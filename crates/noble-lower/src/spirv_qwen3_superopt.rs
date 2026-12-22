#![forbid(unsafe_code)]
//! Superoptimized Borealis SPIR-V 1.5 Qwen3-4B-4bit Compute Kernels (`arch_id = 16..=21`).
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`, `#![forbid(unsafe_code)]`, zero `#[allow]`):
//! - Exploits exact Qwen3-4B-4bit dimensions (`K in {2560, 4096, 9728}`, all exact multiples of
//!   `512 = 16 lanes * 32 nibbles/uvec4`; `N in {1024, 2560, 4096, 9728, 151936}`, all exact
//!   multiples of `16`):
//!   - **128-bit coalesced `uvec4` weight loads** (32 nibbles/load = 256B cache-line-aligned
//!     burst per 16-lane half-warp, 4x fewer LSU load instructions than scalar `u32`).
//!   - **128-bit coalesced `vec4` activation loads** (8 `vec4`s = 32 FP32s loaded ONCE per
//!     half-warp and reused across 2 or 4 output rows + shared `xsum = sum(x)`).
//!   - **4x fewer BF16 scale/bias loads** (`group_idx = k_uvec4 >> 1`, exact single-group
//!     invariance for `group_size = 64`).
//!   - **4-cycle 16-lane `OpGroupNonUniformShuffleXor`** (`masks 8, 4, 2, 1`, never crossing
//!     half-warp boundary bit 4) + single-cycle `GLSL.std.450 Fma`.
//! - Emits 6 superoptimized compute shaders packed into `NFAT` v3 alongside `arch_id = 6..=15`:
//!   - `arch_id = 16`: `noble_q4_gemv_uvec4_16lane_bf16` (1 row/half-warp, 4 rows/WG)
//!   - `arch_id = 17`: `noble_q4_gemv_uvec4_2row_bf16` (2 rows/half-warp sharing `X`, 8 rows/WG)
//!   - `arch_id = 18`: `noble_q4_fused_gate_up_swiglu_uvec4_bf16` (2 rows/half-warp fused
//!     `SiLU(gate(x)) * up(x)`, 4 weight streams sharing ONE `X` load, eliminating 72 dispatches
//!     + 36 full-GPU barriers + 2.8 MB intermediate traffic/token)
//!   - `arch_id = 19`: `noble_rmsnorm_vec4_bf16` (128-bit `vec4` X/Y + 64-bit `uvec2` BF16 weights)
//!   - `arch_id = 20`: `noble_q4_gemv_uvec4_4row_bf16` (4 rows/half-warp sharing `X`, 16 rows/WG)
//!   - `arch_id = 21`: `noble_q4_gemm_prefill4_uvec4_bf16` (4-token batched Q4 GEMM reusing `W`,
//!     `S`, `B` and unpacked nibbles across 4 prompt tokens, cutting prefill weight traffic 4x)

use crate::spirv_qwen3_borealis::{
    emit_load_bf16_as_f32, finalize_spirv15, Bf16LoadCtx, IdGen, Qwen3SpirvInst, ADDR_LOGICAL,
    BARRIER_WG_ACQREL, BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER,
    CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN, DEC_DESC_SET,
    DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_EXP, GLSL_FMA, GLSL_INVERSE_SQRT, MEM_VULKAN,
    MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_FADD, OP_FDIV, OP_FMUL, OP_IADD, OP_IEQUAL, OP_IMUL,
    OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN, SC_INPUT,
    SC_PUSH_CONSTANT, SC_STORAGE_BUFFER, SC_WORKGROUP,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_Q4_GEMV_UVEC4_16LANE_ARCH_ID: u32 = 16;
pub const BOREALIS_Q4_GEMV_UVEC4_2ROW_ARCH_ID: u32 = 17;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_UVEC4_ARCH_ID: u32 = 18;
pub const BOREALIS_RMSNORM_VEC4_BF16_ARCH_ID: u32 = 19;
pub const BOREALIS_Q4_GEMV_UVEC4_4ROW_ARCH_ID: u32 = 20;
pub const BOREALIS_Q4_GEMM_PREFILL4_UVEC4_ARCH_ID: u32 = 21;

#[derive(Clone, Copy)]
pub(crate) struct Uvec4DotCtx {
    pub(crate) id_u32: u32,
    pub(crate) id_f32: u32,
    pub(crate) id_uvec4: u32,
    pub(crate) id_ptr_sb_uvec4: u32,
    pub(crate) id_glsl: u32,
    pub(crate) bf16: Bf16LoadCtx,
    pub(crate) c0: u32,
    pub(crate) c15: u32,
    pub(crate) cf0: u32,
    pub(crate) shifts: [u32; 7], // 4, 8, 12, 16, 20, 24, 28
}

#[derive(Clone, Copy)]
pub(crate) struct WeightBufs {
    pub(crate) var_w: u32,
    pub(crate) var_s: u32,
    pub(crate) var_b: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct ShuffleCtx {
    pub(crate) id_f32: u32,
    pub(crate) c_scope_sg: u32,
    pub(crate) c8: u32,
    pub(crate) c4: u32,
    pub(crate) c2: u32,
    pub(crate) c1: u32,
}

/// Emit 4-cycle 16-lane half-warp sum reduction using `OpGroupNonUniformShuffleXor(8, 4, 2, 1)`.
/// Never crosses bit 4, so lanes `[0..15]` and `[16..31]` reduce independently in parallel.
pub(crate) fn emit_halfwarp_shuffle_xor_reduce(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    sc: ShuffleCtx,
    val: u32,
) -> u32 {
    let mut cur = val;
    for mask in [sc.c8, sc.c4, sc.c2, sc.c1] {
        let shuf = g.id();
        let sum = g.id();
        insts.push(Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
            result_type: sc.id_f32,
            result_id: shuf,
            exec_scope: sc.c_scope_sg,
            val: cur,
            mask,
        });
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: sc.id_f32,
            result_id: sum,
            lhs: cur,
            rhs: shuf,
        });
        cur = sum;
    }
    cur
}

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
    // Tree-reduce 8 vec4 -> 1 vec4 -> 1 scalar f32 (7 vec4 adds + 3 f32 adds)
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
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: ctx.id_f32, result_id: e01, lhs: e[0], rhs: e[1] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: ctx.id_f32, result_id: e23, lhs: e[2], rhs: e[3] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: ctx.id_f32, result_id: xsum, lhs: e01, rhs: e23 },
    ]);
    (scalars, xsum)
}

#[derive(Clone, Copy)]
pub(crate) struct DotRowStep {
    pub(crate) bufs: WeightBufs,
    pub(crate) w_idx: u32,
    pub(crate) g_idx: u32,
    pub(crate) xsum: u32,
    pub(crate) acc: u32,
}

/// Emit one 128-bit `uvec4` (`32` Q4 nibbles) load + 1 BF16 scale + 1 BF16 bias + 32 FMAs
/// against preloaded `x_floats[0..32]` and shared `xsum`, returning updated `acc`.
pub(crate) fn emit_uvec4_q4_dot_with_x(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: Uvec4DotCtx,
    step: DotRowStep,
    x_floats: &[u32; 32],
) -> u32 {
    let ptr_w = g.id();
    let w_vec = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_uvec4,
            result_id: ptr_w,
            base: step.bufs.var_w,
            indexes: vec![ctx.c0, step.w_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_uvec4,
            result_id: w_vec,
            ptr: ptr_w,
        },
    ]);
    let scale = emit_load_bf16_as_f32(g, insts, ctx.bf16, step.bufs.var_s, step.g_idx);
    let bias = emit_load_bf16_as_f32(g, insts, ctx.bf16, step.bufs.var_b, step.g_idx);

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

/// Emit `noble_q4_gemv_uvec4_{16lane,2row,4row}_bf16` (`rows_per_hw in {1, 2, 4}`).
///
/// Layout & Dispatch (`LocalSize = (32, 2, 1)` = 4 half-warps/WG):
/// - `rows_per_hw = 1`: 4 rows/WG, dispatch `(1, N / 4, 1)`
/// - `rows_per_hw = 2`: 8 rows/WG, dispatch `(1, N / 8, 1)`
/// - `rows_per_hw = 4`: 16 rows/WG, dispatch `(1, N / 16, 1)`
/// - Bindings: `0: X (vec4[])`, `1: W (uvec4[])`, `2: S (u32[] bf16)`, `3: B (u32[] bf16)`, `4: Y (f32[])`
/// - Push constants: `[N, K, add_residual, dst_offset]`
fn emit_q4_gemv_uvec4_multirow(
    entry_name: &str,
    rows_per_hw: usize,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(768);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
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

    // Header
    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_s, var_b, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    // Types
    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
    ]);

    // Constants
    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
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
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });

    // Variables
    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_s, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_b, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
    ]);

    // Function body
    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw_hi = g.id();
    let ly_sh = g.id();
    let hw_local = g.id();
    let wgy_sh = g.id();
    let hw_global = g.id();

    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_res = g.id();
    let add_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw_hi, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly_sh, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: hw_local, lhs: ly_sh, rhs: hw_hi },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: hw_global, lhs: wgy_sh, rhs: hw_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_res, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_res, ptr: p_res },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
    ]);

    let row_base = match rows_per_hw {
        1 => hw_global,
        2 => {
            let r = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_SHIFT_LEFT_LOGICAL,
                result_type: id_u32,
                result_id: r,
                lhs: hw_global,
                rhs: c1,
            });
            r
        }
        4 => {
            let r = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_SHIFT_LEFT_LOGICAL,
                result_type: id_u32,
                result_id: r,
                lhs: hw_global,
                rhs: c2,
            });
            r
        }
        _ => {
            return Err(TensorKernelError::SpirvValidation(
                "unsupported rows_per_hw".into(),
            ))
        }
    };

    let row_ok = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row_base, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
    ]);

    // Precompute per-row base offsets for W (uvec4 stride = K >> 5) and S/B (group stride = K >> 6)
    let k_uvec4 = g.id();
    let k_groups = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
    ]);

    let mut row_ids = Vec::with_capacity(rows_per_hw);
    let mut w_bases = Vec::with_capacity(rows_per_hw);
    let mut g_bases = Vec::with_capacity(rows_per_hw);
    let row_offs = [c0, c1, c2, c3];
    for (r, &off) in row_offs.iter().enumerate().take(rows_per_hw) {
        let rid = if r == 0 {
            row_base
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: id,
                lhs: row_base,
                rhs: off,
            });
            id
        };
        let wb = g.id();
        let gb = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: wb, lhs: rid, rhs: k_uvec4 },
            Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: gb, lhs: rid, rhs: k_groups },
        ]);
        row_ids.push(rid);
        w_bases.push(wb);
        g_bases.push(gb);
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    // Loop header: phi_k = lane; phi_k < k_uvec4; phi_k += 16
    let phi_k = g.id();
    let k_next = g.id();
    let phi_accs: Vec<u32> = (0..rows_per_hw).map(|_| g.id()).collect();
    let acc_nexts: Vec<u32> = (0..rows_per_hw).map(|_| g.id()).collect();
    let cmp_k = g.id();

    insts.push(Qwen3SpirvInst::OpLabel(lbl_hdr));
    insts.push(Qwen3SpirvInst::OpPhi {
        result_type: id_u32,
        result_id: phi_k,
        pairs: vec![(lane, lbl_in), (k_next, lbl_cont)],
    });
    for r in 0..rows_per_hw {
        insts.push(Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_accs[r],
            pairs: vec![(cf0, lbl_in), (acc_nexts[r], lbl_cont)],
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
    ]);

    // Loop body: load 8x vec4 X ONCE + compute shared xsum ONCE, then dot against all rows_per_hw
    insts.push(Qwen3SpirvInst::OpLabel(lbl_body));
    let x_v4_base = g.id();
    let g_off = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
    ]);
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

    let dot_ctx = Uvec4DotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        bf16: Bf16LoadCtx {
            id_u32,
            id_f32,
            id_ptr_sb_u32,
            c0,
            c1,
            c4,
            c_hi_mask,
        },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };
    let wbufs = WeightBufs { var_w, var_s, var_b };

    let mut body_results = Vec::with_capacity(rows_per_hw);
    for r in 0..rows_per_hw {
        let w_idx = g.id();
        let g_idx = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_bases[r], rhs: phi_k },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_bases[r], rhs: g_off },
        ]);
        let res = emit_uvec4_q4_dot_with_x(
            &mut g,
            &mut insts,
            dot_ctx,
            DotRowStep { bufs: wbufs, w_idx, g_idx, xsum, acc: phi_accs[r] },
            &x_floats,
        );
        body_results.push(res);
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_cont));

    // Continue block: bind acc_nexts via fadd(res, 0.0) and increment phi_k += 16
    insts.push(Qwen3SpirvInst::OpLabel(lbl_cont));
    for r in 0..rows_per_hw {
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: acc_nexts[r],
            lhs: body_results[r],
            rhs: cf0,
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Merge: 16-lane ShuffleXor reduce per row, lane 0 stores Y[dst_off + row] (+ optional residual)
    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let sc = ShuffleCtx { id_f32, c_scope_sg: c3, c8, c4, c2, c1 };
    let mut reduced = Vec::with_capacity(rows_per_hw);
    for &acc in &phi_accs {
        reduced.push(emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, acc));
    }
    let is_l0 = g.id();
    let lbl_after_l0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
    ]);

    let has_res = g.id();
    insts.push(Qwen3SpirvInst::OpBinary {
        opcode: OP_INOT_EQUAL,
        result_type: id_bool,
        result_id: has_res,
        lhs: add_res,
        rhs: c0,
    });
    for r in 0..rows_per_hw {
        let y_idx = g.id();
        let ptr_y = g.id();
        let lbl_res = g.id();
        let lbl_ow = g.id();
        let lbl_rmerge = g.id();
        let old_y = g.id();
        let sum_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row_ids[r] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
            Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
            Qwen3SpirvInst::OpBranchConditional { cond: has_res, t: lbl_res, f: lbl_ow },
            Qwen3SpirvInst::OpLabel(lbl_res),
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: ptr_y },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: reduced[r] },
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
            Qwen3SpirvInst::OpBranch(lbl_rmerge),
            Qwen3SpirvInst::OpLabel(lbl_ow),
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: reduced[r] },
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

/// Emit `arch_id = 16`: 1-row/half-warp `uvec4` 16-lane Q4 GEMV (`LocalSize = (32, 2, 1)`, 4 rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_16lane_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    emit_q4_gemv_uvec4_multirow("noble_q4_gemv_uvec4_16lane_bf16", 1)
}

/// Emit `arch_id = 17`: 2-row/half-warp `uvec4` Q4 GEMV sharing `X` (`LocalSize = (32, 2, 1)`, 8 rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_2row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    emit_q4_gemv_uvec4_multirow("noble_q4_gemv_uvec4_2row_bf16", 2)
}

/// Emit `arch_id = 20`: 4-row/half-warp `uvec4` Q4 GEMV sharing `X` (`LocalSize = (32, 2, 1)`, 16 rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_4row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    emit_q4_gemv_uvec4_multirow("noble_q4_gemv_uvec4_4row_bf16", 4)
}

/// Emit `arch_id = 18`: Fused 2-row `gate_proj + up_proj + SwiGLU` (`SiLU(gate(x)) * up(x)`).
///
/// Layout & Dispatch (`LocalSize = (32, 2, 1)` = 4 half-warps = 8 MLP rows/WG, dispatch `(1, N/8, 1)`):
/// - Bindings:
///   - `0: X (vec4[])`
///   - `1: W_gate (uvec4[])`, `2: S_gate (u32[] bf16)`, `3: B_gate (u32[] bf16)`
///   - `4: W_up (uvec4[])`,   `5: S_up (u32[] bf16)`,   `6: B_up (u32[] bf16)`
///   - `7: Y (f32[])` (`buf_mlp`, written directly without intermediate `gate`/`up` buffers!)
/// - Push constants: `[N, K, 0, dst_offset]`
pub fn emit_spirv15_borealis_q4_fused_gate_up_swiglu_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(900);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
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
    let var_wg = g.id();
    let var_sg = g.id();
    let var_bg = g.id();
    let var_wu = g.id();
    let var_su = g.id();
    let var_bu = g.id();
    let var_y = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_fused_gate_up_swiglu_uvec4_bf16".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu,
                var_y,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu, var_y]
        .into_iter()
        .enumerate()
    {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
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
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    let cf1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_wg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_sg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_bg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_wu, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_su, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_bu, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
    ]);

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw_hi = g.id();
    let ly_sh = g.id();
    let hw_local = g.id();
    let wgy_sh = g.id();
    let hw_global = g.id();
    let row0 = g.id();
    let row1 = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
    let row_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw_hi, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly_sh, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: hw_local, lhs: ly_sh, rhs: hw_hi },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: hw_global, lhs: wgy_sh, rhs: hw_local },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: row0, lhs: hw_global, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row1, lhs: row0, rhs: c1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row0, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
    ]);

    let k_uvec4 = g.id();
    let k_groups = g.id();
    let w_base0 = g.id();
    let g_base0 = g.id();
    let w_base1 = g.id();
    let g_base1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base0, lhs: row0, rhs: k_uvec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base0, lhs: row0, rhs: k_groups },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base1, lhs: row1, rhs: k_uvec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base1, lhs: row1, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_g0 = g.id();
    let phi_u0 = g.id();
    let phi_g1 = g.id();
    let phi_u1 = g.id();
    let g0_next = g.id();
    let u0_next = g.id();
    let g1_next = g.id();
    let u1_next = g.id();
    let cmp_k = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_g0, pairs: vec![(cf0, lbl_in), (g0_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_u0, pairs: vec![(cf0, lbl_in), (u0_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_g1, pairs: vec![(cf0, lbl_in), (g1_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_u1, pairs: vec![(cf0, lbl_in), (u1_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
    ]);

    insts.push(Qwen3SpirvInst::OpLabel(lbl_body));
    let x_v4_base = g.id();
    let g_off = g.id();
    let w_idx0 = g.id();
    let g_idx0 = g.id();
    let w_idx1 = g.id();
    let g_idx1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx0, lhs: w_base0, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx0, lhs: g_base0, rhs: g_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx1, lhs: w_base1, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx1, lhs: g_base1, rhs: g_off },
    ]);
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
    let dot_ctx = Uvec4DotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        bf16: Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };
    let gate_bufs = WeightBufs { var_w: var_wg, var_s: var_sg, var_b: var_bg };
    let up_bufs = WeightBufs { var_w: var_wu, var_s: var_su, var_b: var_bu };

    let bg0 = emit_uvec4_q4_dot_with_x(&mut g, &mut insts, dot_ctx, DotRowStep { bufs: gate_bufs, w_idx: w_idx0, g_idx: g_idx0, xsum, acc: phi_g0 }, &x_floats);
    let bu0 = emit_uvec4_q4_dot_with_x(&mut g, &mut insts, dot_ctx, DotRowStep { bufs: up_bufs, w_idx: w_idx0, g_idx: g_idx0, xsum, acc: phi_u0 }, &x_floats);
    let bg1 = emit_uvec4_q4_dot_with_x(&mut g, &mut insts, dot_ctx, DotRowStep { bufs: gate_bufs, w_idx: w_idx1, g_idx: g_idx1, xsum, acc: phi_g1 }, &x_floats);
    let bu1 = emit_uvec4_q4_dot_with_x(&mut g, &mut insts, dot_ctx, DotRowStep { bufs: up_bufs, w_idx: w_idx1, g_idx: g_idx1, xsum, acc: phi_u1 }, &x_floats);

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: g0_next, lhs: bg0, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: u0_next, lhs: bu0, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: g1_next, lhs: bg1, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: u1_next, lhs: bu1, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let sc = ShuffleCtx { id_f32, c_scope_sg: c3, c8, c4, c2, c1 };
    let rg0 = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_g0);
    let ru0 = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_u0);
    let rg1 = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_g1);
    let ru1 = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_u1);

    let is_l0 = g.id();
    let lbl_after_l0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
    ]);

    // Fused SwiGLU: (g / (1 + exp(-g))) * u -> Y[dst_off + row]
    for (row_id, rg, ru) in [(row0, rg0, ru0), (row1, rg1, ru1)] {
        let neg_g = g.id();
        let exp_ng = g.id();
        let denom = g.id();
        let silu = g.id();
        let prod = g.id();
        let y_idx = g.id();
        let ptr_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpFNegate { result_type: id_f32, result_id: neg_g, val: rg },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: exp_ng, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![neg_g] },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: denom, lhs: cf1, rhs: exp_ng },
            Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: silu, lhs: rg, rhs: denom },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: prod, lhs: silu, rhs: ru },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row_id },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: prod },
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

    finalize_spirv15("noble_q4_fused_gate_up_swiglu_uvec4_bf16", g.bound(), &insts)
}

/// Emit `arch_id = 19`: 128-bit `vec4` RMSNorm (`X: vec4[]`, `W: uvec2[]` BF16, `Y: vec4[]`).
///
/// Layout & Dispatch (`LocalSize = (256, 1, 1)`, dispatch `(1, 1, 1)`):
/// - Push constants: `[N, eps_bits, 0, 0]` (`N` must be a multiple of 4; `2560 = 640 * 4`).
pub fn emit_spirv15_borealis_rmsnorm_vec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(320);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec2 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_vec4 = g.id();
    let id_ra_uvec2 = g.id();
    let id_sb_vec4 = g.id();
    let id_sb_uvec2 = g.id();
    let id_pc_st = g.id();

    let c8 = g.id();
    let id_arr_f8 = g.id();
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
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_rmsnorm_vec4_bf16".into(),
            interface_ids: vec![var_lid, var_pc, var_x, var_w, var_y, var_wg],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![256, 1, 1],
        },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec2, decoration: DEC_ARRAY_STRIDE, literals: vec![8] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec2, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec2, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec2, component: id_u32, count: 2 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f8, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec2, element: id_uvec2 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec2, members: vec![id_ra_uvec2] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec2_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec2, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_arr, storage_class: SC_WORKGROUP, pointee: id_arr_f8 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c5 = mk_u(5);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c16 = mk_u(16);
    let c31 = mk_u(31);
    let c256 = mk_u(256);
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });
    let c_slots = [c0, c1, c2, c3, c4, c5, c6, c7];

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec2_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_arr, result_id: var_wg, storage_class: SC_WORKGROUP },
    ]);

    let lbl_entry = g.id();
    let lbl_h1 = g.id();
    let lbl_b1 = g.id();
    let lbl_c1 = g.id();
    let lbl_m1 = g.id();
    let lbl_store_sg = g.id();
    let lbl_after_sg = g.id();
    let lbl_h2 = g.id();
    let lbl_b2 = g.id();
    let lbl_c2 = g.id();
    let lbl_m2 = g.id();

    let p_tid = g.id();
    let tid = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let n_v4 = g.id();
    let p_eps = g.id();
    let eps_u = g.id();
    let eps_f = g.id();
    let lane = g.id();
    let sg_id = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_tid, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: tid, ptr: p_tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: n_v4, lhs: n_val, rhs: c2 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_eps, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: eps_u, ptr: p_eps },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: eps_f, val: eps_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: tid, rhs: c31 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: sg_id, lhs: tid, rhs: c5 },
        Qwen3SpirvInst::OpBranch(lbl_h1),
    ]);

    // Pass 1: vectorized vec4 sum of squares
    let phi_i1 = g.id();
    let phi_ss = g.id();
    let i1_next = g.id();
    let ss_next = g.id();
    let cmp1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_h1),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i1, pairs: vec![(tid, lbl_entry), (i1_next, lbl_c1)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_ss, pairs: vec![(cf0, lbl_entry), (ss_next, lbl_c1)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp1, lhs: phi_i1, rhs: n_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_m1, cont: lbl_c1, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp1, t: lbl_b1, f: lbl_m1 },
        Qwen3SpirvInst::OpLabel(lbl_b1),
    ]);
    let ptr_x1 = g.id();
    let xv1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_x1, base: var_x, indexes: vec![c0, phi_i1] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv1, ptr: ptr_x1 },
    ]);
    let mut cur_ss = phi_ss;
    for comp in 0..4 {
        let xc = g.id();
        let nxt = if comp == 3 { ss_next } else { g.id() };
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv1, index: comp as u32 },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: nxt, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, xc, cur_ss] },
        ]);
        cur_ss = nxt;
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_c1),
        Qwen3SpirvInst::OpLabel(lbl_c1),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i1_next, lhs: phi_i1, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_h1),
    ]);

    // Subgroup + 8-slot workgroup reduction
    let sg_sum = g.id();
    let is_l0 = g.id();
    let p_wg_s = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_m1),
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: sg_sum, exec_scope: c3, group_op: 0, val: phi_ss },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_sg, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_store_sg, f: lbl_after_sg },
        Qwen3SpirvInst::OpLabel(lbl_store_sg),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_wg_s, base: var_wg, indexes: vec![sg_id] },
        Qwen3SpirvInst::OpStore { ptr: p_wg_s, obj: sg_sum },
        Qwen3SpirvInst::OpBranch(lbl_after_sg),
        Qwen3SpirvInst::OpLabel(lbl_after_sg),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
    ]);

    // Unrolled 8-way workgroup sum
    let mut tot = cf0;
    for cslot in c_slots {
        let p_w = g.id();
        let v_w = g.id();
        let nxt = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_w, base: var_wg, indexes: vec![cslot] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v_w, ptr: p_w },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: nxt, lhs: tot, rhs: v_w },
        ]);
        tot = nxt;
    }
    let nf = g.id();
    let mean = g.id();
    let mean_eps = g.id();
    let inv_rms = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: nf, val: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: mean, lhs: tot, rhs: nf },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: mean_eps, lhs: mean, rhs: eps_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: inv_rms, ext_set: id_glsl, inst: GLSL_INVERSE_SQRT, operands: vec![mean_eps] },
        Qwen3SpirvInst::OpBranch(lbl_h2),
    ]);

    // Pass 2: load vec4 X + uvec2 W (4 BF16s), scale, store vec4 Y
    let phi_i2 = g.id();
    let i2_next = g.id();
    let cmp2 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_h2),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i2, pairs: vec![(tid, lbl_after_sg), (i2_next, lbl_c2)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp2, lhs: phi_i2, rhs: n_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_m2, cont: lbl_c2, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp2, t: lbl_b2, f: lbl_m2 },
        Qwen3SpirvInst::OpLabel(lbl_b2),
    ]);

    let ptr_x2 = g.id();
    let xv2 = g.id();
    let ptr_w2 = g.id();
    let wv2 = g.id();
    let w01 = g.id();
    let w23 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_x2, base: var_x, indexes: vec![c0, phi_i2] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv2, ptr: ptr_x2 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec2, result_id: ptr_w2, base: var_w, indexes: vec![c0, phi_i2] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec2, result_id: wv2, ptr: ptr_w2 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w01, composite: wv2, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w23, composite: wv2, index: 1 },
    ]);

    // Unpack 4 BF16s from (w01, w23): lo -> (word << 16), hi -> (word & 0xFFFF_0000)
    let mut y_comps = Vec::with_capacity(4);
    for (idx, (w_src, is_hi)) in [(w01, false), (w01, true), (w23, false), (w23, true)].into_iter().enumerate() {
        let bits = g.id();
        let wf = g.id();
        let xc = g.id();
        let xs = g.id();
        let yc = g.id();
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
        insts.extend([
            Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: wf, val: bits },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv2, index: idx as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: xs, lhs: xc, rhs: inv_rms },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: yc, lhs: xs, rhs: wf },
        ]);
        y_comps.push(yc);
    }

    let yv = g.id();
    let ptr_y2 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: yv, constituents: y_comps },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_y2, base: var_y, indexes: vec![c0, phi_i2] },
        Qwen3SpirvInst::OpStore { ptr: ptr_y2, obj: yv },
        Qwen3SpirvInst::OpBranch(lbl_c2),
        Qwen3SpirvInst::OpLabel(lbl_c2),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i2_next, lhs: phi_i2, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_h2),
        Qwen3SpirvInst::OpLabel(lbl_m2),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_rmsnorm_vec4_bf16", g.bound(), &insts)
}

/// Emit `arch_id = 21`: 4-token batched Q4 GEMM (`noble_q4_gemm_prefill4_uvec4_bf16`).
///
/// Loads each `uvec4` weight word + BF16 scale + BF16 bias and unpacks nibbles ONCE, reusing
/// them across 4 contiguous prompt tokens in `X` (`token t` at `t * (K >> 2)`) and storing to
/// `Y[dst_offset + t * N + row]` (+ optional `add_residual`). Cuts prompt prefill weight traffic
/// by 4x!
///
/// Layout & Dispatch (`LocalSize = (32, 2, 1)` = 4 rows/WG, dispatch `(1, N / 4, 1)`):
/// - Bindings: `0: X (vec4[], 4*K floats)`, `1: W (uvec4[])`, `2: S (u32[] bf16)`, `3: B (u32[] bf16)`, `4: Y (f32[])`
/// - Push constants: `[N, K, add_residual, dst_offset]`
pub fn emit_spirv15_borealis_q4_gemm_prefill4_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(950);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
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

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_gemm_prefill4_uvec4_bf16".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_s, var_b, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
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
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });
    let shifts = [c4, c8, c12, c16, c20, c24, c28];

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_s, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_b, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
    ]);

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw_hi = g.id();
    let ly_sh = g.id();
    let hw_local = g.id();
    let wgy_sh = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_res = g.id();
    let add_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
    let row_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw_hi, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly_sh, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: hw_local, lhs: ly_sh, rhs: hw_hi },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy_sh, rhs: hw_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_res, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_res, ptr: p_res },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
    ]);

    let k_uvec4 = g.id();
    let k_groups = g.id();
    let k_v4 = g.id();
    let k_v4_2 = g.id();
    let k_v4_3 = g.id();
    let w_base = g.id();
    let g_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_v4, lhs: k_val, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_v4_2, lhs: k_v4, rhs: k_v4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_v4_3, lhs: k_v4_2, rhs: k_v4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base, lhs: row, rhs: k_uvec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_a = [g.id(), g.id(), g.id(), g.id()];
    let a_next = [g.id(), g.id(), g.id(), g.id()];
    let cmp_k = g.id();

    insts.push(Qwen3SpirvInst::OpLabel(lbl_hdr));
    insts.push(Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] });
    for t in 0..4 {
        insts.push(Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_a[t], pairs: vec![(cf0, lbl_in), (a_next[t], lbl_cont)] });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    // Load W (uvec4), scale, bias ONCE for all 4 tokens
    let w_idx = g.id();
    let g_off = g.id();
    let g_idx = g.id();
    let ptr_w = g.id();
    let w_vec = g.id();
    let x_v4_0 = g.id();
    let x_v4_1 = g.id();
    let x_v4_2 = g.id();
    let x_v4_3 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_base, rhs: g_off },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec4, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec4, result_id: w_vec, ptr: ptr_w },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_0, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: x_v4_1, lhs: x_v4_0, rhs: k_v4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: x_v4_2, lhs: x_v4_0, rhs: k_v4_2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: x_v4_3, lhs: x_v4_0, rhs: k_v4_3 },
    ]);
    let bf16 = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let scale = emit_load_bf16_as_f32(&mut g, &mut insts, bf16, var_s, g_idx);
    let bias = emit_load_bf16_as_f32(&mut g, &mut insts, bf16, var_b, g_idx);

    let tok_x_bases = [x_v4_0, x_v4_1, x_v4_2, x_v4_3];
    let mut dq = [cf0; 4];
    let mut xs = [cf0; 4];

    // Process 1 u32 word (8 nibbles) at a time: unpack 8 nibbles ONCE, dot with all 4 tokens
    let c_w_offs = [c0, c1, c2, c3, c4, c5, c6, c7];
    for wi in 0..4 {
        let word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: word,
            composite: w_vec,
            index: wi as u32,
        });
        let mut qf = [0u32; 8];
        for ni in 0..8 {
            let nib = match ni {
                0 => {
                    let m = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: word, rhs: c15 });
                    m
                }
                7 => {
                    let s = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[6] });
                    s
                }
                _ => {
                    let s = g.id();
                    let m = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[ni - 1] },
                        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: s, rhs: c15 },
                    ]);
                    m
                }
            };
            let q = g.id();
            insts.push(Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: q, val: nib });
            qf[ni] = q;
        }
        for t in 0..4 {
            for pair in 0..2 {
                let v_off = wi * 2 + pair;
                let idx_v = if v_off == 0 {
                    tok_x_bases[t]
                } else {
                    let id = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_IADD,
                        result_type: id_u32,
                        result_id: id,
                        lhs: tok_x_bases[t],
                        rhs: c_w_offs[v_off],
                    });
                    id
                };
                let ptr_xv = g.id();
                let xv = g.id();
                insts.extend([
                    Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_xv, base: var_x, indexes: vec![c0, idx_v] },
                    Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: ptr_xv },
                ]);
                for c in 0..4 {
                    let xc = g.id();
                    let dq_n = g.id();
                    let xs_n = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c as u32 },
                        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: dq_n, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, qf[pair * 4 + c], dq[t]] },
                        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: xs_n, lhs: xs[t], rhs: xc },
                    ]);
                    dq[t] = dq_n;
                    xs[t] = xs_n;
                }
            }
        }
    }

    let mut body_res = [0u32; 4];
    for t in 0..4 {
        let ab = g.id();
        let a_s = g.id();
        insts.extend([
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: ab, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![bias, xs[t], phi_a[t]] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: a_s, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![scale, dq[t], ab] },
        ]);
        body_res[t] = a_s;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
    ]);
    for t in 0..4 {
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: a_next[t],
            lhs: body_res[t],
            rhs: cf0,
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let sc = ShuffleCtx { id_f32, c_scope_sg: c3, c8, c4, c2, c1 };
    let mut reduced = [0u32; 4];
    for t in 0..4 {
        reduced[t] = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_a[t]);
    }

    let is_l0 = g.id();
    let lbl_after_l0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
    ]);
    let has_res = g.id();
    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: has_res, lhs: add_res, rhs: c0 });

    let y_base = g.id();
    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_base, lhs: dst_off, rhs: row });
    let mut cur_y_idx = y_base;
    for (t, &red_val) in reduced.iter().enumerate() {
        if t > 0 {
            let nxt = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: nxt, lhs: cur_y_idx, rhs: n_val });
            cur_y_idx = nxt;
        }
        let ptr_y = g.id();
        let lbl_res = g.id();
        let lbl_ow = g.id();
        let lbl_rmerge = g.id();
        let old_y = g.id();
        let sum_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, cur_y_idx] },
            Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
            Qwen3SpirvInst::OpBranchConditional { cond: has_res, t: lbl_res, f: lbl_ow },
            Qwen3SpirvInst::OpLabel(lbl_res),
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: ptr_y },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: red_val },
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
            Qwen3SpirvInst::OpBranch(lbl_rmerge),
            Qwen3SpirvInst::OpLabel(lbl_ow),
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: red_val },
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

    finalize_spirv15("noble_q4_gemm_prefill4_uvec4_bf16", g.bound(), &insts)
}
