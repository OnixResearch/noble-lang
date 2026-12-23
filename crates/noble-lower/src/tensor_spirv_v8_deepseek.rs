#![forbid(unsafe_code)]
//! Wave 8 Noble DeepSeek-V2/V3/V4 Multi-Head Latent Attention (MLA) & Unquantized BF16 Router
//! SPIR-V 1.5 Compute Kernels (`arch_id = 49..=52`) targeting Apple M2 Ultra Borealis
//! (`G14D B1`, Vulkan 1.3, subgroup size 32).
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`):
//! - `arch_id = 49`: `noble_bf16_gemv_vec4` — 16-lane/row vectorized BF16 GEMV for unquantized
//!   BF16 MoE routers (`mlp.gate.weight` `[64, 2048]` in DeepSeek-V2/V3).
//! - `arch_id = 50`: `noble_mla_qk_rope_d192_kv_pack` — 1-dispatch fused DeepSeek interleaved YaRN
//!   RoPE (`d_rope = 64` pairs `(2i, 2i+1)` via precomputed `inv_freq[32]`) + `k_nope[128]`/`k_pe[64]`/`v[128]`
//!   KV cache writer for `d_qk = 192, d_v = 128`.
//! - `arch_id = 51`: `noble_mla_attn_flash8_d192_v128` — 8-SIMDgroup FlashDecoding FP32-KV MLA
//!   attention (`d_qk = 192 = 32*4 + 16*4`, `d_v = 128 = 32*4`, branchless `lane & 15` tail).
//! - `arch_id = 52`: `noble_mla_attn_flash8_q4kv_batch_d192_v128` — 8-SIMDgroup Batched / Paged /
//!   Causal-Tree `Q4-KV` FlashDecoding MLA attention (`6` Q4 blocks/K-head = `144 B` vs `768 B` FP32;
//!   `4` Q4 blocks/V-head = `96 B` vs `512 B` FP32; `5.33x` KV compression, `B = 1..16`).

use crate::spirv_qwen3_borealis::{
    finalize_spirv15, IdGen, Qwen3SpirvInst, ADDR_LOGICAL, BARRIER_WG_ACQREL,
    BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER,
    CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN, DEC_DESC_SET,
    DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_COS, GLSL_EXP, GLSL_FMA, GLSL_FMAX, GLSL_SIN, MEM_VULKAN,
    MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_FADD, OP_FDIV, OP_FMUL, OP_FSUB, OP_IADD, OP_IEQUAL,
    OP_IMUL, OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN,
    SC_INPUT, SC_PUSH_CONSTANT, SC_STORAGE_BUFFER, SC_WORKGROUP,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_BF16_GEMV_VEC4_ARCH_ID: u32 = 49;
pub const BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID: u32 = 50;
pub const BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID: u32 = 51;
pub const BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID: u32 = 52;

/// `arch_id = 49`: 16-lane/row Vectorized Unquantized BF16 GEMV (`4` rows/WG, `LocalSize (32, 2, 1)`).
///
/// - Bindings (3): `0: X (vec4[], K/4)`, `1: W (uvec2[], N * K/4 packed BF16 pairs)`, `2: Y (f32[])`.
/// - Push constants: `[N, K, add_res, dst_off]`.
/// - Dispatch: `(1, N.div_ceil(4), 1)` (`K` multiple of 4).
pub fn compile_borealis_bf16_gemv_vec4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(260);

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
    let id_ra_f32 = g.id();
    let id_sb_vec4 = g.id();
    let id_sb_uvec2 = g.id();
    let id_sb_f32 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_sb_uvec2_st = g.id();
    let id_ptr_sb_uvec2 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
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
            name: "noble_bf16_gemv_vec4".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 2, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec2, decoration: DEC_ARRAY_STRIDE, literals: vec![8] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec2, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec2, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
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
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec2, element: id_uvec2 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec2, members: vec![id_ra_uvec2] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec2_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec2, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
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
    let c8 = mk_u(8);
    let c15 = mk_u(15);
    let c16 = mk_u(16);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_x, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec2_st, var_w, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_y, SC_STORAGE_BUFFER),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_res = g.id();
    let lbl_ow = g.id();
    let lbl_rmerge = g.id();
    let lbl_after_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw = g.id();
    let ly2 = g.id();
    let local_row = g.id();
    let wgy4 = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_add = g.id();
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
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly2, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: local_row, lhs: ly2, rhs: hw },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy4, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy4, rhs: local_row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_add, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_res, ptr: p_add },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_in),
    ]);

    let k_v4 = g.id();
    let w_row_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_v4, lhs: k_val, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row_base, lhs: row, rhs: k_v4 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
    let cmp_k = g.id();
    let px = g.id();
    let xv = g.id();
    let w_idx = g.id();
    let pw = g.id();
    let wv = g.id();
    let w01 = g.id();
    let w23 = g.id();
    let w0_sh = g.id();
    let w0_f = g.id();
    let w1_m = g.id();
    let w1_f = g.id();
    let w2_sh = g.id();
    let w2_f = g.id();
    let w3_m = g.id();
    let w3_f = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_acc, pairs: vec![(cf0, lbl_in), (acc_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px, base: var_x, indexes: vec![c0, phi_k] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: px },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row_base, rhs: phi_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec2, result_id: pw, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec2, result_id: wv, ptr: pw },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w01, composite: wv, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w23, composite: wv, index: 1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: w0_sh, lhs: w01, rhs: c16 },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w0_f, val: w0_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: w1_m, lhs: w01, rhs: c_hi_mask },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w1_f, val: w1_m },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: w2_sh, lhs: w23, rhs: c16 },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w2_f, val: w2_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: w3_m, lhs: w23, rhs: c_hi_mask },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w3_f, val: w3_m },
    ]);
    let wfs = [w0_f, w1_f, w2_f, w3_f];
    let mut cur = phi_acc;
    for (c, &wf) in wfs.iter().enumerate() {
        let xc = g.id();
        let nxt = if c == 3 { acc_next } else { g.id() };
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c as u32 },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: nxt, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, wf, cur] },
        ]);
        cur = nxt;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    // 16-lane half-warp XOR reduction (xor 8, 4, 2, 1)
    let mut sum = phi_acc;
    for xor_m in [c8, c4, c2, c1] {
        let sh = g.id();
        let sm = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: sh, exec_scope: c3, val: sum, mask: xor_m },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sm, lhs: sum, rhs: sh },
        ]);
        sum = sm;
    }

    let is_l0 = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
    let do_res = g.id();
    let y_old = g.id();
    let y_new = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: do_res, lhs: add_res, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: do_res, t: lbl_res, f: lbl_ow },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: y_old, ptr: ptr_y },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: y_new, lhs: y_old, rhs: sum },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: y_new },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_rmerge),
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_bf16_gemv_vec4", g.bound(), &insts)
}

/// `arch_id = 50`: Fused DeepSeek MLA Interleaved YaRN RoPE (`d_rope = 64`) + KV Cache Pack
/// (`d_nope = 128`, `d_qk = 192`, `d_v = 128`).
///
/// - `LocalSize = (128, 1, 1)`, `Grid = (num_heads, 1, 1)`.
/// - Bindings (6):
///   - `0: Q (f32[], [num_heads * 192])` — `[q_nope[128], q_pe[64]]` per head; `q_pe` rotated in-place.
///   - `1: K_NOPE_V (f32[], [num_heads * 256])` — `[k_nope[128], v[128]]` per head from `kv_b_proj`.
///   - `2: K_PE (f32[])` — shared `k_pe[64]` starting at `k_pe_off` inside `kv_a_proj_with_mqa` output.
///   - `3: INV_FREQ (f32[], [32])` — precomputed YaRN `inv_freq[0..32]`.
///   - `4: K_CACHE (f32[])` — writes `[(kv_pos_write * num_heads + h) * 192 + 0..192]`.
///   - `5: V_CACHE (f32[])` — writes `[(kv_pos_write * num_heads + h) * 128 + 0..128]`.
/// - Push constants: `[rope_pos, num_heads, kv_pos_write, k_pe_off]`.
pub fn compile_borealis_mla_qk_rope_d192_kv_pack() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(260);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_fn = g.id();
    let id_ra_f32 = g.id();
    let id_sb_f32 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_q = g.id();
    let var_knv = g.id();
    let var_kpe = g.id();
    let var_invf = g.id();
    let var_kc = g.id();
    let var_vc = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_mla_qk_rope_d192_kv_pack".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_q, var_knv, var_kpe, var_invf, var_kc, var_vc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![128, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_q, var_knv, var_kpe, var_invf, var_kc, var_vc].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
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
    let c7 = mk_u(7);
    let c8 = mk_u(8);
    let c32 = mk_u(32);
    let c128 = mk_u(128);
    let c192 = mk_u(192);

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_f32_st, var_q, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_knv, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_kpe, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_invf, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_kc, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_vc, SC_STORAGE_BUFFER),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_rope = g.id();
    let lbl_done = g.id();

    let p_h = g.id();
    let h = g.id();
    let p_tid = g.id();
    let tid = g.id();
    let p_pos = g.id();
    let rope_pos = g.id();
    let p_nh = g.id();
    let num_heads = g.id();
    let p_kvp = g.id();
    let kv_pos = g.id();
    let p_kpo = g.id();
    let kpe_off = g.id();

    let pos_h = g.id();
    let flat_h = g.id();
    let k_dst_base = g.id();
    let v_dst_base = g.id();
    let knv_base = g.id();
    let kn_idx = g.id();
    let p_kn = g.id();
    let kn_val = g.id();
    let kd_idx = g.id();
    let p_kd = g.id();
    let v_src_base = g.id();
    let v_src_idx = g.id();
    let p_vs = g.id();
    let v_val = g.id();
    let vd_idx = g.id();
    let p_vd = g.id();
    let is_rope = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_h, base: var_wg_id, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: h, ptr: p_h },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_tid, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: tid, ptr: p_tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_pos, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: rope_pos, ptr: p_pos },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_nh, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: num_heads, ptr: p_nh },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_kvp, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: kv_pos, ptr: p_kvp },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_kpo, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: kpe_off, ptr: p_kpo },
        // Copy k_nope[0..128] and v[0..128] for head `h` into K_CACHE / V_CACHE
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: pos_h, lhs: kv_pos, rhs: num_heads },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: flat_h, lhs: pos_h, rhs: h },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: k_dst_base, lhs: flat_h, rhs: c192 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: v_dst_base, lhs: flat_h, rhs: c7 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: knv_base, lhs: h, rhs: c8 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kn_idx, lhs: knv_base, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_kn, base: var_knv, indexes: vec![c0, kn_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: kn_val, ptr: p_kn },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kd_idx, lhs: k_dst_base, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_kd, base: var_kc, indexes: vec![c0, kd_idx] },
        Qwen3SpirvInst::OpStore { ptr: p_kd, obj: kn_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: v_src_base, lhs: knv_base, rhs: c128 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: v_src_idx, lhs: v_src_base, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_vs, base: var_knv, indexes: vec![c0, v_src_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v_val, ptr: p_vs },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: vd_idx, lhs: v_dst_base, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_vd, base: var_vc, indexes: vec![c0, vd_idx] },
        Qwen3SpirvInst::OpStore { ptr: p_vd, obj: v_val },
        // Lanes 0..31 rotate interleaved pairs (2*tid, 2*tid + 1) of q_pe (in-place) and k_pe (-> K_CACHE)
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: is_rope, lhs: tid, rhs: c32 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_rope, t: lbl_rope, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_rope),
    ]);

    let pos_f = g.id();
    let p_if = g.id();
    let inv_f = g.id();
    let angle = g.id();
    let c_val = g.id();
    let s_val = g.id();
    let pair_off = g.id();
    let rope_off0 = g.id();
    let rope_off1 = g.id();

    let q_h_base = g.id();
    let q_idx0 = g.id();
    let q_idx1 = g.id();
    let p_q0 = g.id();
    let p_q1 = g.id();
    let q0 = g.id();
    let q1 = g.id();
    let q0c = g.id();
    let q1s = g.id();
    let qr0 = g.id();
    let q0s = g.id();
    let q1c = g.id();
    let qr1 = g.id();

    let kp_idx0 = g.id();
    let kp_idx1 = g.id();
    let p_kp0 = g.id();
    let p_kp1 = g.id();
    let k0 = g.id();
    let k1 = g.id();
    let k0c = g.id();
    let k1s = g.id();
    let kr0 = g.id();
    let k0s = g.id();
    let k1c = g.id();
    let kr1 = g.id();
    let kc_idx0 = g.id();
    let kc_idx1 = g.id();
    let p_kc0 = g.id();
    let p_kc1 = g.id();

    insts.extend([
        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: pos_f, val: rope_pos },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_if, base: var_invf, indexes: vec![c0, tid] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: inv_f, ptr: p_if },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: angle, lhs: pos_f, rhs: inv_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: c_val, ext_set: id_glsl, inst: GLSL_COS, operands: vec![angle] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: s_val, ext_set: id_glsl, inst: GLSL_SIN, operands: vec![angle] },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: pair_off, lhs: tid, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: rope_off0, lhs: c128, rhs: pair_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: rope_off1, lhs: rope_off0, rhs: c1 },
        // Rotate Q[h*192 + 128 + 2*tid .. +1]
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: q_h_base, lhs: h, rhs: c192 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_idx0, lhs: q_h_base, rhs: rope_off0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_idx1, lhs: q_h_base, rhs: rope_off1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_q0, base: var_q, indexes: vec![c0, q_idx0] },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_q1, base: var_q, indexes: vec![c0, q_idx1] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: q0, ptr: p_q0 },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: q1, ptr: p_q1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: q0c, lhs: q0, rhs: c_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: q1s, lhs: q1, rhs: s_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: qr0, lhs: q0c, rhs: q1s },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: q0s, lhs: q0, rhs: s_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: q1c, lhs: q1, rhs: c_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: qr1, lhs: q0s, rhs: q1c },
        Qwen3SpirvInst::OpStore { ptr: p_q0, obj: qr0 },
        Qwen3SpirvInst::OpStore { ptr: p_q1, obj: qr1 },
        // Rotate shared K_PE[kpe_off + 2*tid .. +1] -> K_CACHE[k_dst_base + 128 + 2*tid .. +1]
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kp_idx0, lhs: kpe_off, rhs: pair_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kp_idx1, lhs: kp_idx0, rhs: c1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_kp0, base: var_kpe, indexes: vec![c0, kp_idx0] },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_kp1, base: var_kpe, indexes: vec![c0, kp_idx1] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: k0, ptr: p_kp0 },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: k1, ptr: p_kp1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: k0c, lhs: k0, rhs: c_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: k1s, lhs: k1, rhs: s_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: kr0, lhs: k0c, rhs: k1s },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: k0s, lhs: k0, rhs: s_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: k1c, lhs: k1, rhs: c_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: kr1, lhs: k0s, rhs: k1c },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kc_idx0, lhs: k_dst_base, rhs: rope_off0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kc_idx1, lhs: k_dst_base, rhs: rope_off1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_kc0, base: var_kc, indexes: vec![c0, kc_idx0] },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_kc1, base: var_kc, indexes: vec![c0, kc_idx1] },
        Qwen3SpirvInst::OpStore { ptr: p_kc0, obj: kr0 },
        Qwen3SpirvInst::OpStore { ptr: p_kc1, obj: kr1 },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_mla_qk_rope_d192_kv_pack", g.bound(), &insts)
}

/// `arch_id = 51`: FlashDecoding 8-SIMDgroup FP32-KV MLA Attention (`d_qk = 192`, `d_v = 128`).
///
/// - `LocalSize = (32, 8, 1)`, `Grid = (num_heads, 1, 1)`.
/// - Bindings (4): `0: Q (vec4[], H*48)`, `1: K_CACHE (vec4[], seq*H*48)`,
///   `2: V_CACHE (vec4[], seq*H*32)`, `3: OUT (vec4[], H*32)`.
/// - Push constants: `[seq_len, num_heads, 0, softmax_scale_bits]`.
pub fn compile_borealis_mla_attn_flash8_d192_v128() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(600);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_arr_f8 = g.id();
    let id_arr_v256 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_wg_f8 = g.id();
    let id_ptr_wg_f = g.id();
    let id_ptr_wg_v256 = g.id();
    let id_ptr_wg_v4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_q = g.id();
    let var_kc = g.id();
    let var_vc = g.id();
    let var_out = g.id();
    let var_sm = g.id();
    let var_sl = g.id();
    let var_so = g.id();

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
            name: "noble_mla_attn_flash8_d192_v128".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_q, var_kc, var_vc, var_out, var_sm, var_sl, var_so],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 8, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_q, var_kc, var_vc, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    let c8 = g.id();
    let c256 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c256, word: 256 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f8, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_v256, element: id_vec4, length_id: c256 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f8, storage_class: SC_WORKGROUP, pointee: id_arr_f8 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_v256, storage_class: SC_WORKGROUP, pointee: id_arr_v256 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_v4, storage_class: SC_WORKGROUP, pointee: id_vec4 },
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
    let c15 = mk_u(15);
    let c16 = mk_u(16);
    let c32 = mk_u(32);
    let c48 = mk_u(48);
    let c_slots8: [u32; 8] = [c0, c1, c2, c3, c4, c5, mk_u(6), mk_u(7)];
    let c_sg_base8: [u32; 8] = [c0, c32, mk_u(64), mk_u(96), mk_u(128), mk_u(160), mk_u(192), mk_u(224)];
    let c_bar = mk_u(BARRIER_WG_ACQREL);

    let cf0 = g.id();
    let cf_neg_inf = g.id();
    let cf_eps = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: (-1.0e30_f32).to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_eps, word: 1.0e-30_f32.to_bits() },
    ]);

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_q, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec4_st, var_kc, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec4_st, var_vc, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec4_st, var_out, SC_STORAGE_BUFFER),
        (id_ptr_wg_f8, var_sm, SC_WORKGROUP),
        (id_ptr_wg_f8, var_sl, SC_WORKGROUP),
        (id_ptr_wg_v256, var_so, SC_WORKGROUP),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_store_ml = g.id();
    let lbl_after_ml = g.id();
    let lbl_sg0 = g.id();
    let lbl_done = g.id();

    let p_h = g.id();
    let h = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_seq = g.id();
    let seq_len = g.id();
    let p_nh = g.id();
    let num_heads = g.id();
    let p_sc = g.id();
    let sc_u = g.id();
    let sc_f = g.id();
    let q_base = g.id();
    let q_lo_idx = g.id();
    let ptr_qlo = g.id();
    let q_lo_vec = g.id();
    let lane_m16 = g.id();
    let lane_hi_off = g.id();
    let q_hi_idx = g.id();
    let ptr_qhi = g.id();
    let q_hi_raw = g.id();
    let is_lo16 = g.id();
    let h_v_base = g.id();
    let out_idx = g.id();
    let k_tok_stride = g.id();
    let v_tok_stride = g.id();
    let k_h_lo = g.id();
    let k_h_hi = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_h, base: var_wg_id, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: h, ptr: p_h },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_sg, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sg, ptr: p_sg },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_seq, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: seq_len, ptr: p_seq },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_nh, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: num_heads, ptr: p_nh },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_sc, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sc_u, ptr: p_sc },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: sc_f, val: sc_u },
        // Load Q_lo (d=0..127) and branchless masked Q_hi (d=128..191 for lane < 16, else 0.0)
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: q_base, lhs: h, rhs: c48 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_lo_idx, lhs: q_base, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_qlo, base: var_q, indexes: vec![c0, q_lo_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: q_lo_vec, ptr: ptr_qlo },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane_m16, lhs: lane, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: lane_hi_off, lhs: c32, rhs: lane_m16 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_hi_idx, lhs: q_base, rhs: lane_hi_off },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_qhi, base: var_q, indexes: vec![c0, q_hi_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: q_hi_raw, ptr: ptr_qhi },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: is_lo16, lhs: lane, rhs: c16 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: h_v_base, lhs: h, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: out_idx, lhs: h_v_base, rhs: lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: k_tok_stride, lhs: num_heads, rhs: c48 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: v_tok_stride, lhs: num_heads, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_h_lo, lhs: q_base, rhs: lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_h_hi, lhs: q_base, rhs: lane_hi_off },
    ]);
    let mut q_lo = [0u32; 4];
    let mut q_hi = [0u32; 4];
    for c in 0..4usize {
        let ql = g.id();
        let qhr = g.id();
        let qh_m = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: ql, composite: q_lo_vec, index: c as u32 },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: qhr, composite: q_hi_raw, index: c as u32 },
            Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: qh_m, cond: is_lo16, obj1: qhr, obj2: cf0 },
        ]);
        q_lo[c] = ql;
        q_hi[c] = qh_m;
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_t = g.id();
    let t_next = g.id();
    let phi_m = g.id();
    let m_next = g.id();
    let phi_l = g.id();
    let l_next = g.id();
    let phi_o = [g.id(), g.id(), g.id(), g.id()];
    let o_next = [g.id(), g.id(), g.id(), g.id()];
    let cmp_t = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_t, pairs: vec![(sg, lbl_entry), (t_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_m, pairs: vec![(cf_neg_inf, lbl_entry), (m_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_l, pairs: vec![(cf0, lbl_entry), (l_next, lbl_cont)] },
    ]);
    for &po in &phi_o {
        let idx = phi_o.iter().position(|&x| x == po).unwrap_or(0);
        insts.push(Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: po, pairs: vec![(cf0, lbl_entry), (o_next[idx], lbl_cont)] });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_t, lhs: phi_t, rhs: seq_len },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_t, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let tk_base = g.id();
    let klo_idx = g.id();
    let khi_idx = g.id();
    let ptr_klo = g.id();
    let ptr_khi = g.id();
    let k_lo_v = g.id();
    let k_hi_v = g.id();
    let tv_base = g.id();
    let v_idx = g.id();
    let ptr_v = g.id();
    let v_vec = g.id();

    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: tk_base, lhs: phi_t, rhs: k_tok_stride },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: klo_idx, lhs: tk_base, rhs: k_h_lo },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: khi_idx, lhs: tk_base, rhs: k_h_hi },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_klo, base: var_kc, indexes: vec![c0, klo_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: k_lo_v, ptr: ptr_klo },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_khi, base: var_kc, indexes: vec![c0, khi_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: k_hi_v, ptr: ptr_khi },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: tv_base, lhs: phi_t, rhs: v_tok_stride },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: v_idx, lhs: tv_base, rhs: out_idx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_v, base: var_vc, indexes: vec![c0, v_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: v_vec, ptr: ptr_v },
    ]);

    let mut dot_lane = cf0;
    for c in 0..4usize {
        let kl = g.id();
        let d_a = g.id();
        let kh = g.id();
        let d_b = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: kl, composite: k_lo_v, index: c as u32 });
        if c == 0 {
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: d_a, lhs: q_lo[c], rhs: kl });
        } else {
            insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d_a, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q_lo[c], kl, dot_lane] });
        }
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: kh, composite: k_hi_v, index: c as u32 },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d_b, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q_hi[c], kh, d_a] },
        ]);
        dot_lane = d_b;
    }

    let dot_tot = g.id();
    let score = g.id();
    let new_m = g.id();
    let dm = g.id();
    let alpha = g.id();
    let ds = g.id();
    let p_val = g.id();
    let l_scaled = g.id();
    let new_l = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: dot_tot, exec_scope: c3, group_op: 0, val: dot_lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: score, lhs: dot_tot, rhs: sc_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: new_m, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![phi_m, score] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: phi_m, rhs: new_m },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: alpha, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: ds, lhs: score, rhs: new_m },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: p_val, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![ds] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: l_scaled, lhs: phi_l, rhs: alpha },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: new_l, lhs: l_scaled, rhs: p_val },
    ]);

    let mut new_o = [0u32; 4];
    for c in 0..4usize {
        let vc = g.id();
        let os = g.id();
        let on = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: vc, composite: v_vec, index: c as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: os, lhs: phi_o[c], rhs: alpha },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![p_val, vc, os] },
        ]);
        new_o[c] = on;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: m_next, lhs: new_m, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: l_next, lhs: new_l, rhs: cf0 },
    ]);
    for c in 0..4usize {
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: o_next[c], lhs: new_o[c], rhs: cf0 });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_next, lhs: phi_t, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    let o_vec = g.id();
    let sg_sh = g.id();
    let so_idx = g.id();
    let p_so = g.id();
    let is_l0 = g.id();
    let p_sm = g.id();
    let p_sl = g.id();
    let is_sg0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: o_vec, constituents: phi_o.to_vec() },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: sg_sh, lhs: sg, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: so_idx, lhs: sg_sh, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p_so, base: var_so, indexes: vec![so_idx] },
        Qwen3SpirvInst::OpStore { ptr: p_so, obj: o_vec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_ml, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_store_ml, f: lbl_after_ml },
        Qwen3SpirvInst::OpLabel(lbl_store_ml),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sm, base: var_sm, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_sm, obj: phi_m },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sl, base: var_sl, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_sl, obj: phi_l },
        Qwen3SpirvInst::OpBranch(lbl_after_ml),
        Qwen3SpirvInst::OpLabel(lbl_after_ml),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_sg0, lhs: sg, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_sg0, t: lbl_sg0, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_sg0),
    ]);

    let mut ms = [0u32; 8];
    let mut ls = [0u32; 8];
    let mut gmax = cf_neg_inf;
    for s in 0..8usize {
        let pm = g.id();
        let mv = g.id();
        let pl = g.id();
        let lv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pm, base: var_sm, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: mv, ptr: pm },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pl, base: var_sl, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: lv, ptr: pl },
        ]);
        ms[s] = mv;
        ls[s] = lv;
        gmax = if s == 0 {
            mv
        } else {
            let mx = g.id();
            insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: mx, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![gmax, mv] });
            mx
        };
    }

    let mut l_tot = cf_eps;
    let mut o_tot = [cf0; 4];
    for s in 0..8usize {
        let dm = g.id();
        let w = g.id();
        let lw = g.id();
        let idx = g.id();
        let p = g.id();
        let ov = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: ms[s], rhs: gmax },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: w, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: lw, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![w, ls[s], l_tot] },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: idx, lhs: c_sg_base8[s], rhs: lane },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p, base: var_so, indexes: vec![idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: ov, ptr: p },
        ]);
        l_tot = lw;
        for (c, ot) in o_tot.iter_mut().enumerate() {
            let oc = g.id();
            let on = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: oc, composite: ov, index: c as u32 },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![w, oc, *ot] },
            ]);
            *ot = on;
        }
    }

    let mut out_c = [0u32; 4];
    for c in 0..4usize {
        let d = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: d, lhs: o_tot[c], rhs: l_tot });
        out_c[c] = d;
    }
    let out_v = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: out_v, constituents: out_c.to_vec() },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_out, base: var_out, indexes: vec![c0, out_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_out, obj: out_v },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_mla_attn_flash8_d192_v128", g.bound(), &insts)
}

/// `arch_id = 52`: Batched / Paged / Causal-Tree `Q4-KV` Flash8 MLA Attention (`d_qk = 192`, `d_v = 128`).
///
/// - `Grid = (num_heads, 1, B)`, `LocalSize = (32, 8, 1)`.
/// - K has `6` Q4 blocks/head (`192 / 32`, `144 B/head` vs `768 B` FP32 = `5.33x`);
///   V has `4` Q4 blocks/head (`128 / 32`, `96 B/head` vs `512 B` FP32 = `5.33x`).
/// - Compatible with `arch_id = 37` (`noble_kv_quant_q4_write`) with zero extra quant kernels!
/// - Bindings (7): `0: Q (vec4[])`, `1: KQ (u32[])`, `2: KM (vec2[])`, `3: VQ (u32[])`,
///   `4: VM (vec2[])`, `5: OUT (vec4[])`, `6: SLOT_META (u32[], [seq_len_b, kv_base_pos_b])`.
/// - Push constants: `[num_heads, 0, 0, softmax_scale_bits]`.
pub fn compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128() -> Result<SpirvModuleArtifact, TensorKernelError> {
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
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_arr_f8 = g.id();
    let id_arr_v256 = g.id();
    let id_ra_u32 = g.id();
    let id_ra_vec2 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_vec2 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_vec2_st = g.id();
    let id_ptr_sb_vec2 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_wg_f8 = g.id();
    let id_ptr_wg_f = g.id();
    let id_ptr_wg_v256 = g.id();
    let id_ptr_wg_v4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_q = g.id();
    let var_kq = g.id();
    let var_km = g.id();
    let var_vq = g.id();
    let var_vm = g.id();
    let var_out = g.id();
    let var_meta = g.id();
    let var_sm = g.id();
    let var_sl = g.id();
    let var_so = g.id();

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
            name: "noble_mla_attn_flash8_q4kv_batch_d192_v128".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_q, var_kq, var_km, var_vq, var_vm, var_out,
                var_meta, var_sm, var_sl, var_so,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 8, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec2, decoration: DEC_ARRAY_STRIDE, literals: vec![8] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec2, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec2, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_q, var_kq, var_km, var_vq, var_vm, var_out, var_meta].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    let c8 = g.id();
    let c256 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec2, component: id_f32, count: 2 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c256, word: 256 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f8, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_v256, element: id_vec4, length_id: c256 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec2, element: id_vec2 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec2, members: vec![id_ra_vec2] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec2_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec2, storage_class: SC_STORAGE_BUFFER, pointee: id_vec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f8, storage_class: SC_WORKGROUP, pointee: id_arr_f8 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_v256, storage_class: SC_WORKGROUP, pointee: id_arr_v256 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_v4, storage_class: SC_WORKGROUP, pointee: id_vec4 },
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
    let c12 = mk_u(12);
    let c15 = mk_u(15);
    let c16 = mk_u(16);
    let c32 = mk_u(32);
    let c48 = mk_u(48);
    let c_slots8: [u32; 8] = [c0, c1, c2, c3, c4, c5, c6, mk_u(7)];
    let c_sg_base8: [u32; 8] = [c0, c32, mk_u(64), mk_u(96), mk_u(128), mk_u(160), mk_u(192), mk_u(224)];
    let c_bar = mk_u(BARRIER_WG_ACQREL);

    let cf0 = g.id();
    let cf_neg_inf = g.id();
    let cf_eps = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: (-1.0e30_f32).to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_eps, word: 1.0e-30_f32.to_bits() },
    ]);

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_q, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_kq, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec2_st, var_km, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_vq, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec2_st, var_vm, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec4_st, var_out, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_meta, SC_STORAGE_BUFFER),
        (id_ptr_wg_f8, var_sm, SC_WORKGROUP),
        (id_ptr_wg_f8, var_sl, SC_WORKGROUP),
        (id_ptr_wg_v256, var_so, SC_WORKGROUP),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_store_ml = g.id();
    let lbl_after_ml = g.id();
    let lbl_sg0 = g.id();
    let lbl_done = g.id();

    let p_h = g.id();
    let h = g.id();
    let p_wgz = g.id();
    let b_idx = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_nh = g.id();
    let num_heads = g.id();
    let p_seq_ov = g.id();
    let seq_ov = g.id();
    let p_kvb_ov = g.id();
    let kvb_ov = g.id();
    let p_sc = g.id();
    let sc_u = g.id();
    let sc_f = g.id();
    let meta_off = g.id();
    let meta_off1 = g.id();
    let p_seq = g.id();
    let seq_meta = g.id();
    let p_kvb = g.id();
    let kvb_meta = g.id();
    let use_ov = g.id();
    let seq_len = g.id();
    let kv_base_pos = g.id();

    let b_h = g.id();
    let qh_flat = g.id();
    let q_base = g.id();
    let q_lo_idx = g.id();
    let ptr_qlo = g.id();
    let q_lo_vec = g.id();
    let lane_m16 = g.id();
    let lane_hi_off = g.id();
    let q_hi_idx = g.id();
    let ptr_qhi = g.id();
    let q_hi_raw = g.id();
    let is_lo16 = g.id();
    let out_base = g.id();
    let out_idx = g.id();

    let lane_blk_lo = g.id();
    let lane_blk_hi_r = g.id();
    let lane_blk_hi = g.id();
    let lane_sw_s = g.id();
    let lane_sw = g.id();
    let lane_hi_b = g.id();
    let hi_shift = g.id();
    let k_blks_tok = g.id();
    let k_h_blks = g.id();
    let k_h_blk_lo = g.id();
    let k_h_blk_hi = g.id();
    let v_blks_tok = g.id();
    let v_h_blks = g.id();
    let v_h_blk = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_h, base: var_wg_id, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: h, ptr: p_h },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgz, base: var_wg_id, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: b_idx, ptr: p_wgz },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_sg, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sg, ptr: p_sg },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_nh, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: num_heads, ptr: p_nh },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_seq_ov, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: seq_ov, ptr: p_seq_ov },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_kvb_ov, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: kvb_ov, ptr: p_kvb_ov },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_sc, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sc_u, ptr: p_sc },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: sc_f, val: sc_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: meta_off, lhs: b_idx, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: meta_off1, lhs: meta_off, rhs: c1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_seq, base: var_meta, indexes: vec![c0, meta_off] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: seq_meta, ptr: p_seq },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_kvb, base: var_meta, indexes: vec![c0, meta_off1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: kvb_meta, ptr: p_kvb },
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: use_ov, lhs: seq_ov, rhs: c0 },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: seq_len, cond: use_ov, obj1: seq_ov, obj2: seq_meta },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: kv_base_pos, cond: use_ov, obj1: kvb_ov, obj2: kvb_meta },
        // Q_lo (d=0..127) and branchless masked Q_hi (d=128..191)
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: b_h, lhs: b_idx, rhs: num_heads },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: qh_flat, lhs: b_h, rhs: h },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: q_base, lhs: qh_flat, rhs: c48 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_lo_idx, lhs: q_base, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_qlo, base: var_q, indexes: vec![c0, q_lo_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: q_lo_vec, ptr: ptr_qlo },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane_m16, lhs: lane, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: lane_hi_off, lhs: c32, rhs: lane_m16 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_hi_idx, lhs: q_base, rhs: lane_hi_off },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_qhi, base: var_q, indexes: vec![c0, q_hi_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: q_hi_raw, ptr: ptr_qhi },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: is_lo16, lhs: lane, rhs: c16 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: out_base, lhs: qh_flat, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: out_idx, lhs: out_base, rhs: lane },
        // Block coordinates for K (6 blocks/head) and V (4 blocks/head)
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: lane_blk_lo, lhs: lane, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: lane_blk_hi_r, lhs: lane_m16, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: lane_blk_hi, lhs: c4, rhs: lane_blk_hi_r },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: lane_sw_s, lhs: lane, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane_sw, lhs: lane_sw_s, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane_hi_b, lhs: lane, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: hi_shift, lhs: lane_hi_b, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: k_blks_tok, lhs: num_heads, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: k_h_blks, lhs: h, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_h_blk_lo, lhs: k_h_blks, rhs: lane_blk_lo },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_h_blk_hi, lhs: k_h_blks, rhs: lane_blk_hi },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: v_blks_tok, lhs: num_heads, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: v_h_blks, lhs: h, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: v_h_blk, lhs: v_h_blks, rhs: lane_blk_lo },
    ]);
    let mut q_lo = [0u32; 4];
    let mut q_hi = [0u32; 4];
    for c in 0..4usize {
        let ql = g.id();
        let qhr = g.id();
        let qh_m = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: ql, composite: q_lo_vec, index: c as u32 },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: qhr, composite: q_hi_raw, index: c as u32 },
            Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: qh_m, cond: is_lo16, obj1: qhr, obj2: cf0 },
        ]);
        q_lo[c] = ql;
        q_hi[c] = qh_m;
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_t = g.id();
    let t_next = g.id();
    let phi_m = g.id();
    let m_next = g.id();
    let phi_l = g.id();
    let l_next = g.id();
    let phi_o = [g.id(), g.id(), g.id(), g.id()];
    let o_next = [g.id(), g.id(), g.id(), g.id()];
    let cmp_t = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_t, pairs: vec![(sg, lbl_entry), (t_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_m, pairs: vec![(cf_neg_inf, lbl_entry), (m_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_l, pairs: vec![(cf0, lbl_entry), (l_next, lbl_cont)] },
    ]);
    for c in 0..4usize {
        insts.push(Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_o[c], pairs: vec![(cf0, lbl_entry), (o_next[c], lbl_cont)] });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_t, lhs: phi_t, rhs: seq_len },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_t, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let pos_abs = g.id();
    let tk_blks = g.id();
    let k_blk_lo = g.id();
    let k_blk_hi = g.id();
    let tv_blks = g.id();
    let v_blk = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: pos_abs, lhs: kv_base_pos, rhs: phi_t },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: tk_blks, lhs: pos_abs, rhs: k_blks_tok },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_blk_lo, lhs: tk_blks, rhs: k_h_blk_lo },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_blk_hi, lhs: tk_blks, rhs: k_h_blk_hi },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: tv_blks, lhs: pos_abs, rhs: v_blks_tok },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: v_blk, lhs: tv_blks, rhs: v_h_blk },
    ]);

    let mut load_dequant4_blk = |var_qbuf: u32, var_mbuf: u32, blk_id: u32| -> [u32; 4] {
        let wb = g.id();
        let wi = g.id();
        let pq = g.id();
        let w = g.id();
        let w_shifted = g.id();
        let pm = g.id();
        let mv = g.id();
        let sc = g.id();
        let mn = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wb, lhs: blk_id, rhs: c2 },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: wi, lhs: wb, rhs: lane_sw },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: pq, base: var_qbuf, indexes: vec![c0, wi] },
            Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: w, ptr: pq },
            Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: w_shifted, lhs: w, rhs: hi_shift },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec2, result_id: pm, base: var_mbuf, indexes: vec![c0, blk_id] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec2, result_id: mv, ptr: pm },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: sc, composite: mv, index: 0 },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: mn, composite: mv, index: 1 },
        ]);
        let mut out = [0u32; 4];
        let shs = [c0, c4, c8, c12];
        for c in 0..4usize {
            let shifted = if c == 0 {
                w_shifted
            } else {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: w_shifted, rhs: shs[c] });
                s
            };
            let nib = g.id();
            let qf = g.id();
            let val = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: nib, lhs: shifted, rhs: c15 },
                Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: qf, val: nib },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: val, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![qf, sc, mn] },
            ]);
            out[c] = val;
        }
        out
    };

    let kv_lo = load_dequant4_blk(var_kq, var_km, k_blk_lo);
    let kv_hi = load_dequant4_blk(var_kq, var_km, k_blk_hi);
    let vv = load_dequant4_blk(var_vq, var_vm, v_blk);

    let mut dot_lane = cf0;
    for c in 0..4usize {
        let d_a = g.id();
        let d_b = g.id();
        if c == 0 {
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: d_a, lhs: q_lo[c], rhs: kv_lo[c] });
        } else {
            insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d_a, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q_lo[c], kv_lo[c], dot_lane] });
        }
        insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d_b, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q_hi[c], kv_hi[c], d_a] });
        dot_lane = d_b;
    }

    let dot_tot = g.id();
    let score = g.id();
    let new_m = g.id();
    let dm = g.id();
    let alpha = g.id();
    let ds = g.id();
    let p_val = g.id();
    let l_scaled = g.id();
    let new_l = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: dot_tot, exec_scope: c3, group_op: 0, val: dot_lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: score, lhs: dot_tot, rhs: sc_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: new_m, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![phi_m, score] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: phi_m, rhs: new_m },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: alpha, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: ds, lhs: score, rhs: new_m },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: p_val, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![ds] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: l_scaled, lhs: phi_l, rhs: alpha },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: new_l, lhs: l_scaled, rhs: p_val },
    ]);

    let mut new_o = [0u32; 4];
    for c in 0..4usize {
        let os = g.id();
        let on = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: os, lhs: phi_o[c], rhs: alpha },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![p_val, vv[c], os] },
        ]);
        new_o[c] = on;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: m_next, lhs: new_m, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: l_next, lhs: new_l, rhs: cf0 },
    ]);
    for c in 0..4usize {
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: o_next[c], lhs: new_o[c], rhs: cf0 });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_next, lhs: phi_t, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    let o_vec = g.id();
    let sg_sh = g.id();
    let so_idx = g.id();
    let p_so = g.id();
    let is_l0 = g.id();
    let p_sm = g.id();
    let p_sl = g.id();
    let is_sg0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: o_vec, constituents: phi_o.to_vec() },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: sg_sh, lhs: sg, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: so_idx, lhs: sg_sh, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p_so, base: var_so, indexes: vec![so_idx] },
        Qwen3SpirvInst::OpStore { ptr: p_so, obj: o_vec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_ml, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_store_ml, f: lbl_after_ml },
        Qwen3SpirvInst::OpLabel(lbl_store_ml),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sm, base: var_sm, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_sm, obj: phi_m },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sl, base: var_sl, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_sl, obj: phi_l },
        Qwen3SpirvInst::OpBranch(lbl_after_ml),
        Qwen3SpirvInst::OpLabel(lbl_after_ml),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_sg0, lhs: sg, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_sg0, t: lbl_sg0, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_sg0),
    ]);

    let mut ms = [0u32; 8];
    let mut ls = [0u32; 8];
    let mut gmax = cf_neg_inf;
    for s in 0..8usize {
        let pm = g.id();
        let mv = g.id();
        let pl = g.id();
        let lv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pm, base: var_sm, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: mv, ptr: pm },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pl, base: var_sl, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: lv, ptr: pl },
        ]);
        ms[s] = mv;
        ls[s] = lv;
        gmax = if s == 0 {
            mv
        } else {
            let mx = g.id();
            insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: mx, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![gmax, mv] });
            mx
        };
    }

    let mut l_tot = cf_eps;
    let mut o_tot = [cf0; 4];
    for s in 0..8usize {
        let dm = g.id();
        let w = g.id();
        let lw = g.id();
        let idx = g.id();
        let p = g.id();
        let ov = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: ms[s], rhs: gmax },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: w, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: lw, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![w, ls[s], l_tot] },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: idx, lhs: c_sg_base8[s], rhs: lane },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p, base: var_so, indexes: vec![idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: ov, ptr: p },
        ]);
        l_tot = lw;
        for (c, ot) in o_tot.iter_mut().enumerate() {
            let oc = g.id();
            let on = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: oc, composite: ov, index: c as u32 },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![w, oc, *ot] },
            ]);
            *ot = on;
        }
    }

    let mut out_c = [0u32; 4];
    for c in 0..4usize {
        let d = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: d, lhs: o_tot[c], rhs: l_tot });
        out_c[c] = d;
    }
    let out_v = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: out_v, constituents: out_c.to_vec() },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_out, base: var_out, indexes: vec![c0, out_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_out, obj: out_v },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_mla_attn_flash8_q4kv_batch_d192_v128", g.bound(), &insts)
}
