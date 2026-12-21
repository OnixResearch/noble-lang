#![forbid(unsafe_code)]
//! Typed Closed-Enum SPIR-V 1.5 `SPV_KHR_cooperative_matrix` Compute Shader Emitter & Validator
//! targeting Apple M2 Ultra Borealis (`G14D B1`, `VK_KHR_cooperative_matrix` `8x8` subgroup=32).
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`):
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO raw unvalidated SPIR-V word blobs.
//! - Every instruction is constructed via closed enum [`CoopMatSpirvInst`] and validated by
//!   fail-closed structural decoder [`validate_coopmat_spirv15_binary`].
//! - Emits a live-executable `8x8` FP16->FP32 cooperative-matrix GEMM shader
//!   (`C[M, N] = A_f16[M, K] @ B_f16[K, N]`) where each `(32, 1, 1)` AGX SIMD-group computes
//!   one `8x8` output tile via hardware `OpCooperativeMatrixLoadKHR`,
//!   `OpCooperativeMatrixMulAddKHR`, and `OpCooperativeMatrixStoreKHR`.

use std::collections::BTreeSet;

use noble_ssa::identity::VerificationTier;
use serde::Serialize;

use crate::tensor_kernels::{
    ResidualAssumption, SpirvModuleArtifact, TensorKernelError, SPIRV_MAGIC_NUMBER,
    SPIRV_VERSION_1_5,
};

// SPIR-V 1.5 + SPV_KHR_cooperative_matrix opcodes (Khronos Unified Spec)
const SPV_OP_EXTENSION: u16 = 10;
const SPV_OP_MEMORY_MODEL: u16 = 14;
const SPV_OP_ENTRY_POINT: u16 = 15;
const SPV_OP_EXECUTION_MODE: u16 = 16;
const SPV_OP_CAPABILITY: u16 = 17;
const SPV_OP_TYPE_VOID: u16 = 19;
const SPV_OP_TYPE_BOOL: u16 = 20;
const SPV_OP_TYPE_INT: u16 = 21;
const SPV_OP_TYPE_FLOAT: u16 = 22;
const SPV_OP_TYPE_VECTOR: u16 = 23;
const SPV_OP_TYPE_RUNTIME_ARRAY: u16 = 29;
const SPV_OP_TYPE_STRUCT: u16 = 30;
const SPV_OP_TYPE_POINTER: u16 = 32;
const SPV_OP_TYPE_FUNCTION: u16 = 33;
const SPV_OP_CONSTANT: u16 = 43;
const SPV_OP_CONSTANT_NULL: u16 = 46;
const SPV_OP_FUNCTION: u16 = 54;
const SPV_OP_FUNCTION_END: u16 = 56;
const SPV_OP_VARIABLE: u16 = 59;
const SPV_OP_LOAD: u16 = 61;
const SPV_OP_ACCESS_CHAIN: u16 = 65;
const SPV_OP_DECORATE: u16 = 71;
const SPV_OP_MEMBER_DECORATE: u16 = 72;
const SPV_OP_COMPOSITE_EXTRACT: u16 = 81;
const SPV_OP_IADD: u16 = 128;
const SPV_OP_IMUL: u16 = 132;
const SPV_OP_ULESS_THAN: u16 = 176;
const SPV_OP_PHI: u16 = 245;
const SPV_OP_LOOP_MERGE: u16 = 246;
const SPV_OP_LABEL: u16 = 248;
const SPV_OP_BRANCH: u16 = 249;
const SPV_OP_BRANCH_CONDITIONAL: u16 = 250;
const SPV_OP_RETURN: u16 = 253;
const SPV_OP_TYPE_COOP_MAT_KHR: u16 = 4456;
const SPV_OP_COOP_MAT_LOAD_KHR: u16 = 4457;
const SPV_OP_COOP_MAT_STORE_KHR: u16 = 4458;
const SPV_OP_COOP_MAT_MUL_ADD_KHR: u16 = 4459;

// SPIR-V capability constants
const CAP_SHADER: u32 = 1;
const CAP_FLOAT16: u32 = 9;
const CAP_STORAGE_BUFFER_16BIT_ACCESS: u32 = 4433;
const CAP_VULKAN_MEMORY_MODEL: u32 = 5345;
const CAP_COOPERATIVE_MATRIX_KHR: u32 = 6022;

/// Closed typed SPIR-V 1.5 + `SPV_KHR_cooperative_matrix` instruction enum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoopMatSpirvInst {
    OpCapability { capability: u32 },
    OpExtension { name: String },
    OpMemoryModel { addressing: u32, memory: u32 },
    OpEntryPoint {
        exec_model: u32,
        entry_id: u32,
        name: String,
        interface_ids: Vec<u32>,
    },
    OpExecutionMode {
        entry_id: u32,
        mode: u32,
        literals: Vec<u32>,
    },
    OpDecorate {
        target: u32,
        decoration: u32,
        literals: Vec<u32>,
    },
    OpMemberDecorate {
        struct_type: u32,
        member: u32,
        decoration: u32,
        literals: Vec<u32>,
    },
    OpTypeVoid { result_id: u32 },
    OpTypeBool { result_id: u32 },
    OpTypeInt {
        result_id: u32,
        width: u32,
        signedness: u32,
    },
    OpTypeFloat { result_id: u32, width: u32 },
    OpTypeVector {
        result_id: u32,
        component_type: u32,
        count: u32,
    },
    OpTypeRuntimeArray {
        result_id: u32,
        element_type: u32,
    },
    OpTypeStruct {
        result_id: u32,
        member_types: Vec<u32>,
    },
    OpTypePointer {
        result_id: u32,
        storage_class: u32,
        pointee_type: u32,
    },
    OpTypeFunction {
        result_id: u32,
        return_type: u32,
        param_types: Vec<u32>,
    },
    OpTypeCooperativeMatrixKHR {
        result_id: u32,
        component_type: u32,
        scope_id: u32,
        rows_id: u32,
        cols_id: u32,
        use_id: u32,
    },
    OpConstantU32 {
        result_type: u32,
        result_id: u32,
        value: u32,
    },
    OpConstantNull {
        result_type: u32,
        result_id: u32,
    },
    OpVariable {
        result_type: u32,
        result_id: u32,
        storage_class: u32,
    },
    OpFunction {
        result_type: u32,
        result_id: u32,
        control: u32,
        fn_type: u32,
    },
    OpLabel { result_id: u32 },
    OpBranch { target_label: u32 },
    OpLoopMerge {
        merge_block: u32,
        continue_target: u32,
        loop_control: u32,
    },
    OpPhi {
        result_type: u32,
        result_id: u32,
        pairs: Vec<(u32, u32)>,
    },
    OpULessThan {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpBranchConditional {
        condition: u32,
        true_label: u32,
        false_label: u32,
    },
    OpAccessChain {
        result_type: u32,
        result_id: u32,
        base: u32,
        indexes: Vec<u32>,
    },
    OpLoad {
        result_type: u32,
        result_id: u32,
        pointer: u32,
    },
    OpCompositeExtract {
        result_type: u32,
        result_id: u32,
        composite: u32,
        indexes: Vec<u32>,
    },
    OpIAdd {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpIMul {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpCooperativeMatrixLoadKHR {
        result_type: u32,
        result_id: u32,
        pointer: u32,
        memory_layout: u32,
        stride: u32,
    },
    OpCooperativeMatrixMulAddKHR {
        result_type: u32,
        result_id: u32,
        a: u32,
        b: u32,
        c: u32,
    },
    OpCooperativeMatrixStoreKHR {
        pointer: u32,
        object: u32,
        memory_layout: u32,
        stride: u32,
    },
    OpReturn,
    OpFunctionEnd,
}

fn push_spv_words(out: &mut Vec<u32>, opcode: u16, operands: &[u32]) {
    let wc = (1 + operands.len()) as u32;
    out.push((wc << 16) | u32::from(opcode));
    out.extend_from_slice(operands);
}

fn encode_spv_string(s: &str, out: &mut Vec<u32>) {
    let bytes = s.as_bytes();
    let total = bytes.len() + 1;
    let words = total.div_ceil(4);
    for w_idx in 0..words {
        let mut chunk = [0u8; 4];
        for (b, slot) in chunk.iter_mut().enumerate() {
            let p = w_idx * 4 + b;
            if p < bytes.len() {
                *slot = bytes[p];
            }
        }
        out.push(u32::from_le_bytes(chunk));
    }
}

impl CoopMatSpirvInst {
    fn encode_words(&self, out: &mut Vec<u32>) {
        match self {
            Self::OpCapability { capability } => {
                push_spv_words(out, SPV_OP_CAPABILITY, &[*capability])
            }
            Self::OpExtension { name } => {
                let mut ops = Vec::new();
                encode_spv_string(name, &mut ops);
                push_spv_words(out, SPV_OP_EXTENSION, &ops);
            }
            Self::OpMemoryModel { addressing, memory } => {
                push_spv_words(out, SPV_OP_MEMORY_MODEL, &[*addressing, *memory])
            }
            Self::OpEntryPoint {
                exec_model,
                entry_id,
                name,
                interface_ids,
            } => {
                let mut ops = vec![*exec_model, *entry_id];
                encode_spv_string(name, &mut ops);
                ops.extend_from_slice(interface_ids);
                push_spv_words(out, SPV_OP_ENTRY_POINT, &ops);
            }
            Self::OpExecutionMode {
                entry_id,
                mode,
                literals,
            } => {
                let mut ops = vec![*entry_id, *mode];
                ops.extend_from_slice(literals);
                push_spv_words(out, SPV_OP_EXECUTION_MODE, &ops);
            }
            Self::OpDecorate {
                target,
                decoration,
                literals,
            } => {
                let mut ops = vec![*target, *decoration];
                ops.extend_from_slice(literals);
                push_spv_words(out, SPV_OP_DECORATE, &ops);
            }
            Self::OpMemberDecorate {
                struct_type,
                member,
                decoration,
                literals,
            } => {
                let mut ops = vec![*struct_type, *member, *decoration];
                ops.extend_from_slice(literals);
                push_spv_words(out, SPV_OP_MEMBER_DECORATE, &ops);
            }
            Self::OpTypeVoid { result_id } => push_spv_words(out, SPV_OP_TYPE_VOID, &[*result_id]),
            Self::OpTypeBool { result_id } => push_spv_words(out, SPV_OP_TYPE_BOOL, &[*result_id]),
            Self::OpTypeInt {
                result_id,
                width,
                signedness,
            } => push_spv_words(out, SPV_OP_TYPE_INT, &[*result_id, *width, *signedness]),
            Self::OpTypeFloat { result_id, width } => {
                push_spv_words(out, SPV_OP_TYPE_FLOAT, &[*result_id, *width])
            }
            Self::OpTypeVector {
                result_id,
                component_type,
                count,
            } => push_spv_words(
                out,
                SPV_OP_TYPE_VECTOR,
                &[*result_id, *component_type, *count],
            ),
            Self::OpTypeRuntimeArray {
                result_id,
                element_type,
            } => push_spv_words(out, SPV_OP_TYPE_RUNTIME_ARRAY, &[*result_id, *element_type]),
            Self::OpTypeStruct {
                result_id,
                member_types,
            } => {
                let mut ops = vec![*result_id];
                ops.extend_from_slice(member_types);
                push_spv_words(out, SPV_OP_TYPE_STRUCT, &ops);
            }
            Self::OpTypePointer {
                result_id,
                storage_class,
                pointee_type,
            } => push_spv_words(
                out,
                SPV_OP_TYPE_POINTER,
                &[*result_id, *storage_class, *pointee_type],
            ),
            Self::OpTypeFunction {
                result_id,
                return_type,
                param_types,
            } => {
                let mut ops = vec![*result_id, *return_type];
                ops.extend_from_slice(param_types);
                push_spv_words(out, SPV_OP_TYPE_FUNCTION, &ops);
            }
            Self::OpTypeCooperativeMatrixKHR {
                result_id,
                component_type,
                scope_id,
                rows_id,
                cols_id,
                use_id,
            } => push_spv_words(
                out,
                SPV_OP_TYPE_COOP_MAT_KHR,
                &[
                    *result_id,
                    *component_type,
                    *scope_id,
                    *rows_id,
                    *cols_id,
                    *use_id,
                ],
            ),
            Self::OpConstantU32 {
                result_type,
                result_id,
                value,
            } => push_spv_words(out, SPV_OP_CONSTANT, &[*result_type, *result_id, *value]),
            Self::OpConstantNull {
                result_type,
                result_id,
            } => push_spv_words(out, SPV_OP_CONSTANT_NULL, &[*result_type, *result_id]),
            Self::OpVariable {
                result_type,
                result_id,
                storage_class,
            } => push_spv_words(
                out,
                SPV_OP_VARIABLE,
                &[*result_type, *result_id, *storage_class],
            ),
            Self::OpFunction {
                result_type,
                result_id,
                control,
                fn_type,
            } => push_spv_words(
                out,
                SPV_OP_FUNCTION,
                &[*result_type, *result_id, *control, *fn_type],
            ),
            Self::OpLabel { result_id } => push_spv_words(out, SPV_OP_LABEL, &[*result_id]),
            Self::OpBranch { target_label } => {
                push_spv_words(out, SPV_OP_BRANCH, &[*target_label])
            }
            Self::OpLoopMerge {
                merge_block,
                continue_target,
                loop_control,
            } => push_spv_words(
                out,
                SPV_OP_LOOP_MERGE,
                &[*merge_block, *continue_target, *loop_control],
            ),
            Self::OpPhi {
                result_type,
                result_id,
                pairs,
            } => {
                let mut ops = vec![*result_type, *result_id];
                for &(val, blk) in pairs {
                    ops.push(val);
                    ops.push(blk);
                }
                push_spv_words(out, SPV_OP_PHI, &ops);
            }
            Self::OpULessThan {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_ULESS_THAN, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpBranchConditional {
                condition,
                true_label,
                false_label,
            } => push_spv_words(
                out,
                SPV_OP_BRANCH_CONDITIONAL,
                &[*condition, *true_label, *false_label],
            ),
            Self::OpAccessChain {
                result_type,
                result_id,
                base,
                indexes,
            } => {
                let mut ops = vec![*result_type, *result_id, *base];
                ops.extend_from_slice(indexes);
                push_spv_words(out, SPV_OP_ACCESS_CHAIN, &ops);
            }
            Self::OpLoad {
                result_type,
                result_id,
                pointer,
            } => push_spv_words(out, SPV_OP_LOAD, &[*result_type, *result_id, *pointer]),
            Self::OpCompositeExtract {
                result_type,
                result_id,
                composite,
                indexes,
            } => {
                let mut ops = vec![*result_type, *result_id, *composite];
                ops.extend_from_slice(indexes);
                push_spv_words(out, SPV_OP_COMPOSITE_EXTRACT, &ops);
            }
            Self::OpIAdd {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_IADD, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpIMul {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_IMUL, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpCooperativeMatrixLoadKHR {
                result_type,
                result_id,
                pointer,
                memory_layout,
                stride,
            } => push_spv_words(
                out,
                SPV_OP_COOP_MAT_LOAD_KHR,
                &[*result_type, *result_id, *pointer, *memory_layout, *stride],
            ),
            Self::OpCooperativeMatrixMulAddKHR {
                result_type,
                result_id,
                a,
                b,
                c,
            } => push_spv_words(
                out,
                SPV_OP_COOP_MAT_MUL_ADD_KHR,
                &[*result_type, *result_id, *a, *b, *c],
            ),
            Self::OpCooperativeMatrixStoreKHR {
                pointer,
                object,
                memory_layout,
                stride,
            } => push_spv_words(
                out,
                SPV_OP_COOP_MAT_STORE_KHR,
                &[*pointer, *object, *memory_layout, *stride],
            ),
            Self::OpReturn => push_spv_words(out, SPV_OP_RETURN, &[]),
            Self::OpFunctionEnd => push_spv_words(out, SPV_OP_FUNCTION_END, &[]),
        }
    }
}

/// Structural summary returned by [`validate_coopmat_spirv15_binary`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CoopMatSpirvValidationReport {
    pub magic: u32,
    pub version_word: u32,
    pub id_bound: u32,
    pub instruction_count: usize,
    pub defined_ids: usize,
    pub has_coopmat_capability: bool,
    pub has_coopmat_extension: bool,
    pub has_coopmat_types: bool,
    pub has_coopmat_load: bool,
    pub has_coopmat_muladd: bool,
    pub has_coopmat_store: bool,
    pub has_loop_merge: bool,
}

/// Emit a live-executable SPIR-V 1.5 `SPV_KHR_cooperative_matrix` `8x8` FP16->FP32 GEMM
/// compute shader for Apple M2 Ultra Borealis (`G14D B1`, subgroup size 32, LocalSize 32x1x1).
///
/// Descriptor Set 0 bindings:
/// - `binding 0`: `A` (`StorageBuffer`, `half[]`, row-major `[M, K]`, stride 2 B)
/// - `binding 1`: `B` (`StorageBuffer`, `half[]`, row-major `[K, N]`, stride 2 B)
/// - `binding 2`: `C` (`StorageBuffer`, `float[]`, row-major `[M, N]`, stride 4 B)
/// - `binding 3`: `Params` (`StorageBuffer`, `{ u32 M; u32 N; u32 K; }`)
///
/// Dispatch `(N / 8, M / 8, 1)` workgroups (`M, N, K` multiples of 8).
pub fn emit_spirv15_borealis_coopmat_fp16_f32_gemm(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    // Dense SSA IDs 1..=69, bound = 70
    const ID_VOID: u32 = 1;
    const ID_FN_TYPE: u32 = 2;
    const ID_MAIN: u32 = 3;
    const ID_BOOL: u32 = 4;
    const ID_U32: u32 = 5;
    const ID_F16: u32 = 6;
    const ID_F32: u32 = 7;
    const ID_VEC3_U32: u32 = 8;
    const ID_PTR_INPUT_VEC3: u32 = 9;
    const ID_VAR_WGID: u32 = 10;
    const ID_C_0: u32 = 11;
    const ID_C_1: u32 = 12;
    const ID_C_2: u32 = 13;
    const ID_C_3: u32 = 14; // Scope::Subgroup = 3
    const ID_C_8: u32 = 15; // Tile = 8x8
    const ID_COOP_A: u32 = 16; // 8x8 f16 MatrixA (use=0)
    const ID_COOP_B: u32 = 17; // 8x8 f16 MatrixB (use=1)
    const ID_COOP_ACC: u32 = 18; // 8x8 f32 Accumulator (use=2)
    const ID_COOP_ZERO: u32 = 19; // OpConstantNull ID_COOP_ACC
    const ID_ARR_F16: u32 = 20;
    const ID_STRUCT_F16: u32 = 21;
    const ID_PTR_SB_STRUCT_F16: u32 = 22;
    const ID_PTR_SB_F16: u32 = 23;
    const ID_ARR_F32: u32 = 24;
    const ID_STRUCT_F32: u32 = 25;
    const ID_PTR_SB_STRUCT_F32: u32 = 26;
    const ID_PTR_SB_F32: u32 = 27;
    const ID_STRUCT_PARAMS: u32 = 28;
    const ID_PTR_SB_PARAMS: u32 = 29;
    const ID_PTR_SB_U32: u32 = 30;
    const ID_VAR_A: u32 = 31;
    const ID_VAR_B: u32 = 32;
    const ID_VAR_C: u32 = 33;
    const ID_VAR_PARAMS: u32 = 34;
    // Function body IDs
    const ID_LBL_ENTRY: u32 = 35;
    const ID_WGID_VAL: u32 = 36;
    const ID_GX: u32 = 37;
    const ID_GY: u32 = 38;
    const ID_ROW0: u32 = 39;
    const ID_COL0: u32 = 40;
    const ID_PTR_N: u32 = 41;
    const ID_N: u32 = 42;
    const ID_PTR_K: u32 = 43;
    const ID_K: u32 = 44;
    const ID_A_ROW_BASE: u32 = 45;
    const ID_C_ROW_BASE: u32 = 46;
    const ID_C_OFF: u32 = 47;
    const ID_LBL_HDR: u32 = 48;
    const ID_PHI_K: u32 = 49;
    const ID_PHI_ACC: u32 = 50;
    const ID_CMP: u32 = 51;
    const ID_LBL_BODY: u32 = 52;
    const ID_A_IDX: u32 = 53;
    const ID_PTR_A_TILE: u32 = 54;
    const ID_MAT_A: u32 = 55;
    const ID_B_ROW: u32 = 56;
    const ID_B_IDX: u32 = 57;
    const ID_PTR_B_TILE: u32 = 58;
    const ID_MAT_B: u32 = 59;
    const ID_ACC_NEXT: u32 = 60;
    const ID_LBL_CONT: u32 = 61;
    const ID_K_NEXT: u32 = 62;
    const ID_LBL_MERGE: u32 = 63;
    const ID_PTR_C_TILE: u32 = 64;
    const ID_BOUND: u32 = 65;

    const ADDR_LOGICAL: u32 = 0;
    const MEM_VULKAN: u32 = 3;
    const EXEC_GLCOMPUTE: u32 = 5;
    const MODE_LOCAL_SIZE: u32 = 17;
    const SC_INPUT: u32 = 1;
    const SC_STORAGE_BUFFER: u32 = 12;
    const DEC_BLOCK: u32 = 2;
    const DEC_ARRAY_STRIDE: u32 = 6;
    const DEC_BUILTIN: u32 = 11;
    const DEC_BINDING: u32 = 33;
    const DEC_DESC_SET: u32 = 34;
    const DEC_OFFSET: u32 = 35;
    const BUILTIN_WORKGROUP_ID: u32 = 26;

    let insts = vec![
        // Section 1: Capabilities
        CoopMatSpirvInst::OpCapability { capability: CAP_SHADER },
        CoopMatSpirvInst::OpCapability { capability: CAP_FLOAT16 },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_STORAGE_BUFFER_16BIT_ACCESS,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_VULKAN_MEMORY_MODEL,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_COOPERATIVE_MATRIX_KHR,
        },
        // Section 2: Extensions
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_16bit_storage".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_vulkan_memory_model".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_cooperative_matrix".to_string(),
        },
        // Section 3: MemoryModel (Vulkan memory model required by SPV_KHR_cooperative_matrix)
        CoopMatSpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        // Section 4: EntryPoint
        CoopMatSpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: ID_MAIN,
            name: "noble_coopmat_fp16_f32_gemm".to_string(),
            interface_ids: vec![ID_VAR_WGID, ID_VAR_A, ID_VAR_B, ID_VAR_C, ID_VAR_PARAMS],
        },
        // Section 5: ExecutionMode (32, 1, 1) = 1 Apple AGX SIMD-group
        CoopMatSpirvInst::OpExecutionMode {
            entry_id: ID_MAIN,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 1, 1],
        },
        // Section 6: Decorations
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_WGID,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_ARR_F16,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![2],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_STRUCT_F16,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_F16,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_ARR_F32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_STRUCT_F32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_F32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_STRUCT_PARAMS,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_PARAMS,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_PARAMS,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: ID_STRUCT_PARAMS,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_A,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_A,
            decoration: DEC_BINDING,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_B,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_B,
            decoration: DEC_BINDING,
            literals: vec![1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_C,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_C,
            decoration: DEC_BINDING,
            literals: vec![2],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_PARAMS,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: ID_VAR_PARAMS,
            decoration: DEC_BINDING,
            literals: vec![3],
        },
        // Section 7: Types, Constants, Global Variables
        CoopMatSpirvInst::OpTypeVoid { result_id: ID_VOID },
        CoopMatSpirvInst::OpTypeFunction {
            result_id: ID_FN_TYPE,
            return_type: ID_VOID,
            param_types: vec![],
        },
        CoopMatSpirvInst::OpTypeBool { result_id: ID_BOOL },
        CoopMatSpirvInst::OpTypeInt {
            result_id: ID_U32,
            width: 32,
            signedness: 0,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: ID_F16,
            width: 16,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: ID_F32,
            width: 32,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: ID_VEC3_U32,
            component_type: ID_U32,
            count: 3,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_INPUT_VEC3,
            storage_class: SC_INPUT,
            pointee_type: ID_VEC3_U32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: ID_PTR_INPUT_VEC3,
            result_id: ID_VAR_WGID,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_C_0,
            value: 0,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_C_1,
            value: 1,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_C_2,
            value: 2,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_C_3,
            value: 3,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: ID_U32,
            result_id: ID_C_8,
            value: 8,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: ID_COOP_A,
            component_type: ID_F16,
            scope_id: ID_C_3,
            rows_id: ID_C_8,
            cols_id: ID_C_8,
            use_id: ID_C_0,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: ID_COOP_B,
            component_type: ID_F16,
            scope_id: ID_C_3,
            rows_id: ID_C_8,
            cols_id: ID_C_8,
            use_id: ID_C_1,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: ID_COOP_ACC,
            component_type: ID_F32,
            scope_id: ID_C_3,
            rows_id: ID_C_8,
            cols_id: ID_C_8,
            use_id: ID_C_2,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: ID_COOP_ACC,
            result_id: ID_COOP_ZERO,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: ID_ARR_F16,
            element_type: ID_F16,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: ID_STRUCT_F16,
            member_types: vec![ID_ARR_F16],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_STRUCT_F16,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_STRUCT_F16,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_F16,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_F16,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: ID_ARR_F32,
            element_type: ID_F32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: ID_STRUCT_F32,
            member_types: vec![ID_ARR_F32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_STRUCT_F32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_STRUCT_F32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_F32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_F32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: ID_STRUCT_PARAMS,
            member_types: vec![ID_U32, ID_U32, ID_U32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_PARAMS,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_STRUCT_PARAMS,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: ID_PTR_SB_U32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: ID_U32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: ID_PTR_SB_STRUCT_F16,
            result_id: ID_VAR_A,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: ID_PTR_SB_STRUCT_F16,
            result_id: ID_VAR_B,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: ID_PTR_SB_STRUCT_F32,
            result_id: ID_VAR_C,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: ID_PTR_SB_PARAMS,
            result_id: ID_VAR_PARAMS,
            storage_class: SC_STORAGE_BUFFER,
        },
        // Section 8: Function body (8x8 Cooperative Matrix K-loop)
        CoopMatSpirvInst::OpFunction {
            result_type: ID_VOID,
            result_id: ID_MAIN,
            control: 0,
            fn_type: ID_FN_TYPE,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: ID_LBL_ENTRY,
        },
        CoopMatSpirvInst::OpLoad {
            result_type: ID_VEC3_U32,
            result_id: ID_WGID_VAL,
            pointer: ID_VAR_WGID,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: ID_U32,
            result_id: ID_GX,
            composite: ID_WGID_VAL,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: ID_U32,
            result_id: ID_GY,
            composite: ID_WGID_VAL,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpIMul {
            result_type: ID_U32,
            result_id: ID_ROW0,
            lhs: ID_GY,
            rhs: ID_C_8,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: ID_U32,
            result_id: ID_COL0,
            lhs: ID_GX,
            rhs: ID_C_8,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_U32,
            result_id: ID_PTR_N,
            base: ID_VAR_PARAMS,
            indexes: vec![ID_C_1],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: ID_U32,
            result_id: ID_N,
            pointer: ID_PTR_N,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_U32,
            result_id: ID_PTR_K,
            base: ID_VAR_PARAMS,
            indexes: vec![ID_C_2],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: ID_U32,
            result_id: ID_K,
            pointer: ID_PTR_K,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: ID_U32,
            result_id: ID_A_ROW_BASE,
            lhs: ID_ROW0,
            rhs: ID_K,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: ID_U32,
            result_id: ID_C_ROW_BASE,
            lhs: ID_ROW0,
            rhs: ID_N,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: ID_U32,
            result_id: ID_C_OFF,
            lhs: ID_C_ROW_BASE,
            rhs: ID_COL0,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: ID_LBL_HDR,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: ID_LBL_HDR,
        },
        CoopMatSpirvInst::OpPhi {
            result_type: ID_U32,
            result_id: ID_PHI_K,
            pairs: vec![(ID_C_0, ID_LBL_ENTRY), (ID_K_NEXT, ID_LBL_CONT)],
        },
        CoopMatSpirvInst::OpPhi {
            result_type: ID_COOP_ACC,
            result_id: ID_PHI_ACC,
            pairs: vec![(ID_COOP_ZERO, ID_LBL_ENTRY), (ID_ACC_NEXT, ID_LBL_CONT)],
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: ID_BOOL,
            result_id: ID_CMP,
            lhs: ID_PHI_K,
            rhs: ID_K,
        },
        CoopMatSpirvInst::OpLoopMerge {
            merge_block: ID_LBL_MERGE,
            continue_target: ID_LBL_CONT,
            loop_control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: ID_CMP,
            true_label: ID_LBL_BODY,
            false_label: ID_LBL_MERGE,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: ID_LBL_BODY,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: ID_U32,
            result_id: ID_A_IDX,
            lhs: ID_A_ROW_BASE,
            rhs: ID_PHI_K,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_F16,
            result_id: ID_PTR_A_TILE,
            base: ID_VAR_A,
            indexes: vec![ID_C_0, ID_A_IDX],
        },
        CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
            result_type: ID_COOP_A,
            result_id: ID_MAT_A,
            pointer: ID_PTR_A_TILE,
            memory_layout: ID_C_0,
            stride: ID_K,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: ID_U32,
            result_id: ID_B_ROW,
            lhs: ID_PHI_K,
            rhs: ID_N,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: ID_U32,
            result_id: ID_B_IDX,
            lhs: ID_B_ROW,
            rhs: ID_COL0,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_F16,
            result_id: ID_PTR_B_TILE,
            base: ID_VAR_B,
            indexes: vec![ID_C_0, ID_B_IDX],
        },
        CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
            result_type: ID_COOP_B,
            result_id: ID_MAT_B,
            pointer: ID_PTR_B_TILE,
            memory_layout: ID_C_0,
            stride: ID_N,
        },
        CoopMatSpirvInst::OpCooperativeMatrixMulAddKHR {
            result_type: ID_COOP_ACC,
            result_id: ID_ACC_NEXT,
            a: ID_MAT_A,
            b: ID_MAT_B,
            c: ID_PHI_ACC,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: ID_LBL_CONT,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: ID_LBL_CONT,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: ID_U32,
            result_id: ID_K_NEXT,
            lhs: ID_PHI_K,
            rhs: ID_C_8,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: ID_LBL_HDR,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: ID_LBL_MERGE,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: ID_PTR_SB_F32,
            result_id: ID_PTR_C_TILE,
            base: ID_VAR_C,
            indexes: vec![ID_C_0, ID_C_OFF],
        },
        CoopMatSpirvInst::OpCooperativeMatrixStoreKHR {
            pointer: ID_PTR_C_TILE,
            object: ID_PHI_ACC,
            memory_layout: ID_C_0,
            stride: ID_N,
        },
        CoopMatSpirvInst::OpReturn,
        CoopMatSpirvInst::OpFunctionEnd,
    ];

    let mut words = Vec::with_capacity(512);
    words.push(SPIRV_MAGIC_NUMBER);
    words.push(SPIRV_VERSION_1_5);
    words.push(0x0000_4E42); // "NB" = Noble
    words.push(ID_BOUND);
    words.push(0);
    for inst in &insts {
        inst.encode_words(&mut words);
    }

    let mut binary_bytes = Vec::with_capacity(words.len() * 4);
    for w in &words {
        binary_bytes.extend_from_slice(&w.to_le_bytes());
    }

    let report = validate_coopmat_spirv15_binary(&binary_bytes)?;
    if report.instruction_count != insts.len() {
        return Err(TensorKernelError::SpirvValidation(format!(
            "decoded instruction count {} != emitted {}",
            report.instruction_count,
            insts.len()
        )));
    }

    let spirv_blake3 = blake3::hash(&binary_bytes).to_hex().to_string();
    Ok(SpirvModuleArtifact {
        entry_name: "noble_coopmat_fp16_f32_gemm".to_string(),
        spirv_version_word: SPIRV_VERSION_1_5,
        id_bound: ID_BOUND,
        verification_tier: VerificationTier::T3AccelIr,
        residual_assumptions: vec![ResidualAssumption::VulkanSpirvDriverCompiler],
        execution_admitted: false,
        word_count: words.len(),
        instruction_count: insts.len(),
        binary_bytes,
        spirv_blake3,
    })
}

/// Fail-closed structural validator for binary SPIR-V 1.5 `SPV_KHR_cooperative_matrix` shaders.
pub fn validate_coopmat_spirv15_binary(
    bytes: &[u8],
) -> Result<CoopMatSpirvValidationReport, TensorKernelError> {
    if bytes.len() < 20 || !bytes.len().is_multiple_of(4) {
        return Err(TensorKernelError::SpirvValidation(format!(
            "invalid SPIR-V byte length {}",
            bytes.len()
        )));
    }
    let words: Vec<u32> = bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let magic = words[0];
    let version_word = words[1];
    let id_bound = words[3];
    if magic != SPIRV_MAGIC_NUMBER || version_word != SPIRV_VERSION_1_5 || id_bound == 0 || words[4] != 0 {
        return Err(TensorKernelError::SpirvValidation(
            "invalid SPIR-V 1.5 header".into(),
        ));
    }

    let mut pos = 5usize;
    let mut instruction_count = 0usize;
    let mut defined_ids = BTreeSet::new();
    let mut section_stage: u8 = 0;
    let mut has_coopmat_capability = false;
    let mut has_coopmat_extension = false;
    let mut has_coopmat_types = false;
    let mut has_coopmat_load = false;
    let mut has_coopmat_muladd = false;
    let mut has_coopmat_store = false;
    let mut has_loop_merge = false;
    let mut in_function = false;
    let mut saw_return = false;

    while pos < words.len() {
        let head = words[pos];
        let wc = (head >> 16) as usize;
        let opcode = (head & 0xFFFF) as u16;
        if wc == 0 || pos + wc > words.len() {
            return Err(TensorKernelError::SpirvValidation(format!(
                "invalid instruction word_count={wc} at word {pos}"
            )));
        }
        let ops = &words[pos + 1..pos + wc];
        instruction_count += 1;

        let next_stage = match opcode {
            SPV_OP_CAPABILITY => {
                if ops.first().copied() == Some(CAP_COOPERATIVE_MATRIX_KHR) {
                    has_coopmat_capability = true;
                }
                1
            }
            SPV_OP_EXTENSION => {
                let mut raw = Vec::with_capacity(ops.len() * 4);
                for &w in ops {
                    raw.extend_from_slice(&w.to_le_bytes());
                }
                if let Some(nul) = raw.iter().position(|&b| b == 0) {
                    if &raw[..nul] == b"SPV_KHR_cooperative_matrix" {
                        has_coopmat_extension = true;
                    }
                }
                2
            }
            SPV_OP_MEMORY_MODEL => 3,
            SPV_OP_ENTRY_POINT => 4,
            SPV_OP_EXECUTION_MODE => 5,
            SPV_OP_DECORATE | SPV_OP_MEMBER_DECORATE => 6,
            SPV_OP_TYPE_VOID
            | SPV_OP_TYPE_BOOL
            | SPV_OP_TYPE_INT
            | SPV_OP_TYPE_FLOAT
            | SPV_OP_TYPE_VECTOR
            | SPV_OP_TYPE_RUNTIME_ARRAY
            | SPV_OP_TYPE_STRUCT
            | SPV_OP_TYPE_POINTER
            | SPV_OP_TYPE_FUNCTION
            | SPV_OP_CONSTANT
            | SPV_OP_CONSTANT_NULL
            | SPV_OP_VARIABLE => 7,
            SPV_OP_TYPE_COOP_MAT_KHR => {
                has_coopmat_types = true;
                7
            }
            SPV_OP_FUNCTION => {
                if in_function {
                    return Err(TensorKernelError::SpirvValidation(
                        "nested OpFunction not permitted".into(),
                    ));
                }
                in_function = true;
                8
            }
            SPV_OP_FUNCTION_END => {
                if !in_function {
                    return Err(TensorKernelError::SpirvValidation(
                        "OpFunctionEnd outside function".into(),
                    ));
                }
                in_function = false;
                8
            }
            SPV_OP_LOOP_MERGE => {
                has_loop_merge = true;
                8
            }
            SPV_OP_COOP_MAT_LOAD_KHR => {
                has_coopmat_load = true;
                8
            }
            SPV_OP_COOP_MAT_MUL_ADD_KHR => {
                has_coopmat_muladd = true;
                8
            }
            SPV_OP_COOP_MAT_STORE_KHR => {
                has_coopmat_store = true;
                8
            }
            SPV_OP_RETURN => {
                saw_return = true;
                8
            }
            SPV_OP_LABEL
            | SPV_OP_BRANCH
            | SPV_OP_BRANCH_CONDITIONAL
            | SPV_OP_PHI
            | SPV_OP_ULESS_THAN
            | SPV_OP_ACCESS_CHAIN
            | SPV_OP_LOAD
            | SPV_OP_COMPOSITE_EXTRACT
            | SPV_OP_IADD
            | SPV_OP_IMUL => 8,
            other => {
                return Err(TensorKernelError::SpirvValidation(format!(
                    "unexpected CoopMat SPIR-V opcode {other} at word {pos}"
                )));
            }
        };

        if next_stage < section_stage {
            return Err(TensorKernelError::SpirvValidation(format!(
                "SPIR-V section ordering violation at word {pos}: {next_stage} < {section_stage}"
            )));
        }
        section_stage = next_stage;

        let maybe_res = match opcode {
            SPV_OP_TYPE_VOID
            | SPV_OP_TYPE_BOOL
            | SPV_OP_TYPE_INT
            | SPV_OP_TYPE_FLOAT
            | SPV_OP_TYPE_VECTOR
            | SPV_OP_TYPE_RUNTIME_ARRAY
            | SPV_OP_TYPE_STRUCT
            | SPV_OP_TYPE_POINTER
            | SPV_OP_TYPE_FUNCTION
            | SPV_OP_TYPE_COOP_MAT_KHR
            | SPV_OP_LABEL => ops.first().copied(),
            SPV_OP_CONSTANT
            | SPV_OP_CONSTANT_NULL
            | SPV_OP_VARIABLE
            | SPV_OP_FUNCTION
            | SPV_OP_PHI
            | SPV_OP_ULESS_THAN
            | SPV_OP_ACCESS_CHAIN
            | SPV_OP_LOAD
            | SPV_OP_COMPOSITE_EXTRACT
            | SPV_OP_IADD
            | SPV_OP_IMUL
            | SPV_OP_COOP_MAT_LOAD_KHR
            | SPV_OP_COOP_MAT_MUL_ADD_KHR => ops.get(1).copied(),
            _ => None,
        };
        if let Some(res_id) = maybe_res {
            if res_id == 0 || res_id >= id_bound {
                return Err(TensorKernelError::SpirvValidation(format!(
                    "SSA result ID {res_id} out of bound 1..{id_bound}"
                )));
            }
            if !defined_ids.insert(res_id) {
                return Err(TensorKernelError::SpirvValidation(format!(
                    "duplicate SSA result ID {res_id}"
                )));
            }
        }
        pos += wc;
    }

    if in_function || !saw_return {
        return Err(TensorKernelError::SpirvValidation(
            "missing OpReturn or unterminated OpFunction".into(),
        ));
    }
    if !has_coopmat_capability
        || !has_coopmat_extension
        || !has_coopmat_types
        || !has_coopmat_load
        || !has_coopmat_muladd
        || !has_coopmat_store
        || !has_loop_merge
    {
        return Err(TensorKernelError::SpirvValidation(
            "CoopMat SPIR-V module missing mandatory CooperativeMatrixKHR ops or loop".into(),
        ));
    }

    Ok(CoopMatSpirvValidationReport {
        magic,
        version_word,
        id_bound,
        instruction_count,
        defined_ids: defined_ids.len(),
        has_coopmat_capability,
        has_coopmat_extension,
        has_coopmat_types,
        has_coopmat_load,
        has_coopmat_muladd,
        has_coopmat_store,
        has_loop_merge,
    })
}

/// Magic header for Noble `NFAT` v3 accelerator slice containers (`b"NFAT\x03\x00\x00\x00"`).
pub const BOREALIS_COOPMAT_NFAT_V3_MAGIC: [u8; 8] = *b"NFAT\x03\x00\x00\x00";
/// `NFAT` v3 slice architecture ID for Borealis `SPV_KHR_cooperative_matrix` SPIR-V 1.5 (`T3AccelIr`).
pub const BOREALIS_COOPMAT_NFAT_ARCH_ID: u32 = 6;
const NFAT_V3_HEADER_BYTES: usize = 16;
const NFAT_V3_RECORD_BYTES: usize = 64;

/// Deterministic `NFAT` v3 accelerator slice container wrapping the Borealis `SPV_KHR_cooperative_matrix`
/// SPIR-V 1.5 compute shader (`T3AccelIr`), suitable for BLAKE3 pinning inside an LMS-signed `.npkg` v3.
///
/// Intentionally does NOT implement `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BorealisCoopMatNfatV3Package {
    pub schema: String,
    pub target_tag: String,
    pub nfat_arch_id: u32,
    pub verification_tier: VerificationTier,
    pub residual_assumptions: Vec<ResidualAssumption>,
    pub execution_admitted: bool,
    pub spirv_blake3: String,
    pub nfat_blake3: String,
    pub nfat_bytes: Vec<u8>,
}

/// Pack `borealis_coopmat_fp16_f32_gemm` into a canonical `NFAT` v3 accelerator slice container
/// with 16-byte aligned slice layout and BLAKE3 integrity binding.
pub fn pack_borealis_coopmat_nfat_v3() -> Result<BorealisCoopMatNfatV3Package, TensorKernelError> {
    let art = emit_spirv15_borealis_coopmat_fp16_f32_gemm()?;
    let spirv_b3 = *blake3::hash(&art.binary_bytes).as_bytes();
    let dir_end = NFAT_V3_HEADER_BYTES + NFAT_V3_RECORD_BYTES;
    let slice_off = dir_end.div_ceil(16) * 16;
    let mut nfat = vec![0u8; slice_off + art.binary_bytes.len()];
    nfat[0..8].copy_from_slice(&BOREALIS_COOPMAT_NFAT_V3_MAGIC);
    nfat[8..12].copy_from_slice(&1u32.to_le_bytes()); // slice_count = 1
    // bytes 12..16 reserved_zero = 0

    let rec = NFAT_V3_HEADER_BYTES;
    nfat[rec..rec + 4].copy_from_slice(&BOREALIS_COOPMAT_NFAT_ARCH_ID.to_le_bytes());
    // rec+4..rec+8 reserved_zero = 0
    nfat[rec + 8..rec + 16].copy_from_slice(&(slice_off as u64).to_le_bytes());
    nfat[rec + 16..rec + 24].copy_from_slice(&(art.binary_bytes.len() as u64).to_le_bytes());
    // rec+24..rec+32 reserved_zero = 0
    nfat[rec + 32..rec + 64].copy_from_slice(&spirv_b3);
    nfat[slice_off..slice_off + art.binary_bytes.len()].copy_from_slice(&art.binary_bytes);

    let (_extracted, _rep) = unpack_and_verify_borealis_coopmat_nfat_v3(&nfat, Some(spirv_b3))?;
    let nfat_blake3 = blake3::hash(&nfat).to_hex().to_string();

    Ok(BorealisCoopMatNfatV3Package {
        schema: "noble-borealis-coopmat-nfat/v3".to_string(),
        target_tag: "spirv15-coopmat-borealis".to_string(),
        nfat_arch_id: BOREALIS_COOPMAT_NFAT_ARCH_ID,
        verification_tier: art.verification_tier,
        residual_assumptions: art.residual_assumptions,
        execution_admitted: false,
        spirv_blake3: blake3::Hash::from_bytes(spirv_b3).to_hex().to_string(),
        nfat_blake3,
        nfat_bytes: nfat,
    })
}

/// Fail-closed verifier and extractor for a Borealis `SPV_KHR_cooperative_matrix` `NFAT` v3
/// accelerator slice container. Verifies magic, zero-padding gaps, exact slice bounds, BLAKE3
/// integrity (and optional `.npkg` v3 metadata pin), plus full SPIR-V 1.5 structural validation.
pub fn unpack_and_verify_borealis_coopmat_nfat_v3(
    nfat_bytes: &[u8],
    expected_spirv_blake3: Option<[u8; 32]>,
) -> Result<(Vec<u8>, CoopMatSpirvValidationReport), TensorKernelError> {
    let dir_end = NFAT_V3_HEADER_BYTES + NFAT_V3_RECORD_BYTES;
    if nfat_bytes.len() < dir_end {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 container shorter than header + directory".into(),
        ));
    }
    if nfat_bytes[0..8] != BOREALIS_COOPMAT_NFAT_V3_MAGIC {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 bad magic".into(),
        ));
    }
    let slice_count = u32::from_le_bytes([
        nfat_bytes[8],
        nfat_bytes[9],
        nfat_bytes[10],
        nfat_bytes[11],
    ]);
    if slice_count != 1 || nfat_bytes[12..16] != [0, 0, 0, 0] {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 invalid slice_count or non-zero reserved header bytes".into(),
        ));
    }
    let rec = NFAT_V3_HEADER_BYTES;
    let arch_id = u32::from_le_bytes([
        nfat_bytes[rec],
        nfat_bytes[rec + 1],
        nfat_bytes[rec + 2],
        nfat_bytes[rec + 3],
    ]);
    if arch_id != BOREALIS_COOPMAT_NFAT_ARCH_ID {
        return Err(TensorKernelError::SpirvValidation(format!(
            "NFAT v3 unexpected arch_id {arch_id}"
        )));
    }
    if nfat_bytes[rec + 4..rec + 8] != [0, 0, 0, 0]
        || nfat_bytes[rec + 24..rec + 32] != [0u8; 8]
    {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 non-zero reserved record bytes".into(),
        ));
    }
    let slice_off = usize::try_from(u64::from_le_bytes([
        nfat_bytes[rec + 8],
        nfat_bytes[rec + 9],
        nfat_bytes[rec + 10],
        nfat_bytes[rec + 11],
        nfat_bytes[rec + 12],
        nfat_bytes[rec + 13],
        nfat_bytes[rec + 14],
        nfat_bytes[rec + 15],
    ]))
    .map_err(|_| TensorKernelError::SpirvValidation("NFAT v3 slice_off overflow".into()))?;
    let slice_len = usize::try_from(u64::from_le_bytes([
        nfat_bytes[rec + 16],
        nfat_bytes[rec + 17],
        nfat_bytes[rec + 18],
        nfat_bytes[rec + 19],
        nfat_bytes[rec + 20],
        nfat_bytes[rec + 21],
        nfat_bytes[rec + 22],
        nfat_bytes[rec + 23],
    ]))
    .map_err(|_| TensorKernelError::SpirvValidation("NFAT v3 slice_len overflow".into()))?;
    if slice_off < dir_end || !slice_off.is_multiple_of(16) {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 slice_off unaligned or overlaps directory".into(),
        ));
    }
    let slice_end = slice_off
        .checked_add(slice_len)
        .ok_or_else(|| TensorKernelError::SpirvValidation("NFAT v3 slice extent overflow".into()))?;
    if slice_end != nfat_bytes.len() {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 trailing bytes or truncated slice".into(),
        ));
    }
    if nfat_bytes[dir_end..slice_off].iter().any(|&b| b != 0) {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 non-zero padding gap before slice".into(),
        ));
    }
    let payload = &nfat_bytes[slice_off..slice_end];
    let computed_b3 = *blake3::hash(payload).as_bytes();
    if computed_b3 != nfat_bytes[rec + 32..rec + 64] {
        return Err(TensorKernelError::SpirvValidation(
            "NFAT v3 slice BLAKE3 mismatch".into(),
        ));
    }
    if let Some(pin) = expected_spirv_blake3 {
        if computed_b3 != pin {
            return Err(TensorKernelError::SpirvValidation(
                "NFAT v3 slice does not match .npkg v3 pinned BLAKE3".into(),
            ));
        }
    }
    let report = validate_coopmat_spirv15_binary(payload)?;
    Ok((payload.to_vec(), report))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emit_borealis_coopmat_fp16_f32_gemm_passes_structural_validation() {
        let art = emit_spirv15_borealis_coopmat_fp16_f32_gemm().expect("coopmat spirv must emit");
        assert_eq!(art.verification_tier, VerificationTier::T3AccelIr);
        assert!(!art.execution_admitted);
        assert_eq!(
            art.residual_assumptions,
            vec![ResidualAssumption::VulkanSpirvDriverCompiler]
        );
        let rep = validate_coopmat_spirv15_binary(&art.binary_bytes).expect("must validate");
        assert!(rep.has_coopmat_capability);
        assert!(rep.has_coopmat_extension);
        assert!(rep.has_coopmat_types);
        assert!(rep.has_coopmat_load);
        assert!(rep.has_coopmat_muladd);
        assert!(rep.has_coopmat_store);
        assert!(rep.has_loop_merge);

        // Negative control: corrupt magic fails closed
        let mut bad = art.binary_bytes.clone();
        bad[0] ^= 0xFF;
        assert!(validate_coopmat_spirv15_binary(&bad).is_err());

        // NFAT v3 accelerator container roundtrip + tamper fail-closed
        let pkg = pack_borealis_coopmat_nfat_v3().expect("nfat v3 pack must succeed");
        assert_eq!(pkg.nfat_arch_id, BOREALIS_COOPMAT_NFAT_ARCH_ID);
        assert!(!pkg.execution_admitted);
        let (extracted, rep2) =
            unpack_and_verify_borealis_coopmat_nfat_v3(&pkg.nfat_bytes, None).expect("nfat verify");
        assert_eq!(extracted, art.binary_bytes);
        assert_eq!(rep2, rep);

        let mut tampered = pkg.nfat_bytes.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0x01;
        assert!(unpack_and_verify_borealis_coopmat_nfat_v3(&tampered, None).is_err());
    }
}
