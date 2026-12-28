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
const SPV_OP_EXT_INST_IMPORT: u16 = 11;
const SPV_OP_EXT_INST: u16 = 12;
const SPV_OP_CAPABILITY: u16 = 17;
const SPV_OP_TYPE_VOID: u16 = 19;
const SPV_OP_TYPE_BOOL: u16 = 20;
const SPV_OP_TYPE_INT: u16 = 21;
const SPV_OP_TYPE_FLOAT: u16 = 22;
const SPV_OP_TYPE_VECTOR: u16 = 23;
const SPV_OP_TYPE_ARRAY: u16 = 28;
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
const SPV_OP_STORE: u16 = 62;
const SPV_OP_ACCESS_CHAIN: u16 = 65;
const SPV_OP_DECORATE: u16 = 71;
const SPV_OP_MEMBER_DECORATE: u16 = 72;
const SPV_OP_COMPOSITE_EXTRACT: u16 = 81;
const SPV_OP_CONVERT_U_TO_F: u16 = 112;
const SPV_OP_FCONVERT: u16 = 115;
const SPV_OP_BITCAST: u16 = 124;
const SPV_OP_FNEGATE: u16 = 127;
const SPV_OP_IADD: u16 = 128;
const SPV_OP_FADD: u16 = 129;
const SPV_OP_ISUB: u16 = 130;
const SPV_OP_FSUB: u16 = 131;
const SPV_OP_IMUL: u16 = 132;
const SPV_OP_FMUL: u16 = 133;
const SPV_OP_FDIV: u16 = 136;
const SPV_OP_SELECT: u16 = 169;
const SPV_OP_IEQUAL: u16 = 170;
const SPV_OP_INOT_EQUAL: u16 = 171;
const SPV_OP_ULESS_THAN: u16 = 176;
const SPV_OP_SHIFT_RIGHT_LOGICAL: u16 = 194;
const SPV_OP_SHIFT_LEFT_LOGICAL: u16 = 196;
const SPV_OP_BITWISE_AND: u16 = 199;
const SPV_OP_BIT_FIELD_UEXTRACT: u16 = 203;
const SPV_OP_CONTROL_BARRIER: u16 = 224;
const SPV_OP_PHI: u16 = 245;
const SPV_OP_LOOP_MERGE: u16 = 246;
const SPV_OP_SELECTION_MERGE: u16 = 247;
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
    OpCapability {
        capability: u32,
    },
    OpExtension {
        name: String,
    },
    OpExtInstImport {
        result_id: u32,
        name: String,
    },
    OpExtInst {
        result_type: u32,
        result_id: u32,
        set_id: u32,
        instruction: u32,
        operands: Vec<u32>,
    },
    OpMemoryModel {
        addressing: u32,
        memory: u32,
    },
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
    OpTypeVoid {
        result_id: u32,
    },
    OpTypeBool {
        result_id: u32,
    },
    OpTypeInt {
        result_id: u32,
        width: u32,
        signedness: u32,
    },
    OpTypeFloat {
        result_id: u32,
        width: u32,
    },
    OpTypeVector {
        result_id: u32,
        component_type: u32,
        count: u32,
    },
    OpTypeArray {
        result_id: u32,
        element_type: u32,
        length_id: u32,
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
    OpLabel {
        result_id: u32,
    },
    OpBranch {
        target_label: u32,
    },
    OpLoopMerge {
        merge_block: u32,
        continue_target: u32,
        loop_control: u32,
    },
    OpSelectionMerge {
        merge_block: u32,
        control: u32,
    },
    OpPhi {
        result_type: u32,
        result_id: u32,
        pairs: Vec<(u32, u32)>,
    },
    OpSelect {
        result_type: u32,
        result_id: u32,
        condition: u32,
        obj1: u32,
        obj2: u32,
    },
    OpINotEqual {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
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
    OpStore {
        pointer: u32,
        object: u32,
    },
    OpCompositeExtract {
        result_type: u32,
        result_id: u32,
        composite: u32,
        indexes: Vec<u32>,
    },
    OpConvertUToF {
        result_type: u32,
        result_id: u32,
        unsigned_value: u32,
    },
    OpFConvert {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpBitcast {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpIAdd {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpFAdd {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpISub {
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
    OpFMul {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpShiftRightLogical {
        result_type: u32,
        result_id: u32,
        base: u32,
        shift: u32,
    },
    OpShiftLeftLogical {
        result_type: u32,
        result_id: u32,
        base: u32,
        shift: u32,
    },
    OpBitwiseAnd {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpBitFieldUExtract {
        result_type: u32,
        result_id: u32,
        base: u32,
        offset: u32,
        count: u32,
    },
    OpFNegate {
        result_type: u32,
        result_id: u32,
        operand: u32,
    },
    OpFSub {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpFDiv {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpIEqual {
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpControlBarrier {
        execution_scope: u32,
        memory_scope: u32,
        memory_semantics: u32,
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
            Self::OpExtInstImport { result_id, name } => {
                let mut ops = vec![*result_id];
                encode_spv_string(name, &mut ops);
                push_spv_words(out, SPV_OP_EXT_INST_IMPORT, &ops);
            }
            Self::OpExtInst {
                result_type,
                result_id,
                set_id,
                instruction,
                operands,
            } => {
                let mut ops = vec![*result_type, *result_id, *set_id, *instruction];
                ops.extend_from_slice(operands);
                push_spv_words(out, SPV_OP_EXT_INST, &ops);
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
            Self::OpTypeArray {
                result_id,
                element_type,
                length_id,
            } => push_spv_words(
                out,
                SPV_OP_TYPE_ARRAY,
                &[*result_id, *element_type, *length_id],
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
            Self::OpBranch { target_label } => push_spv_words(out, SPV_OP_BRANCH, &[*target_label]),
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
            } => push_spv_words(
                out,
                SPV_OP_ULESS_THAN,
                &[*result_type, *result_id, *lhs, *rhs],
            ),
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
            Self::OpStore { pointer, object } => {
                push_spv_words(out, SPV_OP_STORE, &[*pointer, *object])
            }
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
            Self::OpConvertUToF {
                result_type,
                result_id,
                unsigned_value,
            } => push_spv_words(
                out,
                SPV_OP_CONVERT_U_TO_F,
                &[*result_type, *result_id, *unsigned_value],
            ),
            Self::OpFConvert {
                result_type,
                result_id,
                val,
            } => push_spv_words(out, SPV_OP_FCONVERT, &[*result_type, *result_id, *val]),
            Self::OpBitcast {
                result_type,
                result_id,
                val,
            } => push_spv_words(out, SPV_OP_BITCAST, &[*result_type, *result_id, *val]),
            Self::OpIAdd {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_IADD, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpFAdd {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_FADD, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpISub {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_ISUB, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpSelectionMerge {
                merge_block,
                control,
            } => push_spv_words(out, SPV_OP_SELECTION_MERGE, &[*merge_block, *control]),
            Self::OpSelect {
                result_type,
                result_id,
                condition,
                obj1,
                obj2,
            } => push_spv_words(
                out,
                SPV_OP_SELECT,
                &[*result_type, *result_id, *condition, *obj1, *obj2],
            ),
            Self::OpINotEqual {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(
                out,
                SPV_OP_INOT_EQUAL,
                &[*result_type, *result_id, *lhs, *rhs],
            ),
            Self::OpIMul {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_IMUL, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpFMul {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_FMUL, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpShiftRightLogical {
                result_type,
                result_id,
                base,
                shift,
            } => push_spv_words(
                out,
                SPV_OP_SHIFT_RIGHT_LOGICAL,
                &[*result_type, *result_id, *base, *shift],
            ),
            Self::OpShiftLeftLogical {
                result_type,
                result_id,
                base,
                shift,
            } => push_spv_words(
                out,
                SPV_OP_SHIFT_LEFT_LOGICAL,
                &[*result_type, *result_id, *base, *shift],
            ),
            Self::OpBitwiseAnd {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(
                out,
                SPV_OP_BITWISE_AND,
                &[*result_type, *result_id, *lhs, *rhs],
            ),
            Self::OpBitFieldUExtract {
                result_type,
                result_id,
                base,
                offset,
                count,
            } => push_spv_words(
                out,
                SPV_OP_BIT_FIELD_UEXTRACT,
                &[*result_type, *result_id, *base, *offset, *count],
            ),
            Self::OpFNegate {
                result_type,
                result_id,
                operand,
            } => push_spv_words(out, SPV_OP_FNEGATE, &[*result_type, *result_id, *operand]),
            Self::OpFSub {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_FSUB, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpFDiv {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_FDIV, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpIEqual {
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_spv_words(out, SPV_OP_IEQUAL, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpControlBarrier {
                execution_scope,
                memory_scope,
                memory_semantics,
            } => push_spv_words(
                out,
                SPV_OP_CONTROL_BARRIER,
                &[*execution_scope, *memory_scope, *memory_semantics],
            ),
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
        CoopMatSpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_FLOAT16,
        },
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
    if noble_verified_cores::lower_core::check_npkg_so_and_accel_container(
        magic == SPIRV_MAGIC_NUMBER,
        words[4] == 0,
        version_word == SPIRV_VERSION_1_5,
        id_bound != 0,
    )
    .is_err()
    {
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
            SPV_OP_EXT_INST_IMPORT => 2,
            SPV_OP_MEMORY_MODEL => 3,
            SPV_OP_ENTRY_POINT => 4,
            SPV_OP_EXECUTION_MODE => 5,
            SPV_OP_DECORATE | SPV_OP_MEMBER_DECORATE => 6,
            SPV_OP_TYPE_VOID
            | SPV_OP_TYPE_BOOL
            | SPV_OP_TYPE_INT
            | SPV_OP_TYPE_FLOAT
            | SPV_OP_TYPE_VECTOR
            | SPV_OP_TYPE_ARRAY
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
            | SPV_OP_SELECTION_MERGE
            | SPV_OP_PHI
            | SPV_OP_SELECT
            | SPV_OP_IEQUAL
            | SPV_OP_INOT_EQUAL
            | SPV_OP_ULESS_THAN
            | SPV_OP_ACCESS_CHAIN
            | SPV_OP_LOAD
            | SPV_OP_STORE
            | SPV_OP_COMPOSITE_EXTRACT
            | SPV_OP_CONVERT_U_TO_F
            | SPV_OP_FCONVERT
            | SPV_OP_BITCAST
            | SPV_OP_FNEGATE
            | SPV_OP_IADD
            | SPV_OP_FADD
            | SPV_OP_ISUB
            | SPV_OP_FSUB
            | SPV_OP_IMUL
            | SPV_OP_FMUL
            | SPV_OP_FDIV
            | SPV_OP_SHIFT_RIGHT_LOGICAL
            | SPV_OP_SHIFT_LEFT_LOGICAL
            | SPV_OP_BITWISE_AND
            | SPV_OP_BIT_FIELD_UEXTRACT
            | SPV_OP_EXT_INST
            | SPV_OP_CONTROL_BARRIER => 8,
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
            SPV_OP_EXT_INST_IMPORT
            | SPV_OP_TYPE_VOID
            | SPV_OP_TYPE_BOOL
            | SPV_OP_TYPE_INT
            | SPV_OP_TYPE_FLOAT
            | SPV_OP_TYPE_VECTOR
            | SPV_OP_TYPE_ARRAY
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
            | SPV_OP_SELECT
            | SPV_OP_IEQUAL
            | SPV_OP_INOT_EQUAL
            | SPV_OP_ULESS_THAN
            | SPV_OP_ACCESS_CHAIN
            | SPV_OP_LOAD
            | SPV_OP_COMPOSITE_EXTRACT
            | SPV_OP_CONVERT_U_TO_F
            | SPV_OP_FCONVERT
            | SPV_OP_BITCAST
            | SPV_OP_FNEGATE
            | SPV_OP_IADD
            | SPV_OP_FADD
            | SPV_OP_ISUB
            | SPV_OP_FSUB
            | SPV_OP_IMUL
            | SPV_OP_FMUL
            | SPV_OP_FDIV
            | SPV_OP_SHIFT_RIGHT_LOGICAL
            | SPV_OP_SHIFT_LEFT_LOGICAL
            | SPV_OP_BITWISE_AND
            | SPV_OP_BIT_FIELD_UEXTRACT
            | SPV_OP_EXT_INST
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
/// `NFAT` v3 slice architecture ID for Borealis `SPV_KHR_cooperative_matrix` 8x8 FP16->FP32 (`T3AccelIr`).
pub const BOREALIS_COOPMAT_NFAT_ARCH_ID: u32 = 6;
/// `NFAT` v3 slice architecture ID for Borealis `SPV_KHR_cooperative_matrix` 32x32 (4x4 register-blocked) FP16->FP32 (`T3AccelIr`).
pub const BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID: u32 = 7;
/// `NFAT` v3 slice architecture ID for Borealis fused MLX affine Q4-dequant + `SPV_KHR_cooperative_matrix` 8x8 (`T3AccelIr`).
pub const BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID: u32 = 8;
/// `NFAT` v3 slice architecture ID for Borealis hardware `SPV_KHR_cooperative_matrix` 16x32 Batched Q4 GEMM (`T3AccelIr`).
pub const BOREALIS_COOPMAT_Q4_GEMM_BATCH16_ARCH_ID: u32 = 53;
/// Wave 19 v3: Dedicated `32(N) x 16(B) x 128(K)` 4-SIMDgroup coalesced `uvec4` hardware CoopMat
/// Q4 GEMM (`arch_id = 69`) with `stride=132/36` zero-bank-conflict SRAM, native FP16 dequant,
/// and 2 FP32 CoopMat accumulators/SIMDgroup (+67.8% Qwen3-4B / +27.1% Qwen3-30B / +30.0% DeepSeek-V2-Lite at B=16).
pub const BOREALIS_COOPMAT_Q4_GEMM_B16_64X16_ARCH_ID: u32 = 69;
const NFAT_V3_HEADER_BYTES: usize = 16;
const NFAT_V3_RECORD_BYTES: usize = 64;

struct SpvIdAlloc {
    next: u32,
}

impl SpvIdAlloc {
    const fn new() -> Self {
        Self { next: 1 }
    }
    fn id(&mut self) -> u32 {
        let v = self.next;
        self.next += 1;
        v
    }
    const fn bound(&self) -> u32 {
        self.next
    }
}

fn emit_const_u32(
    g: &mut SpvIdAlloc,
    insts: &mut Vec<CoopMatSpirvInst>,
    id_u32: u32,
    val: u32,
) -> u32 {
    let id = g.id();
    insts.push(CoopMatSpirvInst::OpConstantU32 {
        result_type: id_u32,
        result_id: id,
        value: val,
    });
    id
}

fn emit_const_u32_cached(
    g: &mut SpvIdAlloc,
    insts: &mut Vec<CoopMatSpirvInst>,
    id_u32: u32,
    val: u32,
    known: &[(u32, u32)],
) -> u32 {
    for &(k, id) in known {
        if k == val {
            return id;
        }
    }
    emit_const_u32(g, insts, id_u32, val)
}

fn emit_u32_add_if(
    g: &mut SpvIdAlloc,
    insts: &mut Vec<CoopMatSpirvInst>,
    id_u32: u32,
    emit_add: bool,
    base: u32,
    offset: u32,
) -> u32 {
    if !emit_add {
        return base;
    }
    let id = g.id();
    insts.push(CoopMatSpirvInst::OpIAdd {
        result_type: id_u32,
        result_id: id,
        lhs: base,
        rhs: offset,
    });
    id
}

struct XRowV4PrecomputeCtx {
    id_u32: u32,
    id_bool: u32,
    m_loc0: u32,
    m_add_offs: [u32; 2],
    t_base: u32,
    val_b: u32,
    b_m1: u32,
    k_div4: u32,
    k_v4: u32,
}

fn emit_x_row_v4_precompute(
    g: &mut SpvIdAlloc,
    insts: &mut Vec<CoopMatSpirvInst>,
    ctx: &XRowV4PrecomputeCtx,
) -> ([u32; 2], [u32; 2]) {
    let mut x_row_v4 = [0u32; 2];
    let mut t_ok_p = [0u32; 2];
    for p in 0..2usize {
        let m_loc = emit_u32_add_if(g, insts, ctx.id_u32, p != 0, ctx.m_loc0, ctx.m_add_offs[p]);
        let t_p = g.id();
        let tok = g.id();
        let tsafe = g.id();
        let t_mul_k4 = g.id();
        let xrv = g.id();
        insts.extend([
            CoopMatSpirvInst::OpIAdd {
                result_type: ctx.id_u32,
                result_id: t_p,
                lhs: ctx.t_base,
                rhs: m_loc,
            },
            CoopMatSpirvInst::OpULessThan {
                result_type: ctx.id_bool,
                result_id: tok,
                lhs: t_p,
                rhs: ctx.val_b,
            },
            CoopMatSpirvInst::OpSelect {
                result_type: ctx.id_u32,
                result_id: tsafe,
                condition: tok,
                obj1: t_p,
                obj2: ctx.b_m1,
            },
            CoopMatSpirvInst::OpIMul {
                result_type: ctx.id_u32,
                result_id: t_mul_k4,
                lhs: tsafe,
                rhs: ctx.k_div4,
            },
            CoopMatSpirvInst::OpIAdd {
                result_type: ctx.id_u32,
                result_id: xrv,
                lhs: t_mul_k4,
                rhs: ctx.k_v4,
            },
        ]);
        t_ok_p[p] = tok;
        x_row_v4[p] = xrv;
    }
    (x_row_v4, t_ok_p)
}

struct XVec4TileToSaCtx {
    id_u32: u32,
    id_f16: u32,
    id_c0: u32,
    id_ptr_sb_v4f32: u32,
    id_var_x: u32,
    id_vec4_f32: u32,
    id_vec4_f16: u32,
    id_v4f16_zero: u32,
    id_ptr_wg_f16: u32,
    id_var_sa: u32,
    x_row_v4: [u32; 2],
    t_ok_p: [u32; 2],
    kv4_off: u32,
    sa_base0: u32,
    sa_st_offs: [[u32; 4]; 2],
}

fn emit_x_vec4_tile_to_sa(
    g: &mut SpvIdAlloc,
    insts: &mut Vec<CoopMatSpirvInst>,
    ctx: &XVec4TileToSaCtx,
) {
    for p in 0..2usize {
        let x_idx = g.id();
        let px = g.id();
        let xf4 = g.id();
        let xh4 = g.id();
        let xh4_m = g.id();
        insts.extend([
            CoopMatSpirvInst::OpIAdd {
                result_type: ctx.id_u32,
                result_id: x_idx,
                lhs: ctx.x_row_v4[p],
                rhs: ctx.kv4_off,
            },
            CoopMatSpirvInst::OpAccessChain {
                result_type: ctx.id_ptr_sb_v4f32,
                result_id: px,
                base: ctx.id_var_x,
                indexes: vec![ctx.id_c0, x_idx],
            },
            CoopMatSpirvInst::OpLoad {
                result_type: ctx.id_vec4_f32,
                result_id: xf4,
                pointer: px,
            },
            CoopMatSpirvInst::OpFConvert {
                result_type: ctx.id_vec4_f16,
                result_id: xh4,
                val: xf4,
            },
            CoopMatSpirvInst::OpSelect {
                result_type: ctx.id_vec4_f16,
                result_id: xh4_m,
                condition: ctx.t_ok_p[p],
                obj1: xh4,
                obj2: ctx.id_v4f16_zero,
            },
        ]);
        for c in 0..4u32 {
            let sa_idx = emit_u32_add_if(
                g,
                insts,
                ctx.id_u32,
                p != 0 || c != 0,
                ctx.sa_base0,
                ctx.sa_st_offs[p][c as usize],
            );
            let psa = g.id();
            let elem = g.id();
            insts.extend([
                CoopMatSpirvInst::OpAccessChain {
                    result_type: ctx.id_ptr_wg_f16,
                    result_id: psa,
                    base: ctx.id_var_sa,
                    indexes: vec![sa_idx],
                },
                CoopMatSpirvInst::OpCompositeExtract {
                    result_type: ctx.id_f16,
                    result_id: elem,
                    composite: xh4_m,
                    indexes: vec![c],
                },
                CoopMatSpirvInst::OpStore {
                    pointer: psa,
                    object: elem,
                },
            ]);
        }
    }
}

struct Q4Dequant16ToSbCtx {
    id_u32: u32,
    id_f16: u32,
    id_c4: u32,
    id_c15: u32,
    id_ptr_wg_f16: u32,
    id_var_sb: u32,
    w_vec: u32,
    nib_shifts: [u32; 8],
    scale_h: u32,
    bias_h: u32,
    sb_base0: u32,
    sb_st_offs: [u32; 16],
}

fn emit_q4_dequant_16_to_sb(
    g: &mut SpvIdAlloc,
    insts: &mut Vec<CoopMatSpirvInst>,
    ctx: &Q4Dequant16ToSbCtx,
) {
    for wpart in 0..2u32 {
        let w_packed = g.id();
        insts.push(CoopMatSpirvInst::OpCompositeExtract {
            result_type: ctx.id_u32,
            result_id: w_packed,
            composite: ctx.w_vec,
            indexes: vec![wpart],
        });
        for ni in 0..8usize {
            let nib = match ni {
                0 => {
                    let m = g.id();
                    insts.push(CoopMatSpirvInst::OpBitwiseAnd {
                        result_type: ctx.id_u32,
                        result_id: m,
                        lhs: w_packed,
                        rhs: ctx.id_c15,
                    });
                    m
                }
                7 => {
                    let s = g.id();
                    insts.push(CoopMatSpirvInst::OpShiftRightLogical {
                        result_type: ctx.id_u32,
                        result_id: s,
                        base: w_packed,
                        shift: ctx.nib_shifts[7],
                    });
                    s
                }
                _ => {
                    let u = g.id();
                    insts.push(CoopMatSpirvInst::OpBitFieldUExtract {
                        result_type: ctx.id_u32,
                        result_id: u,
                        base: w_packed,
                        offset: ctx.nib_shifts[ni],
                        count: ctx.id_c4,
                    });
                    u
                }
            };
            let qh = g.id();
            let prod = g.id();
            let deq_f16 = g.id();
            let sb_i = (wpart as usize) * 8 + ni;
            let sb_idx = emit_u32_add_if(
                g,
                insts,
                ctx.id_u32,
                sb_i != 0,
                ctx.sb_base0,
                ctx.sb_st_offs[sb_i],
            );
            let psb = g.id();
            insts.extend([
                CoopMatSpirvInst::OpConvertUToF {
                    result_type: ctx.id_f16,
                    result_id: qh,
                    unsigned_value: nib,
                },
                CoopMatSpirvInst::OpFMul {
                    result_type: ctx.id_f16,
                    result_id: prod,
                    lhs: qh,
                    rhs: ctx.scale_h,
                },
                CoopMatSpirvInst::OpFAdd {
                    result_type: ctx.id_f16,
                    result_id: deq_f16,
                    lhs: prod,
                    rhs: ctx.bias_h,
                },
                CoopMatSpirvInst::OpAccessChain {
                    result_type: ctx.id_ptr_wg_f16,
                    result_id: psb,
                    base: ctx.id_var_sb,
                    indexes: vec![sb_idx],
                },
                CoopMatSpirvInst::OpStore {
                    pointer: psb,
                    object: deq_f16,
                },
            ]);
        }
    }
}

fn finalize_coopmat_spirv15(
    entry_name: &str,
    id_bound: u32,
    insts: &[CoopMatSpirvInst],
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut words = Vec::with_capacity(5 + insts.len() * 6);
    words.push(SPIRV_MAGIC_NUMBER);
    words.push(SPIRV_VERSION_1_5);
    words.push(0); // generator magic
    words.push(id_bound);
    words.push(0); // schema
    for inst in insts {
        inst.encode_words(&mut words);
    }
    let mut binary_bytes = Vec::with_capacity(words.len() * 4);
    for w in &words {
        binary_bytes.extend_from_slice(&w.to_le_bytes());
    }
    let rep = validate_coopmat_spirv15_binary(&binary_bytes)?;
    let spirv_blake3 = blake3::hash(&binary_bytes).to_hex().to_string();
    Ok(SpirvModuleArtifact {
        entry_name: entry_name.to_string(),
        spirv_version_word: SPIRV_VERSION_1_5,
        id_bound,
        word_count: words.len(),
        instruction_count: rep.instruction_count,
        verification_tier: VerificationTier::T3AccelIr,
        residual_assumptions: vec![ResidualAssumption::VulkanSpirvDriverCompiler],
        execution_admitted: false,
        spirv_blake3,
        binary_bytes,
    })
}

/// Emit a register-blocked `32x32` (`4x4` grid of `8x8` `OpTypeCooperativeMatrixKHR` tiles,
/// `16` FP32 accumulators, zero barriers) FP16->FP32 GEMM compute shader for Apple M2 Ultra
/// Borealis (`G14D B1`, subgroup size 32, `LocalSize (32, 1, 1)`).
///
/// Achieves `4x` higher arithmetic intensity (`16 FLOPs/B`) than single-tile `8x8` by reusing
/// each loaded `8x8` A-tile across 4 B-tiles and each B-tile across 4 A-tiles per `k += 8` step.
///
/// Descriptor Set 0 bindings (identical ABI to `emit_spirv15_borealis_coopmat_fp16_f32_gemm`):
/// - `binding 0`: `A` (`StorageBuffer`, `half[]`, row-major `[M, K]`)
/// - `binding 1`: `B` (`StorageBuffer`, `half[]`, row-major `[K, N]`)
/// - `binding 2`: `C` (`StorageBuffer`, `float[]`, row-major `[M, N]`)
/// - `binding 3`: `Params` (`StorageBuffer`, `{ u32 M; u32 N; u32 K; }`)
///
/// Dispatch `(N / 32, M / 32, 1)` workgroups (`M, N` multiples of 32, `K` multiple of 8).
pub fn emit_spirv15_borealis_coopmat_32x32_fp16_f32_gemm(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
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

    let mut g = SpvIdAlloc::new();
    let id_void = g.id();
    let id_fn_type = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f16 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let id_var_wgid = g.id();

    let id_c0 = g.id();
    let id_c1 = g.id();
    let id_c2 = g.id();
    let id_c3 = g.id();
    let id_c8 = g.id();
    let id_c16 = g.id();
    let id_c24 = g.id();
    let id_c32 = g.id();
    let tile_offs = [id_c0, id_c8, id_c16, id_c24];

    let id_coop_a = g.id();
    let id_coop_b = g.id();
    let id_coop_acc = g.id();
    let id_coop_zero = g.id();

    let id_arr_f16 = g.id();
    let id_struct_f16 = g.id();
    let id_ptr_sb_sf16 = g.id();
    let id_ptr_sb_f16 = g.id();
    let id_arr_f32 = g.id();
    let id_struct_f32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_struct_params = g.id();
    let id_ptr_sb_params = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_var_a = g.id();
    let id_var_b = g.id();
    let id_var_c = g.id();
    let id_var_params = g.id();

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();

    let phi_k = g.id();
    let mut phi_acc = [[0u32; 4]; 4];
    for row in &mut phi_acc {
        for slot in row.iter_mut() {
            *slot = g.id();
        }
    }
    let k_next = g.id();
    let mut acc_next = [[0u32; 4]; 4];
    for row in &mut acc_next {
        for slot in row.iter_mut() {
            *slot = g.id();
        }
    }

    let mut insts = vec![
        CoopMatSpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_FLOAT16,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_STORAGE_BUFFER_16BIT_ACCESS,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_VULKAN_MEMORY_MODEL,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_COOPERATIVE_MATRIX_KHR,
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_16bit_storage".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_vulkan_memory_model".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_cooperative_matrix".to_string(),
        },
        CoopMatSpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        CoopMatSpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_coopmat_32x32_fp16_f32_gemm".to_string(),
            interface_ids: vec![id_var_wgid, id_var_a, id_var_b, id_var_c, id_var_params],
        },
        CoopMatSpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 1, 1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f16,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![2],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f16,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f16,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_params,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_params,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_params,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_params,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_a,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_a,
            decoration: DEC_BINDING,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_b,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_b,
            decoration: DEC_BINDING,
            literals: vec![1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_c,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_c,
            decoration: DEC_BINDING,
            literals: vec![2],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_params,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_params,
            decoration: DEC_BINDING,
            literals: vec![3],
        },
        // Types & constants
        CoopMatSpirvInst::OpTypeVoid { result_id: id_void },
        CoopMatSpirvInst::OpTypeFunction {
            result_id: id_fn_type,
            return_type: id_void,
            param_types: vec![],
        },
        CoopMatSpirvInst::OpTypeBool { result_id: id_bool },
        CoopMatSpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f16,
            width: 16,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec3_u32,
            component_type: id_u32,
            count: 3,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_in_vec3,
            storage_class: SC_INPUT,
            pointee_type: id_vec3_u32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_wgid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c0,
            value: 0,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1,
            value: 1,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2,
            value: 2,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c3,
            value: 3,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c8,
            value: 8,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c16,
            value: 16,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c24,
            value: 24,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c32,
            value: 32,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_a,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c0,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_b,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c1,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_acc,
            component_type: id_f32,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c2,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_coop_acc,
            result_id: id_coop_zero,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f16,
            element_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f16,
            member_types: vec![id_arr_f16],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf16,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f16,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f16,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f32,
            element_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f32,
            member_types: vec![id_arr_f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_params,
            member_types: vec![id_u32, id_u32, id_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_params,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_params,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf16,
            result_id: id_var_a,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf16,
            result_id: id_var_b,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf32,
            result_id: id_var_c,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_params,
            result_id: id_var_params,
            storage_class: SC_STORAGE_BUFFER,
        },
    ];

    // Function entry
    insts.push(CoopMatSpirvInst::OpFunction {
        result_type: id_void,
        result_id: id_main,
        control: 0,
        fn_type: id_fn_type,
    });
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_entry,
    });

    let wgid = g.id();
    let gx = g.id();
    let gy = g.id();
    let row0 = g.id();
    let col0 = g.id();
    let ptr_n = g.id();
    let val_n = g.id();
    let ptr_k = g.id();
    let val_k = g.id();
    insts.extend([
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: wgid,
            pointer: id_var_wgid,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: gx,
            composite: wgid,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: gy,
            composite: wgid,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: row0,
            lhs: gy,
            rhs: id_c32,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: col0,
            lhs: gx,
            rhs: id_c32,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ptr_n,
            base: id_var_params,
            indexes: vec![id_c1],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_n,
            pointer: ptr_n,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ptr_k,
            base: id_var_params,
            indexes: vec![id_c2],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_k,
            pointer: ptr_k,
        },
    ]);

    // Precompute A row bases & C row bases for the 4 vertical 8-row strips
    let mut a_row_base = [0u32; 4];
    let mut c_row_base = [0u32; 4];
    for i in 0..4 {
        let r_i = emit_u32_add_if(&mut g, &mut insts, id_u32, i != 0, row0, tile_offs[i]);
        let ab = g.id();
        let cb = g.id();
        insts.push(CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: ab,
            lhs: r_i,
            rhs: val_k,
        });
        insts.push(CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: cb,
            lhs: r_i,
            rhs: val_n,
        });
        a_row_base[i] = ab;
        c_row_base[i] = cb;
    }
    let mut col_i = [0u32; 4];
    for j in 0..4 {
        col_i[j] = emit_u32_add_if(&mut g, &mut insts, id_u32, j != 0, col0, tile_offs[j]);
    }
    insts.push(CoopMatSpirvInst::OpBranch {
        target_label: lbl_hdr,
    });

    // Loop header: phi_k + 16 phi_acc[4][4]
    insts.push(CoopMatSpirvInst::OpLabel { result_id: lbl_hdr });
    insts.push(CoopMatSpirvInst::OpPhi {
        result_type: id_u32,
        result_id: phi_k,
        pairs: vec![(id_c0, lbl_entry), (k_next, lbl_cont)],
    });
    for i in 0..4 {
        for j in 0..4 {
            insts.push(CoopMatSpirvInst::OpPhi {
                result_type: id_coop_acc,
                result_id: phi_acc[i][j],
                pairs: vec![(id_coop_zero, lbl_entry), (acc_next[i][j], lbl_cont)],
            });
        }
    }
    let cmp = g.id();
    insts.push(CoopMatSpirvInst::OpULessThan {
        result_type: id_bool,
        result_id: cmp,
        lhs: phi_k,
        rhs: val_k,
    });
    insts.push(CoopMatSpirvInst::OpLoopMerge {
        merge_block: lbl_merge,
        continue_target: lbl_cont,
        loop_control: 0,
    });
    insts.push(CoopMatSpirvInst::OpBranchConditional {
        condition: cmp,
        true_label: lbl_body,
        false_label: lbl_merge,
    });

    // Loop body: load 4 A-tiles + 4 B-tiles, execute 16 CoopMat MMAs
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_body,
    });
    let load_4_coopmat_tiles = |g: &mut SpvIdAlloc,
                                insts: &mut Vec<CoopMatSpirvInst>,
                                lhs_ids: [u32; 4],
                                rhs_ids: [u32; 4],
                                var_id: u32,
                                coop_ty: u32,
                                stride: u32|
     -> [u32; 4] {
        let mut tiles = [0u32; 4];
        for idx_i in 0..4 {
            let elem_idx = g.id();
            let ptr = g.id();
            let mat = g.id();
            insts.push(CoopMatSpirvInst::OpIAdd {
                result_type: id_u32,
                result_id: elem_idx,
                lhs: lhs_ids[idx_i],
                rhs: rhs_ids[idx_i],
            });
            insts.push(CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f16,
                result_id: ptr,
                base: var_id,
                indexes: vec![id_c0, elem_idx],
            });
            insts.push(CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                result_type: coop_ty,
                result_id: mat,
                pointer: ptr,
                memory_layout: id_c0,
                stride,
            });
            tiles[idx_i] = mat;
        }
        tiles
    };
    let mat_a = load_4_coopmat_tiles(
        &mut g, &mut insts, a_row_base, [phi_k; 4], id_var_a, id_coop_a, val_k,
    );
    let b_row = g.id();
    insts.push(CoopMatSpirvInst::OpIMul {
        result_type: id_u32,
        result_id: b_row,
        lhs: phi_k,
        rhs: val_n,
    });
    let mat_b = load_4_coopmat_tiles(
        &mut g, &mut insts, [b_row; 4], col_i, id_var_b, id_coop_b, val_n,
    );
    for i in 0..4 {
        for j in 0..4 {
            insts.push(CoopMatSpirvInst::OpCooperativeMatrixMulAddKHR {
                result_type: id_coop_acc,
                result_id: acc_next[i][j],
                a: mat_a[i],
                b: mat_b[j],
                c: phi_acc[i][j],
            });
        }
    }
    insts.push(CoopMatSpirvInst::OpBranch {
        target_label: lbl_cont,
    });

    // Continue block: k += 8
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_cont,
    });
    insts.push(CoopMatSpirvInst::OpIAdd {
        result_type: id_u32,
        result_id: k_next,
        lhs: phi_k,
        rhs: id_c8,
    });
    insts.push(CoopMatSpirvInst::OpBranch {
        target_label: lbl_hdr,
    });

    // Merge block: store 16 8x8 FP32 tiles
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_merge,
    });
    for i in 0..4 {
        for j in 0..4 {
            let c_idx = g.id();
            let ptr_c = g.id();
            insts.push(CoopMatSpirvInst::OpIAdd {
                result_type: id_u32,
                result_id: c_idx,
                lhs: c_row_base[i],
                rhs: col_i[j],
            });
            insts.push(CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: ptr_c,
                base: id_var_c,
                indexes: vec![id_c0, c_idx],
            });
            insts.push(CoopMatSpirvInst::OpCooperativeMatrixStoreKHR {
                pointer: ptr_c,
                object: phi_acc[i][j],
                memory_layout: id_c0,
                stride: val_n,
            });
        }
    }
    insts.push(CoopMatSpirvInst::OpReturn);
    insts.push(CoopMatSpirvInst::OpFunctionEnd);

    finalize_coopmat_spirv15("noble_coopmat_32x32_fp16_f32_gemm", g.bound(), &insts)
}

/// Emit a fused MLX-layout Affine 4-bit Q4 Dequant-in-Workgroup-SRAM + `SPV_KHR_cooperative_matrix`
/// `8x8` FP16->FP32 GEMM compute shader for Apple M2 Ultra Borealis (`G14D B1`, `LocalSize (32,1,1)`).
///
/// Exact MLX `mx.quantized_matmul` affine Q4 (`bits=4`, `group_size=64`) layout:
/// - `binding 0`: `A` (`StorageBuffer`, `half[]`, row-major `[M, K]`)
/// - `binding 1`: `W_q4` (`StorageBuffer`, `uint[]`, `[N, K / 8]` — 8 little-endian 4-bit nibbles/u32)
/// - `binding 2`: `Scales` (`StorageBuffer`, `half[]`, `[N, K / 64]`)
/// - `binding 3`: `Biases` (`StorageBuffer`, `half[]`, `[N, K / 64]`)
/// - `binding 4`: `C` (`StorageBuffer`, `float[]`, row-major `[M, N]`)
/// - `binding 5`: `Params` (`StorageBuffer`, `{ u32 M; u32 N; u32 K; }`)
///
/// Each `(32, 1, 1)` AGX SIMD-group cooperatively dequantizes `W_q4` (`2` elements/lane) into a
/// `128 B` `Workgroup` `half[64]` scratch tile (`q * scale + bias`), loads `A` and `sB` via
/// hardware `OpCooperativeMatrixLoadKHR`, and accumulates via `OpCooperativeMatrixMulAddKHR`.
/// Dispatch `(N / 8, M / 8, 1)` (`M, N` multiples of 8, `K` multiple of 64).
pub fn emit_spirv15_borealis_coopmat_q4_f32_gemm() -> Result<SpirvModuleArtifact, TensorKernelError>
{
    const ADDR_LOGICAL: u32 = 0;
    const MEM_VULKAN: u32 = 3;
    const EXEC_GLCOMPUTE: u32 = 5;
    const MODE_LOCAL_SIZE: u32 = 17;
    const SC_INPUT: u32 = 1;
    const SC_WORKGROUP: u32 = 4;
    const SC_STORAGE_BUFFER: u32 = 12;
    const DEC_BLOCK: u32 = 2;
    const DEC_ARRAY_STRIDE: u32 = 6;
    const DEC_BUILTIN: u32 = 11;
    const DEC_BINDING: u32 = 33;
    const DEC_DESC_SET: u32 = 34;
    const DEC_OFFSET: u32 = 35;
    const BUILTIN_WORKGROUP_ID: u32 = 26;
    const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
    const BARRIER_SEMANTICS_WG_ACQREL: u32 = 0x108; // AcquireRelease (0x8) | WorkgroupMemory (0x100)

    let mut g = SpvIdAlloc::new();
    let id_void = g.id();
    let id_fn_type = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f16 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let id_var_wgid = g.id();
    let id_var_lid = g.id();

    let id_c0 = g.id();
    let id_c1 = g.id();
    let id_c2 = g.id();
    let id_c3 = g.id();
    let id_c4 = g.id();
    let id_c6 = g.id();
    let id_c7 = g.id();
    let id_c8 = g.id();
    let id_c15 = g.id();
    let id_c32 = g.id();
    let id_c64 = g.id();
    let id_c_barsem = g.id();

    let id_coop_a = g.id();
    let id_coop_b = g.id();
    let id_coop_acc = g.id();
    let id_coop_zero = g.id();

    let id_arr_f16 = g.id();
    let id_struct_f16 = g.id();
    let id_ptr_sb_sf16 = g.id();
    let id_ptr_sb_f16 = g.id();
    let id_arr_u32 = g.id();
    let id_struct_u32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_arr_f32 = g.id();
    let id_struct_f32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_struct_params = g.id();
    let id_ptr_sb_params = g.id();

    // Workgroup shared-memory 8x8 f16 staging tile (half[64] = 128 B)
    let id_wg_arr_f16 = g.id();
    let id_ptr_wg_arr_f16 = g.id();
    let id_ptr_wg_f16 = g.id();
    let id_var_sb = g.id();

    let id_var_a = g.id();
    let id_var_wq4 = g.id();
    let id_var_scales = g.id();
    let id_var_biases = g.id();
    let id_var_c = g.id();
    let id_var_params = g.id();

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let phi_k = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
    let k_next = g.id();

    let mut insts = vec![
        CoopMatSpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_FLOAT16,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_STORAGE_BUFFER_16BIT_ACCESS,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_VULKAN_MEMORY_MODEL,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_COOPERATIVE_MATRIX_KHR,
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_16bit_storage".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_vulkan_memory_model".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_cooperative_matrix".to_string(),
        },
        CoopMatSpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        CoopMatSpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_coopmat_q4_f32_gemm".to_string(),
            interface_ids: vec![
                id_var_wgid,
                id_var_lid,
                id_var_sb,
                id_var_a,
                id_var_wq4,
                id_var_scales,
                id_var_biases,
                id_var_c,
                id_var_params,
            ],
        },
        CoopMatSpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 1, 1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f16,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![2],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f16,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f16,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_params,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_params,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_params,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_params,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_a,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_a,
            decoration: DEC_BINDING,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wq4,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wq4,
            decoration: DEC_BINDING,
            literals: vec![1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_scales,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_scales,
            decoration: DEC_BINDING,
            literals: vec![2],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_biases,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_biases,
            decoration: DEC_BINDING,
            literals: vec![3],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_c,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_c,
            decoration: DEC_BINDING,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_params,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_params,
            decoration: DEC_BINDING,
            literals: vec![5],
        },
        // Types & constants
        CoopMatSpirvInst::OpTypeVoid { result_id: id_void },
        CoopMatSpirvInst::OpTypeFunction {
            result_id: id_fn_type,
            return_type: id_void,
            param_types: vec![],
        },
        CoopMatSpirvInst::OpTypeBool { result_id: id_bool },
        CoopMatSpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f16,
            width: 16,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec3_u32,
            component_type: id_u32,
            count: 3,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_in_vec3,
            storage_class: SC_INPUT,
            pointee_type: id_vec3_u32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_wgid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_lid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c0,
            value: 0,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1,
            value: 1,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2,
            value: 2,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c3,
            value: 3,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c4,
            value: 4,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c6,
            value: 6,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c7,
            value: 7,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c8,
            value: 8,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c15,
            value: 15,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c32,
            value: 32,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c64,
            value: 64,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_barsem,
            value: BARRIER_SEMANTICS_WG_ACQREL,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_a,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c0,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_b,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c1,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_acc,
            component_type: id_f32,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c2,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_coop_acc,
            result_id: id_coop_zero,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f16,
            element_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f16,
            member_types: vec![id_arr_f16],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf16,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f16,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f16,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_u32,
            element_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_u32,
            member_types: vec![id_arr_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_su32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_u32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f32,
            element_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f32,
            member_types: vec![id_arr_f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_params,
            member_types: vec![id_u32, id_u32, id_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_params,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_params,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_arr_f16,
            element_type: id_f16,
            length_id: id_c64,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_arr_f16,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_arr_f16,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f16,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f16,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_arr_f16,
            result_id: id_var_sb,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf16,
            result_id: id_var_a,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_wq4,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf16,
            result_id: id_var_scales,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf16,
            result_id: id_var_biases,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf32,
            result_id: id_var_c,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_params,
            result_id: id_var_params,
            storage_class: SC_STORAGE_BUFFER,
        },
    ];

    insts.push(CoopMatSpirvInst::OpFunction {
        result_type: id_void,
        result_id: id_main,
        control: 0,
        fn_type: id_fn_type,
    });
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_entry,
    });

    let wgid = g.id();
    let lid_vec = g.id();
    let gx = g.id();
    let gy = g.id();
    let lid = g.id();
    let row0 = g.id();
    let col0 = g.id();
    let ptr_n = g.id();
    let val_n = g.id();
    let ptr_k = g.id();
    let val_k = g.id();
    let k_div8 = g.id();
    let k_div64 = g.id();
    let a_row_base = g.id();
    let c_row_base = g.id();
    let c_off = g.id();
    let ptr_sb0 = g.id();

    // Precompute lane-invariant indices for the 2 elements dequantized by lane `lid` (`lid` and `lid + 32`):
    // n_loc = lid & 7 (same for lid and lid+32!), col = col0 + n_loc
    // k_loc0 = lid >> 3 (0..3), shift0 = k_loc0 * 4 (0,4,8,12)
    // k_loc1 = (lid + 32) >> 3 (4..7), shift1 = k_loc1 * 4 (16,20,24,28)
    let lid_hi = g.id();
    let n_loc = g.id();
    let col_lane = g.id();
    let w_row_base = g.id();
    let sb_row_base = g.id();
    let k_loc0 = g.id();
    let shift0 = g.id();
    let k_loc1 = g.id();
    let shift1 = g.id();
    let ptr_sb_lo = g.id();
    let ptr_sb_hi = g.id();

    insts.extend([
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: wgid,
            pointer: id_var_wgid,
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: lid_vec,
            pointer: id_var_lid,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: gx,
            composite: wgid,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: gy,
            composite: wgid,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: lid,
            composite: lid_vec,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: row0,
            lhs: gy,
            rhs: id_c8,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: col0,
            lhs: gx,
            rhs: id_c8,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ptr_n,
            base: id_var_params,
            indexes: vec![id_c1],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_n,
            pointer: ptr_n,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ptr_k,
            base: id_var_params,
            indexes: vec![id_c2],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_k,
            pointer: ptr_k,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div8,
            base: val_k,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div64,
            base: val_k,
            shift: id_c6,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: a_row_base,
            lhs: row0,
            rhs: val_k,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: c_row_base,
            lhs: row0,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: c_off,
            lhs: c_row_base,
            rhs: col0,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f16,
            result_id: ptr_sb0,
            base: id_var_sb,
            indexes: vec![id_c0],
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: lid_hi,
            lhs: lid,
            rhs: id_c32,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: n_loc,
            lhs: lid,
            rhs: id_c7,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_lane,
            lhs: col0,
            rhs: n_loc,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: w_row_base,
            lhs: col_lane,
            rhs: k_div8,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sb_row_base,
            lhs: col_lane,
            rhs: k_div64,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_loc0,
            base: lid,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: shift0,
            base: k_loc0,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_loc1,
            base: lid_hi,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: shift1,
            base: k_loc1,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f16,
            result_id: ptr_sb_lo,
            base: id_var_sb,
            indexes: vec![lid],
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f16,
            result_id: ptr_sb_hi,
            base: id_var_sb,
            indexes: vec![lid_hi],
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
    ]);

    // Loop header
    let cmp = g.id();
    insts.extend([
        CoopMatSpirvInst::OpLabel { result_id: lbl_hdr },
        CoopMatSpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_k,
            pairs: vec![(id_c0, lbl_entry), (k_next, lbl_cont)],
        },
        CoopMatSpirvInst::OpPhi {
            result_type: id_coop_acc,
            result_id: phi_acc,
            pairs: vec![(id_coop_zero, lbl_entry), (acc_next, lbl_cont)],
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: cmp,
            lhs: phi_k,
            rhs: val_k,
        },
        CoopMatSpirvInst::OpLoopMerge {
            merge_block: lbl_merge,
            continue_target: lbl_cont,
            loop_control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: cmp,
            true_label: lbl_body,
            false_label: lbl_merge,
        },
    ]);

    // Loop body: cooperative Q4 affine dequant into sB[64] -> barrier -> CoopMat Load + MulAdd -> barrier
    let k_w_idx = g.id();
    let w_idx = g.id();
    let ptr_w = g.id();
    let w_packed = g.id();
    let k_g_idx = g.id();
    let g_idx = g.id();
    let ptr_sc = g.id();
    let sc_val = g.id();
    let ptr_bi = g.id();
    let bi_val = g.id();
    let sh0 = g.id();
    let q0_u = g.id();
    let q0_f = g.id();
    let d0_mul = g.id();
    let d0_val = g.id();
    let sh1 = g.id();
    let q1_u = g.id();
    let q1_f = g.id();
    let d1_mul = g.id();
    let d1_val = g.id();
    let a_idx = g.id();
    let ptr_a = g.id();
    let mat_a = g.id();
    let mat_b = g.id();

    insts.extend([
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_body,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_w_idx,
            base: phi_k,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: w_idx,
            lhs: w_row_base,
            rhs: k_w_idx,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ptr_w,
            base: id_var_wq4,
            indexes: vec![id_c0, w_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: w_packed,
            pointer: ptr_w,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_g_idx,
            base: phi_k,
            shift: id_c6,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: g_idx,
            lhs: sb_row_base,
            rhs: k_g_idx,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f16,
            result_id: ptr_sc,
            base: id_var_scales,
            indexes: vec![id_c0, g_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_f16,
            result_id: sc_val,
            pointer: ptr_sc,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f16,
            result_id: ptr_bi,
            base: id_var_biases,
            indexes: vec![id_c0, g_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_f16,
            result_id: bi_val,
            pointer: ptr_bi,
        },
        // Lane element 0 (k_loc = 0..3)
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: sh0,
            base: w_packed,
            shift: shift0,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: q0_u,
            lhs: sh0,
            rhs: id_c15,
        },
        CoopMatSpirvInst::OpConvertUToF {
            result_type: id_f16,
            result_id: q0_f,
            unsigned_value: q0_u,
        },
        CoopMatSpirvInst::OpFMul {
            result_type: id_f16,
            result_id: d0_mul,
            lhs: q0_f,
            rhs: sc_val,
        },
        CoopMatSpirvInst::OpFAdd {
            result_type: id_f16,
            result_id: d0_val,
            lhs: d0_mul,
            rhs: bi_val,
        },
        CoopMatSpirvInst::OpStore {
            pointer: ptr_sb_lo,
            object: d0_val,
        },
        // Lane element 1 (k_loc = 4..7)
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: sh1,
            base: w_packed,
            shift: shift1,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: q1_u,
            lhs: sh1,
            rhs: id_c15,
        },
        CoopMatSpirvInst::OpConvertUToF {
            result_type: id_f16,
            result_id: q1_f,
            unsigned_value: q1_u,
        },
        CoopMatSpirvInst::OpFMul {
            result_type: id_f16,
            result_id: d1_mul,
            lhs: q1_f,
            rhs: sc_val,
        },
        CoopMatSpirvInst::OpFAdd {
            result_type: id_f16,
            result_id: d1_val,
            lhs: d1_mul,
            rhs: bi_val,
        },
        CoopMatSpirvInst::OpStore {
            pointer: ptr_sb_hi,
            object: d1_val,
        },
        // Synchronize Workgroup SRAM before CooperativeMatrixLoadKHR
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: a_idx,
            lhs: a_row_base,
            rhs: phi_k,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f16,
            result_id: ptr_a,
            base: id_var_a,
            indexes: vec![id_c0, a_idx],
        },
        CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
            result_type: id_coop_a,
            result_id: mat_a,
            pointer: ptr_a,
            memory_layout: id_c0,
            stride: val_k,
        },
        CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
            result_type: id_coop_b,
            result_id: mat_b,
            pointer: ptr_sb0,
            memory_layout: id_c0,
            stride: id_c8,
        },
        CoopMatSpirvInst::OpCooperativeMatrixMulAddKHR {
            result_type: id_coop_acc,
            result_id: acc_next,
            a: mat_a,
            b: mat_b,
            c: phi_acc,
        },
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_cont,
        },
    ]);

    // Continue & merge
    let ptr_c = g.id();
    insts.extend([
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_cont,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: id_c8,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_merge,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: ptr_c,
            base: id_var_c,
            indexes: vec![id_c0, c_off],
        },
        CoopMatSpirvInst::OpCooperativeMatrixStoreKHR {
            pointer: ptr_c,
            object: phi_acc,
            memory_layout: id_c0,
            stride: val_n,
        },
        CoopMatSpirvInst::OpReturn,
        CoopMatSpirvInst::OpFunctionEnd,
    ]);

    finalize_coopmat_spirv15("noble_coopmat_q4_f32_gemm", g.bound(), &insts)
}

/// `arch_id = 53`: Hardware `SPV_KHR_cooperative_matrix` (`8x8x8` FP16->FP32) Batched Q4 GEMM
/// (`16x16` output tile, `K_step = 32`, `2x2 = 4` hardware matrix accumulators per `(32, 1, 1)` AGX SIMD-group).
///
/// Wave 8b 100%-coalesced memory architecture:
/// - `X` loaded via `vec4<f32>` (128-bit) 8-lane coalesced cache-line reads (`4` loads/lane -> `16x32` `sA`).
/// - `W` loaded via 4-lane contiguous `u32` reads along `K` (`16 B` coalesced/row, `2` rows/lane -> `32x16` `sB`),
///   sharing one BF16 `(scale, bias)` per 4-lane group across the full `K_step = 32` (never crossing `gs = 64`).
/// - `4` unrolled `K = 8` steps (`16` hardware `OpCooperativeMatrixMulAddKHR` = `8,192` FMAs) per barrier pair
///   with only `4` FP32 `CoopMat` accumulators (zero register spill) and `3,072 B` total SRAM.
/// - Coalesced `16`-column half-warp epilogue stores into `Y`.
///
/// Exact drop-in buffer & push-constant ABI match for `arch_id = 48` (`noble_q4_gemm_batch16_uvec4_bf16`):
/// - Bindings (5): `0: X (vec4<f32>[], [B, K/4])`, `1: W (u32[], [N, K/8])`,
///   `2: S (u32[], [N, K/64] packed BF16)`, `3: B (u32[], [N, K/64] packed BF16)`,
///   `4: Y (f32[], [B, N])`.
/// - Push constants (16 B): `[N, K, (B << 1) | add_res, dst_off]`.
/// - Dispatch: `(1, N.div_ceil(16), B.div_ceil(16))`, `LocalSize = (32, 1, 1)`.
pub fn emit_spirv15_borealis_coopmat_q4_gemm_batch16_f32(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    // Wave 25 v10: 8-SIMDgroup (256 threads, LocalSize(32, 8, 1)) 64(N) x 32(B) x 64(K)
    // Borealis SPV_KHR_cooperative_matrix Q4 GEMM (`arch_id = 53`).
    // Empirically proven global Pareto optimum across 6 tile/occupancy designs on Apple M2 Ultra (G14D B1):
    // - 14.75 KiB SRAM (<= 16 KiB -> 2 WGs/core = 16 SGs/core, 2x Wave 20 v4's 21 KiB):
    //   * sA[32 x 68] f16 (4.25 KiB) — ONLY 2 coalesced vec4<f32> X loads/thread
    //   * sB[64 x 68] f16 (8.50 KiB) — SINGLE 32B-coalesced uvec2 W load/thread (16 ubfx dequants/thread)
    //   * sC[8 x 64]  f32 (2.00 KiB) — compact 4-pass epilogue ONCE at end of GEMM
    // - 2(B) x 2(N) = 4 FP32 CoopMat accs/SG (8 regs/lane -> zero spill), 1.00 MMA/load (2x arch 69 v7)!
    // - Accepts B-tile in wgid.x (L2/SLC-shared innermost!) OR wgid.z seamlessly.
    const ADDR_LOGICAL: u32 = 0;
    const MEM_VULKAN: u32 = 3;
    const EXEC_GLCOMPUTE: u32 = 5;
    const MODE_LOCAL_SIZE: u32 = 17;
    const SC_INPUT: u32 = 1;
    const SC_WORKGROUP: u32 = 4;
    const SC_PUSH_CONSTANT: u32 = 9;
    const SC_STORAGE_BUFFER: u32 = 12;
    const DEC_BLOCK: u32 = 2;
    const DEC_ARRAY_STRIDE: u32 = 6;
    const DEC_BUILTIN: u32 = 11;
    const DEC_BINDING: u32 = 33;
    const DEC_DESC_SET: u32 = 34;
    const DEC_OFFSET: u32 = 35;
    const BUILTIN_WORKGROUP_ID: u32 = 26;
    const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
    const BARRIER_SEMANTICS_WG_ACQREL: u32 = 0x108;

    let mut g = SpvIdAlloc::new();
    let id_void = g.id();
    let id_fn_type = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f16 = g.id();
    let id_f32 = g.id();
    let id_vec2_u32 = g.id();
    let id_vec3_u32 = g.id();
    let id_vec4_f32 = g.id();
    let id_vec4_f16 = g.id();
    let id_ptr_in_vec3 = g.id();
    let id_var_wgid = g.id();
    let id_var_lid = g.id();

    let id_c0 = g.id();
    let id_c1 = g.id();
    let id_c2 = g.id();
    let id_c3 = g.id();
    let id_c4 = g.id();
    let id_c5 = g.id();
    let id_c6 = g.id();
    let id_c7 = g.id();
    let id_c8 = g.id();
    let id_c12 = g.id();
    let id_c15 = g.id();
    let id_c16 = g.id();
    let id_c20 = g.id();
    let id_c24 = g.id();
    let id_c28 = g.id();
    let id_c32 = g.id();
    let id_c64 = g.id();
    let id_c68 = g.id();
    let id_c512 = g.id();
    let id_c544 = g.id();
    let id_c1088 = g.id();
    let id_c2176 = g.id();
    let id_c4352 = g.id();
    let id_c_hi_mask = g.id();
    let id_c_barsem = g.id();

    let id_coop_a = g.id();
    let id_coop_b = g.id();
    let id_coop_acc = g.id();
    let id_coop_zero = g.id();
    let id_v4f16_zero = g.id();

    let id_arr_u32 = g.id();
    let id_struct_u32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_arr_v2u32 = g.id();
    let id_struct_v2u32 = g.id();
    let id_ptr_sb_sv2u32 = g.id();
    let id_ptr_sb_v2u32 = g.id();
    let id_arr_f32 = g.id();
    let id_struct_f32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_v4f32 = g.id();
    let id_struct_v4f32 = g.id();
    let id_ptr_sb_sv4f32 = g.id();
    let id_ptr_sb_v4f32 = g.id();
    let id_struct_pc = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();

    // 14.75 KiB SRAM (<= 16 KiB -> 2 WGs/core = 16 SGs/core!):
    // sA[2176] f16 (32x68, 4.25 KiB), sB[4352] f16 (64x68, 8.50 KiB), sC[512] f32 (8x64, 2.00 KiB)
    let id_wg_sa = g.id();
    let id_ptr_wg_sa = g.id();
    let id_wg_sb = g.id();
    let id_ptr_wg_sb = g.id();
    let id_ptr_wg_f16 = g.id();
    let id_wg_sc = g.id();
    let id_ptr_wg_sc = g.id();
    let id_ptr_wg_f32 = g.id();

    let id_var_sa = g.id();
    let id_var_sb = g.id();
    let id_var_sc = g.id();
    let id_var_pc = g.id();
    let id_var_x = g.id();
    let id_var_w = g.id();
    let id_var_s = g.id();
    let id_var_b = g.id();
    let id_var_y = g.id();

    let mut insts = vec![
        CoopMatSpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_FLOAT16,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_STORAGE_BUFFER_16BIT_ACCESS,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_VULKAN_MEMORY_MODEL,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_COOPERATIVE_MATRIX_KHR,
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_16bit_storage".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_vulkan_memory_model".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_cooperative_matrix".to_string(),
        },
        CoopMatSpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        CoopMatSpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_coopmat_q4_gemm_batch16_f32".to_string(),
            interface_ids: vec![
                id_var_wgid,
                id_var_lid,
                id_var_sa,
                id_var_sb,
                id_var_sc,
                id_var_pc,
                id_var_x,
                id_var_w,
                id_var_s,
                id_var_b,
                id_var_y,
            ],
        },
        CoopMatSpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 8, 1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_v2u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_v2u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_v2u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_v4f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_v4f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_v4f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_pc,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ];
    for (bind, var) in [id_var_x, id_var_w, id_var_s, id_var_b, id_var_y]
        .into_iter()
        .enumerate()
    {
        insts.push(CoopMatSpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(CoopMatSpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        CoopMatSpirvInst::OpTypeVoid { result_id: id_void },
        CoopMatSpirvInst::OpTypeFunction {
            result_id: id_fn_type,
            return_type: id_void,
            param_types: vec![],
        },
        CoopMatSpirvInst::OpTypeBool { result_id: id_bool },
        CoopMatSpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f16,
            width: 16,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec2_u32,
            component_type: id_u32,
            count: 2,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec3_u32,
            component_type: id_u32,
            count: 3,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_f32,
            component_type: id_f32,
            count: 4,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_f16,
            component_type: id_f16,
            count: 4,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_in_vec3,
            storage_class: SC_INPUT,
            pointee_type: id_vec3_u32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_wgid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_lid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c0,
            value: 0,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1,
            value: 1,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2,
            value: 2,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c3,
            value: 3,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c4,
            value: 4,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c5,
            value: 5,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c6,
            value: 6,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c7,
            value: 7,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c8,
            value: 8,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c12,
            value: 12,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c15,
            value: 15,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c16,
            value: 16,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c20,
            value: 20,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c24,
            value: 24,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c28,
            value: 28,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c32,
            value: 32,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c64,
            value: 64,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c68,
            value: 68,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c512,
            value: 512,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c544,
            value: 544,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1088,
            value: 1088,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2176,
            value: 2176,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c4352,
            value: 4352,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_hi_mask,
            value: 0xFFFF_0000,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_barsem,
            value: BARRIER_SEMANTICS_WG_ACQREL,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_a,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c0,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_b,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c1,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_acc,
            component_type: id_f32,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c2,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_coop_acc,
            result_id: id_coop_zero,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_vec4_f16,
            result_id: id_v4f16_zero,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_u32,
            element_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_u32,
            member_types: vec![id_arr_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_su32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_u32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v2u32,
            element_type: id_vec2_u32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_v2u32,
            member_types: vec![id_arr_v2u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv2u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_v2u32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v2u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_vec2_u32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f32,
            element_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f32,
            member_types: vec![id_arr_f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v4f32,
            element_type: id_vec4_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_v4f32,
            member_types: vec![id_arr_v4f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_v4f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_vec4_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_pc,
            member_types: vec![id_u32, id_u32, id_u32, id_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee_type: id_struct_pc,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sa,
            element_type: id_f16,
            length_id: id_c2176,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sa,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sa,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sb,
            element_type: id_f16,
            length_id: id_c4352,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sb,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sb,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f16,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sc,
            element_type: id_f32,
            length_id: id_c512,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sc,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sc,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f32,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sa,
            result_id: id_var_sa,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sb,
            result_id: id_var_sb,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sc,
            result_id: id_var_sc,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: id_var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sv4f32,
            result_id: id_var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sv2u32,
            result_id: id_var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_s,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_b,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf32,
            result_id: id_var_y,
            storage_class: SC_STORAGE_BUFFER,
        },
    ]);

    let m_add_offs = [id_c0, id_c16];
    let mut sa_st_offs = [[0u32; 4]; 2];
    let sa_known = [
        (0, id_c0),
        (1, id_c1),
        (2, id_c2),
        (3, id_c3),
        (1088, id_c1088),
    ];
    for p in 0..2usize {
        for c in 0..4usize {
            let v = (p as u32) * 1088 + (c as u32);
            sa_st_offs[p][c] = emit_const_u32_cached(&mut g, &mut insts, id_u32, v, &sa_known);
        }
    }
    let mut sb_st_offs = [0u32; 16];
    let sb_known = [(0, id_c0), (68, id_c68)];
    for (idx, slot) in sb_st_offs.iter_mut().enumerate() {
        *slot = emit_const_u32_cached(&mut g, &mut insts, id_u32, (idx as u32) * 68, &sb_known);
    }
    let nib_shifts = [id_c0, id_c4, id_c8, id_c12, id_c16, id_c20, id_c24, id_c28];
    let mut sa_ld_add = [[0u32; 8]; 2];
    let mut sb_ld_add = [[0u32; 2]; 8];
    let ld_known = [(0, id_c0), (544, id_c544)];
    for ks in 0..8usize {
        sa_ld_add[0][ks] =
            emit_const_u32_cached(&mut g, &mut insts, id_u32, (ks as u32) * 8, &[(0, id_c0)]);
        sa_ld_add[1][ks] = emit_const_u32_cached(
            &mut g,
            &mut insts,
            id_u32,
            544 + (ks as u32) * 8,
            &[(544, id_c544)],
        );
        for j in 0..2usize {
            let v = (ks as u32) * 544 + (j as u32) * 8;
            sb_ld_add[ks][j] = emit_const_u32_cached(&mut g, &mut insts, id_u32, v, &ld_known);
        }
    }
    let ep_row_adds = [id_c0, id_c4];
    let ep_sc_adds = [id_c0, id_c32];

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();

    let phi_k = g.id();
    let k_next = g.id();
    let mut phi_acc = [[0u32; 2]; 2];
    let mut acc_next = [[0u32; 2]; 2];
    for i in 0..2usize {
        for j in 0..2usize {
            phi_acc[i][j] = g.id();
            acc_next[i][j] = g.id();
        }
    }

    insts.push(CoopMatSpirvInst::OpFunction {
        result_type: id_void,
        result_id: id_main,
        control: 0,
        fn_type: id_fn_type,
    });
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_entry,
    });

    let wgid = g.id();
    let lid_vec = g.id();
    let wgx = g.id();
    let wgy = g.id();
    let wgz = g.id();
    let b_tile = g.id();
    let lid_x = g.id();
    let sg = g.id();
    let sg_sh5 = g.id();
    let tid = g.id();
    let sg_m = g.id();
    let sg_n = g.id();
    let sa_sg_base = g.id();
    let sb_sg_base = g.id();
    let sc_sg_base = g.id();
    let p_n = g.id();
    let val_n = g.id();
    let p_k = g.id();
    let val_k = g.id();
    let p_fb = g.id();
    let fb_val = g.id();
    let val_b = g.id();
    let add_res = g.id();
    let is_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
    let col0 = g.id();
    let n_m1 = g.id();
    let t_base = g.id();
    let b_m1 = g.id();
    let k_div4 = g.id();
    let k_div16 = g.id();
    let k_div64 = g.id();
    let m_loc0 = g.id();
    let k_v4 = g.id();
    let sa_row_off = g.id();
    let kv4_sh2 = g.id();
    let sa_base0 = g.id();
    let n_loc = g.id();
    let u_loc = g.id();
    let u_mul_1088 = g.id();
    let sb_base0 = g.id();

    insts.extend([
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: wgid,
            pointer: id_var_wgid,
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: lid_vec,
            pointer: id_var_lid,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgx,
            composite: wgid,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgy,
            composite: wgid,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgz,
            composite: wgid,
            indexes: vec![2],
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: b_tile,
            lhs: wgx,
            rhs: wgz,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: lid_x,
            composite: lid_vec,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: sg,
            composite: lid_vec,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sg_sh5,
            base: sg,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: tid,
            lhs: sg_sh5,
            rhs: lid_x,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: sg_m,
            base: sg,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: sg_n,
            lhs: sg,
            rhs: id_c3,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sa_sg_base,
            lhs: sg_m,
            rhs: id_c1088,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sb_sg_base,
            base: sg_n,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sc_sg_base,
            base: sg,
            shift: id_c6,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: id_var_pc,
            indexes: vec![id_c0],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_n,
            pointer: p_n,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: id_var_pc,
            indexes: vec![id_c1],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_k,
            pointer: p_k,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_fb,
            base: id_var_pc,
            indexes: vec![id_c2],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: fb_val,
            pointer: p_fb,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: val_b,
            base: fb_val,
            shift: id_c1,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: add_res,
            lhs: fb_val,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpINotEqual {
            result_type: id_bool,
            result_id: is_res,
            lhs: add_res,
            rhs: id_c0,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_doff,
            base: id_var_pc,
            indexes: vec![id_c3],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: dst_off,
            pointer: p_doff,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: col0,
            base: wgy,
            shift: id_c6,
        },
        CoopMatSpirvInst::OpISub {
            result_type: id_u32,
            result_id: n_m1,
            lhs: val_n,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: t_base,
            base: b_tile,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpISub {
            result_type: id_u32,
            result_id: b_m1,
            lhs: val_b,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div4,
            base: val_k,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div16,
            base: val_k,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div64,
            base: val_k,
            shift: id_c6,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: m_loc0,
            base: tid,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: k_v4,
            lhs: tid,
            rhs: id_c15,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sa_row_off,
            lhs: m_loc0,
            rhs: id_c68,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: kv4_sh2,
            base: k_v4,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sa_base0,
            lhs: sa_row_off,
            rhs: kv4_sh2,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: n_loc,
            base: tid,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: u_loc,
            lhs: tid,
            rhs: id_c3,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: u_mul_1088,
            lhs: u_loc,
            rhs: id_c1088,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sb_base0,
            lhs: u_mul_1088,
            rhs: n_loc,
        },
    ]);

    let (x_row_v4, t_ok_p) = emit_x_row_v4_precompute(
        &mut g,
        &mut insts,
        &XRowV4PrecomputeCtx {
            id_u32,
            id_bool,
            m_loc0,
            m_add_offs,
            t_base,
            val_b,
            b_m1,
            k_div4,
            k_v4,
        },
    );

    let col_r = g.id();
    let col_ok = g.id();
    let col_safe = g.id();
    let w_mul = g.id();
    let w_row_base = g.id();
    let sb_row_base = g.id();
    insts.extend([
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_r,
            lhs: col0,
            rhs: n_loc,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_ok,
            lhs: col_r,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: col_safe,
            condition: col_ok,
            obj1: col_r,
            obj2: n_m1,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: w_mul,
            lhs: col_safe,
            rhs: k_div16,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: w_row_base,
            lhs: w_mul,
            rhs: u_loc,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sb_row_base,
            lhs: col_safe,
            rhs: k_div64,
        },
    ]);

    let p_sc_st0 = g.id();
    insts.extend([
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f32,
            result_id: p_sc_st0,
            base: id_var_sc,
            indexes: vec![sc_sg_base],
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
    ]);

    insts.push(CoopMatSpirvInst::OpLabel { result_id: lbl_hdr });
    insts.push(CoopMatSpirvInst::OpPhi {
        result_type: id_u32,
        result_id: phi_k,
        pairs: vec![(id_c0, lbl_entry), (k_next, lbl_cont)],
    });
    for i in 0..2usize {
        for j in 0..2usize {
            insts.push(CoopMatSpirvInst::OpPhi {
                result_type: id_coop_acc,
                result_id: phi_acc[i][j],
                pairs: vec![(id_coop_zero, lbl_entry), (acc_next[i][j], lbl_cont)],
            });
        }
    }
    let cmp_k = g.id();
    insts.extend([
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: val_k,
        },
        CoopMatSpirvInst::OpLoopMerge {
            merge_block: lbl_merge,
            continue_target: lbl_cont,
            loop_control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: cmp_k,
            true_label: lbl_body,
            false_label: lbl_merge,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_body,
        },
    ]);

    let kv4_off = g.id();
    let ku2_off = g.id();
    let kg = g.id();
    insts.extend([
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: kv4_off,
            base: phi_k,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: ku2_off,
            base: phi_k,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: kg,
            base: phi_k,
            shift: id_c6,
        },
    ]);

    emit_x_vec4_tile_to_sa(
        &mut g,
        &mut insts,
        &XVec4TileToSaCtx {
            id_u32,
            id_f16,
            id_c0,
            id_ptr_sb_v4f32,
            id_var_x,
            id_vec4_f32,
            id_vec4_f16,
            id_v4f16_zero,
            id_ptr_wg_f16,
            id_var_sa,
            x_row_v4,
            t_ok_p,
            kv4_off,
            sa_base0,
            sa_st_offs,
        },
    );

    let g_idx = g.id();
    let g_word = g.id();
    let g_bit = g.id();
    let g_odd = g.id();
    let ps = g.id();
    let s_u32 = g.id();
    let s_lo = g.id();
    let s_hi = g.id();
    let s_bits = g.id();
    let scale_f = g.id();
    let scale_h = g.id();
    let pb = g.id();
    let b_u32 = g.id();
    let b_lo = g.id();
    let b_hi = g.id();
    let b_bits = g.id();
    let bias_f = g.id();
    let bias_h = g.id();
    let w_idx = g.id();
    let pw = g.id();
    let w_vec = g.id();
    insts.extend([
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: g_idx,
            lhs: sb_row_base,
            rhs: kg,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: g_word,
            base: g_idx,
            shift: id_c1,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: g_bit,
            lhs: g_idx,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpINotEqual {
            result_type: id_bool,
            result_id: g_odd,
            lhs: g_bit,
            rhs: id_c0,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ps,
            base: id_var_s,
            indexes: vec![id_c0, g_word],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: s_u32,
            pointer: ps,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: s_lo,
            base: s_u32,
            shift: id_c16,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: s_hi,
            lhs: s_u32,
            rhs: id_c_hi_mask,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: s_bits,
            condition: g_odd,
            obj1: s_hi,
            obj2: s_lo,
        },
        CoopMatSpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: scale_f,
            val: s_bits,
        },
        CoopMatSpirvInst::OpFConvert {
            result_type: id_f16,
            result_id: scale_h,
            val: scale_f,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: pb,
            base: id_var_b,
            indexes: vec![id_c0, g_word],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: b_u32,
            pointer: pb,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: b_lo,
            base: b_u32,
            shift: id_c16,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: b_hi,
            lhs: b_u32,
            rhs: id_c_hi_mask,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: b_bits,
            condition: g_odd,
            obj1: b_hi,
            obj2: b_lo,
        },
        CoopMatSpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: bias_f,
            val: b_bits,
        },
        CoopMatSpirvInst::OpFConvert {
            result_type: id_f16,
            result_id: bias_h,
            val: bias_f,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: w_idx,
            lhs: w_row_base,
            rhs: ku2_off,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_v2u32,
            result_id: pw,
            base: id_var_w,
            indexes: vec![id_c0, w_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec2_u32,
            result_id: w_vec,
            pointer: pw,
        },
    ]);
    emit_q4_dequant_16_to_sb(
        &mut g,
        &mut insts,
        &Q4Dequant16ToSbCtx {
            id_u32,
            id_f16,
            id_c4,
            id_c15,
            id_ptr_wg_f16,
            id_var_sb,
            w_vec,
            nib_shifts,
            scale_h,
            bias_h,
            sb_base0,
            sb_st_offs,
        },
    );

    insts.push(CoopMatSpirvInst::OpControlBarrier {
        execution_scope: id_c2,
        memory_scope: id_c2,
        memory_semantics: id_c_barsem,
    });
    let mut cur_acc = phi_acc;
    for ks in 0..8usize {
        let mut ma = [0u32; 2];
        for i in 0..2usize {
            let idx_a = emit_u32_add_if(
                &mut g,
                &mut insts,
                id_u32,
                i != 0 || ks != 0,
                sa_sg_base,
                sa_ld_add[i][ks],
            );
            let pa = g.id();
            let m_id = g.id();
            insts.extend([
                CoopMatSpirvInst::OpAccessChain {
                    result_type: id_ptr_wg_f16,
                    result_id: pa,
                    base: id_var_sa,
                    indexes: vec![idx_a],
                },
                CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                    result_type: id_coop_a,
                    result_id: m_id,
                    pointer: pa,
                    memory_layout: id_c0,
                    stride: id_c68,
                },
            ]);
            ma[i] = m_id;
        }
        for j in 0..2usize {
            let idx_b = emit_u32_add_if(
                &mut g,
                &mut insts,
                id_u32,
                ks != 0 || j != 0,
                sb_sg_base,
                sb_ld_add[ks][j],
            );
            let pb = g.id();
            let mb = g.id();
            insts.extend([
                CoopMatSpirvInst::OpAccessChain {
                    result_type: id_ptr_wg_f16,
                    result_id: pb,
                    base: id_var_sb,
                    indexes: vec![idx_b],
                },
                CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                    result_type: id_coop_b,
                    result_id: mb,
                    pointer: pb,
                    memory_layout: id_c0,
                    stride: id_c68,
                },
            ]);
            for i in 0..2usize {
                let dst = if ks == 7 { acc_next[i][j] } else { g.id() };
                insts.push(CoopMatSpirvInst::OpCooperativeMatrixMulAddKHR {
                    result_type: id_coop_acc,
                    result_id: dst,
                    a: ma[i],
                    b: mb,
                    c: cur_acc[i][j],
                });
                cur_acc[i][j] = dst;
            }
        }
    }
    insts.extend([
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_cont,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_cont,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: id_c64,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_merge,
        },
    ]);

    let m_e0 = g.id();
    let n_sub = g.id();
    let sgm_sh4 = g.id();
    let tok_sg_base = g.id();
    let m_e0_sh3 = g.id();
    let sc_rd_tmp = g.id();
    let sc_rd_base = g.id();
    let col_sg_base = g.id();
    let col_nj0 = g.id();
    let col_nj1 = g.id();
    let col_ok0 = g.id();
    let col_ok1 = g.id();
    insts.extend([
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: m_e0,
            base: lid_x,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: n_sub,
            lhs: lid_x,
            rhs: id_c7,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sgm_sh4,
            base: sg_m,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: tok_sg_base,
            lhs: t_base,
            rhs: sgm_sh4,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: m_e0_sh3,
            base: m_e0,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sc_rd_tmp,
            lhs: sc_sg_base,
            rhs: m_e0_sh3,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sc_rd_base,
            lhs: sc_rd_tmp,
            rhs: n_sub,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_sg_base,
            lhs: col0,
            rhs: sb_sg_base,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_nj0,
            lhs: col_sg_base,
            rhs: n_sub,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_nj1,
            lhs: col_nj0,
            rhs: id_c8,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_ok0,
            lhs: col_nj0,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_ok1,
            lhs: col_nj1,
            rhs: val_n,
        },
    ]);
    let mut ptr_sc_rd = [0u32; 2];
    for step in 0..2usize {
        let idx = emit_u32_add_if(
            &mut g,
            &mut insts,
            id_u32,
            step != 0,
            sc_rd_base,
            ep_sc_adds[step],
        );
        let p = g.id();
        insts.push(CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f32,
            result_id: p,
            base: id_var_sc,
            indexes: vec![idx],
        });
        ptr_sc_rd[step] = p;
    }

    for mi in 0..2usize {
        let tok_mi_base = emit_u32_add_if(&mut g, &mut insts, id_u32, mi != 0, tok_sg_base, id_c8);
        let tok_e0 = g.id();
        insts.push(CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: tok_e0,
            lhs: tok_mi_base,
            rhs: m_e0,
        });
        for nj in 0..2usize {
            let col_cur = if nj == 0 { col_nj0 } else { col_nj1 };
            let col_cur_ok = if nj == 0 { col_ok0 } else { col_ok1 };
            insts.extend([
                CoopMatSpirvInst::OpCooperativeMatrixStoreKHR {
                    pointer: p_sc_st0,
                    object: phi_acc[mi][nj],
                    memory_layout: id_c0,
                    stride: id_c8,
                },
                CoopMatSpirvInst::OpControlBarrier {
                    execution_scope: id_c2,
                    memory_scope: id_c2,
                    memory_semantics: id_c_barsem,
                },
            ]);
            let lbl_c_then = g.id();
            let lbl_c_merge = g.id();
            insts.extend([
                CoopMatSpirvInst::OpSelectionMerge {
                    merge_block: lbl_c_merge,
                    control: 0,
                },
                CoopMatSpirvInst::OpBranchConditional {
                    condition: col_cur_ok,
                    true_label: lbl_c_then,
                    false_label: lbl_c_merge,
                },
                CoopMatSpirvInst::OpLabel {
                    result_id: lbl_c_then,
                },
            ]);
            for step in 0..2usize {
                let tok_s = emit_u32_add_if(
                    &mut g,
                    &mut insts,
                    id_u32,
                    step != 0,
                    tok_e0,
                    ep_row_adds[step],
                );
                let tok_ok = g.id();
                let lbl_t_then = g.id();
                let lbl_t_merge = g.id();
                let val_c = g.id();
                let tok_n = g.id();
                let y_base = g.id();
                let y_idx = g.id();
                let py = g.id();
                let lbl_res = g.id();
                let lbl_ow = g.id();
                let lbl_rmerge = g.id();
                let old_y = g.id();
                let sum_y = g.id();
                insts.extend([
                    CoopMatSpirvInst::OpULessThan {
                        result_type: id_bool,
                        result_id: tok_ok,
                        lhs: tok_s,
                        rhs: val_b,
                    },
                    CoopMatSpirvInst::OpSelectionMerge {
                        merge_block: lbl_t_merge,
                        control: 0,
                    },
                    CoopMatSpirvInst::OpBranchConditional {
                        condition: tok_ok,
                        true_label: lbl_t_then,
                        false_label: lbl_t_merge,
                    },
                    CoopMatSpirvInst::OpLabel {
                        result_id: lbl_t_then,
                    },
                    CoopMatSpirvInst::OpLoad {
                        result_type: id_f32,
                        result_id: val_c,
                        pointer: ptr_sc_rd[step],
                    },
                    CoopMatSpirvInst::OpIMul {
                        result_type: id_u32,
                        result_id: tok_n,
                        lhs: tok_s,
                        rhs: val_n,
                    },
                    CoopMatSpirvInst::OpIAdd {
                        result_type: id_u32,
                        result_id: y_base,
                        lhs: dst_off,
                        rhs: tok_n,
                    },
                    CoopMatSpirvInst::OpIAdd {
                        result_type: id_u32,
                        result_id: y_idx,
                        lhs: y_base,
                        rhs: col_cur,
                    },
                    CoopMatSpirvInst::OpAccessChain {
                        result_type: id_ptr_sb_f32,
                        result_id: py,
                        base: id_var_y,
                        indexes: vec![id_c0, y_idx],
                    },
                    CoopMatSpirvInst::OpSelectionMerge {
                        merge_block: lbl_rmerge,
                        control: 0,
                    },
                    CoopMatSpirvInst::OpBranchConditional {
                        condition: is_res,
                        true_label: lbl_res,
                        false_label: lbl_ow,
                    },
                    CoopMatSpirvInst::OpLabel { result_id: lbl_res },
                    CoopMatSpirvInst::OpLoad {
                        result_type: id_f32,
                        result_id: old_y,
                        pointer: py,
                    },
                    CoopMatSpirvInst::OpFAdd {
                        result_type: id_f32,
                        result_id: sum_y,
                        lhs: old_y,
                        rhs: val_c,
                    },
                    CoopMatSpirvInst::OpStore {
                        pointer: py,
                        object: sum_y,
                    },
                    CoopMatSpirvInst::OpBranch {
                        target_label: lbl_rmerge,
                    },
                    CoopMatSpirvInst::OpLabel { result_id: lbl_ow },
                    CoopMatSpirvInst::OpStore {
                        pointer: py,
                        object: val_c,
                    },
                    CoopMatSpirvInst::OpBranch {
                        target_label: lbl_rmerge,
                    },
                    CoopMatSpirvInst::OpLabel {
                        result_id: lbl_rmerge,
                    },
                    CoopMatSpirvInst::OpBranch {
                        target_label: lbl_t_merge,
                    },
                    CoopMatSpirvInst::OpLabel {
                        result_id: lbl_t_merge,
                    },
                ]);
            }
            insts.extend([
                CoopMatSpirvInst::OpBranch {
                    target_label: lbl_c_merge,
                },
                CoopMatSpirvInst::OpLabel {
                    result_id: lbl_c_merge,
                },
            ]);
            if !(mi == 1 && nj == 1) {
                insts.push(CoopMatSpirvInst::OpControlBarrier {
                    execution_scope: id_c2,
                    memory_scope: id_c2,
                    memory_semantics: id_c_barsem,
                });
            }
        }
    }

    insts.extend([CoopMatSpirvInst::OpReturn, CoopMatSpirvInst::OpFunctionEnd]);

    finalize_coopmat_spirv15("noble_coopmat_q4_gemm_batch16_f32", g.bound(), &insts)
}

/// Wave 24 v7: 8-SIMDgroup (`LocalSize(32, 8, 1)`, 256 threads) `32(N) x 16(B) x 128(K)`
/// Borealis `SPV_KHR_cooperative_matrix` Q4 GEMM (`arch_id = 69`) for Apple M2 Ultra `B >= 8`!
///
/// - **2x AGX Core Occupancy (`16` SGs/core)**: `15.125 KiB` SRAM (`<= 16 KiB` -> 2 WGs/core x 8 SGs/WG)
///   with ONLY `1` FP32 CoopMat accumulator per SIMDgroup (`2` regs/lane -> zero register spill!).
/// - **2x Faster Dequant & X-Load per K-step**: `8` consecutive threads/row x `uvec2` (`64B` full
///   coalesced cacheline -> ONLY `16` Q4 dequants/thread) + ONLY `2` `512B`-coalesced `vec4<f32>` X loads/thread.
/// - **Zero bank-conflict SRAM (`15.125 KiB`)**: `sA[16x132]` f16 (`4.125 KiB`), `sB[128x36]` f16 (`9.0 KiB`),
///   `sC[16x32]` f32 (`2.0 KiB`), `100%` native `RowMajor f16` Honeykrisp fast path.
/// - **Grid**: `(1, ceil(N / 32), ceil(B / 16))`.
/// - **PushConstants**: `[N, K, (B << 1) | add_res, dst_off]`.
pub fn emit_spirv15_borealis_coopmat_q4_gemm_b16_64x16_f32(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    const ADDR_LOGICAL: u32 = 0;
    const MEM_VULKAN: u32 = 3;
    const EXEC_GLCOMPUTE: u32 = 5;
    const MODE_LOCAL_SIZE: u32 = 17;
    const SC_INPUT: u32 = 1;
    const SC_WORKGROUP: u32 = 4;
    const SC_PUSH_CONSTANT: u32 = 9;
    const SC_STORAGE_BUFFER: u32 = 12;
    const DEC_BLOCK: u32 = 2;
    const DEC_ARRAY_STRIDE: u32 = 6;
    const DEC_BUILTIN: u32 = 11;
    const DEC_BINDING: u32 = 33;
    const DEC_DESC_SET: u32 = 34;
    const DEC_OFFSET: u32 = 35;
    const BUILTIN_WORKGROUP_ID: u32 = 26;
    const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
    const BARRIER_SEMANTICS_WG_ACQREL: u32 = 0x108;

    let mut g = SpvIdAlloc::new();
    let id_void = g.id();
    let id_fn_type = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f16 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_vec4_u32 = g.id();
    let id_vec4_f32 = g.id();
    let id_vec4_f16 = g.id();
    let id_ptr_in_vec3 = g.id();
    let id_var_wgid = g.id();
    let id_var_lid = g.id();

    let id_c0 = g.id();
    let id_c1 = g.id();
    let id_c2 = g.id();
    let id_c3 = g.id();
    let id_c4 = g.id();
    let id_c5 = g.id();
    let id_c6 = g.id();
    let id_c8 = g.id();
    let id_c12 = g.id();
    let id_c15 = g.id();
    let id_c16 = g.id();
    let id_c20 = g.id();
    let id_c24 = g.id();
    let id_c28 = g.id();
    let id_c31 = g.id();
    let id_c32 = g.id();
    let id_c36 = g.id();
    let id_c128 = g.id();
    let id_c132 = g.id();
    let id_c512 = g.id();
    let id_c1056 = g.id();
    let id_c1152 = g.id();
    let id_c2112 = g.id();
    let id_c4608 = g.id();
    let id_c_hi_mask = g.id();
    let id_c_barsem = g.id();

    let id_coop_a = g.id();
    let id_coop_b = g.id();
    let id_coop_acc = g.id();
    let id_coop_zero = g.id();
    let id_v4f16_zero = g.id();

    let id_arr_u32 = g.id();
    let id_struct_u32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_arr_v4u32 = g.id();
    let id_struct_v4u32 = g.id();
    let id_ptr_sb_sv4u32 = g.id();
    let id_ptr_sb_v4u32 = g.id();
    let id_arr_f32 = g.id();
    let id_struct_f32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_v4f32 = g.id();
    let id_struct_v4f32 = g.id();
    let id_ptr_sb_sv4f32 = g.id();
    let id_ptr_sb_v4f32 = g.id();
    let id_struct_pc = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();

    // 15 KiB SRAM: sA[2048] f16 (4 KiB), sB[4608] f16 (9 KiB, stride=36), sC[512] f32 (2 KiB)
    let id_wg_sa = g.id();
    let id_ptr_wg_sa = g.id();
    let id_wg_sb = g.id();
    let id_ptr_wg_sb = g.id();
    let id_ptr_wg_f16 = g.id();
    let id_wg_sc = g.id();
    let id_ptr_wg_sc = g.id();
    let id_ptr_wg_f32 = g.id();

    let id_var_sa = g.id();
    let id_var_sb = g.id();
    let id_var_sc = g.id();
    let id_var_pc = g.id();
    let id_var_x = g.id();
    let id_var_w = g.id();
    let id_var_s = g.id();
    let id_var_b = g.id();
    let id_var_y = g.id();

    let mut insts = vec![
        CoopMatSpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_FLOAT16,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_STORAGE_BUFFER_16BIT_ACCESS,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_VULKAN_MEMORY_MODEL,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_COOPERATIVE_MATRIX_KHR,
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_16bit_storage".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_vulkan_memory_model".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_cooperative_matrix".to_string(),
        },
        CoopMatSpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        CoopMatSpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_coopmat_q4_gemm_b16_64x16_f32".to_string(),
            interface_ids: vec![
                id_var_wgid,
                id_var_lid,
                id_var_sa,
                id_var_sb,
                id_var_sc,
                id_var_pc,
                id_var_x,
                id_var_w,
                id_var_s,
                id_var_b,
                id_var_y,
            ],
        },
        CoopMatSpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 8, 1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_v4u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_v4u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_v4u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_v4f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_v4f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_v4f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_pc,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ];
    for (bind, var) in [id_var_x, id_var_w, id_var_s, id_var_b, id_var_y]
        .into_iter()
        .enumerate()
    {
        insts.push(CoopMatSpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(CoopMatSpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        CoopMatSpirvInst::OpTypeVoid { result_id: id_void },
        CoopMatSpirvInst::OpTypeFunction {
            result_id: id_fn_type,
            return_type: id_void,
            param_types: vec![],
        },
        CoopMatSpirvInst::OpTypeBool { result_id: id_bool },
        CoopMatSpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f16,
            width: 16,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec3_u32,
            component_type: id_u32,
            count: 3,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_u32,
            component_type: id_u32,
            count: 2,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_f32,
            component_type: id_f32,
            count: 4,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_f16,
            component_type: id_f16,
            count: 4,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_in_vec3,
            storage_class: SC_INPUT,
            pointee_type: id_vec3_u32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_wgid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_lid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c0,
            value: 0,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1,
            value: 1,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2,
            value: 2,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c3,
            value: 3,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c4,
            value: 4,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c5,
            value: 5,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c6,
            value: 6,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c8,
            value: 8,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c12,
            value: 12,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c15,
            value: 15,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c16,
            value: 16,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c20,
            value: 20,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c24,
            value: 24,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c28,
            value: 28,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c31,
            value: 31,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c32,
            value: 32,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c36,
            value: 36,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c128,
            value: 128,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c132,
            value: 132,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c512,
            value: 512,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1056,
            value: 1056,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1152,
            value: 1152,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2112,
            value: 2112,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c4608,
            value: 4608,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_hi_mask,
            value: 0xFFFF_0000,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_barsem,
            value: BARRIER_SEMANTICS_WG_ACQREL,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_a,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c0,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_b,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c1,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_acc,
            component_type: id_f32,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c2,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_coop_acc,
            result_id: id_coop_zero,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_vec4_f16,
            result_id: id_v4f16_zero,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_u32,
            element_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_u32,
            member_types: vec![id_arr_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_su32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_u32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v4u32,
            element_type: id_vec4_u32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_v4u32,
            member_types: vec![id_arr_v4u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv4u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_v4u32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v4u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_vec4_u32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f32,
            element_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f32,
            member_types: vec![id_arr_f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v4f32,
            element_type: id_vec4_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_v4f32,
            member_types: vec![id_arr_v4f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_v4f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_vec4_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_pc,
            member_types: vec![id_u32, id_u32, id_u32, id_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee_type: id_struct_pc,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sa,
            element_type: id_f16,
            length_id: id_c2112,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sa,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sa,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sb,
            element_type: id_f16,
            length_id: id_c4608,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sb,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sb,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f16,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sc,
            element_type: id_f32,
            length_id: id_c512,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sc,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sc,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f32,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sa,
            result_id: id_var_sa,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sb,
            result_id: id_var_sb,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sc,
            result_id: id_var_sc,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: id_var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sv4f32,
            result_id: id_var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sv4u32,
            result_id: id_var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_s,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_b,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf32,
            result_id: id_var_y,
            storage_class: SC_STORAGE_BUFFER,
        },
    ]);

    let id_c7 = emit_const_u32(&mut g, &mut insts, id_u32, 7);
    let id_c576 = emit_const_u32(&mut g, &mut insts, id_u32, 576);
    // Wave 24 v7: 8-SIMDgroup (256 threads) 32(N)x16(B)x128(K), 1 FP32 CoopMat acc/SG (2 regs/lane -> 16 SGs/core!),
    // ONLY 2 X-loads/thread + ONLY 16 Q4 dequants/thread (64B-coalesced uvec2 W loads)!
    let sa_st_offs = [
        [id_c0, id_c1, id_c2, id_c3],
        [
            id_c1056,
            emit_const_u32(&mut g, &mut insts, id_u32, 1057),
            emit_const_u32(&mut g, &mut insts, id_u32, 1058),
            emit_const_u32(&mut g, &mut insts, id_u32, 1059),
        ],
    ];
    let m_add_offs = [id_c0, id_c8];
    // 16 consecutive K elements stored into sB[128][36] at zero-conflict stride 36
    let mut sb_st_offs = [0u32; 16];
    let sb_known = [(0, id_c0), (36, id_c36)];
    for (idx, slot) in sb_st_offs.iter_mut().enumerate() {
        *slot = emit_const_u32_cached(&mut g, &mut insts, id_u32, (idx as u32) * 36, &sb_known);
    }
    let nib_shifts = [id_c0, id_c4, id_c8, id_c12, id_c16, id_c20, id_c24, id_c28];
    // 16 K=8 steps for sA (offset ks * 8) and sB (offset ks * 8 * 36 = ks * 288)
    let mut sa_ld_add = [0u32; 16];
    let mut sb_ld_add = [0u32; 16];
    for ks in 0..16usize {
        sa_ld_add[ks] =
            emit_const_u32_cached(&mut g, &mut insts, id_u32, (ks as u32) * 8, &[(0, id_c0)]);
        sb_ld_add[ks] =
            emit_const_u32_cached(&mut g, &mut insts, id_u32, (ks as u32) * 288, &[(0, id_c0)]);
    }

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_col_ok = g.id();
    let lbl_ehdr = g.id();
    let lbl_ebody = g.id();
    let lbl_res = g.id();
    let lbl_ow = g.id();
    let lbl_rmerge = g.id();
    let lbl_econt = g.id();
    let lbl_emerge = g.id();
    let lbl_done = g.id();

    let phi_k = g.id();
    let k_next = g.id();
    // ONLY 1 FP32 CoopMat accumulator per SIMDgroup (1(B) x 1(N) = 8x8 -> 2 regs/lane, 16 SGs/core!)
    let phi_acc = g.id();
    let acc_next = g.id();

    insts.push(CoopMatSpirvInst::OpFunction {
        result_type: id_void,
        result_id: id_main,
        control: 0,
        fn_type: id_fn_type,
    });
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_entry,
    });

    let wgid = g.id();
    let lid_vec = g.id();
    let wgy = g.id();
    let wgz = g.id();
    let lid_x = g.id();
    let sg = g.id();
    let sg_sh5 = g.id();
    let tid = g.id();
    let sg_m = g.id();
    let sg_n = g.id();
    let sa_sg_base = g.id();
    let sb_sg_base = g.id();
    let sc_m_off = g.id();
    let sc_sg_base = g.id();
    let p_n = g.id();
    let val_n = g.id();
    let p_k = g.id();
    let val_k = g.id();
    let p_fb = g.id();
    let fb_val = g.id();
    let val_b = g.id();
    let add_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
    let col0 = g.id();
    let n_m1 = g.id();
    let t_base = g.id();
    let b_m1 = g.id();
    let k_div4 = g.id();
    let k_div16 = g.id();
    let k_div64 = g.id();
    let m_loc0 = g.id();
    let k_v4 = g.id();
    let sa_row_off = g.id();
    let kv4_sh2 = g.id();
    let sa_base0 = g.id();
    let n_loc = g.id();
    let u_loc = g.id();
    let u_half = g.id();
    let u_mul_576 = g.id();
    let sb_base0 = g.id();
    let t_end_cand = g.id();
    let t_end_lt = g.id();
    let t_end = g.id();

    insts.extend([
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: wgid,
            pointer: id_var_wgid,
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: lid_vec,
            pointer: id_var_lid,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgy,
            composite: wgid,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgz,
            composite: wgid,
            indexes: vec![2],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: lid_x,
            composite: lid_vec,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: sg,
            composite: lid_vec,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sg_sh5,
            base: sg,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: tid,
            lhs: sg_sh5,
            rhs: lid_x,
        },
        // 2(B) x 4(N) SIMDgroups: sg_m = sg >> 2 (rows 0/8), sg_n = sg & 3 (cols 0/8/16/24)
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: sg_m,
            base: sg,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: sg_n,
            lhs: sg,
            rhs: id_c3,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sa_sg_base,
            lhs: sg_m,
            rhs: id_c1056,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sb_sg_base,
            base: sg_n,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sc_m_off,
            base: sg_m,
            shift: id_c8,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sc_sg_base,
            lhs: sc_m_off,
            rhs: sb_sg_base,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: id_var_pc,
            indexes: vec![id_c0],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_n,
            pointer: p_n,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: id_var_pc,
            indexes: vec![id_c1],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_k,
            pointer: p_k,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_fb,
            base: id_var_pc,
            indexes: vec![id_c2],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: fb_val,
            pointer: p_fb,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: val_b,
            base: fb_val,
            shift: id_c1,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: add_res,
            lhs: fb_val,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_doff,
            base: id_var_pc,
            indexes: vec![id_c3],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: dst_off,
            pointer: p_doff,
        },
        // col0 = wgy * 32, t_base = wgz * 16
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: col0,
            base: wgy,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpISub {
            result_type: id_u32,
            result_id: n_m1,
            lhs: val_n,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: t_base,
            base: wgz,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpISub {
            result_type: id_u32,
            result_id: b_m1,
            lhs: val_b,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div4,
            base: val_k,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div16,
            base: val_k,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div64,
            base: val_k,
            shift: id_c6,
        },
        // sA[16x132]: 256 threads = 8 rows/pass (m_loc0 = tid >> 5 in 0..7, k_v4 = tid & 31) -> ONLY 2 passes!
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: m_loc0,
            base: tid,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: k_v4,
            lhs: tid,
            rhs: id_c31,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sa_row_off,
            lhs: m_loc0,
            rhs: id_c132,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: kv4_sh2,
            base: k_v4,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sa_base0,
            lhs: sa_row_off,
            rhs: kv4_sh2,
        },
        // sB[128x36]: 8 consecutive threads/row x 1 uvec2 (8B) = 64B full cacheline, ONLY 16 dequants/thread!
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: n_loc,
            base: tid,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: u_loc,
            lhs: tid,
            rhs: id_c7,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: u_half,
            base: u_loc,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: u_mul_576,
            lhs: u_loc,
            rhs: id_c576,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sb_base0,
            lhs: u_mul_576,
            rhs: n_loc,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: t_end_cand,
            lhs: t_base,
            rhs: id_c16,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: t_end_lt,
            lhs: t_end_cand,
            rhs: val_b,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: t_end,
            condition: t_end_lt,
            obj1: t_end_cand,
            obj2: val_b,
        },
    ]);

    // Precompute ONLY 2 coalesced vec4<f32> X-load addresses covering all 16 tokens x 128 K
    let (x_row_v4, t_ok_p) = emit_x_row_v4_precompute(
        &mut g,
        &mut insts,
        &XRowV4PrecomputeCtx {
            id_u32,
            id_bool,
            m_loc0,
            m_add_offs,
            t_base,
            val_b,
            b_m1,
            k_div4,
            k_v4,
        },
    );

    // Precompute SINGLE coalesced uvec2 weight load base per thread
    let col_r = g.id();
    let col_ok = g.id();
    let col_safe = g.id();
    let w_mul = g.id();
    let w_row_base = g.id();
    let sb_mul = g.id();
    let sb_row_base = g.id();
    insts.extend([
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_r,
            lhs: col0,
            rhs: n_loc,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_ok,
            lhs: col_r,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: col_safe,
            condition: col_ok,
            obj1: col_r,
            obj2: n_m1,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: w_mul,
            lhs: col_safe,
            rhs: k_div16,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: w_row_base,
            lhs: w_mul,
            rhs: u_loc,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sb_mul,
            lhs: col_safe,
            rhs: k_div64,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sb_row_base,
            lhs: sb_mul,
            rhs: u_half,
        },
    ]);

    insts.push(CoopMatSpirvInst::OpBranch {
        target_label: lbl_hdr,
    });

    // K-loop (step 128 -> 4x fewer barriers!) with ONLY 1 FP32 CoopMat accumulator per SIMDgroup!
    insts.push(CoopMatSpirvInst::OpLabel { result_id: lbl_hdr });
    insts.push(CoopMatSpirvInst::OpPhi {
        result_type: id_u32,
        result_id: phi_k,
        pairs: vec![(id_c0, lbl_entry), (k_next, lbl_cont)],
    });
    insts.push(CoopMatSpirvInst::OpPhi {
        result_type: id_coop_acc,
        result_id: phi_acc,
        pairs: vec![(id_coop_zero, lbl_entry), (acc_next, lbl_cont)],
    });
    let cmp_k = g.id();
    insts.extend([
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: val_k,
        },
        CoopMatSpirvInst::OpLoopMerge {
            merge_block: lbl_merge,
            continue_target: lbl_cont,
            loop_control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: cmp_k,
            true_label: lbl_body,
            false_label: lbl_merge,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_body,
        },
    ]);

    let kv4_off = g.id();
    let ku_off = g.id();
    let kg = g.id();
    insts.extend([
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: kv4_off,
            base: phi_k,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: ku_off,
            base: phi_k,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: kg,
            base: phi_k,
            shift: id_c6,
        },
    ]);

    // 1. Load 16x128 X tile via ONLY 2 512B-coalesced vec4<f32> reads/thread -> sA[2112] f16
    emit_x_vec4_tile_to_sa(
        &mut g,
        &mut insts,
        &XVec4TileToSaCtx {
            id_u32,
            id_f16,
            id_c0,
            id_ptr_sb_v4f32,
            id_var_x,
            id_vec4_f32,
            id_vec4_f16,
            id_v4f16_zero,
            id_ptr_wg_f16,
            id_var_sa,
            x_row_v4,
            t_ok_p,
            kv4_off,
            sa_base0,
            sa_st_offs,
        },
    );

    // 2. Load 32x128 Q4 W tile via SINGLE 64B-coalesced uvec2 load/thread (ONLY 16 dequants/thread!) -> sB[128x36] f16
    let g_idx = g.id();
    let g_word = g.id();
    let g_bit = g.id();
    let g_odd = g.id();
    let ps = g.id();
    let s_u32 = g.id();
    let s_lo = g.id();
    let s_hi = g.id();
    let s_bits = g.id();
    let scale_f = g.id();
    let pb = g.id();
    let b_u32 = g.id();
    let b_lo = g.id();
    let b_hi = g.id();
    let b_bits = g.id();
    let bias_f = g.id();
    let w_idx = g.id();
    let pw = g.id();
    let w_vec = g.id();
    insts.extend([
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: g_idx,
            lhs: sb_row_base,
            rhs: kg,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: g_word,
            base: g_idx,
            shift: id_c1,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: g_bit,
            lhs: g_idx,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpINotEqual {
            result_type: id_bool,
            result_id: g_odd,
            lhs: g_bit,
            rhs: id_c0,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: ps,
            base: id_var_s,
            indexes: vec![id_c0, g_word],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: s_u32,
            pointer: ps,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: s_lo,
            base: s_u32,
            shift: id_c16,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: s_hi,
            lhs: s_u32,
            rhs: id_c_hi_mask,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: s_bits,
            condition: g_odd,
            obj1: s_hi,
            obj2: s_lo,
        },
        CoopMatSpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: scale_f,
            val: s_bits,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: pb,
            base: id_var_b,
            indexes: vec![id_c0, g_word],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: b_u32,
            pointer: pb,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: b_lo,
            base: b_u32,
            shift: id_c16,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: b_hi,
            lhs: b_u32,
            rhs: id_c_hi_mask,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: b_bits,
            condition: g_odd,
            obj1: b_hi,
            obj2: b_lo,
        },
        CoopMatSpirvInst::OpBitcast {
            result_type: id_f32,
            result_id: bias_f,
            val: b_bits,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: w_idx,
            lhs: w_row_base,
            rhs: ku_off,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_v4u32,
            result_id: pw,
            base: id_var_w,
            indexes: vec![id_c0, w_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec4_u32,
            result_id: w_vec,
            pointer: pw,
        },
    ]);
    let scale_h = g.id();
    let bias_h = g.id();
    insts.extend([
        CoopMatSpirvInst::OpFConvert {
            result_type: id_f16,
            result_id: scale_h,
            val: scale_f,
        },
        CoopMatSpirvInst::OpFConvert {
            result_type: id_f16,
            result_id: bias_h,
            val: bias_f,
        },
    ]);
    emit_q4_dequant_16_to_sb(
        &mut g,
        &mut insts,
        &Q4Dequant16ToSbCtx {
            id_u32,
            id_f16,
            id_c4,
            id_c15,
            id_ptr_wg_f16,
            id_var_sb,
            w_vec,
            nib_shifts,
            scale_h,
            bias_h,
            sb_base0,
            sb_st_offs,
        },
    );

    // 3. Barrier -> 16 unrolled K=8 steps (16 CoopMat MulAdds/SIMDgroup = 128 MMAs/WG across 8 SGs!) -> Barrier
    insts.push(CoopMatSpirvInst::OpControlBarrier {
        execution_scope: id_c2,
        memory_scope: id_c2,
        memory_semantics: id_c_barsem,
    });
    let mut cur_acc = phi_acc;
    for ks in 0..16usize {
        let idx_a = emit_u32_add_if(
            &mut g,
            &mut insts,
            id_u32,
            ks != 0,
            sa_sg_base,
            sa_ld_add[ks],
        );
        let idx_b = emit_u32_add_if(
            &mut g,
            &mut insts,
            id_u32,
            ks != 0,
            sb_sg_base,
            sb_ld_add[ks],
        );
        let pa = g.id();
        let ma = g.id();
        let pb = g.id();
        let mb = g.id();
        let dst = if ks == 15 { acc_next } else { g.id() };
        insts.extend([
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f16,
                result_id: pa,
                base: id_var_sa,
                indexes: vec![idx_a],
            },
            CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                result_type: id_coop_a,
                result_id: ma,
                pointer: pa,
                memory_layout: id_c0,
                stride: id_c132,
            },
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f16,
                result_id: pb,
                base: id_var_sb,
                indexes: vec![idx_b],
            },
            CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                result_type: id_coop_b,
                result_id: mb,
                pointer: pb,
                memory_layout: id_c0,
                stride: id_c36,
            },
            CoopMatSpirvInst::OpCooperativeMatrixMulAddKHR {
                result_type: id_coop_acc,
                result_id: dst,
                a: ma,
                b: mb,
                c: cur_acc,
            },
        ]);
        cur_acc = dst;
    }
    insts.extend([
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_cont,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_cont,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: id_c128,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_merge,
        },
    ]);

    // 4. Epilogue: 8 SIMDgroups store 1x1 FP32 CoopMat tile to sC[16x32] (stride=32) -> barrier -> ONLY 2 coalesced rows/thread!
    let psc = g.id();
    insts.extend([
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f32,
            result_id: psc,
            base: id_var_sc,
            indexes: vec![sc_sg_base],
        },
        CoopMatSpirvInst::OpCooperativeMatrixStoreKHR {
            pointer: psc,
            object: phi_acc,
            memory_layout: id_c0,
            stride: id_c32,
        },
    ]);
    let m_e0 = g.id();
    let n_e = g.id();
    let col_e = g.id();
    let col_e_ok = g.id();
    insts.extend([
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: m_e0,
            base: tid,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: n_e,
            lhs: tid,
            rhs: id_c31,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_e,
            lhs: col0,
            rhs: n_e,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_e_ok,
            lhs: col_e,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpSelectionMerge {
            merge_block: lbl_done,
            control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: col_e_ok,
            true_label: lbl_col_ok,
            false_label: lbl_done,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_col_ok,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_ehdr,
        },
    ]);

    let phi_m = g.id();
    let m_next = g.id();
    let tok_e = g.id();
    let cmp_e = g.id();
    let m_sh5 = g.id();
    let sc_idx = g.id();
    let p_sc = g.id();
    let val_c = g.id();
    let tok_n = g.id();
    let y_base = g.id();
    let y_idx = g.id();
    let py = g.id();
    let is_res = g.id();
    let old_y = g.id();
    let sum_y = g.id();
    insts.extend([
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_ehdr,
        },
        CoopMatSpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_m,
            pairs: vec![(m_e0, lbl_col_ok), (m_next, lbl_econt)],
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: tok_e,
            lhs: t_base,
            rhs: phi_m,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: cmp_e,
            lhs: tok_e,
            rhs: t_end,
        },
        CoopMatSpirvInst::OpLoopMerge {
            merge_block: lbl_emerge,
            continue_target: lbl_econt,
            loop_control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: cmp_e,
            true_label: lbl_ebody,
            false_label: lbl_emerge,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_ebody,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: m_sh5,
            base: phi_m,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sc_idx,
            lhs: m_sh5,
            rhs: n_e,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f32,
            result_id: p_sc,
            base: id_var_sc,
            indexes: vec![sc_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_f32,
            result_id: val_c,
            pointer: p_sc,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: tok_n,
            lhs: tok_e,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: y_base,
            lhs: dst_off,
            rhs: tok_n,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: y_idx,
            lhs: y_base,
            rhs: col_e,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: py,
            base: id_var_y,
            indexes: vec![id_c0, y_idx],
        },
        CoopMatSpirvInst::OpINotEqual {
            result_type: id_bool,
            result_id: is_res,
            lhs: add_res,
            rhs: id_c0,
        },
        CoopMatSpirvInst::OpSelectionMerge {
            merge_block: lbl_rmerge,
            control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: is_res,
            true_label: lbl_res,
            false_label: lbl_ow,
        },
        CoopMatSpirvInst::OpLabel { result_id: lbl_res },
        CoopMatSpirvInst::OpLoad {
            result_type: id_f32,
            result_id: old_y,
            pointer: py,
        },
        CoopMatSpirvInst::OpFAdd {
            result_type: id_f32,
            result_id: sum_y,
            lhs: old_y,
            rhs: val_c,
        },
        CoopMatSpirvInst::OpStore {
            pointer: py,
            object: sum_y,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_rmerge,
        },
        CoopMatSpirvInst::OpLabel { result_id: lbl_ow },
        CoopMatSpirvInst::OpStore {
            pointer: py,
            object: val_c,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_rmerge,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_rmerge,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_econt,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_econt,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: m_next,
            lhs: phi_m,
            rhs: id_c8,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_ehdr,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_emerge,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_done,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_done,
        },
        CoopMatSpirvInst::OpReturn,
        CoopMatSpirvInst::OpFunctionEnd,
    ]);

    finalize_coopmat_spirv15("noble_coopmat_q4_gemm_b16_64x16_f32", g.bound(), &insts)
}

/// Wave 25: 8-SIMDgroup (`LocalSize(32, 8, 1)`, 256 threads) `32(N) x 16(B) x 64(K)`
/// Borealis `SPV_KHR_cooperative_matrix` BF16 GEMM (`arch_id = 86`) for Apple M2 Ultra `B >= 8`!
///
/// - **3x AGX Core Occupancy (`24` SGs/core)**: ONLY `8.625 KiB` SRAM (`sA[16x68]` 2.125 KiB +
///   `sB[64x36]` 4.5 KiB + `sC[16x32]` 2.0 KiB) with `1` FP32 CoopMat acc/SG (`2` regs/lane!).
/// - **Zero Q4 Dequant Overhead**: `1` `vec4<f32>` X load/thread + `2` 64B-coalesced `uvec2` BF16
///   W loads/thread (`8` BF16 weights/thread -> ~5-7x faster RWKV-7 BF16 LoRA at B=16/32/64!).
/// - **Exact `arch 86` ABI**:
///   - `binding 0`: `x` (`vec4<f32>[]`, `[B, K]`)
///   - `binding 1`: `w` (`uvec2[]`, packed BF16 `[N, K]`)
///   - `binding 2`: `y` (`f32[]`, `[B, out_stride]`)
///   - PushConstants: `[N, K, out_stride, act_mode | (batch_n << 8)]` (`act_mode`: 0=linear, 1=tanh, 2=sigmoid)
///   - Grid: `(1, ceil(N / 32), ceil(B / 16))` (also accepts `b_tile` in `wgid.x`).
pub fn emit_spirv15_borealis_coopmat_bf16_gemm_batch16_f32(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    const ADDR_LOGICAL: u32 = 0;
    const MEM_VULKAN: u32 = 3;
    const EXEC_GLCOMPUTE: u32 = 5;
    const MODE_LOCAL_SIZE: u32 = 17;
    const SC_INPUT: u32 = 1;
    const SC_WORKGROUP: u32 = 4;
    const SC_PUSH_CONSTANT: u32 = 9;
    const SC_STORAGE_BUFFER: u32 = 12;
    const DEC_BLOCK: u32 = 2;
    const DEC_ARRAY_STRIDE: u32 = 6;
    const DEC_BUILTIN: u32 = 11;
    const DEC_BINDING: u32 = 33;
    const DEC_DESC_SET: u32 = 34;
    const DEC_OFFSET: u32 = 35;
    const BUILTIN_WORKGROUP_ID: u32 = 26;
    const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
    const BARRIER_SEMANTICS_WG_ACQREL: u32 = 0x108;
    const GLSL_EXP: u32 = 27;
    const GLSL_FMIN: u32 = 37;
    const GLSL_FMAX: u32 = 40;

    let mut g = SpvIdAlloc::new();
    let id_glsl = g.id();
    let id_void = g.id();
    let id_fn_type = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f16 = g.id();
    let id_f32 = g.id();
    let id_vec2_u32 = g.id();
    let id_vec3_u32 = g.id();
    let id_vec4_f32 = g.id();
    let id_vec4_f16 = g.id();
    let id_ptr_in_vec3 = g.id();
    let id_var_wgid = g.id();
    let id_var_lid = g.id();
    let id_main = g.id();

    let id_c0 = g.id();
    let id_c1 = g.id();
    let id_c2 = g.id();
    let id_c3 = g.id();
    let id_c4 = g.id();
    let id_c5 = g.id();
    let id_c7 = g.id();
    let id_c8 = g.id();
    let id_c15 = g.id();
    let id_c16 = g.id();
    let id_c31 = g.id();
    let id_c32 = g.id();
    let id_c36 = g.id();
    let id_c64 = g.id();
    let id_c68 = g.id();
    let id_c144 = g.id();
    let id_c256 = g.id();
    let id_c288 = g.id();
    let id_c512 = g.id();
    let id_c544 = g.id();
    let id_c1088 = g.id();
    let id_c2304 = g.id();
    let id_c_ff = g.id();
    let id_c_hi_mask = g.id();
    let id_c_barsem = g.id();
    let id_cf1 = g.id();
    let id_cf2 = g.id();
    let id_cf_n2 = g.id();
    let id_cf_n80 = g.id();
    let id_cf_80 = g.id();

    let id_coop_a = g.id();
    let id_coop_b = g.id();
    let id_coop_acc = g.id();
    let id_coop_zero = g.id();
    let id_v4f16_zero = g.id();

    let id_arr_v2u32 = g.id();
    let id_struct_v2u32 = g.id();
    let id_ptr_sb_sv2u32 = g.id();
    let id_ptr_sb_v2u32 = g.id();
    let id_arr_f32 = g.id();
    let id_struct_f32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_v4f32 = g.id();
    let id_struct_v4f32 = g.id();
    let id_ptr_sb_sv4f32 = g.id();
    let id_ptr_sb_v4f32 = g.id();
    let id_struct_pc = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();

    // 8.625 KiB SRAM -> 3 WGs/core = 24 SGs/core!
    let id_wg_sa = g.id();
    let id_ptr_wg_sa = g.id();
    let id_wg_sb = g.id();
    let id_ptr_wg_sb = g.id();
    let id_ptr_wg_f16 = g.id();
    let id_wg_sc = g.id();
    let id_ptr_wg_sc = g.id();
    let id_ptr_wg_f32 = g.id();

    let id_var_sa = g.id();
    let id_var_sb = g.id();
    let id_var_sc = g.id();
    let id_var_pc = g.id();
    let id_var_x = g.id();
    let id_var_w = g.id();
    let id_var_y = g.id();

    let mut insts = vec![
        CoopMatSpirvInst::OpCapability {
            capability: CAP_SHADER,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_FLOAT16,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_STORAGE_BUFFER_16BIT_ACCESS,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_VULKAN_MEMORY_MODEL,
        },
        CoopMatSpirvInst::OpCapability {
            capability: CAP_COOPERATIVE_MATRIX_KHR,
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_16bit_storage".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_vulkan_memory_model".to_string(),
        },
        CoopMatSpirvInst::OpExtension {
            name: "SPV_KHR_cooperative_matrix".to_string(),
        },
        CoopMatSpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".to_string(),
        },
        CoopMatSpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        CoopMatSpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_bf16_gemm_batch16_vec4".to_string(),
            interface_ids: vec![
                id_var_wgid,
                id_var_lid,
                id_var_sa,
                id_var_sb,
                id_var_sc,
                id_var_pc,
                id_var_x,
                id_var_w,
                id_var_y,
            ],
        },
        CoopMatSpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 8, 1],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_v2u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_v2u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_v2u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_arr_v4f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_v4f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_v4f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpDecorate {
            target: id_struct_pc,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        CoopMatSpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ];
    for (bind, var) in [id_var_x, id_var_w, id_var_y].into_iter().enumerate() {
        insts.push(CoopMatSpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(CoopMatSpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![bind as u32],
        });
    }

    insts.extend([
        CoopMatSpirvInst::OpTypeVoid { result_id: id_void },
        CoopMatSpirvInst::OpTypeFunction {
            result_id: id_fn_type,
            return_type: id_void,
            param_types: vec![],
        },
        CoopMatSpirvInst::OpTypeBool { result_id: id_bool },
        CoopMatSpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f16,
            width: 16,
        },
        CoopMatSpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec2_u32,
            component_type: id_u32,
            count: 2,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec3_u32,
            component_type: id_u32,
            count: 3,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_f32,
            component_type: id_f32,
            count: 4,
        },
        CoopMatSpirvInst::OpTypeVector {
            result_id: id_vec4_f16,
            component_type: id_f16,
            count: 4,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_in_vec3,
            storage_class: SC_INPUT,
            pointee_type: id_vec3_u32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_wgid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: id_var_lid,
            storage_class: SC_INPUT,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c0,
            value: 0,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1,
            value: 1,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2,
            value: 2,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c3,
            value: 3,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c4,
            value: 4,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c5,
            value: 5,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c7,
            value: 7,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c8,
            value: 8,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c15,
            value: 15,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c16,
            value: 16,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c31,
            value: 31,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c32,
            value: 32,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c36,
            value: 36,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c64,
            value: 64,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c68,
            value: 68,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c144,
            value: 144,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c256,
            value: 256,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c288,
            value: 288,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c512,
            value: 512,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c544,
            value: 544,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c1088,
            value: 1088,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c2304,
            value: 2304,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_ff,
            value: 0xFF,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_hi_mask,
            value: 0xFFFF_0000,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_u32,
            result_id: id_c_barsem,
            value: BARRIER_SEMANTICS_WG_ACQREL,
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_f32,
            result_id: id_cf1,
            value: 1.0f32.to_bits(),
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_f32,
            result_id: id_cf2,
            value: 2.0f32.to_bits(),
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_f32,
            result_id: id_cf_n2,
            value: (-2.0f32).to_bits(),
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_f32,
            result_id: id_cf_n80,
            value: (-80.0f32).to_bits(),
        },
        CoopMatSpirvInst::OpConstantU32 {
            result_type: id_f32,
            result_id: id_cf_80,
            value: 80.0f32.to_bits(),
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_a,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c0,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_b,
            component_type: id_f16,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c1,
        },
        CoopMatSpirvInst::OpTypeCooperativeMatrixKHR {
            result_id: id_coop_acc,
            component_type: id_f32,
            scope_id: id_c3,
            rows_id: id_c8,
            cols_id: id_c8,
            use_id: id_c2,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_coop_acc,
            result_id: id_coop_zero,
        },
        CoopMatSpirvInst::OpConstantNull {
            result_type: id_vec4_f16,
            result_id: id_v4f16_zero,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v2u32,
            element_type: id_vec2_u32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_v2u32,
            member_types: vec![id_arr_v2u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv2u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_v2u32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v2u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_vec2_u32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f32,
            element_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_f32,
            member_types: vec![id_arr_f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v4f32,
            element_type: id_vec4_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_v4f32,
            member_types: vec![id_arr_v4f32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_struct_v4f32,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee_type: id_vec4_f32,
        },
        CoopMatSpirvInst::OpTypeStruct {
            result_id: id_struct_pc,
            member_types: vec![id_u32, id_u32, id_u32, id_u32],
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee_type: id_struct_pc,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee_type: id_u32,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sa,
            element_type: id_f16,
            length_id: id_c1088,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sa,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sa,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sb,
            element_type: id_f16,
            length_id: id_c2304,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sb,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sb,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f16,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f16,
        },
        CoopMatSpirvInst::OpTypeArray {
            result_id: id_wg_sc,
            element_type: id_f32,
            length_id: id_c512,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sc,
            storage_class: SC_WORKGROUP,
            pointee_type: id_wg_sc,
        },
        CoopMatSpirvInst::OpTypePointer {
            result_id: id_ptr_wg_f32,
            storage_class: SC_WORKGROUP,
            pointee_type: id_f32,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sa,
            result_id: id_var_sa,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sb,
            result_id: id_var_sb,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_wg_sc,
            result_id: id_var_sc,
            storage_class: SC_WORKGROUP,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: id_var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sv4f32,
            result_id: id_var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sv2u32,
            result_id: id_var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        CoopMatSpirvInst::OpVariable {
            result_type: id_ptr_sb_sf32,
            result_id: id_var_y,
            storage_class: SC_STORAGE_BUFFER,
        },
    ]);

    let sa_st_offs = [id_c0, id_c1, id_c2, id_c3];
    // 2 passes x 4 BF16s stored into sB[64][36]: pass 0 at {0, 36, 72, 108}, pass 1 at {1152, 1188, 1224, 1260}
    let sb_st_offs = [
        [
            id_c0,
            id_c36,
            emit_const_u32(&mut g, &mut insts, id_u32, 72),
            emit_const_u32(&mut g, &mut insts, id_u32, 108),
        ],
        [
            emit_const_u32(&mut g, &mut insts, id_u32, 1152),
            emit_const_u32(&mut g, &mut insts, id_u32, 1188),
            emit_const_u32(&mut g, &mut insts, id_u32, 1224),
            emit_const_u32(&mut g, &mut insts, id_u32, 1260),
        ],
    ];
    let mut sa_ld_add = [0u32; 8];
    let mut sb_ld_add = [0u32; 8];
    let sb_ld_known = [(0, id_c0), (288, id_c288)];
    for ks in 0..8usize {
        sa_ld_add[ks] =
            emit_const_u32_cached(&mut g, &mut insts, id_u32, (ks as u32) * 8, &[(0, id_c0)]);
        sb_ld_add[ks] =
            emit_const_u32_cached(&mut g, &mut insts, id_u32, (ks as u32) * 288, &sb_ld_known);
    }

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_col_ok = g.id();
    let lbl_done = g.id();

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();

    insts.push(CoopMatSpirvInst::OpFunction {
        result_type: id_void,
        result_id: id_main,
        control: 0,
        fn_type: id_fn_type,
    });
    insts.push(CoopMatSpirvInst::OpLabel {
        result_id: lbl_entry,
    });

    let wgid = g.id();
    let lid_vec = g.id();
    let wgx = g.id();
    let wgy = g.id();
    let wgz = g.id();
    let b_tile = g.id();
    let lid_x = g.id();
    let sg = g.id();
    let sg_sh5 = g.id();
    let tid = g.id();
    let sg_m = g.id();
    let sg_n = g.id();
    let sa_sg_base = g.id();
    let sb_sg_base = g.id();
    let sc_m_off = g.id();
    let sc_sg_base = g.id();
    let p_n = g.id();
    let val_n = g.id();
    let p_k = g.id();
    let val_k = g.id();
    let p_os = g.id();
    let out_stride = g.id();
    let p_pc3 = g.id();
    let pc3 = g.id();
    let act_mode = g.id();
    let val_b = g.id();
    let is_act = g.id();
    let is_tanh = g.id();
    let col0 = g.id();
    let n_m1 = g.id();
    let t_base = g.id();
    let b_m1 = g.id();
    let k_div4 = g.id();
    let m_loc = g.id();
    let k_v4 = g.id();
    let sa_row_off = g.id();
    let kv4_sh2 = g.id();
    let sa_base0 = g.id();
    let t_p = g.id();
    let t_ok = g.id();
    let t_safe = g.id();
    let t_mul_k4 = g.id();
    let x_row_v4 = g.id();
    let n_loc = g.id();
    let u_loc = g.id();
    let u_mul_144 = g.id();
    let sb_base0 = g.id();
    let col_r = g.id();
    let col_ok = g.id();
    let col_safe = g.id();
    let w_mul = g.id();
    let w_row_base = g.id();

    insts.extend([
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: wgid,
            pointer: id_var_wgid,
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec3_u32,
            result_id: lid_vec,
            pointer: id_var_lid,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgx,
            composite: wgid,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgy,
            composite: wgid,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wgz,
            composite: wgid,
            indexes: vec![2],
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: b_tile,
            lhs: wgx,
            rhs: wgz,
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: lid_x,
            composite: lid_vec,
            indexes: vec![0],
        },
        CoopMatSpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: sg,
            composite: lid_vec,
            indexes: vec![1],
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sg_sh5,
            base: sg,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: tid,
            lhs: sg_sh5,
            rhs: lid_x,
        },
        // 2(B) x 4(N) SIMDgroups: 1 FP32 CoopMat accumulator/SG (2 regs/lane -> 24 SGs/core!)
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: sg_m,
            base: sg,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: sg_n,
            lhs: sg,
            rhs: id_c3,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sa_sg_base,
            lhs: sg_m,
            rhs: id_c544,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sb_sg_base,
            base: sg_n,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: sc_m_off,
            base: sg_m,
            shift: id_c8,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sc_sg_base,
            lhs: sc_m_off,
            rhs: sb_sg_base,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: id_var_pc,
            indexes: vec![id_c0],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_n,
            pointer: p_n,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: id_var_pc,
            indexes: vec![id_c1],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val_k,
            pointer: p_k,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_os,
            base: id_var_pc,
            indexes: vec![id_c2],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: out_stride,
            pointer: p_os,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_pc3,
            base: id_var_pc,
            indexes: vec![id_c3],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_u32,
            result_id: pc3,
            pointer: p_pc3,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: act_mode,
            lhs: pc3,
            rhs: id_c_ff,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: val_b,
            base: pc3,
            shift: id_c8,
        },
        CoopMatSpirvInst::OpINotEqual {
            result_type: id_bool,
            result_id: is_act,
            lhs: act_mode,
            rhs: id_c0,
        },
        CoopMatSpirvInst::OpIEqual {
            result_type: id_bool,
            result_id: is_tanh,
            lhs: act_mode,
            rhs: id_c1,
        },
        // col0 = wgy * 32, t_base = b_tile * 16
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: col0,
            base: wgy,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpISub {
            result_type: id_u32,
            result_id: n_m1,
            lhs: val_n,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: t_base,
            base: b_tile,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpISub {
            result_type: id_u32,
            result_id: b_m1,
            lhs: val_b,
            rhs: id_c1,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: k_div4,
            base: val_k,
            shift: id_c2,
        },
        // sA[16x68]: ONLY 1 vec4<f32> X load/thread (m_loc = tid >> 4 in 0..15, k_v4 = tid & 15 in 0..15)!
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: m_loc,
            base: tid,
            shift: id_c4,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: k_v4,
            lhs: tid,
            rhs: id_c15,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: sa_row_off,
            lhs: m_loc,
            rhs: id_c68,
        },
        CoopMatSpirvInst::OpShiftLeftLogical {
            result_type: id_u32,
            result_id: kv4_sh2,
            base: k_v4,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sa_base0,
            lhs: sa_row_off,
            rhs: kv4_sh2,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: t_p,
            lhs: t_base,
            rhs: m_loc,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: t_ok,
            lhs: t_p,
            rhs: val_b,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: t_safe,
            condition: t_ok,
            obj1: t_p,
            obj2: b_m1,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: t_mul_k4,
            lhs: t_safe,
            rhs: k_div4,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: x_row_v4,
            lhs: t_mul_k4,
            rhs: k_v4,
        },
        // sB[64x36]: 32 rows x 8 threads/row x 2 passes of 64B-coalesced uvec2 (ONLY 8 BF16s/thread!)
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: n_loc,
            base: tid,
            shift: id_c3,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: u_loc,
            lhs: tid,
            rhs: id_c7,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: u_mul_144,
            lhs: u_loc,
            rhs: id_c144,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: sb_base0,
            lhs: u_mul_144,
            rhs: n_loc,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_r,
            lhs: col0,
            rhs: n_loc,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_ok,
            lhs: col_r,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_u32,
            result_id: col_safe,
            condition: col_ok,
            obj1: col_r,
            obj2: n_m1,
        },
        CoopMatSpirvInst::OpIMul {
            result_type: id_u32,
            result_id: w_mul,
            lhs: col_safe,
            rhs: k_div4,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: w_row_base,
            lhs: w_mul,
            rhs: u_loc,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
    ]);

    // K-loop (step 64 -> 8 unrolled K=8 CoopMat MMAs/SG)
    insts.push(CoopMatSpirvInst::OpLabel { result_id: lbl_hdr });
    insts.push(CoopMatSpirvInst::OpPhi {
        result_type: id_u32,
        result_id: phi_k,
        pairs: vec![(id_c0, lbl_entry), (k_next, lbl_cont)],
    });
    insts.push(CoopMatSpirvInst::OpPhi {
        result_type: id_coop_acc,
        result_id: phi_acc,
        pairs: vec![(id_coop_zero, lbl_entry), (acc_next, lbl_cont)],
    });
    let cmp_k = g.id();
    insts.extend([
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: val_k,
        },
        CoopMatSpirvInst::OpLoopMerge {
            merge_block: lbl_merge,
            continue_target: lbl_cont,
            loop_control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: cmp_k,
            true_label: lbl_body,
            false_label: lbl_merge,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_body,
        },
    ]);

    let kv4_off = g.id();
    let x_idx = g.id();
    let px = g.id();
    let xf4 = g.id();
    let xh4 = g.id();
    let xh4_m = g.id();
    insts.extend([
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: kv4_off,
            base: phi_k,
            shift: id_c2,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: x_idx,
            lhs: x_row_v4,
            rhs: kv4_off,
        },
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_sb_v4f32,
            result_id: px,
            base: id_var_x,
            indexes: vec![id_c0, x_idx],
        },
        CoopMatSpirvInst::OpLoad {
            result_type: id_vec4_f32,
            result_id: xf4,
            pointer: px,
        },
        CoopMatSpirvInst::OpFConvert {
            result_type: id_vec4_f16,
            result_id: xh4,
            val: xf4,
        },
        CoopMatSpirvInst::OpSelect {
            result_type: id_vec4_f16,
            result_id: xh4_m,
            condition: t_ok,
            obj1: xh4,
            obj2: id_v4f16_zero,
        },
    ]);
    for c in 0..4u32 {
        let sa_idx = emit_u32_add_if(
            &mut g,
            &mut insts,
            id_u32,
            c != 0,
            sa_base0,
            sa_st_offs[c as usize],
        );
        let psa = g.id();
        let elem = g.id();
        insts.extend([
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f16,
                result_id: psa,
                base: id_var_sa,
                indexes: vec![sa_idx],
            },
            CoopMatSpirvInst::OpCompositeExtract {
                result_type: id_f16,
                result_id: elem,
                composite: xh4_m,
                indexes: vec![c],
            },
            CoopMatSpirvInst::OpStore {
                pointer: psa,
                object: elem,
            },
        ]);
    }

    // Load 32x64 BF16 W tile via 2 passes x 1 64B-coalesced uvec2 load/thread -> sB[64x36] f16
    let w_idx0 = g.id();
    insts.push(CoopMatSpirvInst::OpIAdd {
        result_type: id_u32,
        result_id: w_idx0,
        lhs: w_row_base,
        rhs: kv4_off,
    });
    for pass in 0..2usize {
        let w_idx = emit_u32_add_if(&mut g, &mut insts, id_u32, pass != 0, w_idx0, id_c8);
        let pw = g.id();
        let wv = g.id();
        let w01 = g.id();
        let w23 = g.id();
        insts.extend([
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_sb_v2u32,
                result_id: pw,
                base: id_var_w,
                indexes: vec![id_c0, w_idx],
            },
            CoopMatSpirvInst::OpLoad {
                result_type: id_vec2_u32,
                result_id: wv,
                pointer: pw,
            },
            CoopMatSpirvInst::OpCompositeExtract {
                result_type: id_u32,
                result_id: w01,
                composite: wv,
                indexes: vec![0],
            },
            CoopMatSpirvInst::OpCompositeExtract {
                result_type: id_u32,
                result_id: w23,
                composite: wv,
                indexes: vec![1],
            },
        ]);
        for (wi, (word, is_hi)) in [(w01, false), (w01, true), (w23, false), (w23, true)]
            .into_iter()
            .enumerate()
        {
            let bits = g.id();
            let wf = g.id();
            let wh = g.id();
            if !is_hi {
                insts.push(CoopMatSpirvInst::OpShiftLeftLogical {
                    result_type: id_u32,
                    result_id: bits,
                    base: word,
                    shift: id_c16,
                });
            } else {
                insts.push(CoopMatSpirvInst::OpBitwiseAnd {
                    result_type: id_u32,
                    result_id: bits,
                    lhs: word,
                    rhs: id_c_hi_mask,
                });
            }
            let sb_idx = emit_u32_add_if(
                &mut g,
                &mut insts,
                id_u32,
                pass != 0 || wi != 0,
                sb_base0,
                sb_st_offs[pass][wi],
            );
            let psb = g.id();
            insts.extend([
                CoopMatSpirvInst::OpBitcast {
                    result_type: id_f32,
                    result_id: wf,
                    val: bits,
                },
                CoopMatSpirvInst::OpFConvert {
                    result_type: id_f16,
                    result_id: wh,
                    val: wf,
                },
                CoopMatSpirvInst::OpAccessChain {
                    result_type: id_ptr_wg_f16,
                    result_id: psb,
                    base: id_var_sb,
                    indexes: vec![sb_idx],
                },
                CoopMatSpirvInst::OpStore {
                    pointer: psb,
                    object: wh,
                },
            ]);
        }
    }

    insts.push(CoopMatSpirvInst::OpControlBarrier {
        execution_scope: id_c2,
        memory_scope: id_c2,
        memory_semantics: id_c_barsem,
    });
    let mut cur_acc = phi_acc;
    for ks in 0..8usize {
        let idx_a = emit_u32_add_if(
            &mut g,
            &mut insts,
            id_u32,
            ks != 0,
            sa_sg_base,
            sa_ld_add[ks],
        );
        let pa = g.id();
        let ma = g.id();
        let idx_b = emit_u32_add_if(
            &mut g,
            &mut insts,
            id_u32,
            ks != 0,
            sb_sg_base,
            sb_ld_add[ks],
        );
        let pb = g.id();
        let mb = g.id();
        let dst = if ks == 7 { acc_next } else { g.id() };
        insts.extend([
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f16,
                result_id: pa,
                base: id_var_sa,
                indexes: vec![idx_a],
            },
            CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                result_type: id_coop_a,
                result_id: ma,
                pointer: pa,
                memory_layout: id_c0,
                stride: id_c68,
            },
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f16,
                result_id: pb,
                base: id_var_sb,
                indexes: vec![idx_b],
            },
            CoopMatSpirvInst::OpCooperativeMatrixLoadKHR {
                result_type: id_coop_b,
                result_id: mb,
                pointer: pb,
                memory_layout: id_c0,
                stride: id_c36,
            },
            CoopMatSpirvInst::OpCooperativeMatrixMulAddKHR {
                result_type: id_coop_acc,
                result_id: dst,
                a: ma,
                b: mb,
                c: cur_acc,
            },
        ]);
        cur_acc = dst;
    }
    insts.extend([
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_cont,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_cont,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: id_c64,
        },
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_hdr,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_merge,
        },
    ]);

    // Epilogue: store 16x32 sC -> barrier -> 2 direct coalesced stores/thread (ZERO loop!) + optional tanh/sigmoid!
    let p_sc_st = g.id();
    let ep_row0 = g.id();
    let ep_col = g.id();
    let col_g = g.id();
    let col_g_ok = g.id();
    insts.extend([
        CoopMatSpirvInst::OpAccessChain {
            result_type: id_ptr_wg_f32,
            result_id: p_sc_st,
            base: id_var_sc,
            indexes: vec![sc_sg_base],
        },
        CoopMatSpirvInst::OpCooperativeMatrixStoreKHR {
            pointer: p_sc_st,
            object: phi_acc,
            memory_layout: id_c0,
            stride: id_c32,
        },
        CoopMatSpirvInst::OpControlBarrier {
            execution_scope: id_c2,
            memory_scope: id_c2,
            memory_semantics: id_c_barsem,
        },
        CoopMatSpirvInst::OpShiftRightLogical {
            result_type: id_u32,
            result_id: ep_row0,
            base: tid,
            shift: id_c5,
        },
        CoopMatSpirvInst::OpBitwiseAnd {
            result_type: id_u32,
            result_id: ep_col,
            lhs: tid,
            rhs: id_c31,
        },
        CoopMatSpirvInst::OpIAdd {
            result_type: id_u32,
            result_id: col_g,
            lhs: col0,
            rhs: ep_col,
        },
        CoopMatSpirvInst::OpULessThan {
            result_type: id_bool,
            result_id: col_g_ok,
            lhs: col_g,
            rhs: val_n,
        },
        CoopMatSpirvInst::OpSelectionMerge {
            merge_block: lbl_done,
            control: 0,
        },
        CoopMatSpirvInst::OpBranchConditional {
            condition: col_g_ok,
            true_label: lbl_col_ok,
            false_label: lbl_done,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_col_ok,
        },
    ]);

    for ep in 0..2usize {
        let row_loc = emit_u32_add_if(&mut g, &mut insts, id_u32, ep != 0, ep_row0, id_c8);
        let tok_g = g.id();
        let tok_ok = g.id();
        let lbl_t_then = g.id();
        let lbl_t_merge = g.id();
        let sc_idx = emit_u32_add_if(&mut g, &mut insts, id_u32, ep != 0, tid, id_c256);
        let p_sc_rd = g.id();
        let val_raw = g.id();
        let lbl_act_then = g.id();
        let lbl_act_merge = g.id();
        let lbl_act_else = g.id();
        let val_out = g.id();
        // Inside act branch: compute tanh & sigmoid matching arch 86 .nssa.gpu exact formula
        let neg_v = g.id();
        let m2_v = g.id();
        let arg = g.id();
        let cl_lo = g.id();
        let cl_hi = g.id();
        let e_val = g.id();
        let den = g.id();
        let sig_v = g.id();
        let t_div = g.id();
        let tanh_v = g.id();
        let act_v = g.id();
        let y_row = g.id();
        let y_idx = g.id();
        let py = g.id();

        insts.extend([
            CoopMatSpirvInst::OpIAdd {
                result_type: id_u32,
                result_id: tok_g,
                lhs: t_base,
                rhs: row_loc,
            },
            CoopMatSpirvInst::OpULessThan {
                result_type: id_bool,
                result_id: tok_ok,
                lhs: tok_g,
                rhs: val_b,
            },
            CoopMatSpirvInst::OpSelectionMerge {
                merge_block: lbl_t_merge,
                control: 0,
            },
            CoopMatSpirvInst::OpBranchConditional {
                condition: tok_ok,
                true_label: lbl_t_then,
                false_label: lbl_t_merge,
            },
            CoopMatSpirvInst::OpLabel {
                result_id: lbl_t_then,
            },
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_wg_f32,
                result_id: p_sc_rd,
                base: id_var_sc,
                indexes: vec![sc_idx],
            },
            CoopMatSpirvInst::OpLoad {
                result_type: id_f32,
                result_id: val_raw,
                pointer: p_sc_rd,
            },
            CoopMatSpirvInst::OpSelectionMerge {
                merge_block: lbl_act_merge,
                control: 0,
            },
            CoopMatSpirvInst::OpBranchConditional {
                condition: is_act,
                true_label: lbl_act_then,
                false_label: lbl_act_else,
            },
            CoopMatSpirvInst::OpLabel {
                result_id: lbl_act_then,
            },
            CoopMatSpirvInst::OpFNegate {
                result_type: id_f32,
                result_id: neg_v,
                operand: val_raw,
            },
            CoopMatSpirvInst::OpFMul {
                result_type: id_f32,
                result_id: m2_v,
                lhs: val_raw,
                rhs: id_cf_n2,
            },
            CoopMatSpirvInst::OpSelect {
                result_type: id_f32,
                result_id: arg,
                condition: is_tanh,
                obj1: m2_v,
                obj2: neg_v,
            },
            CoopMatSpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: cl_lo,
                set_id: id_glsl,
                instruction: GLSL_FMAX,
                operands: vec![arg, id_cf_n80],
            },
            CoopMatSpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: cl_hi,
                set_id: id_glsl,
                instruction: GLSL_FMIN,
                operands: vec![cl_lo, id_cf_80],
            },
            CoopMatSpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: e_val,
                set_id: id_glsl,
                instruction: GLSL_EXP,
                operands: vec![cl_hi],
            },
            CoopMatSpirvInst::OpFAdd {
                result_type: id_f32,
                result_id: den,
                lhs: id_cf1,
                rhs: e_val,
            },
            CoopMatSpirvInst::OpFDiv {
                result_type: id_f32,
                result_id: sig_v,
                lhs: id_cf1,
                rhs: den,
            },
            CoopMatSpirvInst::OpFDiv {
                result_type: id_f32,
                result_id: t_div,
                lhs: id_cf2,
                rhs: den,
            },
            CoopMatSpirvInst::OpFSub {
                result_type: id_f32,
                result_id: tanh_v,
                lhs: t_div,
                rhs: id_cf1,
            },
            CoopMatSpirvInst::OpSelect {
                result_type: id_f32,
                result_id: act_v,
                condition: is_tanh,
                obj1: tanh_v,
                obj2: sig_v,
            },
            CoopMatSpirvInst::OpBranch {
                target_label: lbl_act_merge,
            },
            CoopMatSpirvInst::OpLabel {
                result_id: lbl_act_else,
            },
            CoopMatSpirvInst::OpBranch {
                target_label: lbl_act_merge,
            },
            CoopMatSpirvInst::OpLabel {
                result_id: lbl_act_merge,
            },
            CoopMatSpirvInst::OpPhi {
                result_type: id_f32,
                result_id: val_out,
                pairs: vec![(act_v, lbl_act_then), (val_raw, lbl_act_else)],
            },
            CoopMatSpirvInst::OpIMul {
                result_type: id_u32,
                result_id: y_row,
                lhs: tok_g,
                rhs: out_stride,
            },
            CoopMatSpirvInst::OpIAdd {
                result_type: id_u32,
                result_id: y_idx,
                lhs: y_row,
                rhs: col_g,
            },
            CoopMatSpirvInst::OpAccessChain {
                result_type: id_ptr_sb_f32,
                result_id: py,
                base: id_var_y,
                indexes: vec![id_c0, y_idx],
            },
            CoopMatSpirvInst::OpStore {
                pointer: py,
                object: val_out,
            },
            CoopMatSpirvInst::OpBranch {
                target_label: lbl_t_merge,
            },
            CoopMatSpirvInst::OpLabel {
                result_id: lbl_t_merge,
            },
        ]);
    }

    insts.extend([
        CoopMatSpirvInst::OpBranch {
            target_label: lbl_done,
        },
        CoopMatSpirvInst::OpLabel {
            result_id: lbl_done,
        },
        CoopMatSpirvInst::OpReturn,
        CoopMatSpirvInst::OpFunctionEnd,
    ]);

    finalize_coopmat_spirv15("noble_bf16_gemm_batch16_vec4", g.bound(), &insts)
}

/// Deterministic `NFAT` v3 accelerator slice container wrapping a Borealis `SPV_KHR_cooperative_matrix`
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

fn pack_nfat_v3_spirv_slice(
    arch_id: u32,
    target_tag: &str,
    art: SpirvModuleArtifact,
) -> Result<BorealisCoopMatNfatV3Package, TensorKernelError> {
    let spirv_b3 = *blake3::hash(&art.binary_bytes).as_bytes();
    let dir_end = NFAT_V3_HEADER_BYTES + NFAT_V3_RECORD_BYTES;
    let slice_off = dir_end.div_ceil(16) * 16;
    let mut nfat = vec![0u8; slice_off + art.binary_bytes.len()];
    nfat[0..8].copy_from_slice(&BOREALIS_COOPMAT_NFAT_V3_MAGIC);
    nfat[8..12].copy_from_slice(&1u32.to_le_bytes());

    let rec = NFAT_V3_HEADER_BYTES;
    nfat[rec..rec + 4].copy_from_slice(&arch_id.to_le_bytes());
    nfat[rec + 8..rec + 16].copy_from_slice(&(slice_off as u64).to_le_bytes());
    nfat[rec + 16..rec + 24].copy_from_slice(&(art.binary_bytes.len() as u64).to_le_bytes());
    nfat[rec + 32..rec + 64].copy_from_slice(&spirv_b3);
    nfat[slice_off..slice_off + art.binary_bytes.len()].copy_from_slice(&art.binary_bytes);

    let (_extracted, _rep) = unpack_and_verify_nfat_v3_spirv_slice(&nfat, arch_id, Some(spirv_b3))?;
    let nfat_blake3 = blake3::hash(&nfat).to_hex().to_string();

    Ok(BorealisCoopMatNfatV3Package {
        schema: "noble-borealis-coopmat-nfat/v3".to_string(),
        target_tag: target_tag.to_string(),
        nfat_arch_id: arch_id,
        verification_tier: art.verification_tier,
        residual_assumptions: art.residual_assumptions,
        execution_admitted: false,
        spirv_blake3: blake3::Hash::from_bytes(spirv_b3).to_hex().to_string(),
        nfat_blake3,
        nfat_bytes: nfat,
    })
}

/// Pack `borealis_coopmat_fp16_f32_gemm` (`8x8`) into a canonical `NFAT` v3 slice (`arch_id = 6`).
pub fn pack_borealis_coopmat_nfat_v3() -> Result<BorealisCoopMatNfatV3Package, TensorKernelError> {
    let art = emit_spirv15_borealis_coopmat_fp16_f32_gemm()?;
    pack_nfat_v3_spirv_slice(
        BOREALIS_COOPMAT_NFAT_ARCH_ID,
        "spirv15-coopmat-borealis",
        art,
    )
}

/// Pack `borealis_coopmat_32x32_fp16_f32_gemm` (`32x32`, 4x4 register-blocked) into a canonical
/// `NFAT` v3 slice (`arch_id = 7`).
pub fn pack_borealis_coopmat_32x32_nfat_v3(
) -> Result<BorealisCoopMatNfatV3Package, TensorKernelError> {
    let art = emit_spirv15_borealis_coopmat_32x32_fp16_f32_gemm()?;
    pack_nfat_v3_spirv_slice(
        BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID,
        "spirv15-coopmat-32x32-borealis",
        art,
    )
}

/// Pack `borealis_coopmat_q4_f32_gemm` (fused MLX affine Q4 dequant + CoopMat) into a canonical
/// `NFAT` v3 slice (`arch_id = 8`).
pub fn pack_borealis_coopmat_q4_nfat_v3() -> Result<BorealisCoopMatNfatV3Package, TensorKernelError>
{
    let art = emit_spirv15_borealis_coopmat_q4_f32_gemm()?;
    pack_nfat_v3_spirv_slice(
        BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID,
        "spirv15-coopmat-q4-borealis",
        art,
    )
}

/// Fail-closed verifier and extractor for any Borealis `SPV_KHR_cooperative_matrix` `NFAT` v3
/// accelerator slice container (`arch_id` in `{6, 7, 8}`).
pub fn unpack_and_verify_nfat_v3_spirv_slice(
    nfat_bytes: &[u8],
    expected_arch_id: u32,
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
    let slice_count =
        u32::from_le_bytes([nfat_bytes[8], nfat_bytes[9], nfat_bytes[10], nfat_bytes[11]]);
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
    if arch_id != expected_arch_id {
        return Err(TensorKernelError::SpirvValidation(format!(
            "NFAT v3 unexpected arch_id {arch_id} (expected {expected_arch_id})"
        )));
    }
    if nfat_bytes[rec + 4..rec + 8] != [0, 0, 0, 0] || nfat_bytes[rec + 24..rec + 32] != [0u8; 8] {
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
    let slice_end = slice_off.checked_add(slice_len).ok_or_else(|| {
        TensorKernelError::SpirvValidation("NFAT v3 slice extent overflow".into())
    })?;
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

/// Fail-closed verifier and extractor for the `8x8` Borealis CoopMat `NFAT` v3 slice (`arch_id = 6`).
pub fn unpack_and_verify_borealis_coopmat_nfat_v3(
    nfat_bytes: &[u8],
    expected_spirv_blake3: Option<[u8; 32]>,
) -> Result<(Vec<u8>, CoopMatSpirvValidationReport), TensorKernelError> {
    unpack_and_verify_nfat_v3_spirv_slice(
        nfat_bytes,
        BOREALIS_COOPMAT_NFAT_ARCH_ID,
        expected_spirv_blake3,
    )
}
