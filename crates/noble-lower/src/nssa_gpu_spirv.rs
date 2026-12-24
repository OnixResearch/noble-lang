#![forbid(unsafe_code)]
//! General-Purpose `NSSA-GPU → SPIR-V 1.5` Compute Shader Compiler Backend.
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`). Compiles any parsed and statically
//! verified [`NssaGpuProgram`] (`.nssa` source) directly into a valid Vulkan 1.3 SPIR-V 1.5
//! compute shader binary (`OpMemoryModel Logical Vulkan`), validated by `finalize_spirv15` /
//! `validate_general_spirv15_binary` and Khronos `spirv-val --target-env vulkan1.3`.

use std::collections::BTreeMap;

use crate::nssa_gpu_ir::{
    parse_nssa_gpu, F32BinOp, F32CmpOp, F32UnaryOp, GpuBuiltin, GpuExpr, GpuStmt, GpuType,
    NssaGpuProgram, U32BinOp, U32CmpOp,
};
use crate::spirv_qwen3_borealis::{
    finalize_spirv15, IdGen, Qwen3SpirvInst, ADDR_LOGICAL, BARRIER_WG_ACQREL,
    BUILTIN_GLOBAL_INVOCATION_ID, BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID,
    CAP_GROUP_NON_UNIFORM, CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE,
    CAP_SHADER, CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN,
    DEC_DESC_SET, DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_COS, GLSL_EXP, GLSL_FCLAMP, GLSL_FMA, GLSL_FMAX,
    GLSL_LOG,
    GLSL_FMIN, GLSL_INVERSE_SQRT, GLSL_ROUND, GLSL_SIN, MEM_VULKAN, MODE_LOCAL_SIZE,
    OP_BITWISE_AND, OP_BITWISE_OR, OP_BITWISE_XOR, OP_FADD, OP_FDIV, OP_FMUL, OP_FORD_GREATER_THAN,
    OP_FSUB, OP_IADD, OP_IEQUAL, OP_IMUL, OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL,
    OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN, SC_INPUT, SC_PUSH_CONSTANT, SC_STORAGE_BUFFER,
    SC_WORKGROUP,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

// Additional standard SPIR-V 1.5 binary opcodes
const OP_ISUB: u16 = 130;
const OP_UGREATER_THAN: u16 = 172;
const OP_UGREATER_THAN_EQUAL: u16 = 174;
const OP_ULESS_THAN_EQUAL: u16 = 178;
const OP_FORD_LESS_THAN: u16 = 184;

/// Compile raw `.nssa` GPU compute kernel source directly into a validated SPIR-V 1.5 artifact.
pub fn compile_nssa_gpu_source_to_spirv15(
    source: &str,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let prog = parse_nssa_gpu(source)?;
    compile_nssa_gpu_to_spirv15(&prog)
}

/// Compile a parsed, VC-verified [`NssaGpuProgram`] into a validated Vulkan 1.3 SPIR-V 1.5 binary.
pub fn compile_nssa_gpu_to_spirv15(
    prog: &NssaGpuProgram,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let _vc = crate::nssa_gpu_vcgen::verify_nssa_gpu_vc(prog)?;
    let mut c = SpirvCompiler::new(prog);
    c.emit_all(prog)
}

struct SpirvCompiler {
    g: IdGen,
    id_glsl: Option<u32>,
    id_void: u32,
    id_bool: u32,
    id_u32: u32,
    id_f32: u32,
    id_vec2: u32,
    id_vec4: u32,
    id_uvec2: u32,
    id_uvec3: u32,
    id_uvec4: u32,
    id_fn_ty: u32,
    id_main: u32,

    id_ptr_in_uvec3: u32,
    id_ptr_in_u32: u32,
    id_ptr_pc_st: u32,
    id_ptr_pc_u32: u32,

    var_gid: Option<u32>,
    var_wg_id: Option<u32>,
    var_lid: Option<u32>,
    var_pc: Option<u32>,

    /// Storage buffer type IDs keyed by element type: (ra_id, sb_struct_id, ptr_sb_st, ptr_sb_elem).
    sb_types: BTreeMap<u8, (u32, u32, u32, u32)>,
    /// Declared buffer variables keyed by buffer name -> (var_id, elem_ty).
    buf_vars: BTreeMap<String, (u32, GpuType)>,
    /// Declared workgroup array variables keyed by array name -> (var_id, arr_ty, ptr_arr, ptr_elem, elem_ty, len).
    wg_vars: BTreeMap<String, (u32, u32, u32, u32, GpuType, u32)>,

    /// Interned scalar constants (emitted in header section before OpVariable / OpFunction).
    u32_consts: BTreeMap<u32, u32>,
    f32_consts: BTreeMap<u32, u32>,
    const_insts: Vec<Qwen3SpirvInst>,

    /// Active SSA variable name -> SPIR-V result ID.
    var_ids: BTreeMap<String, u32>,
    /// Active SSA variable name -> static `GpuType`.
    var_tys: BTreeMap<String, GpuType>,
    /// Current SPIR-V basic block label ID (used for exact `OpPhi` predecessor edges).
    cur_label: u32,
    /// Function body instructions (`OpFunction` .. `OpFunctionEnd`).
    body_insts: Vec<Qwen3SpirvInst>,
}

fn ty_key(ty: GpuType) -> u8 {
    match ty {
        GpuType::Bool => 0,
        GpuType::U32 => 1,
        GpuType::F32 => 2,
        GpuType::Vec2 => 3,
        GpuType::Vec4 => 4,
        GpuType::UVec2 => 5,
        GpuType::UVec4 => 6,
    }
}

impl SpirvCompiler {
    fn new(prog: &NssaGpuProgram) -> Self {
        let mut g = IdGen::new();
        let feat = prog.features();
        let id_glsl = feat.uses_glsl_ext.then(|| g.id());
        let id_void = g.id();
        let id_bool = g.id();
        let id_u32 = g.id();
        let id_f32 = g.id();
        let id_vec2 = g.id();
        let id_vec4 = g.id();
        let id_uvec2 = g.id();
        let id_uvec3 = g.id();
        let id_uvec4 = g.id();
        let id_fn_ty = g.id();
        let id_main = g.id();

        let id_ptr_in_uvec3 = g.id();
        let id_ptr_in_u32 = g.id();
        let id_ptr_pc_st = g.id();
        let id_ptr_pc_u32 = g.id();

        let var_gid = feat.uses_global_id.then(|| g.id());
        let var_wg_id = feat.uses_workgroup_id.then(|| g.id());
        let var_lid = feat.uses_local_id.then(|| g.id());
        let var_pc = feat.uses_push_const.then(|| g.id());

        Self {
            g,
            id_glsl,
            id_void,
            id_bool,
            id_u32,
            id_f32,
            id_vec2,
            id_vec4,
            id_uvec2,
            id_uvec3,
            id_uvec4,
            id_fn_ty,
            id_main,
            id_ptr_in_uvec3,
            id_ptr_in_u32,
            id_ptr_pc_st,
            id_ptr_pc_u32,
            var_gid,
            var_wg_id,
            var_lid,
            var_pc,
            sb_types: BTreeMap::new(),
            buf_vars: BTreeMap::new(),
            wg_vars: BTreeMap::new(),
            u32_consts: BTreeMap::new(),
            f32_consts: BTreeMap::new(),
            const_insts: Vec::new(),
            var_ids: BTreeMap::new(),
            var_tys: BTreeMap::new(),
            cur_label: 0,
            body_insts: Vec::new(),
        }
    }

    fn type_id(&self, ty: GpuType) -> u32 {
        match ty {
            GpuType::Bool => self.id_bool,
            GpuType::U32 => self.id_u32,
            GpuType::F32 => self.id_f32,
            GpuType::Vec2 => self.id_vec2,
            GpuType::Vec4 => self.id_vec4,
            GpuType::UVec2 => self.id_uvec2,
            GpuType::UVec4 => self.id_uvec4,
        }
    }

    fn const_u32(&mut self, word: u32) -> u32 {
        if let Some(&id) = self.u32_consts.get(&word) {
            return id;
        }
        let id = self.g.id();
        self.u32_consts.insert(word, id);
        self.const_insts.push(Qwen3SpirvInst::OpConstant {
            result_type: self.id_u32,
            result_id: id,
            word,
        });
        id
    }

    fn const_f32_bits(&mut self, bits: u32) -> u32 {
        if let Some(&id) = self.f32_consts.get(&bits) {
            return id;
        }
        let id = self.g.id();
        self.f32_consts.insert(bits, id);
        self.const_insts.push(Qwen3SpirvInst::OpConstant {
            result_type: self.id_f32,
            result_id: id,
            word: bits,
        });
        id
    }

    fn ensure_sb_type(&mut self, elem_ty: GpuType) -> (u32, u32, u32, u32) {
        let key = ty_key(elem_ty);
        if let Some(&ids) = self.sb_types.get(&key) {
            return ids;
        }
        let ra = self.g.id();
        let st = self.g.id();
        let ptr_st = self.g.id();
        let ptr_el = self.g.id();
        let ids = (ra, st, ptr_st, ptr_el);
        self.sb_types.insert(key, ids);
        ids
    }

    fn emit_all(&mut self, prog: &NssaGpuProgram) -> Result<SpirvModuleArtifact, TensorKernelError> {
        let feat = prog.features();
        let id_pc_st = self.g.id();

        // Pre-allocate storage buffer types & variables.
        for b in &prog.buffers {
            let _ = self.ensure_sb_type(b.elem_ty);
            let var_id = self.g.id();
            self.buf_vars.insert(b.name.clone(), (var_id, b.elem_ty));
        }

        // Pre-allocate workgroup array length constants, types & variables.
        let mut wg_len_consts = Vec::with_capacity(prog.workgroups.len());
        for w in &prog.workgroups {
            let len_cid = self.const_u32(w.len);
            let arr_ty = self.g.id();
            let ptr_arr = self.g.id();
            let ptr_elem = self.g.id();
            let var_id = self.g.id();
            self.wg_vars
                .insert(w.name.clone(), (var_id, arr_ty, ptr_arr, ptr_elem, w.elem_ty, w.len));
            wg_len_consts.push((w.name.clone(), len_cid));
        }

        // Lower function body first so all dynamic OpConstants are interned before header assembly.
        let lbl_entry = self.g.id();
        self.body_insts.push(Qwen3SpirvInst::OpFunction {
            result_type: self.id_void,
            result_id: self.id_main,
            control: 0,
            fn_type: self.id_fn_ty,
        });
        self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));
        self.cur_label = lbl_entry;
        self.lower_stmts(&prog.body)?;
        self.body_insts.push(Qwen3SpirvInst::OpReturn);
        self.body_insts.push(Qwen3SpirvInst::OpFunctionEnd);

        // Assemble SPIR-V 1.5 header in strict spec section order.
        let mut insts = Vec::with_capacity(128 + self.const_insts.len() + self.body_insts.len());

        // 1. Capabilities
        insts.push(Qwen3SpirvInst::OpCapability(CAP_SHADER));
        if feat.uses_subgroup_add || feat.uses_subgroup_shuffle {
            insts.push(Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM));
        }
        if feat.uses_subgroup_add {
            insts.push(Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC));
        }
        if feat.uses_subgroup_shuffle {
            insts.push(Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE));
        }
        insts.push(Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL));

        // 2. Extensions & ExtInstImport
        insts.push(Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()));
        if let Some(glsl_id) = self.id_glsl {
            insts.push(Qwen3SpirvInst::OpExtInstImport {
                result_id: glsl_id,
                name: "GLSL.std.450".to_string(),
            });
        }

        // 3. Memory model, EntryPoint, ExecutionMode
        insts.push(Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        });

        let mut interface_ids = Vec::new();
        if let Some(v) = self.var_gid {
            interface_ids.push(v);
        }
        if let Some(v) = self.var_wg_id {
            interface_ids.push(v);
        }
        if let Some(v) = self.var_lid {
            interface_ids.push(v);
        }
        if let Some(v) = self.var_pc {
            interface_ids.push(v);
        }
        for b in &prog.buffers {
            if let Some(&(vid, _)) = self.buf_vars.get(&b.name) {
                interface_ids.push(vid);
            }
        }
        for w in &prog.workgroups {
            if let Some(&(vid, ..)) = self.wg_vars.get(&w.name) {
                interface_ids.push(vid);
            }
        }

        insts.push(Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: self.id_main,
            name: prog.name.clone(),
            interface_ids,
        });
        insts.push(Qwen3SpirvInst::OpExecutionMode {
            entry_id: self.id_main,
            mode: MODE_LOCAL_SIZE,
            literals: prog.local_size.to_vec(),
        });

        // 4. Decorations
        if let Some(v) = self.var_gid {
            insts.push(Qwen3SpirvInst::OpDecorate {
                target: v,
                decoration: DEC_BUILTIN,
                literals: vec![BUILTIN_GLOBAL_INVOCATION_ID],
            });
        }
        if let Some(v) = self.var_wg_id {
            insts.push(Qwen3SpirvInst::OpDecorate {
                target: v,
                decoration: DEC_BUILTIN,
                literals: vec![BUILTIN_WORKGROUP_ID],
            });
        }
        if let Some(v) = self.var_lid {
            insts.push(Qwen3SpirvInst::OpDecorate {
                target: v,
                decoration: DEC_BUILTIN,
                literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
            });
        }

        for (&k, &(ra, st, _, _)) in &self.sb_types {
            let elem_ty = key_to_ty(k);
            insts.push(Qwen3SpirvInst::OpDecorate {
                target: ra,
                decoration: DEC_ARRAY_STRIDE,
                literals: vec![elem_ty.byte_stride()],
            });
            insts.push(Qwen3SpirvInst::OpDecorate {
                target: st,
                decoration: DEC_BLOCK,
                literals: vec![],
            });
            insts.push(Qwen3SpirvInst::OpMemberDecorate {
                struct_type: st,
                member: 0,
                decoration: DEC_OFFSET,
                literals: vec![0],
            });
        }

        if self.var_pc.is_some() {
            insts.push(Qwen3SpirvInst::OpDecorate {
                target: id_pc_st,
                decoration: DEC_BLOCK,
                literals: vec![],
            });
            for m in 0..4u32 {
                insts.push(Qwen3SpirvInst::OpMemberDecorate {
                    struct_type: id_pc_st,
                    member: m,
                    decoration: DEC_OFFSET,
                    literals: vec![m * 4],
                });
            }
        }

        for b in &prog.buffers {
            if let Some(&(vid, _)) = self.buf_vars.get(&b.name) {
                insts.push(Qwen3SpirvInst::OpDecorate {
                    target: vid,
                    decoration: DEC_DESC_SET,
                    literals: vec![0],
                });
                insts.push(Qwen3SpirvInst::OpDecorate {
                    target: vid,
                    decoration: DEC_BINDING,
                    literals: vec![b.binding],
                });
            }
        }

        // 5. Core scalar / vector / function types
        insts.extend([
            Qwen3SpirvInst::OpTypeVoid(self.id_void),
            Qwen3SpirvInst::OpTypeBool(self.id_bool),
            Qwen3SpirvInst::OpTypeInt { result_id: self.id_u32, width: 32, signedness: 0 },
            Qwen3SpirvInst::OpTypeFloat { result_id: self.id_f32, width: 32 },
            Qwen3SpirvInst::OpTypeVector {
                result_id: self.id_vec2,
                component: self.id_f32,
                count: 2,
            },
            Qwen3SpirvInst::OpTypeVector {
                result_id: self.id_vec4,
                component: self.id_f32,
                count: 4,
            },
            Qwen3SpirvInst::OpTypeVector {
                result_id: self.id_uvec2,
                component: self.id_u32,
                count: 2,
            },
            Qwen3SpirvInst::OpTypeVector {
                result_id: self.id_uvec3,
                component: self.id_u32,
                count: 3,
            },
            Qwen3SpirvInst::OpTypeVector {
                result_id: self.id_uvec4,
                component: self.id_u32,
                count: 4,
            },
            Qwen3SpirvInst::OpTypeFunction {
                result_id: self.id_fn_ty,
                ret: self.id_void,
                params: vec![],
            },
        ]);

        // 6. All interned OpConstants (must precede OpTypeArray referencing length constants)
        insts.extend(self.const_insts.iter().cloned());

        // 7. Workgroup array types & pointers
        for (wname, len_cid) in &wg_len_consts {
            if let Some(&(_, arr_ty, ptr_arr, ptr_elem, elem_ty, _)) = self.wg_vars.get(wname) {
                let ety_id = self.type_id(elem_ty);
                insts.extend([
                    Qwen3SpirvInst::OpTypeArray {
                        result_id: arr_ty,
                        element: ety_id,
                        length_id: *len_cid,
                    },
                    Qwen3SpirvInst::OpTypePointer {
                        result_id: ptr_arr,
                        storage_class: SC_WORKGROUP,
                        pointee: arr_ty,
                    },
                    Qwen3SpirvInst::OpTypePointer {
                        result_id: ptr_elem,
                        storage_class: SC_WORKGROUP,
                        pointee: ety_id,
                    },
                ]);
            }
        }

        // 8. Storage buffer runtime array, struct & pointer types
        for (&k, &(ra, st, ptr_st, ptr_el)) in &self.sb_types {
            let ety_id = self.type_id(key_to_ty(k));
            insts.extend([
                Qwen3SpirvInst::OpTypeRuntimeArray { result_id: ra, element: ety_id },
                Qwen3SpirvInst::OpTypeStruct { result_id: st, members: vec![ra] },
                Qwen3SpirvInst::OpTypePointer {
                    result_id: ptr_st,
                    storage_class: SC_STORAGE_BUFFER,
                    pointee: st,
                },
                Qwen3SpirvInst::OpTypePointer {
                    result_id: ptr_el,
                    storage_class: SC_STORAGE_BUFFER,
                    pointee: ety_id,
                },
            ]);
        }

        // 9. Builtin input & push-constant pointer types
        if self.var_gid.is_some() || self.var_wg_id.is_some() || self.var_lid.is_some() {
            insts.extend([
                Qwen3SpirvInst::OpTypePointer {
                    result_id: self.id_ptr_in_uvec3,
                    storage_class: SC_INPUT,
                    pointee: self.id_uvec3,
                },
                Qwen3SpirvInst::OpTypePointer {
                    result_id: self.id_ptr_in_u32,
                    storage_class: SC_INPUT,
                    pointee: self.id_u32,
                },
            ]);
        }
        if self.var_pc.is_some() {
            insts.extend([
                Qwen3SpirvInst::OpTypeStruct {
                    result_id: id_pc_st,
                    members: vec![self.id_u32, self.id_u32, self.id_u32, self.id_u32],
                },
                Qwen3SpirvInst::OpTypePointer {
                    result_id: self.id_ptr_pc_st,
                    storage_class: SC_PUSH_CONSTANT,
                    pointee: id_pc_st,
                },
                Qwen3SpirvInst::OpTypePointer {
                    result_id: self.id_ptr_pc_u32,
                    storage_class: SC_PUSH_CONSTANT,
                    pointee: self.id_u32,
                },
            ]);
        }

        // 10. Global OpVariables
        if let Some(v) = self.var_gid {
            insts.push(Qwen3SpirvInst::OpVariable {
                result_type: self.id_ptr_in_uvec3,
                result_id: v,
                storage_class: SC_INPUT,
            });
        }
        if let Some(v) = self.var_wg_id {
            insts.push(Qwen3SpirvInst::OpVariable {
                result_type: self.id_ptr_in_uvec3,
                result_id: v,
                storage_class: SC_INPUT,
            });
        }
        if let Some(v) = self.var_lid {
            insts.push(Qwen3SpirvInst::OpVariable {
                result_type: self.id_ptr_in_uvec3,
                result_id: v,
                storage_class: SC_INPUT,
            });
        }
        if let Some(v) = self.var_pc {
            insts.push(Qwen3SpirvInst::OpVariable {
                result_type: self.id_ptr_pc_st,
                result_id: v,
                storage_class: SC_PUSH_CONSTANT,
            });
        }
        for b in &prog.buffers {
            if let Some(&(vid, ety)) = self.buf_vars.get(&b.name) {
                let (_, _, ptr_st, _) = self.sb_types[&ty_key(ety)];
                insts.push(Qwen3SpirvInst::OpVariable {
                    result_type: ptr_st,
                    result_id: vid,
                    storage_class: SC_STORAGE_BUFFER,
                });
            }
        }
        for w in &prog.workgroups {
            if let Some(&(vid, _, ptr_arr, ..)) = self.wg_vars.get(&w.name) {
                insts.push(Qwen3SpirvInst::OpVariable {
                    result_type: ptr_arr,
                    result_id: vid,
                    storage_class: SC_WORKGROUP,
                });
            }
        }

        // 11. Function body
        insts.extend(self.body_insts.iter().cloned());

        finalize_spirv15(&prog.name, self.g.bound(), &insts)
    }

    fn var_id(&self, name: &str) -> Result<u32, TensorKernelError> {
        self.var_ids.get(name).copied().ok_or_else(|| {
            TensorKernelError::SpirvValidation(format!("SPIR-V backend: unknown SSA var '%{name}'"))
        })
    }

    fn var_ty(&self, name: &str) -> Result<GpuType, TensorKernelError> {
        self.var_tys.get(name).copied().ok_or_else(|| {
            TensorKernelError::SpirvValidation(format!(
                "SPIR-V backend: unknown SSA type for '%{name}'"
            ))
        })
    }

    fn lower_stmts(&mut self, stmts: &[GpuStmt]) -> Result<(), TensorKernelError> {
        for stmt in stmts {
            match stmt {
                GpuStmt::Assign { dst, expr } => {
                    let (id, ty) = self.lower_expr(expr)?;
                    self.var_ids.insert(dst.clone(), id);
                    self.var_tys.insert(dst.clone(), ty);
                }
                GpuStmt::BufStore { buf, idx, val } => {
                    let (var_b, ety) = self.buf_vars.get(buf).copied().ok_or_else(|| {
                        TensorKernelError::SpirvValidation(format!(
                            "SPIR-V backend: unknown buffer '%{buf}'"
                        ))
                    })?;
                    let (_, _, _, ptr_el) = self.sb_types[&ty_key(ety)];
                    let c0 = self.const_u32(0);
                    let idx_id = self.var_id(idx)?;
                    let val_id = self.var_id(val)?;
                    let ptr = self.g.id();
                    self.body_insts.push(Qwen3SpirvInst::OpAccessChain {
                        result_type: ptr_el,
                        result_id: ptr,
                        base: var_b,
                        indexes: vec![c0, idx_id],
                    });
                    self.body_insts.push(Qwen3SpirvInst::OpStore { ptr, obj: val_id });
                }
                GpuStmt::WgStore { arr, idx, val } => {
                    let (var_w, _, _, ptr_el, _, _) =
                        self.wg_vars.get(arr).copied().ok_or_else(|| {
                            TensorKernelError::SpirvValidation(format!(
                                "SPIR-V backend: unknown wg array '%{arr}'"
                            ))
                        })?;
                    let idx_id = self.var_id(idx)?;
                    let val_id = self.var_id(val)?;
                    let ptr = self.g.id();
                    self.body_insts.push(Qwen3SpirvInst::OpAccessChain {
                        result_type: ptr_el,
                        result_id: ptr,
                        base: var_w,
                        indexes: vec![idx_id],
                    });
                    self.body_insts.push(Qwen3SpirvInst::OpStore { ptr, obj: val_id });
                }
                GpuStmt::BarrierWg => {
                    let c2 = self.const_u32(2);
                    let c_bar = self.const_u32(BARRIER_WG_ACQREL);
                    self.body_insts.push(Qwen3SpirvInst::OpControlBarrier {
                        exec_scope: c2,
                        mem_scope: c2,
                        semantics: c_bar,
                    });
                }
                GpuStmt::If { cond, then_body, else_body } => {
                    let cond_id = self.var_id(cond)?;
                    let lbl_then = self.g.id();
                    let lbl_merge = self.g.id();
                    if else_body.is_empty() {
                        self.body_insts.push(Qwen3SpirvInst::OpSelectionMerge {
                            merge: lbl_merge,
                            control: 0,
                        });
                        self.body_insts.push(Qwen3SpirvInst::OpBranchConditional {
                            cond: cond_id,
                            t: lbl_then,
                            f: lbl_merge,
                        });
                        self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_then));
                        self.cur_label = lbl_then;
                        self.lower_stmts(then_body)?;
                        self.body_insts.push(Qwen3SpirvInst::OpBranch(lbl_merge));
                        self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
                        self.cur_label = lbl_merge;
                    } else {
                        let lbl_else = self.g.id();
                        self.body_insts.push(Qwen3SpirvInst::OpSelectionMerge {
                            merge: lbl_merge,
                            control: 0,
                        });
                        self.body_insts.push(Qwen3SpirvInst::OpBranchConditional {
                            cond: cond_id,
                            t: lbl_then,
                            f: lbl_else,
                        });
                        self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_then));
                        self.cur_label = lbl_then;
                        self.lower_stmts(then_body)?;
                        self.body_insts.push(Qwen3SpirvInst::OpBranch(lbl_merge));
                        self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_else));
                        self.cur_label = lbl_else;
                        self.lower_stmts(else_body)?;
                        self.body_insts.push(Qwen3SpirvInst::OpBranch(lbl_merge));
                        self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
                        self.cur_label = lbl_merge;
                    }
                }
                GpuStmt::Loop { phis, cond, body, next_vals } => {
                    let pre_label = self.cur_label;
                    let lbl_hdr = self.g.id();
                    let lbl_body = self.g.id();
                    let lbl_cont = self.g.id();
                    let lbl_merge = self.g.id();

                    let mut init_ids = Vec::with_capacity(phis.len());
                    for phi in phis {
                        init_ids.push(self.var_id(&phi.init)?);
                    }

                    self.body_insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));
                    self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_hdr));
                    self.cur_label = lbl_hdr;

                    let phi_start_idx = self.body_insts.len();
                    for (phi, &init_id) in phis.iter().zip(init_ids.iter()) {
                        let pid = self.g.id();
                        self.var_ids.insert(phi.name.clone(), pid);
                        self.var_tys.insert(phi.name.clone(), phi.ty);
                        self.body_insts.push(Qwen3SpirvInst::OpPhi {
                            result_type: self.type_id(phi.ty),
                            result_id: pid,
                            pairs: vec![(init_id, pre_label), (0, lbl_cont)],
                        });
                    }

                    let lhs_id = self.var_id(&cond.lhs)?;
                    let rhs_id = self.var_id(&cond.rhs)?;
                    let cmp_id = self.g.id();
                    self.body_insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: u32_cmp_opcode(cond.op),
                        result_type: self.id_bool,
                        result_id: cmp_id,
                        lhs: lhs_id,
                        rhs: rhs_id,
                    });
                    self.body_insts.push(Qwen3SpirvInst::OpLoopMerge {
                        merge: lbl_merge,
                        cont: lbl_cont,
                        control: 0,
                    });
                    self.body_insts.push(Qwen3SpirvInst::OpBranchConditional {
                        cond: cmp_id,
                        t: lbl_body,
                        f: lbl_merge,
                    });

                    self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_body));
                    self.cur_label = lbl_body;
                    self.lower_stmts(body)?;

                    let mut next_ids = Vec::with_capacity(next_vals.len());
                    for nv in next_vals {
                        next_ids.push(self.var_id(nv)?);
                    }
                    // Patch OpPhi back-edge values now that loop body definitions exist.
                    for (idx, &nid) in next_ids.iter().enumerate() {
                        if let Some(Qwen3SpirvInst::OpPhi { pairs, .. }) =
                            self.body_insts.get_mut(phi_start_idx + idx)
                        {
                            pairs[1].0 = nid;
                        }
                    }

                    self.body_insts.push(Qwen3SpirvInst::OpBranch(lbl_cont));
                    self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_cont));
                    self.cur_label = lbl_cont;
                    self.body_insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));
                    self.body_insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
                    self.cur_label = lbl_merge;
                }
            }
        }
        Ok(())
    }

    fn lower_expr(&mut self, expr: &GpuExpr) -> Result<(u32, GpuType), TensorKernelError> {
        match expr {
            GpuExpr::ConstU32(w) => Ok((self.const_u32(*w), GpuType::U32)),
            GpuExpr::ConstF32(bits) => Ok((self.const_f32_bits(*bits), GpuType::F32)),
            GpuExpr::Builtin(b) => {
                let (base, comp) = match b {
                    GpuBuiltin::GlobalIdX => (self.var_gid, 0),
                    GpuBuiltin::GlobalIdY => (self.var_gid, 1),
                    GpuBuiltin::GlobalIdZ => (self.var_gid, 2),
                    GpuBuiltin::WorkgroupIdX => (self.var_wg_id, 0),
                    GpuBuiltin::WorkgroupIdY => (self.var_wg_id, 1),
                    GpuBuiltin::WorkgroupIdZ => (self.var_wg_id, 2),
                    GpuBuiltin::LocalIdX => (self.var_lid, 0),
                    GpuBuiltin::LocalIdY => (self.var_lid, 1),
                    GpuBuiltin::LocalIdZ => (self.var_lid, 2),
                };
                let base_id = base.ok_or_else(|| {
                    TensorKernelError::SpirvValidation("missing builtin var".into())
                })?;
                let comp_c = self.const_u32(comp);
                let ptr = self.g.id();
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpAccessChain {
                    result_type: self.id_ptr_in_u32,
                    result_id: ptr,
                    base: base_id,
                    indexes: vec![comp_c],
                });
                self.body_insts.push(Qwen3SpirvInst::OpLoad {
                    result_type: self.id_u32,
                    result_id: res,
                    ptr,
                });
                Ok((res, GpuType::U32))
            }
            GpuExpr::PushConstU32(slot) => {
                let var_pc = self.var_pc.ok_or_else(|| {
                    TensorKernelError::SpirvValidation("missing push-constant var".into())
                })?;
                let slot_c = self.const_u32(*slot);
                let ptr = self.g.id();
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpAccessChain {
                    result_type: self.id_ptr_pc_u32,
                    result_id: ptr,
                    base: var_pc,
                    indexes: vec![slot_c],
                });
                self.body_insts.push(Qwen3SpirvInst::OpLoad {
                    result_type: self.id_u32,
                    result_id: res,
                    ptr,
                });
                Ok((res, GpuType::U32))
            }
            GpuExpr::PushConstF32(slot) => {
                let (u_id, _) = self.lower_expr(&GpuExpr::PushConstU32(*slot))?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpBitcast {
                    result_type: self.id_f32,
                    result_id: res,
                    val: u_id,
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::BufLoad { buf, idx } => {
                let (var_b, ety) = self.buf_vars.get(buf).copied().ok_or_else(|| {
                    TensorKernelError::SpirvValidation(format!("unknown buffer '%{buf}'"))
                })?;
                let (_, _, _, ptr_el) = self.sb_types[&ty_key(ety)];
                let c0 = self.const_u32(0);
                let idx_id = self.var_id(idx)?;
                let ptr = self.g.id();
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpAccessChain {
                    result_type: ptr_el,
                    result_id: ptr,
                    base: var_b,
                    indexes: vec![c0, idx_id],
                });
                self.body_insts.push(Qwen3SpirvInst::OpLoad {
                    result_type: self.type_id(ety),
                    result_id: res,
                    ptr,
                });
                Ok((res, ety))
            }
            GpuExpr::WgLoad { arr, idx } => {
                let (var_w, _, _, ptr_el, ety, _) =
                    self.wg_vars.get(arr).copied().ok_or_else(|| {
                        TensorKernelError::SpirvValidation(format!("unknown wg array '%{arr}'"))
                    })?;
                let idx_id = self.var_id(idx)?;
                let ptr = self.g.id();
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpAccessChain {
                    result_type: ptr_el,
                    result_id: ptr,
                    base: var_w,
                    indexes: vec![idx_id],
                });
                self.body_insts.push(Qwen3SpirvInst::OpLoad {
                    result_type: self.type_id(ety),
                    result_id: res,
                    ptr,
                });
                Ok((res, ety))
            }
            GpuExpr::U32Bin { op, lhs, rhs } => {
                let lhs_id = self.var_id(lhs)?;
                let rhs_id = self.var_id(rhs)?;
                let res = self.g.id();
                let opcode = match op {
                    U32BinOp::Add => OP_IADD,
                    U32BinOp::Sub => OP_ISUB,
                    U32BinOp::Mul => OP_IMUL,
                    U32BinOp::And => OP_BITWISE_AND,
                    U32BinOp::Or => OP_BITWISE_OR,
                    U32BinOp::Xor => OP_BITWISE_XOR,
                    U32BinOp::Shl => OP_SHIFT_LEFT_LOGICAL,
                    U32BinOp::Shr => OP_SHIFT_RIGHT_LOGICAL,
                };
                self.body_insts.push(Qwen3SpirvInst::OpBinary {
                    opcode,
                    result_type: self.id_u32,
                    result_id: res,
                    lhs: lhs_id,
                    rhs: rhs_id,
                });
                Ok((res, GpuType::U32))
            }
            GpuExpr::U32Cmp { op, lhs, rhs } => {
                let lhs_id = self.var_id(lhs)?;
                let rhs_id = self.var_id(rhs)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: u32_cmp_opcode(*op),
                    result_type: self.id_bool,
                    result_id: res,
                    lhs: lhs_id,
                    rhs: rhs_id,
                });
                Ok((res, GpuType::Bool))
            }
            GpuExpr::F32Bin { op, lhs, rhs } => {
                let lhs_id = self.var_id(lhs)?;
                let rhs_id = self.var_id(rhs)?;
                let res = self.g.id();
                match op {
                    F32BinOp::Add => self.body_insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_FADD,
                        result_type: self.id_f32,
                        result_id: res,
                        lhs: lhs_id,
                        rhs: rhs_id,
                    }),
                    F32BinOp::Sub => self.body_insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_FSUB,
                        result_type: self.id_f32,
                        result_id: res,
                        lhs: lhs_id,
                        rhs: rhs_id,
                    }),
                    F32BinOp::Mul => self.body_insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_FMUL,
                        result_type: self.id_f32,
                        result_id: res,
                        lhs: lhs_id,
                        rhs: rhs_id,
                    }),
                    F32BinOp::Div => self.body_insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_FDIV,
                        result_type: self.id_f32,
                        result_id: res,
                        lhs: lhs_id,
                        rhs: rhs_id,
                    }),
                    F32BinOp::Min | F32BinOp::Max => {
                        let glsl = self.id_glsl.ok_or_else(|| {
                            TensorKernelError::SpirvValidation("missing GLSL.std.450 import".into())
                        })?;
                        let inst = if matches!(op, F32BinOp::Min) { GLSL_FMIN } else { GLSL_FMAX };
                        self.body_insts.push(Qwen3SpirvInst::OpExtInst {
                            result_type: self.id_f32,
                            result_id: res,
                            ext_set: glsl,
                            inst,
                            operands: vec![lhs_id, rhs_id],
                        });
                    }
                }
                Ok((res, GpuType::F32))
            }
            GpuExpr::F32Unary { op, val } => {
                let v_id = self.var_id(val)?;
                let res = self.g.id();
                match op {
                    F32UnaryOp::Neg => self.body_insts.push(Qwen3SpirvInst::OpFNegate {
                        result_type: self.id_f32,
                        result_id: res,
                        val: v_id,
                    }),
                    F32UnaryOp::Exp
                    | F32UnaryOp::Log
                    | F32UnaryOp::Rsqrt
                    | F32UnaryOp::Cos
                    | F32UnaryOp::Sin
                    | F32UnaryOp::Round => {
                        let glsl = self.id_glsl.ok_or_else(|| {
                            TensorKernelError::SpirvValidation("missing GLSL.std.450 import".into())
                        })?;
                        let inst = match op {
                            F32UnaryOp::Exp => GLSL_EXP,
                            F32UnaryOp::Log => GLSL_LOG,
                            F32UnaryOp::Rsqrt => GLSL_INVERSE_SQRT,
                            F32UnaryOp::Cos => GLSL_COS,
                            F32UnaryOp::Sin => GLSL_SIN,
                            F32UnaryOp::Round => GLSL_ROUND,
                            F32UnaryOp::Neg => unreachable!(),
                        };
                        self.body_insts.push(Qwen3SpirvInst::OpExtInst {
                            result_type: self.id_f32,
                            result_id: res,
                            ext_set: glsl,
                            inst,
                            operands: vec![v_id],
                        });
                    }
                }
                Ok((res, GpuType::F32))
            }
            GpuExpr::F32Cmp { op, lhs, rhs } => {
                let lhs_id = self.var_id(lhs)?;
                let rhs_id = self.var_id(rhs)?;
                let res = self.g.id();
                let opcode = match op {
                    F32CmpOp::Ogt => OP_FORD_GREATER_THAN,
                    F32CmpOp::Olt => OP_FORD_LESS_THAN,
                };
                self.body_insts.push(Qwen3SpirvInst::OpBinary {
                    opcode,
                    result_type: self.id_bool,
                    result_id: res,
                    lhs: lhs_id,
                    rhs: rhs_id,
                });
                Ok((res, GpuType::Bool))
            }
            GpuExpr::F32Fma { a, b, c } => {
                let a_id = self.var_id(a)?;
                let b_id = self.var_id(b)?;
                let c_id = self.var_id(c)?;
                let glsl = self.id_glsl.ok_or_else(|| {
                    TensorKernelError::SpirvValidation("missing GLSL.std.450 import".into())
                })?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpExtInst {
                    result_type: self.id_f32,
                    result_id: res,
                    ext_set: glsl,
                    inst: GLSL_FMA,
                    operands: vec![a_id, b_id, c_id],
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::F32Clamp { x, lo, hi } => {
                let x_id = self.var_id(x)?;
                let lo_id = self.var_id(lo)?;
                let hi_id = self.var_id(hi)?;
                let glsl = self.id_glsl.ok_or_else(|| {
                    TensorKernelError::SpirvValidation("missing GLSL.std.450 import".into())
                })?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpExtInst {
                    result_type: self.id_f32,
                    result_id: res,
                    ext_set: glsl,
                    inst: GLSL_FCLAMP,
                    operands: vec![x_id, lo_id, hi_id],
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::U32ToF32(v) => {
                let vid = self.var_id(v)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpConvertUToF {
                    result_type: self.id_f32,
                    result_id: res,
                    val: vid,
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::F32ToU32(v) => {
                let vid = self.var_id(v)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpConvertFToU {
                    result_type: self.id_u32,
                    result_id: res,
                    val: vid,
                });
                Ok((res, GpuType::U32))
            }
            GpuExpr::U32BitcastF32(v) => {
                let vid = self.var_id(v)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpBitcast {
                    result_type: self.id_f32,
                    result_id: res,
                    val: vid,
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::F32BitcastU32(v) => {
                let vid = self.var_id(v)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpBitcast {
                    result_type: self.id_u32,
                    result_id: res,
                    val: vid,
                });
                Ok((res, GpuType::U32))
            }
            GpuExpr::Select { cond, t_val, f_val } => {
                let c_id = self.var_id(cond)?;
                let t_id = self.var_id(t_val)?;
                let f_id = self.var_id(f_val)?;
                let ty = self.var_ty(t_val)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpSelect {
                    result_type: self.type_id(ty),
                    result_id: res,
                    cond: c_id,
                    obj1: t_id,
                    obj2: f_id,
                });
                Ok((res, ty))
            }
            GpuExpr::VecExtract { vec, index } => {
                let vid = self.var_id(vec)?;
                let vty = self.var_ty(vec)?;
                let (ety, _) = vty.vector_info().ok_or_else(|| {
                    TensorKernelError::SpirvValidation("vec.extract on non-vector".into())
                })?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpCompositeExtract {
                    result_type: self.type_id(ety),
                    result_id: res,
                    composite: vid,
                    index: *index,
                });
                Ok((res, ety))
            }
            GpuExpr::Vec2Make(a, b) => {
                let a_id = self.var_id(a)?;
                let b_id = self.var_id(b)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpCompositeConstruct {
                    result_type: self.id_vec2,
                    result_id: res,
                    constituents: vec![a_id, b_id],
                });
                Ok((res, GpuType::Vec2))
            }
            GpuExpr::Vec4Make(a, b, c, d) => {
                let a_id = self.var_id(a)?;
                let b_id = self.var_id(b)?;
                let c_id = self.var_id(c)?;
                let d_id = self.var_id(d)?;
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpCompositeConstruct {
                    result_type: self.id_vec4,
                    result_id: res,
                    constituents: vec![a_id, b_id, c_id, d_id],
                });
                Ok((res, GpuType::Vec4))
            }
            GpuExpr::SubgroupAddF32(v) => {
                let vid = self.var_id(v)?;
                let c3 = self.const_u32(3); // Scope::Subgroup = 3
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpGroupNonUniformFAdd {
                    result_type: self.id_f32,
                    result_id: res,
                    exec_scope: c3,
                    group_op: 0, // GroupOperation::Reduce = 0
                    val: vid,
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::SubgroupShuffleXorF32 { val, mask } => {
                let vid = self.var_id(val)?;
                let mid = self.var_id(mask)?;
                let c3 = self.const_u32(3); // Scope::Subgroup = 3
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
                    result_type: self.id_f32,
                    result_id: res,
                    exec_scope: c3,
                    val: vid,
                    mask: mid,
                });
                Ok((res, GpuType::F32))
            }
            GpuExpr::SubgroupShuffleXorU32 { val, mask } => {
                let vid = self.var_id(val)?;
                let mid = self.var_id(mask)?;
                let c3 = self.const_u32(3); // Scope::Subgroup = 3
                let res = self.g.id();
                self.body_insts.push(Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
                    result_type: self.id_u32,
                    result_id: res,
                    exec_scope: c3,
                    val: vid,
                    mask: mid,
                });
                Ok((res, GpuType::U32))
            }
        }
    }
}

fn u32_cmp_opcode(op: U32CmpOp) -> u16 {
    match op {
        U32CmpOp::Eq => OP_IEQUAL,
        U32CmpOp::Ne => OP_INOT_EQUAL,
        U32CmpOp::Ult => OP_ULESS_THAN,
        U32CmpOp::Ule => OP_ULESS_THAN_EQUAL,
        U32CmpOp::Ugt => OP_UGREATER_THAN,
        U32CmpOp::Uge => OP_UGREATER_THAN_EQUAL,
    }
}

fn key_to_ty(k: u8) -> GpuType {
    match k {
        1 => GpuType::U32,
        2 => GpuType::F32,
        3 => GpuType::Vec2,
        4 => GpuType::Vec4,
        5 => GpuType::UVec2,
        6 => GpuType::UVec4,
        _ => GpuType::Bool,
    }
}
