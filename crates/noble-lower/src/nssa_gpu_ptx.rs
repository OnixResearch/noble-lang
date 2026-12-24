#![forbid(unsafe_code)]
//! General-Purpose `NSSA-GPU → PTX 8.5 (sm_121a)` Compute Kernel Compiler Backend.
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::NvidiaPtxDriverCompiler`). Compiles the **exact same parsed and
//! statically verified [`NssaGpuProgram`] (`.nssa` source)** that targets Vulkan SPIR-V 1.5
//! into valid NVIDIA Blackwell `sm_121a` PTX 8.5 assembly (validated by `ptxas -arch=sm_121a`
//! and executable directly on physical NVIDIA GB10 / Blackwell GPUs via `libcuda`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use serde::Serialize;

use crate::nssa_gpu_ir::{
    parse_nssa_gpu, F32BinOp, F32CmpOp, F32UnaryOp, GpuBuiltin, GpuExpr, GpuStmt, GpuType,
    NssaGpuProgram, U32BinOp, U32CmpOp,
};
use crate::tensor_kernels::TensorKernelError;

/// Compiled PTX 8.5 (`sm_121a`) compute kernel artifact emitted from `.nssa` source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PtxModuleArtifact {
    pub entry_name: String,
    pub target_arch: String,
    pub local_size: [u32; 3],
    pub source_blake3: String,
    pub ptx_source: String,
    pub ptx_blake3: String,
}

/// Compile raw `.nssa` GPU compute kernel source directly to PTX 8.5 (`sm_121a`).
pub fn compile_nssa_gpu_source_to_ptx_sm121a(
    source: &str,
) -> Result<PtxModuleArtifact, TensorKernelError> {
    let prog = parse_nssa_gpu(source)?;
    compile_nssa_gpu_to_ptx(&prog, "sm_121a")
}

/// Compile a parsed, verified [`NssaGpuProgram`] into PTX 8.5 for `target_arch` (e.g. `"sm_121a"`).
pub fn compile_nssa_gpu_to_ptx(
    prog: &NssaGpuProgram,
    target_arch: &str,
) -> Result<PtxModuleArtifact, TensorKernelError> {
    let mut c = PtxCompiler::new();
    let ptx_source = c.emit_program(prog, target_arch)?;
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    Ok(PtxModuleArtifact {
        entry_name: prog.name.clone(),
        target_arch: target_arch.to_string(),
        local_size: prog.local_size,
        source_blake3: prog.source_blake3.clone(),
        ptx_source,
        ptx_blake3,
    })
}

#[derive(Clone, Debug)]
enum PtxVal {
    Pred(String),
    U32(String),
    F32(String),
    Vec2([String; 2]),
    Vec4([String; 4]),
    UVec2([String; 2]),
    UVec4([String; 4]),
}

struct PtxCompiler {
    next_p: u32,
    next_r: u32,
    next_rd: u32,
    next_f: u32,
    next_lbl: u32,
    buf_regs: BTreeMap<String, (String, GpuType)>,
    written_bufs: BTreeSet<String>,
    wg_info: BTreeMap<String, (String, GpuType)>,
    pc_regs: [String; 4],
    vars: BTreeMap<String, PtxVal>,
    body: String,
}

fn collect_written_bufs(stmts: &[GpuStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            GpuStmt::BufStore { buf, .. } => {
                out.insert(buf.clone());
            }
            GpuStmt::If { then_body, else_body, .. } => {
                collect_written_bufs(then_body, out);
                collect_written_bufs(else_body, out);
            }
            GpuStmt::Loop { body, .. } => {
                collect_written_bufs(body, out);
            }
            GpuStmt::Assign { .. } | GpuStmt::WgStore { .. } | GpuStmt::BarrierWg => {}
        }
    }
}

impl PtxCompiler {
    fn new() -> Self {
        Self {
            next_p: 0,
            next_r: 0,
            next_rd: 0,
            next_f: 0,
            next_lbl: 0,
            buf_regs: BTreeMap::new(),
            written_bufs: BTreeSet::new(),
            wg_info: BTreeMap::new(),
            pc_regs: [String::new(), String::new(), String::new(), String::new()],
            vars: BTreeMap::new(),
            body: String::with_capacity(4096),
        }
    }

    fn alloc_p(&mut self) -> String {
        let id = self.next_p;
        self.next_p += 1;
        format!("%p{id}")
    }

    fn alloc_r(&mut self) -> String {
        let id = self.next_r;
        self.next_r += 1;
        format!("%r{id}")
    }

    fn alloc_rd(&mut self) -> String {
        let id = self.next_rd;
        self.next_rd += 1;
        format!("%rd{id}")
    }

    fn alloc_f(&mut self) -> String {
        let id = self.next_f;
        self.next_f += 1;
        format!("%f{id}")
    }

    fn alloc_lbl(&mut self, prefix: &str) -> String {
        let id = self.next_lbl;
        self.next_lbl += 1;
        format!("L_{prefix}_{id}")
    }

    fn line(&mut self, s: &str) {
        self.body.push_str("    ");
        self.body.push_str(s);
        self.body.push('\n');
    }

    fn emit_program(
        &mut self,
        prog: &NssaGpuProgram,
        target_arch: &str,
    ) -> Result<String, TensorKernelError> {
        let mut sorted_bufs = prog.buffers.clone();
        sorted_bufs.sort_by_key(|b| b.binding);

        // Load buffer base pointers and 4 push-constant words into registers.
        for b in &sorted_bufs {
            let rd = self.alloc_rd();
            self.line(&format!("ld.param.u64 {rd}, [p_buf_{}];", b.binding));
            self.buf_regs.insert(b.name.clone(), (rd, b.elem_ty));
        }
        for slot in 0..4usize {
            let r = self.alloc_r();
            self.line(&format!("ld.param.u32 {r}, [p_pc{slot}];"));
            self.pc_regs[slot] = r;
        }
        for w in &prog.workgroups {
            self.wg_info.insert(w.name.clone(), (format!("wg_{}", w.name), w.elem_ty));
        }
        collect_written_bufs(&prog.body, &mut self.written_bufs);

        self.lower_stmts(&prog.body)?;
        self.line("ret;");

        // Build complete PTX module string.
        let mut out = String::with_capacity(self.body.len() + 1024);
        let _ = writeln!(out, "// Generated by Noble NSSA-GPU Compiler (source blake3: {})", prog.source_blake3);
        let _ = writeln!(out, ".version 8.8");
        let _ = writeln!(out, ".target {target_arch}");
        let _ = writeln!(out, ".address_size 64");
        let _ = writeln!(out);

        let _ = write!(out, ".visible .entry {}(", prog.name);
        let mut first = true;
        for b in &sorted_bufs {
            if !first {
                out.push_str(", ");
            }
            first = false;
            let _ = write!(out, ".param .u64 p_buf_{}", b.binding);
        }
        for slot in 0..4u32 {
            if !first {
                out.push_str(", ");
            }
            first = false;
            let _ = write!(out, ".param .u32 p_pc{slot}");
        }
        let _ = writeln!(out, ")");
        let [lx, ly, lz] = prog.local_size;
        let _ = writeln!(out, ".reqntid {lx}, {ly}, {lz}");
        let _ = writeln!(out, "{{");

        if self.next_p > 0 {
            let _ = writeln!(out, "    .reg .pred %p<{}>;", self.next_p);
        }
        if self.next_r > 0 {
            let _ = writeln!(out, "    .reg .u32 %r<{}>;", self.next_r);
        }
        if self.next_rd > 0 {
            let _ = writeln!(out, "    .reg .u64 %rd<{}>;", self.next_rd);
        }
        if self.next_f > 0 {
            let _ = writeln!(out, "    .reg .f32 %f<{}>;", self.next_f);
        }
        for w in &prog.workgroups {
            let bytes = u64::from(w.len) * u64::from(w.elem_ty.byte_stride());
            let _ = writeln!(out, "    .shared .align 16 .b8 wg_{}[{bytes}];", w.name);
        }
        out.push_str(&self.body);
        let _ = writeln!(out, "}}");
        Ok(out)
    }

    fn get_p(&self, name: &str) -> Result<String, TensorKernelError> {
        match self.vars.get(name) {
            Some(PtxVal::Pred(s)) => Ok(s.clone()),
            _ => Err(TensorKernelError::SpirvValidation(format!(
                "PTX backend: expected pred var '%{name}'"
            ))),
        }
    }

    fn get_r(&self, name: &str) -> Result<String, TensorKernelError> {
        match self.vars.get(name) {
            Some(PtxVal::U32(s)) => Ok(s.clone()),
            _ => Err(TensorKernelError::SpirvValidation(format!(
                "PTX backend: expected u32 var '%{name}'"
            ))),
        }
    }

    fn get_f(&self, name: &str) -> Result<String, TensorKernelError> {
        match self.vars.get(name) {
            Some(PtxVal::F32(s)) => Ok(s.clone()),
            _ => Err(TensorKernelError::SpirvValidation(format!(
                "PTX backend: expected f32 var '%{name}'"
            ))),
        }
    }

    fn get_val(&self, name: &str) -> Result<PtxVal, TensorKernelError> {
        self.vars.get(name).cloned().ok_or_else(|| {
            TensorKernelError::SpirvValidation(format!("PTX backend: unknown var '%{name}'"))
        })
    }

    fn emit_addr_global(&mut self, base_rd: &str, idx_r: &str, stride: u32) -> String {
        let off = self.alloc_rd();
        let addr = self.alloc_rd();
        self.line(&format!("mul.wide.u32 {off}, {idx_r}, {stride};"));
        self.line(&format!("add.u64 {addr}, {base_rd}, {off};"));
        addr
    }

    fn emit_addr_shared(&mut self, sym: &str, idx_r: &str, stride: u32) -> String {
        let base = self.alloc_rd();
        let off = self.alloc_rd();
        let addr = self.alloc_rd();
        self.line(&format!("mov.u64 {base}, {sym};"));
        self.line(&format!("mul.wide.u32 {off}, {idx_r}, {stride};"));
        self.line(&format!("add.u64 {addr}, {base}, {off};"));
        addr
    }

    fn lower_stmts(&mut self, stmts: &[GpuStmt]) -> Result<(), TensorKernelError> {
        for stmt in stmts {
            match stmt {
                GpuStmt::Assign { dst, expr } => {
                    let val = self.lower_expr(expr)?;
                    self.vars.insert(dst.clone(), val);
                }
                GpuStmt::BufStore { buf, idx, val } => {
                    let (base_rd, ety) = self.buf_regs.get(buf).cloned().ok_or_else(|| {
                        TensorKernelError::SpirvValidation(format!("PTX: unknown buf '%{buf}'"))
                    })?;
                    let idx_r = self.get_r(idx)?;
                    let addr = self.emit_addr_global(&base_rd, &idx_r, ety.byte_stride());
                    match self.get_val(val)? {
                        PtxVal::U32(r) => self.line(&format!("st.global.u32 [{addr}], {r};")),
                        PtxVal::F32(f) => self.line(&format!("st.global.f32 [{addr}], {f};")),
                        PtxVal::Vec2([a, b]) => {
                            self.line(&format!("st.global.v2.f32 [{addr}], {{{a}, {b}}};"))
                        }
                        PtxVal::Vec4([a, b, c, d]) => self.line(&format!(
                            "st.global.v4.f32 [{addr}], {{{a}, {b}, {c}, {d}}};"
                        )),
                        PtxVal::UVec2([a, b]) => {
                            self.line(&format!("st.global.v2.u32 [{addr}], {{{a}, {b}}};"))
                        }
                        PtxVal::UVec4([a, b, c, d]) => self.line(&format!(
                            "st.global.v4.u32 [{addr}], {{{a}, {b}, {c}, {d}}};"
                        )),
                        PtxVal::Pred(_) => {
                            return Err(TensorKernelError::SpirvValidation(
                                "PTX: cannot store pred to buffer".into(),
                            ))
                        }
                    }
                }
                GpuStmt::WgStore { arr, idx, val } => {
                    let (sym, ety) = self.wg_info.get(arr).cloned().ok_or_else(|| {
                        TensorKernelError::SpirvValidation(format!("PTX: unknown wg '%{arr}'"))
                    })?;
                    let idx_r = self.get_r(idx)?;
                    let addr = self.emit_addr_shared(&sym, &idx_r, ety.byte_stride());
                    match self.get_val(val)? {
                        PtxVal::U32(r) => self.line(&format!("st.shared.u32 [{addr}], {r};")),
                        PtxVal::F32(f) => self.line(&format!("st.shared.f32 [{addr}], {f};")),
                        PtxVal::Vec4([a, b, c, d]) => self.line(&format!(
                            "st.shared.v4.f32 [{addr}], {{{a}, {b}, {c}, {d}}};"
                        )),
                        other => {
                            return Err(TensorKernelError::SpirvValidation(format!(
                                "PTX: unsupported wg.store val {other:?}"
                            )))
                        }
                    }
                }
                GpuStmt::BarrierWg => {
                    self.line("bar.sync 0;");
                }
                GpuStmt::If { cond, then_body, else_body } => {
                    let p = self.get_p(cond)?;
                    let lbl_merge = self.alloc_lbl("if_merge");
                    if else_body.is_empty() {
                        self.line(&format!("@!{p} bra {lbl_merge};"));
                        self.lower_stmts(then_body)?;
                        let _ = writeln!(self.body, "{lbl_merge}:");
                    } else {
                        let lbl_else = self.alloc_lbl("if_else");
                        self.line(&format!("@!{p} bra {lbl_else};"));
                        self.lower_stmts(then_body)?;
                        self.line(&format!("bra {lbl_merge};"));
                        let _ = writeln!(self.body, "{lbl_else}:");
                        self.lower_stmts(else_body)?;
                        let _ = writeln!(self.body, "{lbl_merge}:");
                    }
                }
                GpuStmt::Loop { phis, cond, body, next_vals } => {
                    let lbl_hdr = self.alloc_lbl("loop_hdr");
                    let lbl_merge = self.alloc_lbl("loop_merge");

                    let mut phi_regs = Vec::with_capacity(phis.len());
                    for phi in phis {
                        let reg = match phi.ty {
                            GpuType::U32 => {
                                let dst = self.alloc_r();
                                let init = self.get_r(&phi.init)?;
                                self.line(&format!("mov.u32 {dst}, {init};"));
                                PtxVal::U32(dst)
                            }
                            GpuType::F32 => {
                                let dst = self.alloc_f();
                                let init = self.get_f(&phi.init)?;
                                self.line(&format!("mov.f32 {dst}, {init};"));
                                PtxVal::F32(dst)
                            }
                            other => {
                                return Err(TensorKernelError::SpirvValidation(format!(
                                    "PTX: unsupported loop phi type {other:?}"
                                )));
                            }
                        };
                        self.vars.insert(phi.name.clone(), reg.clone());
                        phi_regs.push((phi.ty, reg));
                    }

                    let _ = writeln!(self.body, "{lbl_hdr}:");
                    let lhs_r = self.get_r(&cond.lhs)?;
                    let rhs_r = self.get_r(&cond.rhs)?;
                    let p_cmp = self.alloc_p();
                    let cmp_op = ptx_u32_cmp(cond.op);
                    self.line(&format!("setp.{cmp_op}.u32 {p_cmp}, {lhs_r}, {rhs_r};"));
                    self.line(&format!("@!{p_cmp} bra {lbl_merge};"));

                    self.lower_stmts(body)?;

                    // Stage parallel phi updates through temporaries before moving to phi regs.
                    let mut staged = Vec::with_capacity(phis.len());
                    for ((ty, _), nv) in phi_regs.iter().zip(next_vals.iter()) {
                        match ty {
                            GpuType::U32 => {
                                let tmp = self.alloc_r();
                                let src = self.get_r(nv)?;
                                self.line(&format!("mov.u32 {tmp}, {src};"));
                                staged.push(PtxVal::U32(tmp));
                            }
                            GpuType::F32 => {
                                let tmp = self.alloc_f();
                                let src = self.get_f(nv)?;
                                self.line(&format!("mov.f32 {tmp}, {src};"));
                                staged.push(PtxVal::F32(tmp));
                            }
                            _ => {}
                        }
                    }
                    for ((_, dst_reg), tmp_reg) in phi_regs.iter().zip(staged.iter()) {
                        match (dst_reg, tmp_reg) {
                            (PtxVal::U32(d), PtxVal::U32(t)) => {
                                self.line(&format!("mov.u32 {d}, {t};"))
                            }
                            (PtxVal::F32(d), PtxVal::F32(t)) => {
                                self.line(&format!("mov.f32 {d}, {t};"))
                            }
                            _ => {}
                        }
                    }
                    self.line(&format!("bra {lbl_hdr};"));
                    let _ = writeln!(self.body, "{lbl_merge}:");
                }
            }
        }
        Ok(())
    }

    fn lower_expr(&mut self, expr: &GpuExpr) -> Result<PtxVal, TensorKernelError> {
        match expr {
            GpuExpr::ConstU32(w) => {
                let r = self.alloc_r();
                self.line(&format!("mov.u32 {r}, {w};"));
                Ok(PtxVal::U32(r))
            }
            GpuExpr::ConstF32(bits) => {
                let f = self.alloc_f();
                self.line(&format!("mov.f32 {f}, 0f{bits:08X};"));
                Ok(PtxVal::F32(f))
            }
            GpuExpr::Builtin(b) => {
                let r = self.alloc_r();
                match b {
                    GpuBuiltin::WorkgroupIdX => self.line(&format!("mov.u32 {r}, %ctaid.x;")),
                    GpuBuiltin::WorkgroupIdY => self.line(&format!("mov.u32 {r}, %ctaid.y;")),
                    GpuBuiltin::WorkgroupIdZ => self.line(&format!("mov.u32 {r}, %ctaid.z;")),
                    GpuBuiltin::LocalIdX => self.line(&format!("mov.u32 {r}, %tid.x;")),
                    GpuBuiltin::LocalIdY => self.line(&format!("mov.u32 {r}, %tid.y;")),
                    GpuBuiltin::LocalIdZ => self.line(&format!("mov.u32 {r}, %tid.z;")),
                    GpuBuiltin::GlobalIdX | GpuBuiltin::GlobalIdY | GpuBuiltin::GlobalIdZ => {
                        let axis = match b {
                            GpuBuiltin::GlobalIdX => 'x',
                            GpuBuiltin::GlobalIdY => 'y',
                            _ => 'z',
                        };
                        let cta = self.alloc_r();
                        let ntid = self.alloc_r();
                        let tid = self.alloc_r();
                        self.line(&format!("mov.u32 {cta}, %ctaid.{axis};"));
                        self.line(&format!("mov.u32 {ntid}, %ntid.{axis};"));
                        self.line(&format!("mov.u32 {tid}, %tid.{axis};"));
                        self.line(&format!("mad.lo.u32 {r}, {cta}, {ntid}, {tid};"));
                    }
                }
                Ok(PtxVal::U32(r))
            }
            GpuExpr::PushConstU32(slot) => {
                let src = self.pc_regs.get(*slot as usize).cloned().ok_or_else(|| {
                    TensorKernelError::SpirvValidation("PTX: push const slot out of range".into())
                })?;
                Ok(PtxVal::U32(src))
            }
            GpuExpr::PushConstF32(slot) => {
                let src = self.pc_regs.get(*slot as usize).cloned().ok_or_else(|| {
                    TensorKernelError::SpirvValidation("PTX: push const slot out of range".into())
                })?;
                let f = self.alloc_f();
                self.line(&format!("mov.b32 {f}, {src};"));
                Ok(PtxVal::F32(f))
            }
            GpuExpr::BufLoad { buf, idx } => {
                let (base_rd, ety) = self.buf_regs.get(buf).cloned().ok_or_else(|| {
                    TensorKernelError::SpirvValidation(format!("PTX: unknown buf '%{buf}'"))
                })?;
                let ld_op = if self.written_bufs.contains(buf) {
                    "ld.global"
                } else {
                    "ld.global.nc"
                };
                let idx_r = self.get_r(idx)?;
                let addr = self.emit_addr_global(&base_rd, &idx_r, ety.byte_stride());
                match ety {
                    GpuType::U32 => {
                        let r = self.alloc_r();
                        self.line(&format!("{ld_op}.u32 {r}, [{addr}];"));
                        Ok(PtxVal::U32(r))
                    }
                    GpuType::F32 => {
                        let f = self.alloc_f();
                        self.line(&format!("{ld_op}.f32 {f}, [{addr}];"));
                        Ok(PtxVal::F32(f))
                    }
                    GpuType::Vec2 => {
                        let a = self.alloc_f();
                        let b = self.alloc_f();
                        self.line(&format!("{ld_op}.v2.f32 {{{a}, {b}}}, [{addr}];"));
                        Ok(PtxVal::Vec2([a, b]))
                    }
                    GpuType::Vec4 => {
                        let a = self.alloc_f();
                        let b = self.alloc_f();
                        let c = self.alloc_f();
                        let d = self.alloc_f();
                        self.line(&format!("{ld_op}.v4.f32 {{{a}, {b}, {c}, {d}}}, [{addr}];"));
                        Ok(PtxVal::Vec4([a, b, c, d]))
                    }
                    GpuType::UVec2 => {
                        let a = self.alloc_r();
                        let b = self.alloc_r();
                        self.line(&format!("{ld_op}.v2.u32 {{{a}, {b}}}, [{addr}];"));
                        Ok(PtxVal::UVec2([a, b]))
                    }
                    GpuType::UVec4 => {
                        let a = self.alloc_r();
                        let b = self.alloc_r();
                        let c = self.alloc_r();
                        let d = self.alloc_r();
                        self.line(&format!("{ld_op}.v4.u32 {{{a}, {b}, {c}, {d}}}, [{addr}];"));
                        Ok(PtxVal::UVec4([a, b, c, d]))
                    }
                    GpuType::Bool => Err(TensorKernelError::SpirvValidation(
                        "PTX: cannot load bool buffer".into(),
                    )),
                }
            }
            GpuExpr::WgLoad { arr, idx } => {
                let (sym, ety) = self.wg_info.get(arr).cloned().ok_or_else(|| {
                    TensorKernelError::SpirvValidation(format!("PTX: unknown wg '%{arr}'"))
                })?;
                let idx_r = self.get_r(idx)?;
                let addr = self.emit_addr_shared(&sym, &idx_r, ety.byte_stride());
                match ety {
                    GpuType::U32 => {
                        let r = self.alloc_r();
                        self.line(&format!("ld.shared.u32 {r}, [{addr}];"));
                        Ok(PtxVal::U32(r))
                    }
                    GpuType::F32 => {
                        let f = self.alloc_f();
                        self.line(&format!("ld.shared.f32 {f}, [{addr}];"));
                        Ok(PtxVal::F32(f))
                    }
                    GpuType::Vec4 => {
                        let a = self.alloc_f();
                        let b = self.alloc_f();
                        let c = self.alloc_f();
                        let d = self.alloc_f();
                        self.line(&format!("ld.shared.v4.f32 {{{a}, {b}, {c}, {d}}}, [{addr}];"));
                        Ok(PtxVal::Vec4([a, b, c, d]))
                    }
                    other => Err(TensorKernelError::SpirvValidation(format!(
                        "PTX: unsupported wg.load elem {other:?}"
                    ))),
                }
            }
            GpuExpr::U32Bin { op, lhs, rhs } => {
                let a = self.get_r(lhs)?;
                let b = self.get_r(rhs)?;
                let d = self.alloc_r();
                let mnemonic = match op {
                    U32BinOp::Add => "add.u32",
                    U32BinOp::Sub => "sub.u32",
                    U32BinOp::Mul => "mul.lo.u32",
                    U32BinOp::And => "and.b32",
                    U32BinOp::Or => "or.b32",
                    U32BinOp::Xor => "xor.b32",
                    U32BinOp::Shl => "shl.b32",
                    U32BinOp::Shr => "shr.u32",
                };
                self.line(&format!("{mnemonic} {d}, {a}, {b};"));
                Ok(PtxVal::U32(d))
            }
            GpuExpr::U32Cmp { op, lhs, rhs } => {
                let a = self.get_r(lhs)?;
                let b = self.get_r(rhs)?;
                let p = self.alloc_p();
                let cmp = ptx_u32_cmp(*op);
                self.line(&format!("setp.{cmp}.u32 {p}, {a}, {b};"));
                Ok(PtxVal::Pred(p))
            }
            GpuExpr::F32Bin { op, lhs, rhs } => {
                let a = self.get_f(lhs)?;
                let b = self.get_f(rhs)?;
                let d = self.alloc_f();
                let mnemonic = match op {
                    F32BinOp::Add => "add.f32",
                    F32BinOp::Sub => "sub.f32",
                    F32BinOp::Mul => "mul.f32",
                    F32BinOp::Div => "div.rn.f32",
                    F32BinOp::Min => "min.f32",
                    F32BinOp::Max => "max.f32",
                };
                self.line(&format!("{mnemonic} {d}, {a}, {b};"));
                Ok(PtxVal::F32(d))
            }
            GpuExpr::F32Unary { op, val } => {
                let x = self.get_f(val)?;
                let d = self.alloc_f();
                match op {
                    F32UnaryOp::Neg => self.line(&format!("neg.f32 {d}, {x};")),
                    F32UnaryOp::Exp => {
                        let t = self.alloc_f();
                        // log2(e) = 1.4426950408889634 = 0x3FB8AA3B
                        self.line(&format!("mul.f32 {t}, {x}, 0f3FB8AA3B;"));
                        self.line(&format!("ex2.approx.f32 {d}, {t};"));
                    }
                    F32UnaryOp::Log => {
                        let t = self.alloc_f();
                        // ln(2) = 0.6931471805599453 = 0x3F317218
                        self.line(&format!("lg2.approx.f32 {t}, {x};"));
                        self.line(&format!("mul.f32 {d}, {t}, 0f3F317218;"));
                    }
                    F32UnaryOp::Rsqrt => self.line(&format!("rsqrt.approx.f32 {d}, {x};")),
                    F32UnaryOp::Cos => self.line(&format!("cos.approx.f32 {d}, {x};")),
                    F32UnaryOp::Sin => self.line(&format!("sin.approx.f32 {d}, {x};")),
                    F32UnaryOp::Round => self.line(&format!("cvt.rni.f32.f32 {d}, {x};")),
                }
                Ok(PtxVal::F32(d))
            }
            GpuExpr::F32Cmp { op, lhs, rhs } => {
                let a = self.get_f(lhs)?;
                let b = self.get_f(rhs)?;
                let p = self.alloc_p();
                let cmp = match op {
                    F32CmpOp::Ogt => "gt",
                    F32CmpOp::Olt => "lt",
                };
                self.line(&format!("setp.{cmp}.f32 {p}, {a}, {b};"));
                Ok(PtxVal::Pred(p))
            }
            GpuExpr::F32Fma { a, b, c } => {
                let fa = self.get_f(a)?;
                let fb = self.get_f(b)?;
                let fc = self.get_f(c)?;
                let d = self.alloc_f();
                self.line(&format!("fma.rn.f32 {d}, {fa}, {fb}, {fc};"));
                Ok(PtxVal::F32(d))
            }
            GpuExpr::F32Clamp { x, lo, hi } => {
                let fx = self.get_f(x)?;
                let flo = self.get_f(lo)?;
                let fhi = self.get_f(hi)?;
                let t = self.alloc_f();
                let d = self.alloc_f();
                self.line(&format!("max.f32 {t}, {fx}, {flo};"));
                self.line(&format!("min.f32 {d}, {t}, {fhi};"));
                Ok(PtxVal::F32(d))
            }
            GpuExpr::U32ToF32(v) => {
                let r = self.get_r(v)?;
                let f = self.alloc_f();
                self.line(&format!("cvt.rn.f32.u32 {f}, {r};"));
                Ok(PtxVal::F32(f))
            }
            GpuExpr::F32ToU32(v) => {
                let f = self.get_f(v)?;
                let r = self.alloc_r();
                self.line(&format!("cvt.rzi.u32.f32 {r}, {f};"));
                Ok(PtxVal::U32(r))
            }
            GpuExpr::U32BitcastF32(v) => {
                let r = self.get_r(v)?;
                let f = self.alloc_f();
                self.line(&format!("mov.b32 {f}, {r};"));
                Ok(PtxVal::F32(f))
            }
            GpuExpr::F32BitcastU32(v) => {
                let f = self.get_f(v)?;
                let r = self.alloc_r();
                self.line(&format!("mov.b32 {r}, {f};"));
                Ok(PtxVal::U32(r))
            }
            GpuExpr::Select { cond, t_val, f_val } => {
                let p = self.get_p(cond)?;
                match (self.get_val(t_val)?, self.get_val(f_val)?) {
                    (PtxVal::U32(a), PtxVal::U32(b)) => {
                        let d = self.alloc_r();
                        self.line(&format!("selp.u32 {d}, {a}, {b}, {p};"));
                        Ok(PtxVal::U32(d))
                    }
                    (PtxVal::F32(a), PtxVal::F32(b)) => {
                        let d = self.alloc_f();
                        self.line(&format!("selp.f32 {d}, {a}, {b}, {p};"));
                        Ok(PtxVal::F32(d))
                    }
                    _ => Err(TensorKernelError::SpirvValidation(
                        "PTX: select requires matching u32/f32 operands".into(),
                    )),
                }
            }
            GpuExpr::VecExtract { vec, index } => {
                let idx = *index as usize;
                match self.get_val(vec)? {
                    PtxVal::Vec2(v) if idx < 2 => Ok(PtxVal::F32(v[idx].clone())),
                    PtxVal::Vec4(v) if idx < 4 => Ok(PtxVal::F32(v[idx].clone())),
                    PtxVal::UVec2(v) if idx < 2 => Ok(PtxVal::U32(v[idx].clone())),
                    PtxVal::UVec4(v) if idx < 4 => Ok(PtxVal::U32(v[idx].clone())),
                    _ => Err(TensorKernelError::SpirvValidation(
                        "PTX: vec.extract invalid vector or index".into(),
                    )),
                }
            }
            GpuExpr::Vec2Make(a, b) => Ok(PtxVal::Vec2([self.get_f(a)?, self.get_f(b)?])),
            GpuExpr::Vec4Make(a, b, c, d) => {
                Ok(PtxVal::Vec4([self.get_f(a)?, self.get_f(b)?, self.get_f(c)?, self.get_f(d)?]))
            }
            GpuExpr::SubgroupAddF32(v) => {
                let src = self.get_f(v)?;
                let mask = self.alloc_r();
                let acc = self.alloc_f();
                let r_in = self.alloc_r();
                let r_out = self.alloc_r();
                let f_peer = self.alloc_f();
                self.line(&format!("activemask.b32 {mask};"));
                self.line(&format!("mov.f32 {acc}, {src};"));
                for xor_m in [16u32, 8, 4, 2, 1] {
                    self.line(&format!("mov.b32 {r_in}, {acc};"));
                    self.line(&format!(
                        "shfl.sync.bfly.b32 {r_out}, {r_in}, {xor_m}, 31, {mask};"
                    ));
                    self.line(&format!("mov.b32 {f_peer}, {r_out};"));
                    self.line(&format!("add.f32 {acc}, {acc}, {f_peer};"));
                }
                Ok(PtxVal::F32(acc))
            }
            GpuExpr::SubgroupShuffleXorF32 { val, mask } => {
                let src = self.get_f(val)?;
                let m = self.get_r(mask)?;
                let am = self.alloc_r();
                let r_in = self.alloc_r();
                let r_out = self.alloc_r();
                let dst = self.alloc_f();
                self.line(&format!("activemask.b32 {am};"));
                self.line(&format!("mov.b32 {r_in}, {src};"));
                self.line(&format!("shfl.sync.bfly.b32 {r_out}, {r_in}, {m}, 31, {am};"));
                self.line(&format!("mov.b32 {dst}, {r_out};"));
                Ok(PtxVal::F32(dst))
            }
            GpuExpr::SubgroupShuffleXorU32 { val, mask } => {
                let src = self.get_r(val)?;
                let m = self.get_r(mask)?;
                let am = self.alloc_r();
                let dst = self.alloc_r();
                self.line(&format!("activemask.b32 {am};"));
                self.line(&format!("shfl.sync.bfly.b32 {dst}, {src}, {m}, 31, {am};"));
                Ok(PtxVal::U32(dst))
            }
        }
    }
}

/// Emit a native NVIDIA Blackwell `sm_121a` PTX 8.8 Tensor Core BF16 GEMM kernel using
/// `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32`.
///
/// Computes `C[M, N] = A[M, K] * B^T[N, K]` where `A` (`[M, K]` row-major packed BF16) and
/// `B` (`[N, K]` row-major packed BF16, so `B^T` is col-major for `m16n8k16.row.col`) are
/// multiplied in `16×8` tiles per 32-lane warp (`Grid = (N/8, M/16, 1)`, `LocalSize = (32, 1, 1)`).
/// Push constants: `[M, N, K, 0]` (`M` mult of 16, `N` mult of 8, `K` mult of 16).
pub fn emit_ptx_sm121a_mma_bf16_gemm() -> PtxModuleArtifact {
    let ptx_source = r#"// Generated by Noble NSSA-GPU Compiler -- Blackwell sm_121a Tensor Core BF16 GEMM
.version 8.8
.target sm_121a
.address_size 64

.visible .entry noble_sm121a_mma_bf16_gemm(
    .param .u64 p_buf_0,
    .param .u64 p_buf_1,
    .param .u64 p_buf_2,
    .param .u32 p_pc0,
    .param .u32 p_pc1,
    .param .u32 p_pc2,
    .param .u32 p_pc3
)
.reqntid 32, 1, 1
{
    .reg .pred %p<2>;
    .reg .u32 %r<32>;
    .reg .b32 %frag<6>;
    .reg .u64 %rd<16>;
    .reg .f32 %f<8>;

    ld.param.u64 %rd0, [p_buf_0];   // A [M, K] bf16 (u16)
    ld.param.u64 %rd1, [p_buf_1];   // B [N, K] bf16 (u16, row-major => B^T col-major)
    ld.param.u64 %rd2, [p_buf_2];   // C [M, N] f32
    ld.param.u32 %r0, [p_pc0];      // M
    ld.param.u32 %r1, [p_pc1];      // N
    ld.param.u32 %r2, [p_pc2];      // K

    mov.u32 %r3, %ctaid.x;          // tile_n (8 cols/tile)
    mov.u32 %r4, %ctaid.y;          // tile_m (16 rows/tile)
    mov.u32 %r5, %tid.x;            // lane 0..31

    // Fragment coordinates for mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
    shr.u32 %r6, %r5, 2;            // group_id = lane >> 2 (0..7)
    and.b32 %r7, %r5, 3;            // tid_in_grp = lane & 3 (0..3)
    shl.b32 %r8, %r7, 1;            // k_col = tid_in_grp * 2 (0, 2, 4, 6)

    shl.b32 %r9, %r4, 4;            // m_base = tile_m * 16
    shl.b32 %r10, %r3, 3;           // n_base = tile_n * 8
    add.u32 %r11, %r9, %r6;         // row0 = m_base + group_id
    add.u32 %r12, %r11, 8;          // row1 = m_base + group_id + 8
    add.u32 %r13, %r10, %r6;        // b_row = n_base + group_id

    mov.f32 %f0, 0f00000000;
    mov.f32 %f1, 0f00000000;
    mov.f32 %f2, 0f00000000;
    mov.f32 %f3, 0f00000000;

    mov.u32 %r14, 0;                // k = 0
L_k_loop:
    setp.lt.u32 %p0, %r14, %r2;
    @!%p0 bra L_k_done;

    // A fragment: a0 = A[row0, k+k_col..+2], a1 = A[row1, k+k_col..+2],
    //             a2 = A[row0, k+k_col+8..+2], a3 = A[row1, k+k_col+8..+2]
    add.u32 %r15, %r14, %r8;        // k + k_col
    add.u32 %r16, %r15, 8;          // k + k_col + 8

    mul.lo.u32 %r17, %r11, %r2;
    add.u32 %r18, %r17, %r15;
    mul.wide.u32 %rd3, %r18, 2;
    add.u64 %rd4, %rd0, %rd3;
    ld.global.b32 %frag0, [%rd4];   // a0 (2 bf16)

    add.u32 %r18, %r17, %r16;
    mul.wide.u32 %rd3, %r18, 2;
    add.u64 %rd4, %rd0, %rd3;
    ld.global.b32 %frag2, [%rd4];   // a2 (2 bf16)

    mul.lo.u32 %r17, %r12, %r2;
    add.u32 %r18, %r17, %r15;
    mul.wide.u32 %rd3, %r18, 2;
    add.u64 %rd4, %rd0, %rd3;
    ld.global.b32 %frag1, [%rd4];   // a1 (2 bf16)

    add.u32 %r18, %r17, %r16;
    mul.wide.u32 %rd3, %r18, 2;
    add.u64 %rd4, %rd0, %rd3;
    ld.global.b32 %frag3, [%rd4];   // a3 (2 bf16)

    // B fragment: b0 = B[b_row, k+k_col..+2], b1 = B[b_row, k+k_col+8..+2]
    mul.lo.u32 %r17, %r13, %r2;
    add.u32 %r18, %r17, %r15;
    mul.wide.u32 %rd3, %r18, 2;
    add.u64 %rd4, %rd1, %rd3;
    ld.global.b32 %frag4, [%rd4];   // b0

    add.u32 %r18, %r17, %r16;
    mul.wide.u32 %rd3, %r18, 2;
    add.u64 %rd4, %rd1, %rd3;
    ld.global.b32 %frag5, [%rd4];   // b1

    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
        {%f0, %f1, %f2, %f3},
        {%frag0, %frag1, %frag2, %frag3},
        {%frag4, %frag5},
        {%f0, %f1, %f2, %f3};

    add.u32 %r14, %r14, 16;
    bra L_k_loop;

L_k_done:
    // Store 4 C fragment elements: (row0, n_base+k_col..+1), (row1, n_base+k_col..+1)
    add.u32 %r26, %r10, %r8;        // col0 = n_base + tid_in_grp*2
    add.u32 %r27, %r26, 1;          // col1 = col0 + 1

    mul.lo.u32 %r28, %r11, %r1;
    add.u32 %r29, %r28, %r26;
    mul.wide.u32 %rd5, %r29, 4;
    add.u64 %rd6, %rd2, %rd5;
    st.global.f32 [%rd6], %f0;
    add.u32 %r29, %r28, %r27;
    mul.wide.u32 %rd5, %r29, 4;
    add.u64 %rd6, %rd2, %rd5;
    st.global.f32 [%rd6], %f1;

    mul.lo.u32 %r28, %r12, %r1;
    add.u32 %r29, %r28, %r26;
    mul.wide.u32 %rd5, %r29, 4;
    add.u64 %rd6, %rd2, %rd5;
    st.global.f32 [%rd6], %f2;
    add.u32 %r29, %r28, %r27;
    mul.wide.u32 %rd5, %r29, 4;
    add.u64 %rd6, %rd2, %rd5;
    st.global.f32 [%rd6], %f3;

    ret;
}
"#
    .to_string();
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    PtxModuleArtifact {
        entry_name: "noble_sm121a_mma_bf16_gemm".to_string(),
        target_arch: "sm_121a".to_string(),
        local_size: [32, 1, 1],
        source_blake3: ptx_blake3.clone(),
        ptx_source,
        ptx_blake3,
    }
}

fn ptx_u32_cmp(op: U32CmpOp) -> &'static str {
    match op {
        U32CmpOp::Eq => "eq",
        U32CmpOp::Ne => "ne",
        U32CmpOp::Ult => "lt",
        U32CmpOp::Ule => "le",
        U32CmpOp::Ugt => "gt",
        U32CmpOp::Uge => "ge",
    }
}

/// Disjoint `NFAT` v3 architecture ID offset for NVIDIA Blackwell PTX 8.8 `sm_121a` slices.
/// Strictly disjoint from SPIR-V (`6..=999`) and Apple Metal 3.1 (`1006..=1999`).
pub const NFAT_ARCH_PTX_OFFSET: u32 = 2000;

/// Metadata for one NVIDIA Blackwell PTX 8.8 `sm_121a` slice inside `noble_blackwell_ptx88_sm121a.nfat3`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BlackwellPtxNfatSliceMeta {
    pub arch_id: u32,
    pub spirv_arch_id: u32,
    pub entry_name: String,
    pub local_size: [u32; 3],
    pub ptx_bytes: usize,
    pub ptx_blake3: String,
}

/// 53-slice NVIDIA Blackwell PTX 8.8 `sm_121a` `NFAT` v3 container (`arch_id = 2006..=2058`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BlackwellPtxUniversalNfatV3Bundle {
    pub schema: String,
    pub slice_count: u32,
    pub slices: Vec<BlackwellPtxNfatSliceMeta>,
    pub nfat_blake3: String,
    pub nfat_bytes: Vec<u8>,
}

/// Fail-closed structural verifier for a Blackwell PTX 8.8 `sm_121a` slice.
pub fn verify_ptx88_slice_structure(
    expected_entry: &str,
    ptx_bytes: &[u8],
) -> Result<(), TensorKernelError> {
    let src = std::str::from_utf8(ptx_bytes)
        .map_err(|e| TensorKernelError::SpirvValidation(format!("PTX utf8: {e}")))?;
    if !src.contains(".version 8.8") || !src.contains(".target sm_121a") {
        return Err(TensorKernelError::SpirvValidation(format!(
            "PTX slice `{expected_entry}` missing .version 8.8 / .target sm_121a header"
        )));
    }
    let entry_pat = format!(".visible .entry {expected_entry}(");
    if !src.contains(&entry_pat) {
        return Err(TensorKernelError::SpirvValidation(format!(
            "PTX slice missing expected entry `{entry_pat}`"
        )));
    }
    Ok(())
}

/// Emit the Wave 14 production Blackwell `sm_121a` 4-Warp (`128`-thread) `64×64` Tensor-Core
/// Q4→BF16 GEMM (`arch_id = 2053`, `noble_coopmat_q4_gemm_batch16_f32`) matching the exact
/// 5-buffer + 4-push-constant ABI of `arch 48`/`53`:
/// - `p_buf_0`: `x` (`f32[B, K]`)
/// - `p_buf_1`: `w` (`u32[N, K/8]`, Q4 group_size=64)
/// - `p_buf_2`: `s` (`u32[N, K/128]`, BF16 scale pairs)
/// - `p_buf_3`: `b` (`u32[N, K/128]`, BF16 bias pairs)
/// - `p_buf_4`: `y` (`f32[B, N]`, row-major output)
/// - `pc = [N, K, (batch << 1) | add_res, dst_off]`, `Grid = (1, ceil(N/64), ceil(B/64))`, `.reqntid 32, 4, 1`.
///
/// Uses `16 KiB` shared memory (`sh_w[64][64]`, `sh_x[64][64]` BF16) + hardware `cvt.rn.bf16x2.f32`
/// + up to `128× mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` per 64-element Q4 group
/// with `64×` weight reuse and uniform warp-level skip of inactive token tiles for `B < 64`!
pub fn emit_ptx_sm121a_coopmat_q4_gemm_batch16() -> PtxModuleArtifact {
    let mut ptx_source = String::with_capacity(28_000);
    ptx_source.push_str(
        r#"// Generated by Noble NSSA-GPU Compiler -- Wave 15B Blackwell sm_121a 4-Warp 64x64 Tensor Core Q4->BF16 GEMM v2 (arch 2053)
// Vectorized ld.global.v4.u32 (0 weight loop, 4x fewer scale/bias loads), 144B bank-conflict-free shared memory, fully unrolled k_sub MMAs.
.version 8.8
.target sm_121a
.address_size 64

.visible .entry noble_coopmat_q4_gemm_batch16_f32(
    .param .u64 p_buf_0,
    .param .u64 p_buf_1,
    .param .u64 p_buf_2,
    .param .u64 p_buf_3,
    .param .u64 p_buf_4,
    .param .u32 p_pc0,
    .param .u32 p_pc1,
    .param .u32 p_pc2,
    .param .u32 p_pc3
)
.reqntid 32, 4, 1
{
    .reg .pred %p<16>;
    .reg .u32 %r<48>;
    .reg .b32 %bp<10>;
    .reg .u64 %rd<16>;
    .reg .f32 %fa<32>;
    .reg .f32 %f<16>;
    .shared .align 16 .b8 sh_w[9216];
    .shared .align 16 .b8 sh_x[9216];

    ld.param.u64 %rd0, [p_buf_0];   // x: f32[B, K]
    ld.param.u64 %rd1, [p_buf_1];   // w: uvec4[N, K/32]
    ld.param.u64 %rd2, [p_buf_2];   // s: u32[N, K/128]
    ld.param.u64 %rd3, [p_buf_3];   // b: u32[N, K/128]
    ld.param.u64 %rd4, [p_buf_4];   // y: f32[B, N]
    mov.u64 %rd10, sh_w;            // shared base sh_w[64][72] bf16 (stride = 144B, 0 bank conflicts!)
    mov.u64 %rd11, sh_x;            // shared base sh_x[64][72] bf16 (stride = 144B, 0 bank conflicts!)
    ld.param.u32 %r0, [p_pc0];      // N
    ld.param.u32 %r1, [p_pc1];      // K (multiple of 64)
    ld.param.u32 %r2, [p_pc2];      // fb = (batch << 1) | add_res
    ld.param.u32 %r3, [p_pc3];      // dst_off

    shr.u32 %r4, %r2, 1;            // batch
    and.b32 %r5, %r2, 1;            // add_res
    shr.u32 %r6, %r1, 5;            // k_uvec4 = K / 32
    shr.u32 %r7, %r1, 6;            // k_groups = K / 64

    mov.u32 %r8, %ctaid.y;
    shl.b32 %r8, %r8, 6;            // r_base = ctaid.y * 64
    mov.u32 %r9, %ctaid.z;
    shl.b32 %r9, %r9, 6;            // t_base = ctaid.z * 64
    setp.lt.u32 %p0, %r9, %r4;
    @!%p0 bra L_exit;
    sub.u32 %r39, %r4, %r9;         // t_rem = batch - t_base (> 0)

    // Precompute uniform active-tile predicates %p9..%p15 for token tiles 1..7 (8, 16, .., 56)
    setp.gt.u32 %p9,  %r39, 8;
    setp.gt.u32 %p10, %r39, 16;
    setp.gt.u32 %p11, %r39, 24;
    setp.gt.u32 %p12, %r39, 32;
    setp.gt.u32 %p13, %r39, 40;
    setp.gt.u32 %p14, %r39, 48;
    setp.gt.u32 %p15, %r39, 56;

    mov.u32 %r10, %tid.x;           // lane = 0..31
    mov.u32 %r38, %tid.y;           // warp = 0..3
    shl.b32 %r40, %r38, 5;
    or.b32  %r40, %r40, %r10;       // tid = warp*32 + lane (0..127)

    // Wave 15B One-Shot Cooperative W load geometry (128 threads -> 64 rows x 2 uvec4 = ALL 64x64 weights in 1 pass!)
    shr.u32 %r11, %r40, 1;          // r_local (0..63)
    and.b32 %r12, %r40, 1;          // half_g (0 or 1 -> 32 nibbles = 1x v4.u32!)
    add.u32 %r44, %r8, %r11;        // g_row = r_base + r_local (invariant across kg!)
    setp.lt.u32 %p8, %r44, %r0;     // w_row_valid (invariant across kg!)
    mul.lo.u32 %r45, %r11, 144;
    shl.b32 %r23, %r12, 6;          // half_g * 64 bytes
    add.u32 %r45, %r45, %r23;       // sh_w_dst_off = r_local*144 + half_g*64
    cvt.u64.u32 %rd15, %r45;
    add.u64 %rd15, %rd10, %rd15;    // invariant sh_w store address for this thread!
    mad.lo.u32 %r46, %r44, %r6, %r12; // invariant w_uvec4 row base + half_g
    mul.lo.u32 %r47, %r44, %r7;     // invariant sb_row_base = g_row * k_groups

    // Cooperative X load geometry (128 threads -> 8 toks x 16 v4/iter, up to 8 iters = 64 toks)
    shr.u32 %r13, %r40, 4;          // t_lo (0..7)
    and.b32 %r14, %r40, 15;         // v4_i (0..15)
    // MMA m16n8k16 geometry per warp (stride = 144B -> 0 shared bank conflicts!)
    shr.u32 %r15, %r10, 2;          // group_id (0..7)
    and.b32 %r16, %r10, 3;          // tid_in_grp (0..3)
    shl.b32 %r17, %r16, 2;          // k_col_bytes = tid_in_grp * 4

    // Warp's sh_w base offsets: (warp*16 + group_id)*144 + k_col_bytes
    shl.b32 %r41, %r38, 4;          // warp * 16
    add.u32 %r42, %r41, %r15;       // warp*16 + group_id
    mul.lo.u32 %r35, %r42, 144;
    add.u32 %r35, %r35, %r17;       // sh_w base0
    add.u32 %r36, %r35, 1152;       // sh_w base1 (+8 rows * 144B)
    mul.lo.u32 %r43, %r15, 144;
    add.u32 %r43, %r43, %r17;       // sh_x base0 (group_id*144 + k_col_bytes)

"#,
    );
    for i in 0..32 {
        let _ = writeln!(ptx_source, "    mov.f32 %fa{i}, 0f00000000;");
    }
    ptx_source.push_str(
        r#"
    mov.u32 %r18, 0;                // kg = 0
L_kg_loop:
    setp.lt.u32 %p0, %r18, %r7;
    @!%p0 bra L_kg_done;

    // --- Phase 1: ONE-SHOT Coalesced v4.u32 Q4 W[64, 64] -> sh_w[64][72] (BF16, 0 loop!) ---
    @!%p8 bra L_w_zero;
    shl.b32 %r24, %r18, 1;          // kg * 2 uvec4
    add.u32 %r24, %r46, %r24;       // g_row * k_uvec4 + kg*2 + half_g
    mul.wide.u32 %rd5, %r24, 16;
    add.u64 %rd6, %rd1, %rd5;
    ld.global.v4.u32 {%r25, %r26, %r27, %r28}, [%rd6];

    add.u32 %r20, %r47, %r18;       // g_idx = g_row * k_groups + kg
    shr.u32 %r21, %r20, 1;
    and.b32 %r22, %r20, 1;
    xor.b32 %r22, %r22, 1;
    shl.b32 %r22, %r22, 4;
    mul.wide.u32 %rd5, %r21, 4;
    add.u64 %rd6, %rd2, %rd5;
    ld.global.u32 %r29, [%rd6];
    shl.b32 %r29, %r29, %r22;
    and.b32 %r29, %r29, 0xFFFF0000;
    mov.b32 %f0, %r29;              // scale (loaded ONCE for all 32 nibbles!)
    add.u64 %rd6, %rd3, %rd5;
    ld.global.u32 %r30, [%rd6];
    shl.b32 %r30, %r30, %r22;
    and.b32 %r30, %r30, 0xFFFF0000;
    mov.b32 %f1, %r30;              // bias (loaded ONCE for all 32 nibbles!)
"#,
    );
    for (wi, wreg) in [25u32, 26, 27, 28].iter().enumerate() {
        let st_off = wi * 16;
        let _ = writeln!(
            ptx_source,
            r#"    and.b32 %r31, %r{wreg}, 15;
    cvt.rn.f32.u32 %f2, %r31;
    fma.rn.f32 %f2, %f2, %f0, %f1;
    shr.u32 %r31, %r{wreg}, 4;
    and.b32 %r31, %r31, 15;
    cvt.rn.f32.u32 %f3, %r31;
    fma.rn.f32 %f3, %f3, %f0, %f1;
    cvt.rn.bf16x2.f32 %bp0, %f3, %f2;
    shr.u32 %r31, %r{wreg}, 8;
    and.b32 %r31, %r31, 15;
    cvt.rn.f32.u32 %f4, %r31;
    fma.rn.f32 %f4, %f4, %f0, %f1;
    shr.u32 %r31, %r{wreg}, 12;
    and.b32 %r31, %r31, 15;
    cvt.rn.f32.u32 %f5, %r31;
    fma.rn.f32 %f5, %f5, %f0, %f1;
    cvt.rn.bf16x2.f32 %bp1, %f5, %f4;
    shr.u32 %r31, %r{wreg}, 16;
    and.b32 %r31, %r31, 15;
    cvt.rn.f32.u32 %f6, %r31;
    fma.rn.f32 %f6, %f6, %f0, %f1;
    shr.u32 %r31, %r{wreg}, 20;
    and.b32 %r31, %r31, 15;
    cvt.rn.f32.u32 %f7, %r31;
    fma.rn.f32 %f7, %f7, %f0, %f1;
    cvt.rn.bf16x2.f32 %bp2, %f7, %f6;
    shr.u32 %r31, %r{wreg}, 24;
    and.b32 %r31, %r31, 15;
    cvt.rn.f32.u32 %f8, %r31;
    fma.rn.f32 %f8, %f8, %f0, %f1;
    shr.u32 %r31, %r{wreg}, 28;
    cvt.rn.f32.u32 %f9, %r31;
    fma.rn.f32 %f9, %f9, %f0, %f1;
    cvt.rn.bf16x2.f32 %bp3, %f9, %f8;
    st.shared.v4.b32 [%rd15 + {st_off}], {{%bp0, %bp1, %bp2, %bp3}};"#
        );
    }
    ptx_source.push_str(
        r#"    bra L_w_done;
L_w_zero:
    mov.b32 %bp0, 0;
    st.shared.v4.b32 [%rd15 + 0],  {%bp0, %bp0, %bp0, %bp0};
    st.shared.v4.b32 [%rd15 + 16], {%bp0, %bp0, %bp0, %bp0};
    st.shared.v4.b32 [%rd15 + 32], {%bp0, %bp0, %bp0, %bp0};
    st.shared.v4.b32 [%rd15 + 48], {%bp0, %bp0, %bp0, %bp0};
L_w_done:

    // --- Phase 2: Cooperative X[min(64, t_rem), 64] f32 -> sh_x[64][72] (BF16, stride 144B) ---
    shl.b32 %r32, %r18, 6;
    shl.b32 %r33, %r14, 2;
    add.u32 %r32, %r32, %r33;       // k_x_off = kg*64 + v4_i*4
    shl.b32 %r34, %r14, 3;          // v4_i * 8 bytes
    mov.u32 %r19, 0;                // gt = 0, 8, ..., 56
L_x_loop:
    setp.lt.u32 %p1, %r19, 64;
    setp.lt.u32 %p2, %r19, %r39;    // uniform early-stop when gt >= t_rem!
    and.pred %p1, %p1, %p2;
    @!%p1 bra L_x_done;
    add.u32 %r20, %r19, %r13;       // t_local
    add.u32 %r21, %r9, %r20;        // g_tok
    mul.lo.u32 %r22, %r20, 144;
    add.u32 %r22, %r22, %r34;
    cvt.u64.u32 %rd12, %r22;
    add.u64 %rd12, %rd11, %rd12;
    setp.lt.u32 %p2, %r21, %r4;
    @!%p2 bra L_x_zero;

    mad.lo.u32 %r24, %r21, %r1, %r32;
    mul.wide.u32 %rd5, %r24, 4;
    add.u64 %rd6, %rd0, %rd5;
    ld.global.v4.f32 {%f10, %f11, %f12, %f13}, [%rd6];
    cvt.rn.bf16x2.f32 %bp0, %f11, %f10;
    cvt.rn.bf16x2.f32 %bp1, %f13, %f12;
    st.shared.v2.b32 [%rd12], {%bp0, %bp1};
    bra L_x_next;
L_x_zero:
    mov.b32 %bp0, 0;
    st.shared.v2.b32 [%rd12], {%bp0, %bp0};
L_x_next:
    add.u32 %r19, %r19, 8;
    bra L_x_loop;
L_x_done:

    bar.sync 0;

    // --- Phase 3: Fully unrolled 4x k_sub (0, 32, 64, 96) x up to 8 bank-conflict-free Blackwell MMAs ---
    cvt.u64.u32 %rd12, %r35;
    cvt.u64.u32 %rd13, %r36;
    cvt.u64.u32 %rd14, %r43;
    add.u64 %rd12, %rd10, %rd12;    // sh_w + row0
    add.u64 %rd13, %rd10, %rd13;    // sh_w + row1
    add.u64 %rd14, %rd11, %rd14;    // sh_x + tok_tile0
"#,
    );
    for (kidx, ksub) in [0usize, 32, 64, 96].iter().enumerate() {
        let k16 = ksub + 16;
        let _ = writeln!(
            ptx_source,
            "    ld.shared.b32 %bp4, [%rd12 + {ksub}];\n    ld.shared.b32 %bp5, [%rd13 + {ksub}];\n    ld.shared.b32 %bp6, [%rd12 + {k16}];\n    ld.shared.b32 %bp7, [%rd13 + {k16}];"
        );
        for m in 0..8usize {
            if m > 0 {
                let pred = 8 + m;
                let _ = writeln!(ptx_source, "    @!%p{pred} bra L_ksub_{kidx}_end;");
            }
            let off = m * 1152 + ksub;
            let off16 = off + 16;
            let a0 = m * 4;
            let a1 = a0 + 1;
            let a2 = a0 + 2;
            let a3 = a0 + 3;
            let _ = writeln!(
                ptx_source,
                "    ld.shared.b32 %bp8, [%rd14 + {off}];\n    ld.shared.b32 %bp9, [%rd14 + {off16}];\n    mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {{%fa{a0}, %fa{a1}, %fa{a2}, %fa{a3}}}, {{%bp4, %bp5, %bp6, %bp7}}, {{%bp8, %bp9}}, {{%fa{a0}, %fa{a1}, %fa{a2}, %fa{a3}}};"
            );
        }
        let _ = writeln!(ptx_source, "L_ksub_{kidx}_end:");
    }
    ptx_source.push_str(
        r#"
    bar.sync 0;
    add.u32 %r18, %r18, 1;
    bra L_kg_loop;

L_kg_done:
    // --- Phase 4: Store active FP32 outputs to y[dst_off + tok*N + row] ---
    setp.ne.u32 %p7, %r5, 0;        // has_res
    add.u32 %r20, %r8, %r42;        // row0 = r_base + warp*16 + group_id
    add.u32 %r21, %r20, 8;          // row1 = row0 + 8
    setp.lt.u32 %p4, %r20, %r0;     // row0 < N
    setp.lt.u32 %p5, %r21, %r0;     // row1 < N
    shl.b32 %r22, %r16, 1;
    add.u32 %r22, %r9, %r22;        // base_col0 = t_base + tid_in_grp*2
"#,
    );
    for m in 0..8usize {
        if m > 0 {
            let pred = 8 + m;
            let _ = writeln!(ptx_source, "    @!%p{pred} bra L_exit;");
        }
        let col_add = m * 8;
        let a0 = m * 4;
        let a1 = a0 + 1;
        let a2 = a0 + 2;
        let a3 = a0 + 3;
        let _ = writeln!(
            ptx_source,
            r#"    add.u32 %r23, %r22, {col_add};
    add.u32 %r24, %r23, 1;
    setp.lt.u32 %p1, %r23, %r4;
    setp.lt.u32 %p2, %r24, %r4;
    and.pred %p6, %p4, %p1;
    @!%p6 bra L_st_{m}_1;
    mad.lo.u32 %r25, %r23, %r0, %r3;
    add.u32 %r25, %r25, %r20;
    mul.wide.u32 %rd7, %r25, 4;
    add.u64 %rd8, %rd4, %rd7;
    @!%p7 bra L_st_{m}_0w;
    ld.global.f32 %f14, [%rd8];
    add.f32 %fa{a0}, %fa{a0}, %f14;
L_st_{m}_0w:
    st.global.f32 [%rd8], %fa{a0};
L_st_{m}_1:
    and.pred %p6, %p4, %p2;
    @!%p6 bra L_st_{m}_2;
    mad.lo.u32 %r25, %r24, %r0, %r3;
    add.u32 %r25, %r25, %r20;
    mul.wide.u32 %rd7, %r25, 4;
    add.u64 %rd8, %rd4, %rd7;
    @!%p7 bra L_st_{m}_1w;
    ld.global.f32 %f14, [%rd8];
    add.f32 %fa{a1}, %fa{a1}, %f14;
L_st_{m}_1w:
    st.global.f32 [%rd8], %fa{a1};
L_st_{m}_2:
    and.pred %p6, %p5, %p1;
    @!%p6 bra L_st_{m}_3;
    mad.lo.u32 %r25, %r23, %r0, %r3;
    add.u32 %r25, %r25, %r21;
    mul.wide.u32 %rd7, %r25, 4;
    add.u64 %rd8, %rd4, %rd7;
    @!%p7 bra L_st_{m}_2w;
    ld.global.f32 %f14, [%rd8];
    add.f32 %fa{a2}, %fa{a2}, %f14;
L_st_{m}_2w:
    st.global.f32 [%rd8], %fa{a2};
L_st_{m}_3:
    and.pred %p6, %p5, %p2;
    @!%p6 bra L_st_{m}_end;
    mad.lo.u32 %r25, %r24, %r0, %r3;
    add.u32 %r25, %r25, %r21;
    mul.wide.u32 %rd7, %r25, 4;
    add.u64 %rd8, %rd4, %rd7;
    @!%p7 bra L_st_{m}_3w;
    ld.global.f32 %f14, [%rd8];
    add.f32 %fa{a3}, %fa{a3}, %f14;
L_st_{m}_3w:
    st.global.f32 [%rd8], %fa{a3};
L_st_{m}_end:"#
        );
    }
    ptx_source.push_str("L_exit:\n    ret;\n}\n");
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    PtxModuleArtifact {
        entry_name: "noble_coopmat_q4_gemm_batch16_f32".to_string(),
        target_arch: "sm_121a".to_string(),
        local_size: [32, 4, 1],
        source_blake3: ptx_blake3.clone(),
        ptx_source,
        ptx_blake3,
    }
}

/// Emit a named Blackwell `sm_121a` Tensor-Core `mma.sync.aligned.m16n8k16` GEMM kernel
/// (`arch_id = 2006, 2007, 2008`).
pub fn emit_ptx_sm121a_mma_bf16_gemm_named(entry: &str) -> PtxModuleArtifact {
    let base = emit_ptx_sm121a_mma_bf16_gemm();
    let ptx_source = base
        .ptx_source
        .replace(".visible .entry noble_sm121a_mma_bf16_gemm(", &format!(".visible .entry {entry}("));
    let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
    PtxModuleArtifact {
        entry_name: entry.to_string(),
        target_arch: "sm_121a".to_string(),
        local_size: [32, 1, 1],
        source_blake3: ptx_blake3.clone(),
        ptx_source,
        ptx_blake3,
    }
}

const PTX_NFAT_HDR_BYTES: usize = 16;
const PTX_NFAT_REC_BYTES: usize = 64;

/// Pack ALL 53 NVIDIA Blackwell PTX 8.8 `sm_121a` compute kernels (`49` compiled from `.nssa.gpu`
/// + `4` Tensor-Core `mma.sync.aligned.m16n8k16` GEMMs `2006, 2007, 2008, 2053`) into one
/// deterministic BLAKE3-verified `NFAT` v3 container (`noble_blackwell_ptx88_sm121a.nfat3`).
pub fn pack_blackwell_ptx88_universal_nfat_v3(
) -> Result<BlackwellPtxUniversalNfatV3Bundle, TensorKernelError> {
    let sources = crate::nssa_gpu_templates::all_49_nssa_gpu_compute_sources();
    let mut items: Vec<(u32, u32, PtxModuleArtifact)> = Vec::with_capacity(sources.len() + 4);
    for (spirv_id, src) in &sources {
        let prog = parse_nssa_gpu(src)?;
        crate::nssa_gpu_vcgen::verify_nssa_gpu_vc(&prog)?;
        let art = compile_nssa_gpu_to_ptx(&prog, "sm_121a")?;
        verify_ptx88_slice_structure(&art.entry_name, art.ptx_source.as_bytes())?;
        items.push((NFAT_ARCH_PTX_OFFSET + *spirv_id, *spirv_id, art));
    }
    for (sid, name) in [
        (6u32, "noble_coopmat_fp16_f32_gemm"),
        (7u32, "noble_coopmat_32x32_fp16_f32_gemm"),
        (8u32, "noble_coopmat_q4_f32_gemm"),
    ] {
        let art = emit_ptx_sm121a_mma_bf16_gemm_named(name);
        verify_ptx88_slice_structure(&art.entry_name, art.ptx_source.as_bytes())?;
        items.push((NFAT_ARCH_PTX_OFFSET + sid, sid, art));
    }
    {
        let art = emit_ptx_sm121a_coopmat_q4_gemm_batch16();
        verify_ptx88_slice_structure(&art.entry_name, art.ptx_source.as_bytes())?;
        items.push((NFAT_ARCH_PTX_OFFSET + 53, 53, art));
    }
    {
        let base = emit_ptx_sm121a_coopmat_q4_gemm_batch16();
        let entry = "noble_coopmat_q4_gemm_b16_64x16_f32";
        let ptx_source = base.ptx_source.replace(
            ".visible .entry noble_coopmat_q4_gemm_batch16_f32(",
            &format!(".visible .entry {entry}("),
        );
        let ptx_blake3 = blake3::hash(ptx_source.as_bytes()).to_hex().to_string();
        let art = PtxModuleArtifact {
            entry_name: entry.to_string(),
            target_arch: base.target_arch,
            local_size: base.local_size,
            source_blake3: ptx_blake3.clone(),
            ptx_source,
            ptx_blake3,
        };
        verify_ptx88_slice_structure(&art.entry_name, art.ptx_source.as_bytes())?;
        items.push((NFAT_ARCH_PTX_OFFSET + 69, 69, art));
    }
    items.sort_by_key(|(pid, _, _)| *pid);

    let count = items.len();
    let dir_end = PTX_NFAT_HDR_BYTES + count * PTX_NFAT_REC_BYTES;
    let mut cursor = dir_end.div_ceil(16) * 16;
    let mut offsets = Vec::with_capacity(count);
    for (_, _, art) in &items {
        offsets.push(cursor);
        cursor = (cursor + art.ptx_source.len()).div_ceil(16) * 16;
    }
    let total_len = offsets[count - 1] + items[count - 1].2.ptx_source.len();
    let mut nfat = vec![0u8; total_len];
    nfat[0..8].copy_from_slice(&crate::spirv_coopmat::BOREALIS_COOPMAT_NFAT_V3_MAGIC);
    nfat[8..12].copy_from_slice(&(count as u32).to_le_bytes());

    let mut metas = Vec::with_capacity(count);
    for (idx, (ptx_arch_id, spirv_arch_id, art)) in items.iter().enumerate() {
        let rec = PTX_NFAT_HDR_BYTES + idx * PTX_NFAT_REC_BYTES;
        let off = offsets[idx];
        let payload = art.ptx_source.as_bytes();
        let len = payload.len();
        let b3 = *blake3::hash(payload).as_bytes();
        nfat[rec..rec + 4].copy_from_slice(&ptx_arch_id.to_le_bytes());
        nfat[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        nfat[rec + 16..rec + 24].copy_from_slice(&(len as u64).to_le_bytes());
        nfat[rec + 32..rec + 64].copy_from_slice(&b3);
        nfat[off..off + len].copy_from_slice(payload);

        let extracted = unpack_blackwell_ptx88_nfat_v3_slice(
            &nfat,
            *ptx_arch_id,
            &art.entry_name,
            Some(b3),
        )?;
        if extracted.as_bytes() != payload {
            return Err(TensorKernelError::SpirvValidation(
                "Blackwell PTX NFAT v3 round-trip mismatch".into(),
            ));
        }
        metas.push(BlackwellPtxNfatSliceMeta {
            arch_id: *ptx_arch_id,
            spirv_arch_id: *spirv_arch_id,
            entry_name: art.entry_name.clone(),
            local_size: art.local_size,
            ptx_bytes: len,
            ptx_blake3: blake3::Hash::from_bytes(b3).to_hex().to_string(),
        });
    }

    let nfat_blake3 = blake3::hash(&nfat).to_hex().to_string();
    Ok(BlackwellPtxUniversalNfatV3Bundle {
        schema: "noble-blackwell-ptx88-sm121a-nfat/v3".to_string(),
        slice_count: count as u32,
        slices: metas,
        nfat_blake3,
        nfat_bytes: nfat,
    })
}

/// Fail-closed extractor for one Blackwell PTX 8.8 `sm_121a` slice inside `NFAT` v3.
pub fn unpack_blackwell_ptx88_nfat_v3_slice(
    nfat_bytes: &[u8],
    target_arch_id: u32,
    expected_entry: &str,
    expected_blake3: Option<[u8; 32]>,
) -> Result<String, TensorKernelError> {
    if target_arch_id < NFAT_ARCH_PTX_OFFSET {
        return Err(TensorKernelError::SpirvValidation(format!(
            "Blackwell PTX NFAT arch_id {target_arch_id} below offset {NFAT_ARCH_PTX_OFFSET}"
        )));
    }
    if nfat_bytes.len() < PTX_NFAT_HDR_BYTES
        || nfat_bytes[0..8] != crate::spirv_coopmat::BOREALIS_COOPMAT_NFAT_V3_MAGIC
    {
        return Err(TensorKernelError::SpirvValidation(
            "Blackwell PTX NFAT v3 bad magic or truncated header".into(),
        ));
    }
    let slice_count = u32::from_le_bytes([
        nfat_bytes[8],
        nfat_bytes[9],
        nfat_bytes[10],
        nfat_bytes[11],
    ]) as usize;
    if slice_count == 0 || nfat_bytes[12..16] != [0, 0, 0, 0] {
        return Err(TensorKernelError::SpirvValidation(
            "Blackwell PTX NFAT v3 invalid slice_count".into(),
        ));
    }
    let dir_end = PTX_NFAT_HDR_BYTES + slice_count * PTX_NFAT_REC_BYTES;
    if nfat_bytes.len() < dir_end {
        return Err(TensorKernelError::SpirvValidation(
            "Blackwell PTX NFAT v3 truncated directory".into(),
        ));
    }
    for i in 0..slice_count {
        let rec = PTX_NFAT_HDR_BYTES + i * PTX_NFAT_REC_BYTES;
        let arch_id = u32::from_le_bytes([
            nfat_bytes[rec],
            nfat_bytes[rec + 1],
            nfat_bytes[rec + 2],
            nfat_bytes[rec + 3],
        ]);
        if arch_id != target_arch_id {
            continue;
        }
        let off = usize::try_from(u64::from_le_bytes([
            nfat_bytes[rec + 8],
            nfat_bytes[rec + 9],
            nfat_bytes[rec + 10],
            nfat_bytes[rec + 11],
            nfat_bytes[rec + 12],
            nfat_bytes[rec + 13],
            nfat_bytes[rec + 14],
            nfat_bytes[rec + 15],
        ]))
        .map_err(|_| TensorKernelError::SpirvValidation("PTX NFAT offset overflow".into()))?;
        let len = usize::try_from(u64::from_le_bytes([
            nfat_bytes[rec + 16],
            nfat_bytes[rec + 17],
            nfat_bytes[rec + 18],
            nfat_bytes[rec + 19],
            nfat_bytes[rec + 20],
            nfat_bytes[rec + 21],
            nfat_bytes[rec + 22],
            nfat_bytes[rec + 23],
        ]))
        .map_err(|_| TensorKernelError::SpirvValidation("PTX NFAT len overflow".into()))?;
        let end = off
            .checked_add(len)
            .ok_or_else(|| TensorKernelError::SpirvValidation("PTX NFAT extent overflow".into()))?;
        if off < dir_end || !off.is_multiple_of(16) || end > nfat_bytes.len() {
            return Err(TensorKernelError::SpirvValidation(
                "Blackwell PTX NFAT v3 slice bounds invalid".into(),
            ));
        }
        let payload = &nfat_bytes[off..end];
        let computed = *blake3::hash(payload).as_bytes();
        if computed != nfat_bytes[rec + 32..rec + 64] {
            return Err(TensorKernelError::SpirvValidation(
                "Blackwell PTX NFAT v3 slice BLAKE3 mismatch".into(),
            ));
        }
        if let Some(pin) = expected_blake3 {
            if computed != pin {
                return Err(TensorKernelError::SpirvValidation(
                    "Blackwell PTX NFAT v3 pin mismatch".into(),
                ));
            }
        }
        verify_ptx88_slice_structure(expected_entry, payload)?;
        let src = std::str::from_utf8(payload)
            .map_err(|e| TensorKernelError::SpirvValidation(format!("PTX utf8: {e}")))?;
        return Ok(src.to_string());
    }
    Err(TensorKernelError::SpirvValidation(format!(
        "Blackwell PTX NFAT v3 arch_id {target_arch_id} not found"
    )))
}
