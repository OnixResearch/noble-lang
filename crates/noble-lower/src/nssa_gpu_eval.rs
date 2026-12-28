#![forbid(unsafe_code)]
//! Deterministic Workgroup-Level CPU Reference Interpreter for `NSSA-GPU` (`.nssa`).
//!
//! Strictly out of the TCB (`noble-lower`). Directly executes any parsed and statically
//! verified [`NssaGpuProgram`] across `(grid_x, grid_y, grid_z)` workgroups and
//! `(local_x, local_y, local_z)` threads with:
//! - exact little-endian storage buffer semantics (`f32`, `u32`, `vec2`, `vec4`, `uvec2`, `uvec4`),
//! - per-workgroup shared memory (`wg<ty>[N]`),
//! - workgroup control barriers (`gpu.barrier.wg`) with fail-closed divergence detection, and
//! - 32-lane subgroup collectives (`subgroup.add.f32`, `subgroup.shuffle_xor.f32`).
//!
//! Used for differential translation validation of production `.nssa` GPU kernels against
//! pure-Rust mathematical specifications before emitting SPIR-V 1.5 and PTX 8.5 `sm_121a`.

use std::collections::BTreeMap;

use crate::nssa_gpu_ir::{
    F32BinOp, F32CmpOp, F32UnaryOp, GpuBuiltin, GpuExpr, GpuStmt, GpuType, NssaGpuProgram,
    U32BinOp, U32CmpOp,
};
use crate::tensor_kernels::TensorKernelError;

/// Raw little-endian byte buffer representing a Vulkan/CUDA GPU storage buffer binding.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GpuEvalBuffer(pub Vec<u8>);

impl GpuEvalBuffer {
    fn from_le_words<T: Copy>(vals: &[T], to_le: impl Fn(T) -> [u8; 4]) -> Self {
        let mut bytes = Vec::with_capacity(vals.len() * 4);
        for &v in vals {
            bytes.extend_from_slice(&to_le(v));
        }
        Self(bytes)
    }

    fn to_le_words<T>(&self, from_le: impl Fn([u8; 4]) -> T) -> Vec<T> {
        self.0
            .chunks_exact(4)
            .map(|c| from_le([c[0], c[1], c[2], c[3]]))
            .collect()
    }

    /// Construct a storage buffer from an `f32` slice.
    pub fn from_f32(vals: &[f32]) -> Self {
        Self::from_le_words(vals, f32::to_le_bytes)
    }

    /// Construct a storage buffer from a `u32` slice.
    pub fn from_u32(vals: &[u32]) -> Self {
        Self::from_le_words(vals, u32::to_le_bytes)
    }

    /// Allocate a zeroed storage buffer of `num_words` 32-bit words.
    pub fn zeroed_words(num_words: usize) -> Self {
        Self(vec![0u8; num_words * 4])
    }

    /// Interpret the buffer contents as `f32` elements.
    pub fn to_f32(&self) -> Vec<f32> {
        self.to_le_words(f32::from_le_bytes)
    }

    /// Interpret the buffer contents as `u32` elements.
    pub fn to_u32(&self) -> Vec<u32> {
        self.to_le_words(u32::from_le_bytes)
    }
}

#[derive(Clone, Copy, Debug)]
enum Val {
    Bool(bool),
    U32(u32),
    F32(f32),
    Vec2([f32; 2]),
    Vec4([f32; 4]),
    UVec2([u32; 2]),
    UVec4([u32; 4]),
}

impl Default for Val {
    fn default() -> Self {
        Self::U32(0)
    }
}

impl Val {
    fn as_bool(self) -> Result<bool, TensorKernelError> {
        match self {
            Self::Bool(b) => Ok(b),
            _ => Err(eval_err("expected bool register value")),
        }
    }

    fn as_u32(self) -> Result<u32, TensorKernelError> {
        match self {
            Self::U32(v) => Ok(v),
            _ => Err(eval_err("expected u32 register value")),
        }
    }

    fn as_f32(self) -> Result<f32, TensorKernelError> {
        match self {
            Self::F32(v) => Ok(v),
            _ => Err(eval_err("expected f32 register value")),
        }
    }
}

#[derive(Clone, Debug)]
enum EvalOp {
    ConstU32 {
        dst: usize,
        val: u32,
    },
    ConstF32 {
        dst: usize,
        val: f32,
    },
    Builtin {
        dst: usize,
        b: GpuBuiltin,
    },
    PushConstU32 {
        dst: usize,
        slot: usize,
    },
    PushConstF32 {
        dst: usize,
        slot: usize,
    },
    BufLoad {
        dst: usize,
        binding: usize,
        ty: GpuType,
        idx: usize,
    },
    BufStore {
        binding: usize,
        ty: GpuType,
        idx: usize,
        val: usize,
    },
    WgLoad {
        dst: usize,
        wg_idx: usize,
        ty: GpuType,
        idx: usize,
    },
    WgStore {
        wg_idx: usize,
        ty: GpuType,
        idx: usize,
        val: usize,
    },
    U32Bin {
        dst: usize,
        op: U32BinOp,
        lhs: usize,
        rhs: usize,
    },
    U32Cmp {
        dst: usize,
        op: U32CmpOp,
        lhs: usize,
        rhs: usize,
    },
    F32Bin {
        dst: usize,
        op: F32BinOp,
        lhs: usize,
        rhs: usize,
    },
    F32Unary {
        dst: usize,
        op: F32UnaryOp,
        val: usize,
    },
    F32Cmp {
        dst: usize,
        op: F32CmpOp,
        lhs: usize,
        rhs: usize,
    },
    F32Fma {
        dst: usize,
        a: usize,
        b: usize,
        c: usize,
    },
    F32Clamp {
        dst: usize,
        x: usize,
        lo: usize,
        hi: usize,
    },
    U32ToF32 {
        dst: usize,
        src: usize,
    },
    F32ToU32 {
        dst: usize,
        src: usize,
    },
    U32BitcastF32 {
        dst: usize,
        src: usize,
    },
    F32BitcastU32 {
        dst: usize,
        src: usize,
    },
    Select {
        dst: usize,
        cond: usize,
        t_val: usize,
        f_val: usize,
    },
    VecExtract {
        dst: usize,
        vec: usize,
        index: usize,
    },
    Vec2Make {
        dst: usize,
        a: usize,
        b: usize,
    },
    Vec4Make {
        dst: usize,
        a: usize,
        b: usize,
        c: usize,
        d: usize,
    },
    Move {
        dst: usize,
        src: usize,
    },
    BranchIfFalse {
        cond: usize,
        target: usize,
    },
    BranchIfU32CmpFalse {
        op: U32CmpOp,
        lhs: usize,
        rhs: usize,
        target: usize,
    },
    Jump {
        target: usize,
    },
    BarrierWg,
    SubgroupAddF32 {
        dst: usize,
        src: usize,
    },
    SubgroupShuffleXorF32 {
        dst: usize,
        src: usize,
        mask: usize,
    },
    SubgroupShuffleXorU32 {
        dst: usize,
        src: usize,
        mask: usize,
    },
    Halt,
}

struct Lowerer {
    buf_map: BTreeMap<String, (usize, GpuType)>,
    wg_map: BTreeMap<String, (usize, GpuType)>,
    reg_map: BTreeMap<String, usize>,
    next_reg: usize,
    ops: Vec<EvalOp>,
}

impl Lowerer {
    fn alloc_reg(&mut self) -> usize {
        let r = self.next_reg;
        self.next_reg += 1;
        r
    }

    fn def_reg(&mut self, name: &str) -> usize {
        let r = self.alloc_reg();
        self.reg_map.insert(name.to_string(), r);
        r
    }

    fn get_reg(&self, name: &str) -> Result<usize, TensorKernelError> {
        self.reg_map
            .get(name)
            .copied()
            .ok_or_else(|| eval_err(&format!("unknown register '%{name}'")))
    }

    fn lower_stmts(&mut self, stmts: &[GpuStmt]) -> Result<(), TensorKernelError> {
        for stmt in stmts {
            match stmt {
                GpuStmt::Assign { dst, expr } => {
                    let d = self.def_reg(dst);
                    self.lower_expr(d, expr)?;
                }
                GpuStmt::BufStore { buf, idx, val } => {
                    let (binding, ty) = self.lookup_mem(&self.buf_map, buf, "buffer")?;
                    let (idx_r, val_r) = self.get_reg_pair(idx, val)?;
                    self.ops.push(EvalOp::BufStore {
                        binding,
                        ty,
                        idx: idx_r,
                        val: val_r,
                    });
                }
                GpuStmt::WgStore { arr, idx, val } => {
                    let (wg_idx, ty) = self.lookup_mem(&self.wg_map, arr, "wg array")?;
                    let (idx_r, val_r) = self.get_reg_pair(idx, val)?;
                    self.ops.push(EvalOp::WgStore {
                        wg_idx,
                        ty,
                        idx: idx_r,
                        val: val_r,
                    });
                }
                GpuStmt::BarrierWg => self.ops.push(EvalOp::BarrierWg),
                GpuStmt::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let c = self.get_reg(cond)?;
                    let br_idx = self.ops.len();
                    self.ops.push(EvalOp::BranchIfFalse { cond: c, target: 0 });
                    self.lower_stmts(then_body)?;
                    if else_body.is_empty() {
                        let merge_pc = self.ops.len();
                        self.ops[br_idx] = EvalOp::BranchIfFalse {
                            cond: c,
                            target: merge_pc,
                        };
                    } else {
                        let jmp_idx = self.ops.len();
                        self.ops.push(EvalOp::Jump { target: 0 });
                        let else_pc = self.ops.len();
                        self.ops[br_idx] = EvalOp::BranchIfFalse {
                            cond: c,
                            target: else_pc,
                        };
                        self.lower_stmts(else_body)?;
                        let merge_pc = self.ops.len();
                        self.ops[jmp_idx] = EvalOp::Jump { target: merge_pc };
                    }
                }
                GpuStmt::Loop {
                    phis,
                    cond,
                    body,
                    next_vals,
                } => {
                    let mut phi_regs = Vec::with_capacity(phis.len());
                    for phi in phis {
                        let init_r = self.get_reg(&phi.init)?;
                        let pr = self.def_reg(&phi.name);
                        self.ops.push(EvalOp::Move {
                            dst: pr,
                            src: init_r,
                        });
                        phi_regs.push(pr);
                    }
                    let hdr_pc = self.ops.len();
                    let lhs_r = self.get_reg(&cond.lhs)?;
                    let rhs_r = self.get_reg(&cond.rhs)?;
                    let br_idx = self.ops.len();
                    self.ops.push(EvalOp::BranchIfU32CmpFalse {
                        op: cond.op,
                        lhs: lhs_r,
                        rhs: rhs_r,
                        target: 0,
                    });
                    self.lower_stmts(body)?;
                    // Stage parallel phi next values before writing back.
                    let mut tmps = Vec::with_capacity(next_vals.len());
                    for nv in next_vals {
                        let nr = self.get_reg(nv)?;
                        let tmp = self.alloc_reg();
                        self.ops.push(EvalOp::Move { dst: tmp, src: nr });
                        tmps.push(tmp);
                    }
                    for (&pr, &tmp) in phi_regs.iter().zip(tmps.iter()) {
                        self.ops.push(EvalOp::Move { dst: pr, src: tmp });
                    }
                    self.ops.push(EvalOp::Jump { target: hdr_pc });
                    let merge_pc = self.ops.len();
                    self.ops[br_idx] = EvalOp::BranchIfU32CmpFalse {
                        op: cond.op,
                        lhs: lhs_r,
                        rhs: rhs_r,
                        target: merge_pc,
                    };
                }
            }
        }
        Ok(())
    }

    fn lower_expr(&mut self, dst: usize, expr: &GpuExpr) -> Result<(), TensorKernelError> {
        let op = match expr {
            GpuExpr::ConstU32(val) => EvalOp::ConstU32 { dst, val: *val },
            GpuExpr::ConstF32(bits) => EvalOp::ConstF32 {
                dst,
                val: f32::from_bits(*bits),
            },
            GpuExpr::Builtin(b) => EvalOp::Builtin { dst, b: *b },
            GpuExpr::PushConstU32(slot) => EvalOp::PushConstU32 {
                dst,
                slot: *slot as usize,
            },
            GpuExpr::PushConstF32(slot) => EvalOp::PushConstF32 {
                dst,
                slot: *slot as usize,
            },
            GpuExpr::BufLoad { buf, idx } => {
                let (binding, ty) = self.lookup_mem(&self.buf_map, buf, "buffer")?;
                EvalOp::BufLoad {
                    dst,
                    binding,
                    ty,
                    idx: self.get_reg(idx)?,
                }
            }
            GpuExpr::WgLoad { arr, idx } => {
                let (wg_idx, ty) = self.lookup_mem(&self.wg_map, arr, "wg array")?;
                EvalOp::WgLoad {
                    dst,
                    wg_idx,
                    ty,
                    idx: self.get_reg(idx)?,
                }
            }
            GpuExpr::U32Bin { op, lhs, rhs } => {
                self.lower_bin(lhs, rhs, |lhs, rhs| EvalOp::U32Bin {
                    dst,
                    op: *op,
                    lhs,
                    rhs,
                })?
            }
            GpuExpr::U32Cmp { op, lhs, rhs } => {
                self.lower_bin(lhs, rhs, |lhs, rhs| EvalOp::U32Cmp {
                    dst,
                    op: *op,
                    lhs,
                    rhs,
                })?
            }
            GpuExpr::F32Bin { op, lhs, rhs } => {
                self.lower_bin(lhs, rhs, |lhs, rhs| EvalOp::F32Bin {
                    dst,
                    op: *op,
                    lhs,
                    rhs,
                })?
            }
            GpuExpr::F32Unary { op, val } => EvalOp::F32Unary {
                dst,
                op: *op,
                val: self.get_reg(val)?,
            },
            GpuExpr::F32Cmp { op, lhs, rhs } => {
                self.lower_bin(lhs, rhs, |lhs, rhs| EvalOp::F32Cmp {
                    dst,
                    op: *op,
                    lhs,
                    rhs,
                })?
            }
            GpuExpr::F32Fma { a, b, c } => EvalOp::F32Fma {
                dst,
                a: self.get_reg(a)?,
                b: self.get_reg(b)?,
                c: self.get_reg(c)?,
            },
            GpuExpr::F32Clamp { x, lo, hi } => EvalOp::F32Clamp {
                dst,
                x: self.get_reg(x)?,
                lo: self.get_reg(lo)?,
                hi: self.get_reg(hi)?,
            },
            GpuExpr::U32ToF32(v) => EvalOp::U32ToF32 {
                dst,
                src: self.get_reg(v)?,
            },
            GpuExpr::F32ToU32(v) => EvalOp::F32ToU32 {
                dst,
                src: self.get_reg(v)?,
            },
            GpuExpr::U32BitcastF32(v) => EvalOp::U32BitcastF32 {
                dst,
                src: self.get_reg(v)?,
            },
            GpuExpr::F32BitcastU32(v) => EvalOp::F32BitcastU32 {
                dst,
                src: self.get_reg(v)?,
            },
            GpuExpr::Select { cond, t_val, f_val } => EvalOp::Select {
                dst,
                cond: self.get_reg(cond)?,
                t_val: self.get_reg(t_val)?,
                f_val: self.get_reg(f_val)?,
            },
            GpuExpr::VecExtract { vec, index } => EvalOp::VecExtract {
                dst,
                vec: self.get_reg(vec)?,
                index: *index as usize,
            },
            GpuExpr::Vec2Make(a, b) => EvalOp::Vec2Make {
                dst,
                a: self.get_reg(a)?,
                b: self.get_reg(b)?,
            },
            GpuExpr::Vec4Make(a, b, c, d) => EvalOp::Vec4Make {
                dst,
                a: self.get_reg(a)?,
                b: self.get_reg(b)?,
                c: self.get_reg(c)?,
                d: self.get_reg(d)?,
            },
            GpuExpr::SubgroupAddF32(v) => EvalOp::SubgroupAddF32 {
                dst,
                src: self.get_reg(v)?,
            },
            GpuExpr::SubgroupShuffleXorF32 { val, mask } => EvalOp::SubgroupShuffleXorF32 {
                dst,
                src: self.get_reg(val)?,
                mask: self.get_reg(mask)?,
            },
            GpuExpr::SubgroupShuffleXorU32 { val, mask } => EvalOp::SubgroupShuffleXorU32 {
                dst,
                src: self.get_reg(val)?,
                mask: self.get_reg(mask)?,
            },
        };
        self.ops.push(op);
        Ok(())
    }

    fn lookup_mem(
        &self,
        map: &BTreeMap<String, (usize, GpuType)>,
        name: &str,
        kind: &str,
    ) -> Result<(usize, GpuType), TensorKernelError> {
        map.get(name)
            .copied()
            .ok_or_else(|| eval_err(&format!("unknown {kind} '%{name}'")))
    }

    fn get_reg_pair(&self, a: &str, b: &str) -> Result<(usize, usize), TensorKernelError> {
        Ok((self.get_reg(a)?, self.get_reg(b)?))
    }

    fn lower_bin(
        &self,
        lhs: &str,
        rhs: &str,
        build: impl FnOnce(usize, usize) -> EvalOp,
    ) -> Result<EvalOp, TensorKernelError> {
        let (l, r) = self.get_reg_pair(lhs, rhs)?;
        Ok(build(l, r))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ThreadStatus {
    Running,
    AtBarrier(usize),
    AtSubgroup(usize),
    Done,
}

struct ThreadState {
    lid: [u32; 3],
    gid: [u32; 3],
    pc: usize,
    regs: Vec<Val>,
    status: ThreadStatus,
}

/// Deterministically execute a verified [`NssaGpuProgram`] on the CPU across `grid` workgroups.
///
/// `buffers` are indexed by `@buf(binding)` (i.e. `buffers[b.binding as usize]`).
pub fn eval_nssa_gpu(
    prog: &NssaGpuProgram,
    grid: [u32; 3],
    push_consts: [u32; 4],
    buffers: &mut [GpuEvalBuffer],
) -> Result<(), TensorKernelError> {
    for b in &prog.buffers {
        if (b.binding as usize) >= buffers.len() {
            return Err(eval_err(&format!(
                "missing buffer for @buf({}) '%{}' (only {} buffers supplied)",
                b.binding,
                b.name,
                buffers.len()
            )));
        }
    }

    let mut lowerer = Lowerer {
        buf_map: prog
            .buffers
            .iter()
            .map(|b| (b.name.clone(), (b.binding as usize, b.elem_ty)))
            .collect(),
        wg_map: prog
            .workgroups
            .iter()
            .enumerate()
            .map(|(i, w)| (w.name.clone(), (i, w.elem_ty)))
            .collect(),
        reg_map: BTreeMap::new(),
        next_reg: 0,
        ops: Vec::new(),
    };
    lowerer.lower_stmts(&prog.body)?;
    lowerer.ops.push(EvalOp::Halt);
    let ops = lowerer.ops;
    let num_regs = lowerer.next_reg;

    let [lx, ly, lz] = prog.local_size;
    let wg_threads = (lx as usize) * (ly as usize) * (lz as usize);

    for gz in 0..grid[2] {
        for gy in 0..grid[1] {
            for gx in 0..grid[0] {
                let wg_id = [gx, gy, gz];
                let mut wg_mem: Vec<Vec<u8>> = prog
                    .workgroups
                    .iter()
                    .map(|w| vec![0u8; (w.len as usize) * (w.elem_ty.byte_stride() as usize)])
                    .collect();

                let mut threads = Vec::with_capacity(wg_threads);
                for tz in 0..lz {
                    for ty in 0..ly {
                        for tx in 0..lx {
                            threads.push(ThreadState {
                                lid: [tx, ty, tz],
                                gid: [gx * lx + tx, gy * ly + ty, gz * lz + tz],
                                pc: 0,
                                regs: vec![Val::default(); num_regs],
                                status: ThreadStatus::Running,
                            });
                        }
                    }
                }

                let mut steps = 0usize;
                let max_steps = 20_000_000usize;

                loop {
                    // 1. Advance every Running thread until Barrier / Subgroup / Done.
                    for th in &mut threads {
                        while th.status == ThreadStatus::Running {
                            steps += 1;
                            if steps > max_steps {
                                return Err(eval_err(&format!(
                                    "kernel '{}' exceeded step budget ({max_steps})",
                                    prog.name
                                )));
                            }
                            let op = &ops[th.pc];
                            match *op {
                                EvalOp::Halt => {
                                    th.status = ThreadStatus::Done;
                                }
                                EvalOp::BarrierWg => {
                                    th.status = ThreadStatus::AtBarrier(th.pc);
                                }
                                EvalOp::SubgroupAddF32 { .. }
                                | EvalOp::SubgroupShuffleXorF32 { .. }
                                | EvalOp::SubgroupShuffleXorU32 { .. } => {
                                    th.status = ThreadStatus::AtSubgroup(th.pc);
                                }
                                EvalOp::ConstU32 { dst, val } => {
                                    th.regs[dst] = Val::U32(val);
                                    th.pc += 1;
                                }
                                EvalOp::ConstF32 { dst, val } => {
                                    th.regs[dst] = Val::F32(val);
                                    th.pc += 1;
                                }
                                EvalOp::Builtin { dst, b } => {
                                    let v = match b {
                                        GpuBuiltin::GlobalIdX => th.gid[0],
                                        GpuBuiltin::GlobalIdY => th.gid[1],
                                        GpuBuiltin::GlobalIdZ => th.gid[2],
                                        GpuBuiltin::WorkgroupIdX => wg_id[0],
                                        GpuBuiltin::WorkgroupIdY => wg_id[1],
                                        GpuBuiltin::WorkgroupIdZ => wg_id[2],
                                        GpuBuiltin::LocalIdX => th.lid[0],
                                        GpuBuiltin::LocalIdY => th.lid[1],
                                        GpuBuiltin::LocalIdZ => th.lid[2],
                                    };
                                    th.regs[dst] = Val::U32(v);
                                    th.pc += 1;
                                }
                                EvalOp::PushConstU32 { dst, slot } => {
                                    th.regs[dst] = Val::U32(push_consts[slot]);
                                    th.pc += 1;
                                }
                                EvalOp::PushConstF32 { dst, slot } => {
                                    th.regs[dst] = Val::F32(f32::from_bits(push_consts[slot]));
                                    th.pc += 1;
                                }
                                EvalOp::BufLoad {
                                    dst,
                                    binding,
                                    ty,
                                    idx,
                                } => {
                                    let i = th.regs[idx].as_u32()? as usize;
                                    th.regs[dst] = read_val(&buffers[binding].0, ty, i, "buf")?;
                                    th.pc += 1;
                                }
                                EvalOp::BufStore {
                                    binding,
                                    ty,
                                    idx,
                                    val,
                                } => {
                                    let i = th.regs[idx].as_u32()? as usize;
                                    write_val(&mut buffers[binding].0, ty, i, th.regs[val], "buf")?;
                                    th.pc += 1;
                                }
                                EvalOp::WgLoad {
                                    dst,
                                    wg_idx,
                                    ty,
                                    idx,
                                } => {
                                    let i = th.regs[idx].as_u32()? as usize;
                                    th.regs[dst] = read_val(&wg_mem[wg_idx], ty, i, "wg")?;
                                    th.pc += 1;
                                }
                                EvalOp::WgStore {
                                    wg_idx,
                                    ty,
                                    idx,
                                    val,
                                } => {
                                    let i = th.regs[idx].as_u32()? as usize;
                                    write_val(&mut wg_mem[wg_idx], ty, i, th.regs[val], "wg")?;
                                    th.pc += 1;
                                }
                                EvalOp::U32Bin { dst, op, lhs, rhs } => {
                                    let a = th.regs[lhs].as_u32()?;
                                    let b = th.regs[rhs].as_u32()?;
                                    let r = match op {
                                        U32BinOp::Add => a.wrapping_add(b),
                                        U32BinOp::Sub => a.wrapping_sub(b),
                                        U32BinOp::Mul => a.wrapping_mul(b),
                                        U32BinOp::And => a & b,
                                        U32BinOp::Or => a | b,
                                        U32BinOp::Xor => a ^ b,
                                        U32BinOp::Shl => a.wrapping_shl(b),
                                        U32BinOp::Shr => a.wrapping_shr(b),
                                    };
                                    th.regs[dst] = Val::U32(r);
                                    th.pc += 1;
                                }
                                EvalOp::U32Cmp { dst, op, lhs, rhs } => {
                                    let a = th.regs[lhs].as_u32()?;
                                    let b = th.regs[rhs].as_u32()?;
                                    th.regs[dst] = Val::Bool(eval_u32_cmp(op, a, b));
                                    th.pc += 1;
                                }
                                EvalOp::F32Bin { dst, op, lhs, rhs } => {
                                    let a = th.regs[lhs].as_f32()?;
                                    let b = th.regs[rhs].as_f32()?;
                                    let r = match op {
                                        F32BinOp::Add => a + b,
                                        F32BinOp::Sub => a - b,
                                        F32BinOp::Mul => a * b,
                                        F32BinOp::Div => a / b,
                                        F32BinOp::Min => a.min(b),
                                        F32BinOp::Max => a.max(b),
                                    };
                                    th.regs[dst] = Val::F32(r);
                                    th.pc += 1;
                                }
                                EvalOp::F32Unary { dst, op, val } => {
                                    let x = th.regs[val].as_f32()?;
                                    let r = match op {
                                        F32UnaryOp::Neg => -x,
                                        F32UnaryOp::Exp => x.exp(),
                                        F32UnaryOp::Log => x.ln(),
                                        F32UnaryOp::Rsqrt => 1.0_f32 / x.sqrt(),
                                        F32UnaryOp::Cos => x.cos(),
                                        F32UnaryOp::Sin => x.sin(),
                                        F32UnaryOp::Round => x.round_ties_even(),
                                    };
                                    th.regs[dst] = Val::F32(r);
                                    th.pc += 1;
                                }
                                EvalOp::F32Cmp { dst, op, lhs, rhs } => {
                                    let a = th.regs[lhs].as_f32()?;
                                    let b = th.regs[rhs].as_f32()?;
                                    let r = match op {
                                        F32CmpOp::Ogt => a > b,
                                        F32CmpOp::Olt => a < b,
                                    };
                                    th.regs[dst] = Val::Bool(r);
                                    th.pc += 1;
                                }
                                EvalOp::F32Fma { dst, a, b, c } => {
                                    let (fa, fb, fc) = read_f32_triple(&th.regs, a, b, c)?;
                                    th.regs[dst] = Val::F32(fa.mul_add(fb, fc));
                                    th.pc += 1;
                                }
                                EvalOp::F32Clamp { dst, x, lo, hi } => {
                                    let (fx, flo, fhi) = read_f32_triple(&th.regs, x, lo, hi)?;
                                    th.regs[dst] = Val::F32(fx.max(flo).min(fhi));
                                    th.pc += 1;
                                }
                                EvalOp::U32ToF32 { dst, src } => {
                                    let v = th.regs[src].as_u32()?;
                                    th.regs[dst] = Val::F32(v as f32);
                                    th.pc += 1;
                                }
                                EvalOp::F32ToU32 { dst, src } => {
                                    let v = th.regs[src].as_f32()?;
                                    th.regs[dst] = Val::U32(v.max(0.0) as u32);
                                    th.pc += 1;
                                }
                                EvalOp::U32BitcastF32 { dst, src } => {
                                    let v = th.regs[src].as_u32()?;
                                    th.regs[dst] = Val::F32(f32::from_bits(v));
                                    th.pc += 1;
                                }
                                EvalOp::F32BitcastU32 { dst, src } => {
                                    let v = th.regs[src].as_f32()?;
                                    th.regs[dst] = Val::U32(v.to_bits());
                                    th.pc += 1;
                                }
                                EvalOp::Select {
                                    dst,
                                    cond,
                                    t_val,
                                    f_val,
                                } => {
                                    let c = th.regs[cond].as_bool()?;
                                    th.regs[dst] = if c { th.regs[t_val] } else { th.regs[f_val] };
                                    th.pc += 1;
                                }
                                EvalOp::VecExtract { dst, vec, index } => {
                                    th.regs[dst] = match th.regs[vec] {
                                        Val::Vec2(v) => Val::F32(v[index]),
                                        Val::Vec4(v) => Val::F32(v[index]),
                                        Val::UVec2(v) => Val::U32(v[index]),
                                        Val::UVec4(v) => Val::U32(v[index]),
                                        _ => return Err(eval_err("vec.extract on non-vector")),
                                    };
                                    th.pc += 1;
                                }
                                EvalOp::Vec2Make { dst, a, b } => {
                                    th.regs[dst] =
                                        Val::Vec2([th.regs[a].as_f32()?, th.regs[b].as_f32()?]);
                                    th.pc += 1;
                                }
                                EvalOp::Vec4Make { dst, a, b, c, d } => {
                                    th.regs[dst] = Val::Vec4([
                                        th.regs[a].as_f32()?,
                                        th.regs[b].as_f32()?,
                                        th.regs[c].as_f32()?,
                                        th.regs[d].as_f32()?,
                                    ]);
                                    th.pc += 1;
                                }
                                EvalOp::Move { dst, src } => {
                                    th.regs[dst] = th.regs[src];
                                    th.pc += 1;
                                }
                                EvalOp::BranchIfFalse { cond, target } => {
                                    if th.regs[cond].as_bool()? {
                                        th.pc += 1;
                                    } else {
                                        th.pc = target;
                                    }
                                }
                                EvalOp::BranchIfU32CmpFalse {
                                    op,
                                    lhs,
                                    rhs,
                                    target,
                                } => {
                                    let a = th.regs[lhs].as_u32()?;
                                    let b = th.regs[rhs].as_u32()?;
                                    if eval_u32_cmp(op, a, b) {
                                        th.pc += 1;
                                    } else {
                                        th.pc = target;
                                    }
                                }
                                EvalOp::Jump { target } => {
                                    th.pc = target;
                                }
                            }
                        }
                    }

                    // 2. Check completion.
                    if threads.iter().all(|t| t.status == ThreadStatus::Done) {
                        break;
                    }

                    // 3. Resolve any 32-lane subgroups waiting at Subgroup ops.
                    let mut resolved_subgroup = false;
                    let num_sg = wg_threads.div_ceil(32);
                    for sg in 0..num_sg {
                        let start = sg * 32;
                        let end = (start + 32).min(wg_threads);
                        let mut target_pc: Option<usize> = None;
                        for th in &threads[start..end] {
                            if let ThreadStatus::AtSubgroup(pc) = th.status {
                                target_pc = Some(match target_pc {
                                    Some(cur) => cur.min(pc),
                                    None => pc,
                                });
                            }
                        }
                        let Some(sg_pc) = target_pc else { continue };
                        resolved_subgroup = true;
                        match ops[sg_pc] {
                            EvalOp::SubgroupAddF32 { dst, src } => {
                                let mut sum = 0.0_f32;
                                for th in &threads[start..end] {
                                    if th.status == ThreadStatus::AtSubgroup(sg_pc) {
                                        sum += th.regs[src].as_f32()?;
                                    }
                                }
                                for th in &mut threads[start..end] {
                                    if th.status == ThreadStatus::AtSubgroup(sg_pc) {
                                        th.regs[dst] = Val::F32(sum);
                                        th.pc += 1;
                                        th.status = ThreadStatus::Running;
                                    }
                                }
                            }
                            EvalOp::SubgroupShuffleXorF32 { dst, src, mask } => {
                                eval_subgroup_shuffle_xor(
                                    &mut threads[start..end],
                                    sg_pc,
                                    dst,
                                    src,
                                    mask,
                                    "subgroup.shuffle_xor",
                                    |v| Ok(Val::F32(v.as_f32()?)),
                                )?;
                            }
                            EvalOp::SubgroupShuffleXorU32 { dst, src, mask } => {
                                eval_subgroup_shuffle_xor(
                                    &mut threads[start..end],
                                    sg_pc,
                                    dst,
                                    src,
                                    mask,
                                    "subgroup.shuffle_xor.u32",
                                    |v| Ok(Val::U32(v.as_u32()?)),
                                )?;
                            }
                            _ => return Err(eval_err("internal subgroup dispatch mismatch")),
                        }
                    }
                    if resolved_subgroup {
                        continue;
                    }

                    // 4. Otherwise all threads MUST be uniformly at the same workgroup barrier.
                    let first_bar = match threads[0].status {
                        ThreadStatus::AtBarrier(pc) => pc,
                        other => {
                            return Err(eval_err(&format!(
                                "workgroup barrier divergence in '{}': thread 0 status {other:?}",
                                prog.name
                            )));
                        }
                    };
                    if !threads
                        .iter()
                        .all(|t| t.status == ThreadStatus::AtBarrier(first_bar))
                    {
                        return Err(eval_err(&format!(
                            "workgroup barrier divergence in '{}' at pc {first_bar}",
                            prog.name
                        )));
                    }
                    for th in &mut threads {
                        th.pc += 1;
                        th.status = ThreadStatus::Running;
                    }
                }
            }
        }
    }
    Ok(())
}

fn eval_u32_cmp(op: U32CmpOp, a: u32, b: u32) -> bool {
    match op {
        U32CmpOp::Eq => a == b,
        U32CmpOp::Ne => a != b,
        U32CmpOp::Ult => a < b,
        U32CmpOp::Ule => a <= b,
        U32CmpOp::Ugt => a > b,
        U32CmpOp::Uge => a >= b,
    }
}

fn read_u32_at(bytes: &[u8], off: usize, kind: &str) -> Result<u32, TensorKernelError> {
    let slice = bytes.get(off..off + 4).ok_or_else(|| {
        eval_err(&format!(
            "{kind} read OOB at byte {off} (len {})",
            bytes.len()
        ))
    })?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn write_u32_at(bytes: &mut [u8], off: usize, v: u32, kind: &str) -> Result<(), TensorKernelError> {
    let len = bytes.len();
    let slice = bytes
        .get_mut(off..off + 4)
        .ok_or_else(|| eval_err(&format!("{kind} write OOB at byte {off} (len {len})")))?;
    slice.copy_from_slice(&v.to_le_bytes());
    Ok(())
}

fn read_val(bytes: &[u8], ty: GpuType, idx: usize, kind: &str) -> Result<Val, TensorKernelError> {
    let base = idx
        .checked_mul(ty.byte_stride() as usize)
        .ok_or_else(|| eval_err("address overflow"))?;
    match ty {
        GpuType::U32 => Ok(Val::U32(read_u32_at(bytes, base, kind)?)),
        GpuType::F32 => Ok(Val::F32(f32::from_bits(read_u32_at(bytes, base, kind)?))),
        GpuType::Vec2 => Ok(Val::Vec2([
            f32::from_bits(read_u32_at(bytes, base, kind)?),
            f32::from_bits(read_u32_at(bytes, base + 4, kind)?),
        ])),
        GpuType::Vec4 => Ok(Val::Vec4([
            f32::from_bits(read_u32_at(bytes, base, kind)?),
            f32::from_bits(read_u32_at(bytes, base + 4, kind)?),
            f32::from_bits(read_u32_at(bytes, base + 8, kind)?),
            f32::from_bits(read_u32_at(bytes, base + 12, kind)?),
        ])),
        GpuType::UVec2 => Ok(Val::UVec2([
            read_u32_at(bytes, base, kind)?,
            read_u32_at(bytes, base + 4, kind)?,
        ])),
        GpuType::UVec4 => Ok(Val::UVec4([
            read_u32_at(bytes, base, kind)?,
            read_u32_at(bytes, base + 4, kind)?,
            read_u32_at(bytes, base + 8, kind)?,
            read_u32_at(bytes, base + 12, kind)?,
        ])),
        GpuType::Bool => Err(eval_err("cannot read bool from memory")),
    }
}

fn write_val(
    bytes: &mut [u8],
    ty: GpuType,
    idx: usize,
    val: Val,
    kind: &str,
) -> Result<(), TensorKernelError> {
    let base = idx
        .checked_mul(ty.byte_stride() as usize)
        .ok_or_else(|| eval_err("address overflow"))?;
    match (ty, val) {
        (GpuType::U32, Val::U32(v)) => write_u32_at(bytes, base, v, kind),
        (GpuType::F32, Val::F32(v)) => write_u32_at(bytes, base, v.to_bits(), kind),
        (GpuType::Vec2, Val::Vec2(v)) => {
            write_u32_at(bytes, base, v[0].to_bits(), kind)?;
            write_u32_at(bytes, base + 4, v[1].to_bits(), kind)
        }
        (GpuType::Vec4, Val::Vec4(v)) => {
            write_u32_words_at(bytes, base, &v.map(f32::to_bits), kind)
        }
        (GpuType::UVec2, Val::UVec2(v)) => write_u32_words_at(bytes, base, &v, kind),
        (GpuType::UVec4, Val::UVec4(v)) => write_u32_words_at(bytes, base, &v, kind),
        _ => Err(eval_err("memory store type mismatch")),
    }
}

fn write_u32_words_at(
    bytes: &mut [u8],
    base: usize,
    words: &[u32],
    kind: &str,
) -> Result<(), TensorKernelError> {
    for (c, &w) in words.iter().enumerate() {
        write_u32_at(bytes, base + c * 4, w, kind)?;
    }
    Ok(())
}

fn read_f32_triple(
    regs: &[Val],
    a: usize,
    b: usize,
    c: usize,
) -> Result<(f32, f32, f32), TensorKernelError> {
    Ok((regs[a].as_f32()?, regs[b].as_f32()?, regs[c].as_f32()?))
}

fn eval_subgroup_shuffle_xor(
    subgroup: &mut [ThreadState],
    sg_pc: usize,
    dst: usize,
    src: usize,
    mask: usize,
    op_label: &str,
    extract: impl Fn(Val) -> Result<Val, TensorKernelError>,
) -> Result<(), TensorKernelError> {
    let mut lane_vals: Vec<Option<Val>> = vec![None; subgroup.len()];
    for (l, th) in subgroup.iter().enumerate() {
        if th.status == ThreadStatus::AtSubgroup(sg_pc) {
            lane_vals[l] = Some(extract(th.regs[src])?);
        }
    }
    for (l, th) in subgroup.iter_mut().enumerate() {
        if th.status == ThreadStatus::AtSubgroup(sg_pc) {
            let m = th.regs[mask].as_u32()? as usize;
            let partner = l ^ m;
            let peer_val = lane_vals.get(partner).copied().flatten().ok_or_else(|| {
                eval_err(&format!(
                    "{op_label} lane {l} -> inactive partner {partner}"
                ))
            })?;
            th.regs[dst] = peer_val;
            th.pc += 1;
            th.status = ThreadStatus::Running;
        }
    }
    Ok(())
}

fn eval_err(msg: &str) -> TensorKernelError {
    TensorKernelError::SpirvValidation(format!("NSSA-GPU eval error: {msg}"))
}
