//! Target-independent dense virtual-register MIR for `shared_ra` (`r[LOWRA-CORE-01]`).
//!
//! Pure untrusted compiler IR with deterministic dense IDs (`VReg`, `BlockId`),
//! explicit block-parameter CFG edges (zero SSA `phi` nodes), explicit `BoundsCheck`
//! instructions for guard-dominated fact elision, and lossless lowering from
//! `StoreWorldSsaProgram`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_ssa::nssa_call_ir::{LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    MemRegionClass, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use serde::Serialize;

use super::SharedRaError;

/// Maximum permitted MIR virtual registers per function.
pub const MAX_MIR_VREGS: u32 = 32_768;

/// Maximum permitted MIR basic blocks per function.
pub const MAX_MIR_BLOCKS: u32 = 16_384;

/// Dense virtual register identifier (`0..num_vregs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct VReg(pub u32);

impl VReg {
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for VReg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

/// Dense basic block identifier (`0..blocks.len()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct BlockId(pub u32);

impl BlockId {
    pub const ENTRY: Self = Self(0);

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for BlockId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}", self.0)
    }
}

/// Closed enum of architectural register classes supported by `shared_ra`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RegClass {
    Gpr,
    FpSimd,
    Flags,
}

/// Closed enum of memory transfer widths.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MirWidth {
    U8,
    U16,
    U32,
    U64,
}

impl MirWidth {
    pub const fn byte_len(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }

    pub const fn from_load_width(w: LoadWidth) -> Self {
        match w {
            LoadWidth::U8 => Self::U8,
            LoadWidth::U16 => Self::U16,
            LoadWidth::U32 => Self::U32,
            LoadWidth::U64 => Self::U64,
        }
    }

    pub const fn from_store_width(w: StoreWidth) -> Self {
        match w {
            StoreWidth::U8 => Self::U8,
            StoreWidth::U16 => Self::U16,
            StoreWidth::U32 => Self::U32,
            StoreWidth::U64 => Self::U64,
        }
    }
}

/// Closed enum of memory region classes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MirMemRegion {
    Ram,
    MmioVolatile,
}

impl MirMemRegion {
    pub const fn from_sw(rc: MemRegionClass) -> Self {
        match rc {
            MemRegionClass::Ram => Self::Ram,
            MemRegionClass::MmioVolatile => Self::MmioVolatile,
        }
    }
}

/// Closed enum of memory byte orders.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MirEndian {
    Little,
    Big,
}

/// Closed enum of scalar binary operations (superset of `ScalarBinOp`, adding `Udiv`, `Urem`, `Rol`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MirBinOp {
    Add,
    Sub,
    Mul,
    Udiv,
    Urem,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
    Rol,
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

impl MirBinOp {
    pub const fn from_scalar(op: ScalarBinOp) -> Self {
        match op {
            ScalarBinOp::Add => Self::Add,
            ScalarBinOp::Sub => Self::Sub,
            ScalarBinOp::Mul => Self::Mul,
            ScalarBinOp::Band => Self::Band,
            ScalarBinOp::Bor => Self::Bor,
            ScalarBinOp::Bxor => Self::Bxor,
            ScalarBinOp::Shl => Self::Shl,
            ScalarBinOp::Shr => Self::Shr,
            ScalarBinOp::Eq => Self::Eq,
            ScalarBinOp::Ne => Self::Ne,
            ScalarBinOp::Ult => Self::Ult,
            ScalarBinOp::Ule => Self::Ule,
            ScalarBinOp::Slt => Self::Slt,
            ScalarBinOp::Sle => Self::Sle,
        }
    }

    pub const fn to_scalar(self) -> Option<ScalarBinOp> {
        match self {
            Self::Add => Some(ScalarBinOp::Add),
            Self::Sub => Some(ScalarBinOp::Sub),
            Self::Mul => Some(ScalarBinOp::Mul),
            Self::Band => Some(ScalarBinOp::Band),
            Self::Bor => Some(ScalarBinOp::Bor),
            Self::Bxor => Some(ScalarBinOp::Bxor),
            Self::Shl => Some(ScalarBinOp::Shl),
            Self::Shr => Some(ScalarBinOp::Shr),
            Self::Eq => Some(ScalarBinOp::Eq),
            Self::Ne => Some(ScalarBinOp::Ne),
            Self::Ult => Some(ScalarBinOp::Ult),
            Self::Ule => Some(ScalarBinOp::Ule),
            Self::Slt => Some(ScalarBinOp::Slt),
            Self::Sle => Some(ScalarBinOp::Sle),
            Self::Udiv | Self::Urem | Self::Rol => None,
        }
    }

    pub const fn is_comparison(self) -> bool {
        matches!(
            self,
            Self::Eq | Self::Ne | Self::Ult | Self::Ule | Self::Slt | Self::Sle
        )
    }

    pub const fn is_commutative(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Mul | Self::Band | Self::Bor | Self::Bxor | Self::Eq | Self::Ne
        )
    }

    /// True when the operation can never trap for any 64-bit operands.
    pub const fn is_total_pure(self) -> bool {
        !matches!(self, Self::Udiv | Self::Urem)
    }

    pub fn eval(self, lhs: u64, rhs: u64) -> u64 {
        match self {
            Self::Udiv => {
                if rhs == 0 {
                    0
                } else {
                    lhs / rhs
                }
            }
            Self::Urem => {
                if rhs == 0 {
                    0
                } else {
                    lhs % rhs
                }
            }
            Self::Rol => lhs.rotate_left((rhs & 63) as u32),
            other => match other.to_scalar() {
                Some(s) => s.eval(lhs, rhs),
                None => 0,
            },
        }
    }
}

/// Closed enum of pure scalar unary operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MirUnaryOp {
    /// Two's-complement 64-bit negation (`0u64.wrapping_sub(x)`).
    Neg,
    /// Bitwise 64-bit complement (`!x`).
    BitNot,
    /// 32-bit byte-swap zero-extended to 64 bits (`u64::from((x as u32).swap_bytes())`).
    Bswap32,
    /// 64-bit byte-swap (`x.swap_bytes()`).
    Bswap64,
}

impl MirUnaryOp {
    pub const fn eval(self, x: u64) -> u64 {
        match self {
            Self::Neg => x.wrapping_neg(),
            Self::BitNot => !x,
            Self::Bswap32 => (x as u32).swap_bytes() as u64,
            Self::Bswap64 => x.swap_bytes(),
        }
    }
}

/// Target-independent virtual-register instruction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum MirInst {
    Nop,
    Const {
        dst: VReg,
        imm: u64,
    },
    Copy {
        dst: VReg,
        src: VReg,
    },
    UnaryOp {
        op: MirUnaryOp,
        dst: VReg,
        src: VReg,
    },
    BinOp {
        op: MirBinOp,
        dst: VReg,
        lhs: VReg,
        rhs: VReg,
    },
    Load {
        region: MirMemRegion,
        width: MirWidth,
        endian: MirEndian,
        dst: VReg,
        base: VReg,
        idx: VReg,
    },
    Store {
        region: MirMemRegion,
        width: MirWidth,
        endian: MirEndian,
        base: VReg,
        idx: VReg,
        val: VReg,
    },
    /// Explicit runtime bounds check: traps if `value >= limit` (when `!inclusive`)
    /// or `value > limit` (when `inclusive`). Eligible for fact-driven elision ONLY
    /// when a dominating guard or entry refinement proves the condition.
    BoundsCheck {
        value: VReg,
        limit: VReg,
        inclusive: bool,
        site_id: u32,
    },
    Call {
        dst: VReg,
        callee_idx: usize,
        callee_hash: String,
        is_store_world: bool,
        args: Vec<VReg>,
    },
}

impl MirInst {
    /// Collect every virtual register read by this instruction in deterministic operand order.
    pub fn uses(&self, out: &mut Vec<VReg>) {
        match self {
            Self::Nop | Self::Const { dst: _, imm: _ } => {}
            Self::Copy { dst: _, src } | Self::UnaryOp { op: _, dst: _, src } => out.push(*src),
            Self::BinOp {
                op: _,
                dst: _,
                lhs,
                rhs,
            } => {
                out.push(*lhs);
                out.push(*rhs);
            }
            Self::Load {
                region: _,
                width: _,
                endian: _,
                dst: _,
                base,
                idx,
            } => {
                out.push(*base);
                out.push(*idx);
            }
            Self::Store {
                region: _,
                width: _,
                endian: _,
                base,
                idx,
                val,
            } => {
                out.push(*base);
                out.push(*idx);
                out.push(*val);
            }
            Self::BoundsCheck {
                value,
                limit,
                inclusive: _,
                site_id: _,
            } => {
                out.push(*value);
                out.push(*limit);
            }
            Self::Call {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                is_store_world: _,
                args,
            } => {
                out.extend(args.iter().copied());
            }
        }
    }

    /// Return the single virtual register written by this instruction, if any.
    pub const fn def(&self) -> Option<VReg> {
        match self {
            Self::Const { dst, .. }
            | Self::Copy { dst, .. }
            | Self::UnaryOp { dst, .. }
            | Self::BinOp { dst, .. }
            | Self::Load { dst, .. }
            | Self::Call { dst, .. } => Some(*dst),
            Self::Nop | Self::Store { .. } | Self::BoundsCheck { .. } => None,
        }
    }

    pub const fn is_call(&self) -> bool {
        matches!(self, Self::Call { .. })
    }
}

/// Directed CFG edge carrying parallel block-parameter arguments.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BlockArgEdge {
    pub target: BlockId,
    pub args: Vec<VReg>,
}

impl BlockArgEdge {
    pub fn plain(target: BlockId) -> Self {
        Self {
            target,
            args: Vec::new(),
        }
    }

    pub fn with_args(target: BlockId, args: Vec<VReg>) -> Self {
        Self { target, args }
    }
}

/// Closed enum of basic-block terminators.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum MirTerminator {
    Jump(BlockArgEdge),
    CondBranch {
        cond: VReg,
        then_edge: BlockArgEdge,
        else_edge: BlockArgEdge,
    },
    Return {
        value: VReg,
    },
    Trap {
        code: u32,
    },
}

impl MirTerminator {
    pub fn uses(&self, out: &mut Vec<VReg>) {
        match self {
            Self::Jump(edge) => out.extend(edge.args.iter().copied()),
            Self::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                out.push(*cond);
                out.extend(then_edge.args.iter().copied());
                out.extend(else_edge.args.iter().copied());
            }
            Self::Return { value } => out.push(*value),
            Self::Trap { code: _ } => {}
        }
    }

    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Self::Jump(edge) => vec![edge.target],
            Self::CondBranch {
                cond: _,
                then_edge,
                else_edge,
            } => {
                if then_edge.target == else_edge.target {
                    vec![then_edge.target]
                } else {
                    vec![then_edge.target, else_edge.target]
                }
            }
            Self::Return { value: _ } | Self::Trap { code: _ } => Vec::new(),
        }
    }
}

/// Structured loop metadata linking MIR blocks back to `StoreWorldStmt::ForLoop`
/// for exact `locations/v2` reporting and loop-bound fact pinning.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MirLoopMeta {
    pub ordinal: usize,
    pub header_block: BlockId,
    pub body_entry_block: BlockId,
    pub latch_block: BlockId,
    pub exit_block: BlockId,
    pub iter_vreg: VReg,
    pub count_vreg: VReg,
    pub iter_slot: usize,
    pub count_slot: usize,
    pub body_blocks: BTreeSet<BlockId>,
}

/// Basic block in `MirFunc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MirBlock {
    pub id: BlockId,
    pub params: Vec<VReg>,
    pub insts: Vec<MirInst>,
    pub terminator: MirTerminator,
    pub loop_depth: u32,
}

/// Complete target-independent virtual-register MIR function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MirFunc {
    pub name: String,
    pub ssa_blake3: String,
    pub arity: usize,
    pub num_vregs: u32,
    pub vreg_classes: Vec<RegClass>,
    pub entry_vregs: Vec<VReg>,
    pub ret_vreg: VReg,
    pub blocks: Vec<MirBlock>,
    pub loops: Vec<MirLoopMeta>,
    /// Mapping from source `StoreWorld` slot index to MIR `VReg`.
    pub source_slot_map: BTreeMap<usize, VReg>,
    /// Number of original `StoreWorld` slots (when lowered from `StoreWorldSsaProgram`).
    pub source_num_slots: usize,
    /// Original `StoreWorld` return slot (when lowered from `StoreWorldSsaProgram`).
    pub source_ret_slot: usize,
}

impl MirFunc {
    /// Validate structural invariants of a `MirFunc` fail-closed.
    pub fn validate(&self) -> Result<(), SharedRaError> {
        if self.blocks.is_empty() {
            return Err(SharedRaError::InvalidMir {
                detail: "MIR function must contain at least an entry block".to_string(),
            });
        }
        if self.blocks.len() > MAX_MIR_BLOCKS as usize {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "block count {} exceeds MAX_MIR_BLOCKS ({MAX_MIR_BLOCKS})",
                    self.blocks.len()
                ),
            });
        }
        if self.num_vregs > MAX_MIR_VREGS {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "vreg count {} exceeds MAX_MIR_VREGS ({MAX_MIR_VREGS})",
                    self.num_vregs
                ),
            });
        }
        if self.vreg_classes.len() != self.num_vregs as usize {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "vreg_classes len {} != num_vregs {}",
                    self.vreg_classes.len(),
                    self.num_vregs
                ),
            });
        }
        if self.entry_vregs.len() != self.arity {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "entry_vregs len {} != arity {}",
                    self.entry_vregs.len(),
                    self.arity
                ),
            });
        }
        if !self.blocks[0].params.is_empty() {
            return Err(SharedRaError::InvalidMir {
                detail: "entry block bb0 must not have block parameters".to_string(),
            });
        }
        let check_vreg = |v: VReg| -> Result<(), SharedRaError> {
            if v.0 >= self.num_vregs {
                return Err(SharedRaError::InvalidMir {
                    detail: format!("vreg {v} out of range (num_vregs={})", self.num_vregs),
                });
            }
            Ok(())
        };
        for &v in &self.entry_vregs {
            check_vreg(v)?;
        }
        check_vreg(self.ret_vreg)?;

        let num_blocks = self.blocks.len();
        for (idx, blk) in self.blocks.iter().enumerate() {
            if blk.id.index() != idx {
                return Err(SharedRaError::InvalidMir {
                    detail: format!("block at index {idx} has mismatched id {}", blk.id),
                });
            }
            for &p in &blk.params {
                check_vreg(p)?;
            }
            let mut uses = Vec::new();
            for inst in &blk.insts {
                if let Some(d) = inst.def() {
                    check_vreg(d)?;
                }
                uses.clear();
                inst.uses(&mut uses);
                for &u in &uses {
                    check_vreg(u)?;
                }
            }
            uses.clear();
            blk.terminator.uses(&mut uses);
            for &u in &uses {
                check_vreg(u)?;
            }
            let check_edge = |edge: &BlockArgEdge| -> Result<(), SharedRaError> {
                if edge.target.index() >= num_blocks {
                    return Err(SharedRaError::InvalidMir {
                        detail: format!(
                            "edge target {} out of range (num_blocks={num_blocks})",
                            edge.target
                        ),
                    });
                }
                let expected = self.blocks[edge.target.index()].params.len();
                if edge.args.len() != expected {
                    return Err(SharedRaError::InvalidMir {
                        detail: format!(
                            "edge to {} supplies {} args, target expects {expected}",
                            edge.target,
                            edge.args.len()
                        ),
                    });
                }
                Ok(())
            };
            match &blk.terminator {
                MirTerminator::Jump(edge) => check_edge(edge)?,
                MirTerminator::CondBranch {
                    cond: _,
                    then_edge,
                    else_edge,
                } => {
                    check_edge(then_edge)?;
                    check_edge(else_edge)?;
                }
                MirTerminator::Return { value: _ } | MirTerminator::Trap { code: _ } => {}
            }
        }
        Ok(())
    }

    /// Lower a `StoreWorldSsaProgram` losslessly into a structured-CFG `MirFunc`.
    pub fn from_store_world_program(prog: &StoreWorldSsaProgram) -> Result<Self, SharedRaError> {
        let num_slots = prog.num_slots();
        if num_slots > MAX_MIR_VREGS as usize {
            return Err(SharedRaError::InvalidMir {
                detail: format!("StoreWorld num_slots {num_slots} exceeds MAX_MIR_VREGS"),
            });
        }
        let mut builder = SwMirBuilder::new(prog)?;
        let entry = builder.new_block(0);
        debug_assert_eq!(entry, BlockId::ENTRY);
        let final_blk = builder.lower_stmt(entry, prog.body(), None, 0)?;
        let ret_vreg = VReg(prog.ret_slot() as u32);
        builder.set_terminator(final_blk, MirTerminator::Return { value: ret_vreg });
        let func = builder.finish();
        func.validate()?;
        Ok(func)
    }

    /// Count non-`Nop` instructions across all blocks.
    pub fn active_inst_count(&self) -> usize {
        self.blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter(|i| !matches!(i, MirInst::Nop))
            .count()
    }

    /// Count active `BoundsCheck` instructions across all blocks.
    pub fn bounds_check_count(&self) -> usize {
        self.blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter(|i| matches!(i, MirInst::BoundsCheck { .. }))
            .count()
    }

    /// Count conditional branches (`CondBranch`) across all blocks.
    pub fn cond_branch_count(&self) -> usize {
        self.blocks
            .iter()
            .filter(|b| matches!(b.terminator, MirTerminator::CondBranch { .. }))
            .count()
    }

    /// Compute CFG successors and predecessors per block.
    pub fn cfg_edges(&self) -> (Vec<Vec<BlockId>>, Vec<Vec<BlockId>>) {
        let n = self.blocks.len();
        let mut succs = vec![Vec::new(); n];
        let mut preds = vec![Vec::new(); n];
        for blk in &self.blocks {
            let s = blk.terminator.successors();
            for &dst in &s {
                preds[dst.index()].push(blk.id);
            }
            succs[blk.id.index()] = s;
        }
        (succs, preds)
    }

    /// Compute deterministic Reverse Postorder (RPO) of reachable blocks starting from `bb0`.
    pub fn reachable_rpo(&self) -> Vec<BlockId> {
        let mut visited = vec![false; self.blocks.len()];
        let mut postorder = Vec::with_capacity(self.blocks.len());
        // Iterative DFS to avoid call-stack overflow on deep CFGs.
        let mut stack: Vec<(BlockId, usize)> = vec![(BlockId::ENTRY, 0)];
        visited[0] = true;
        while let Some((blk_id, next_succ)) = stack.last_mut() {
            let mut succs = self.blocks[blk_id.index()].terminator.successors();
            // Visit secondary/else/exit branches before primary/then/loop-body branches so
            // postorder-reversed (RPO) lays out `[cond, then, else, merge]` and
            // `[header, body..., latch, exit]` contiguously.
            succs.reverse();
            if *next_succ < succs.len() {
                let target = succs[*next_succ];
                *next_succ += 1;
                if !visited[target.index()] {
                    visited[target.index()] = true;
                    stack.push((target, 0));
                }
            } else {
                let finished = *blk_id;
                stack.pop();
                postorder.push(finished);
            }
        }
        postorder.reverse();
        postorder
    }
}

struct SwMirBuilder {
    name: String,
    ssa_blake3: String,
    arity: usize,
    vreg_classes: Vec<RegClass>,
    entry_vregs: Vec<VReg>,
    ret_vreg: VReg,
    blocks: Vec<MirBlock>,
    loops: Vec<MirLoopMeta>,
    source_slot_map: BTreeMap<usize, VReg>,
    source_num_slots: usize,
    source_ret_slot: usize,
}

impl SwMirBuilder {
    fn new(prog: &StoreWorldSsaProgram) -> Result<Self, SharedRaError> {
        let num_slots = prog.num_slots();
        let mut vreg_classes = vec![RegClass::Gpr; num_slots];
        let mut source_slot_map = BTreeMap::new();
        for s in 0..num_slots {
            source_slot_map.insert(s, VReg(s as u32));
        }
        let mut entry_vregs = Vec::with_capacity(prog.arity());
        for a in 0..prog.arity() {
            entry_vregs.push(VReg(a as u32));
        }
        // Ensure ret_slot is valid even on degenerate 0-slot programs.
        if prog.ret_slot() >= vreg_classes.len() {
            vreg_classes.resize(prog.ret_slot() + 1, RegClass::Gpr);
        }
        Ok(Self {
            name: prog.fn_name().to_string(),
            ssa_blake3: prog.ssa_blake3().to_string(),
            arity: prog.arity(),
            vreg_classes,
            entry_vregs,
            ret_vreg: VReg(prog.ret_slot() as u32),
            blocks: Vec::new(),
            loops: Vec::new(),
            source_slot_map,
            source_num_slots: num_slots,
            source_ret_slot: prog.ret_slot(),
        })
    }

    fn alloc_temp_vreg(&mut self, class: RegClass) -> Result<VReg, SharedRaError> {
        let id = u32::try_from(self.vreg_classes.len()).map_err(|_| SharedRaError::InvalidMir {
            detail: "vreg count overflow".to_string(),
        })?;
        if id >= MAX_MIR_VREGS {
            return Err(SharedRaError::InvalidMir {
                detail: format!("vreg count exceeds MAX_MIR_VREGS ({MAX_MIR_VREGS})"),
            });
        }
        self.vreg_classes.push(class);
        Ok(VReg(id))
    }

    fn new_block(&mut self, loop_depth: u32) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(MirBlock {
            id,
            params: Vec::new(),
            insts: Vec::new(),
            terminator: MirTerminator::Trap { code: 0 },
            loop_depth,
        });
        id
    }

    fn push_inst(&mut self, blk: BlockId, inst: MirInst) {
        self.blocks[blk.index()].insts.push(inst);
    }

    fn set_terminator(&mut self, blk: BlockId, term: MirTerminator) {
        self.blocks[blk.index()].terminator = term;
    }

    fn slot_vreg(&self, slot: usize) -> Result<VReg, SharedRaError> {
        self.source_slot_map
            .get(&slot)
            .copied()
            .ok_or_else(|| SharedRaError::InvalidMir {
                detail: format!(
                    "StoreWorld slot {slot} out of bounds (num_slots={})",
                    self.source_num_slots
                ),
            })
    }

    fn lower_stmt(
        &mut self,
        cur: BlockId,
        stmt: &StoreWorldStmt,
        break_target: Option<BlockId>,
        loop_depth: u32,
    ) -> Result<BlockId, SharedRaError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(cur),
            StoreWorldStmt::SetConst { dst, imm } => {
                let d = self.slot_vreg(*dst)?;
                self.push_inst(cur, MirInst::Const { dst: d, imm: *imm });
                Ok(cur)
            }
            StoreWorldStmt::Copy { dst, src } => {
                let d = self.slot_vreg(*dst)?;
                let s = self.slot_vreg(*src)?;
                self.push_inst(cur, MirInst::Copy { dst: d, src: s });
                Ok(cur)
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let d = self.slot_vreg(*dst)?;
                let l = self.slot_vreg(*lhs)?;
                let r = self.slot_vreg(*rhs)?;
                self.push_inst(
                    cur,
                    MirInst::BinOp {
                        op: MirBinOp::from_scalar(*op),
                        dst: d,
                        lhs: l,
                        rhs: r,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                let d = self.slot_vreg(*dst)?;
                let b = self.slot_vreg(*base)?;
                let i = self.slot_vreg(*idx)?;
                self.push_inst(
                    cur,
                    MirInst::Load {
                        region: MirMemRegion::from_sw(*rc),
                        width: MirWidth::from_load_width(*width),
                        endian: MirEndian::Little,
                        dst: d,
                        base: b,
                        idx: i,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                let d = self.slot_vreg(*dst)?;
                let b = self.slot_vreg(*base)?;
                let i = self.slot_vreg(*idx)?;
                self.push_inst(
                    cur,
                    MirInst::Load {
                        region: MirMemRegion::from_sw(*rc),
                        width: MirWidth::from_load_width(*width),
                        endian: MirEndian::Big,
                        dst: d,
                        base: b,
                        idx: i,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                let b = self.slot_vreg(*base)?;
                let i = self.slot_vreg(*idx)?;
                let v = self.slot_vreg(*val)?;
                self.push_inst(
                    cur,
                    MirInst::Store {
                        region: MirMemRegion::from_sw(*rc),
                        width: MirWidth::from_store_width(*width),
                        endian: MirEndian::Little,
                        base: b,
                        idx: i,
                        val: v,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                let b = self.slot_vreg(*base)?;
                let i = self.slot_vreg(*idx)?;
                let v = self.slot_vreg(*val)?;
                self.push_inst(
                    cur,
                    MirInst::Store {
                        region: MirMemRegion::from_sw(*rc),
                        width: MirWidth::from_store_width(*width),
                        endian: MirEndian::Big,
                        base: b,
                        idx: i,
                        val: v,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                let d = self.slot_vreg(*dst)?;
                let mut vargs = Vec::with_capacity(args.len());
                for &a in args {
                    vargs.push(self.slot_vreg(a)?);
                }
                self.push_inst(
                    cur,
                    MirInst::Call {
                        dst: d,
                        callee_idx: *callee_idx,
                        callee_hash: callee_hash.as_str().to_string(),
                        is_store_world: false,
                        args: vargs,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                let d = self.slot_vreg(*dst)?;
                let mut vargs = Vec::with_capacity(args.len());
                for &a in args {
                    vargs.push(self.slot_vreg(a)?);
                }
                self.push_inst(
                    cur,
                    MirInst::Call {
                        dst: d,
                        callee_idx: *callee_idx,
                        callee_hash: callee_hash.as_str().to_string(),
                        is_store_world: true,
                        args: vargs,
                    },
                );
                Ok(cur)
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let cond_v = self.slot_vreg(*cond)?;
                let then_blk = self.new_block(loop_depth);
                let else_blk = self.new_block(loop_depth);
                let merge_blk = self.new_block(loop_depth);
                self.set_terminator(
                    cur,
                    MirTerminator::CondBranch {
                        cond: cond_v,
                        then_edge: BlockArgEdge::plain(then_blk),
                        else_edge: BlockArgEdge::plain(else_blk),
                    },
                );
                let then_end = self.lower_stmt(then_blk, then_body, break_target, loop_depth)?;
                self.set_terminator(then_end, MirTerminator::Jump(BlockArgEdge::plain(merge_blk)));
                let else_end = self.lower_stmt(else_blk, else_body, break_target, loop_depth)?;
                self.set_terminator(else_end, MirTerminator::Jump(BlockArgEdge::plain(merge_blk)));
                Ok(merge_blk)
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let count_v = self.slot_vreg(*count_slot)?;
                let iter_v = self.slot_vreg(*iter_slot)?;
                let cmp_v = self.alloc_temp_vreg(RegClass::Gpr)?;
                let one_v = self.alloc_temp_vreg(RegClass::Gpr)?;
                let inner_depth = loop_depth.saturating_add(1);
                // Reserve preorder loop ordinal BEFORE lowering nested loops inside `body`
                // (matches `store_world_locations::record_heads` preorder loop numbering).
                let ordinal = self.loops.len();
                self.loops.push(MirLoopMeta {
                    ordinal,
                    header_block: BlockId::ENTRY,
                    body_entry_block: BlockId::ENTRY,
                    latch_block: BlockId::ENTRY,
                    exit_block: BlockId::ENTRY,
                    iter_vreg: iter_v,
                    count_vreg: count_v,
                    iter_slot: *iter_slot,
                    count_slot: *count_slot,
                    body_blocks: BTreeSet::new(),
                });

                // Initialize `iter = 0` before entering the loop header.
                self.push_inst(cur, MirInst::Const { dst: iter_v, imm: 0 });
                let header_blk = self.new_block(inner_depth);
                let body_entry_blk = self.new_block(inner_depth);
                let exit_blk = self.new_block(loop_depth);
                self.set_terminator(cur, MirTerminator::Jump(BlockArgEdge::plain(header_blk)));

                // Header: `cmp_v = iter < count; if cmp_v { body } else { exit }`
                self.push_inst(
                    header_blk,
                    MirInst::BinOp {
                        op: MirBinOp::Ult,
                        dst: cmp_v,
                        lhs: iter_v,
                        rhs: count_v,
                    },
                );
                self.set_terminator(
                    header_blk,
                    MirTerminator::CondBranch {
                        cond: cmp_v,
                        then_edge: BlockArgEdge::plain(body_entry_blk),
                        else_edge: BlockArgEdge::plain(exit_blk),
                    },
                );

                let blocks_before_body = self.blocks.len();
                let body_end =
                    self.lower_stmt(body_entry_blk, body, Some(exit_blk), inner_depth)?;
                // Latch: `one_v = 1; iter = iter + one_v; jump header`
                self.push_inst(body_end, MirInst::Const { dst: one_v, imm: 1 });
                self.push_inst(
                    body_end,
                    MirInst::BinOp {
                        op: MirBinOp::Add,
                        dst: iter_v,
                        lhs: iter_v,
                        rhs: one_v,
                    },
                );
                self.set_terminator(
                    body_end,
                    MirTerminator::Jump(BlockArgEdge::plain(header_blk)),
                );

                let mut body_blocks = BTreeSet::new();
                body_blocks.insert(body_entry_blk);
                for idx in blocks_before_body..self.blocks.len() {
                    body_blocks.insert(BlockId(idx as u32));
                }
                self.loops[ordinal] = MirLoopMeta {
                    ordinal,
                    header_block: header_blk,
                    body_entry_block: body_entry_blk,
                    latch_block: body_end,
                    exit_block: exit_blk,
                    iter_vreg: iter_v,
                    count_vreg: count_v,
                    iter_slot: *iter_slot,
                    count_slot: *count_slot,
                    body_blocks,
                };
                Ok(exit_blk)
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                let target = break_target.ok_or_else(|| SharedRaError::InvalidMir {
                    detail: "BreakIf outside enclosing ForLoop".to_string(),
                })?;
                let cond_v = self.slot_vreg(*cond_slot)?;
                let cont_blk = self.new_block(loop_depth);
                self.set_terminator(
                    cur,
                    MirTerminator::CondBranch {
                        cond: cond_v,
                        then_edge: BlockArgEdge::plain(target),
                        else_edge: BlockArgEdge::plain(cont_blk),
                    },
                );
                Ok(cont_blk)
            }
            StoreWorldStmt::Pair(a, b) => {
                let mid = self.lower_stmt(cur, a, break_target, loop_depth)?;
                self.lower_stmt(mid, b, break_target, loop_depth)
            }
        }
    }

    fn finish(self) -> MirFunc {
        MirFunc {
            name: self.name,
            ssa_blake3: self.ssa_blake3,
            arity: self.arity,
            num_vregs: self.vreg_classes.len() as u32,
            vreg_classes: self.vreg_classes,
            entry_vregs: self.entry_vregs,
            ret_vreg: self.ret_vreg,
            blocks: self.blocks,
            loops: self.loops,
            source_slot_map: self.source_slot_map,
            source_num_slots: self.source_num_slots,
            source_ret_slot: self.source_ret_slot,
        }
    }
}

/// Deterministic MIR interpreter outcome for differential verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirEvalOutcome {
    Returned(u64),
    Trapped { code: u32 },
}

/// Pure deterministic reference interpreter for `MirFunc` (supports memory buffers,
/// block-parameter parallel copies, loops, and explicit `BoundsCheck` traps).
pub fn eval_mir_func(
    func: &MirFunc,
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
    step_budget: usize,
) -> Result<MirEvalOutcome, SharedRaError> {
    if args.len() != func.arity {
        return Err(SharedRaError::InvalidMir {
            detail: format!("eval_mir_func expected {} args, got {}", func.arity, args.len()),
        });
    }
    let mut regs = vec![0u64; func.num_vregs as usize];
    for (i, &v) in func.entry_vregs.iter().enumerate() {
        regs[v.index()] = args[i];
    }
    let mut cur = BlockId::ENTRY;
    let mut steps = 0usize;
    loop {
        let blk = &func.blocks[cur.index()];
        for inst in &blk.insts {
            steps = steps.saturating_add(1);
            if steps > step_budget {
                return Err(SharedRaError::InvalidMir {
                    detail: format!("MIR evaluation exceeded step budget ({step_budget})"),
                });
            }
            match inst {
                MirInst::Nop => {}
                MirInst::Const { dst, imm } => {
                    regs[dst.index()] = *imm;
                }
                MirInst::Copy { dst, src } => {
                    regs[dst.index()] = regs[src.index()];
                }
                MirInst::UnaryOp { op, dst, src } => {
                    regs[dst.index()] = op.eval(regs[src.index()]);
                }
                MirInst::BinOp { op, dst, lhs, rhs } => {
                    let lv = regs[lhs.index()];
                    let rv = regs[rhs.index()];
                    if matches!(op, MirBinOp::Udiv | MirBinOp::Urem) && rv == 0 {
                        return Ok(MirEvalOutcome::Trapped { code: 0xDEAD_D100 });
                    }
                    regs[dst.index()] = op.eval(lv, rv);
                }
                MirInst::Load {
                    region: _,
                    width,
                    endian,
                    dst,
                    base,
                    idx,
                } => {
                    let addr = regs[base.index()].wrapping_add(regs[idx.index()]);
                    let n = width.byte_len();
                    let mut bytes = [0u8; 8];
                    for (k, slot) in bytes.iter_mut().take(n).enumerate() {
                        *slot = *mem.get(&addr.wrapping_add(k as u64)).unwrap_or(&0);
                    }
                    let val = match (width, endian) {
                        (MirWidth::U8, _) => u64::from(bytes[0]),
                        (MirWidth::U16, MirEndian::Little) => {
                            u64::from(u16::from_le_bytes([bytes[0], bytes[1]]))
                        }
                        (MirWidth::U16, MirEndian::Big) => {
                            u64::from(u16::from_be_bytes([bytes[0], bytes[1]]))
                        }
                        (MirWidth::U32, MirEndian::Little) => {
                            u64::from(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
                        }
                        (MirWidth::U32, MirEndian::Big) => {
                            u64::from(u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
                        }
                        (MirWidth::U64, MirEndian::Little) => u64::from_le_bytes(bytes),
                        (MirWidth::U64, MirEndian::Big) => u64::from_be_bytes(bytes),
                    };
                    regs[dst.index()] = val;
                }
                MirInst::Store {
                    region: _,
                    width,
                    endian,
                    base,
                    idx,
                    val,
                } => {
                    let addr = regs[base.index()].wrapping_add(regs[idx.index()]);
                    let v = regs[val.index()];
                    let n = width.byte_len();
                    let bytes: [u8; 8] = match (width, endian) {
                        (MirWidth::U8, _) => [v as u8, 0, 0, 0, 0, 0, 0, 0],
                        (MirWidth::U16, MirEndian::Little) => {
                            let b = (v as u16).to_le_bytes();
                            [b[0], b[1], 0, 0, 0, 0, 0, 0]
                        }
                        (MirWidth::U16, MirEndian::Big) => {
                            let b = (v as u16).to_be_bytes();
                            [b[0], b[1], 0, 0, 0, 0, 0, 0]
                        }
                        (MirWidth::U32, MirEndian::Little) => {
                            let b = (v as u32).to_le_bytes();
                            [b[0], b[1], b[2], b[3], 0, 0, 0, 0]
                        }
                        (MirWidth::U32, MirEndian::Big) => {
                            let b = (v as u32).to_be_bytes();
                            [b[0], b[1], b[2], b[3], 0, 0, 0, 0]
                        }
                        (MirWidth::U64, MirEndian::Little) => v.to_le_bytes(),
                        (MirWidth::U64, MirEndian::Big) => v.to_be_bytes(),
                    };
                    for (k, &byte) in bytes.iter().take(n).enumerate() {
                        mem.insert(addr.wrapping_add(k as u64), byte);
                    }
                }
                MirInst::BoundsCheck {
                    value,
                    limit,
                    inclusive,
                    site_id,
                } => {
                    let v = regs[value.index()];
                    let lim = regs[limit.index()];
                    let ok = if *inclusive { v <= lim } else { v < lim };
                    if !ok {
                        return Ok(MirEvalOutcome::Trapped { code: *site_id });
                    }
                }
                MirInst::Call { .. } => {
                    return Err(SharedRaError::UnsupportedOp {
                        op: "Call",
                        detail: "eval_mir_func evaluates leaf MIR functions only".to_string(),
                    });
                }
            }
        }
        steps = steps.saturating_add(1);
        if steps > step_budget {
            return Err(SharedRaError::InvalidMir {
                detail: format!("MIR evaluation exceeded step budget ({step_budget})"),
            });
        }
        match &blk.terminator {
            MirTerminator::Return { value } => {
                return Ok(MirEvalOutcome::Returned(regs[value.index()]));
            }
            MirTerminator::Trap { code } => {
                return Ok(MirEvalOutcome::Trapped { code: *code });
            }
            MirTerminator::Jump(edge) => {
                let target_blk = &func.blocks[edge.target.index()];
                // Simultaneous parallel-copy semantics for block parameters.
                let vals: Vec<u64> = edge.args.iter().map(|v| regs[v.index()]).collect();
                for (param, val) in target_blk.params.iter().zip(vals.into_iter()) {
                    regs[param.index()] = val;
                }
                cur = edge.target;
            }
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                let edge = if regs[cond.index()] != 0 {
                    then_edge
                } else {
                    else_edge
                };
                let target_blk = &func.blocks[edge.target.index()];
                let vals: Vec<u64> = edge.args.iter().map(|v| regs[v.index()]).collect();
                for (param, val) in target_blk.params.iter().zip(vals.into_iter()) {
                    regs[param.index()] = val;
                }
                cur = edge.target;
            }
        }
    }
}
