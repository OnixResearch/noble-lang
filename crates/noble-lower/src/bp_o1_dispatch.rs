#![forbid(unsafe_code)]
//! Block-Parameter SSA (`noble_ssa::block_params`) Lowering to Real x86-64 Machine Code
//! + Zero-Symbol $O(1)$ BLAKE3 Contract-Slot Dispatch Table (`ContractSlotTable`).
//!
//! ## Part A — Block-Parameter SSA -> Flat Parallel-Copy IR -> x86-64 Machine Code
//! Consumes a validated `noble_ssa::block_params::ValidatedBlockParamFn`, lowers parameterized
//! `br`/`cbr` edges via `lower_block_params_to_parallel_copies` (preserving cyclic swaps such as
//! `%a <-> %b`), and emits real x86-64 machine code with deterministic stack-slot allocation,
//! PC-relative branch patching, and a safe byte-level x86-64 decoder/executor for parity
//! verification against `eval_block_param_fn`.
//!
//! ## Part B — Zero-Symbol $O(1)$ BLAKE3 Contract-Slot Dispatch Table
//! Replaces ELF `RUNPATH` / `ld.so` / `GNU_HASH` / GOT string symbol lookup with a deterministic,
//! read-only W^X `ContractSlotTable`:
//! - Resolves every 32-byte BLAKE3 `contract_id` ONCE at load/hot-swap time into a fixed `u16`
//!   slot index (`0..MAX_SLOTS`) backed by an 8-byte direct PC-relative `call rel32` (`0xE8`) stub
//!   (`0xE8 rel32; ret; int3; int3`) — zero indirect `call reg` (`0xFF /2`) gadgets, zero `ld.so`,
//!   zero GOT CoW page faults.
//! - Enforces directional contract subsumption (`c_new ⊑ c_old`) and exact `impl_cert` + machine
//!   code BLAKE3 verification on live hot-swap (`hot_swap_slot`), failing closed with
//!   `E_SLOT_SUBSUMPTION_VIOLATION` or `E_SLOT_HASH_MISMATCH`.
//! - Computes a deterministic `table_blake3` digest over the entire dispatch table for single-pass
//!   boot-time in-guest verification.

use std::collections::BTreeMap;
use std::fmt;

use crate::x86_typed::{
    encode_stream, AluOp, BranchRelaxPolicy, CondCode, Gpr, LabelId, LapInst, RegAllocInst,
    ShiftOp, TypedAsmProgram, X86EncodeError, X86ExtEncodeError,
};
use noble_ssa::block_params::{
    BpBinOp, BpInstKind, BpOperand, FlatLoweredFn, FlatTerminator, ValidatedBlockParamFn,
    lower_block_params_to_parallel_copies,
};
use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Constants & Fail-Closed Error Codes
// ---------------------------------------------------------------------------

/// Maximum number of dispatch slots in a `ContractSlotTable`.
pub const MAX_SLOTS: usize = 4096;

/// Size in bytes of each direct PC-relative `call rel32` (`0xE8`) dispatch stub:
/// `[0xE8, rel0, rel1, rel2, rel3, 0xC3, 0xCC, 0xCC]`.
pub const SLOT_STUB_SIZE: usize = 8;

/// Domain separation tag for `ImplCert` canonical BLAKE3 digest.
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";

/// Domain separation tag for `ContractSlotTable` canonical BLAKE3 digest.
pub const SLOT_TABLE_DOMAIN: &str = "noble-contract-slot-table/v1";

pub const E_BP_LOWER_TOO_MANY_PARAMS: &str = "E_BP_LOWER_TOO_MANY_PARAMS";
pub const E_BP_LOWER_UNKNOWN_VAR: &str = "E_BP_LOWER_UNKNOWN_VAR";
pub const E_BP_LOWER_UNKNOWN_BLOCK: &str = "E_BP_LOWER_UNKNOWN_BLOCK";
pub const E_BP_LOWER_REL32_OVERFLOW: &str = "E_BP_LOWER_REL32_OVERFLOW";
pub const E_BP_EXEC_ARG_ARITY: &str = "E_BP_EXEC_ARG_ARITY";
pub const E_BP_EXEC_STEP_BUDGET: &str = "E_BP_EXEC_STEP_BUDGET";
pub const E_BP_EXEC_DIV_BY_ZERO: &str = "E_BP_EXEC_DIV_BY_ZERO";
pub const E_BP_EXEC_INVALID_OPCODE: &str = "E_BP_EXEC_INVALID_OPCODE";
pub const E_BP_EXEC_OOB_IP: &str = "E_BP_EXEC_OOB_IP";

pub const E_SLOT_TABLE_FULL: &str = "E_SLOT_TABLE_FULL";
pub const E_SLOT_DUPLICATE_CONTRACT: &str = "E_SLOT_DUPLICATE_CONTRACT";
pub const E_SLOT_NOT_FOUND: &str = "E_SLOT_NOT_FOUND";
pub const E_SLOT_OUT_OF_BOUNDS: &str = "E_SLOT_OUT_OF_BOUNDS";
pub const E_SLOT_HASH_MISMATCH: &str = "E_SLOT_HASH_MISMATCH";
pub const E_SLOT_OFFSET_MISMATCH: &str = "E_SLOT_OFFSET_MISMATCH";
pub const E_SLOT_IMAGE_MISMATCH: &str = "E_SLOT_IMAGE_MISMATCH";
pub const E_SLOT_IMAGE_RANGE_OOB: &str = "E_SLOT_IMAGE_RANGE_OOB";
pub const E_SLOT_SUBSUMPTION_VIOLATION: &str = "E_SLOT_SUBSUMPTION_VIOLATION";
pub const E_SLOT_REL32_OVERFLOW: &str = "E_SLOT_REL32_OVERFLOW";
pub const E_SLOT_INDIRECT_GADGET_DETECTED: &str = "E_SLOT_INDIRECT_GADGET_DETECTED";

// Capability bit flags for directional subsumption.
pub const CAP_PURE: u64 = 0;
pub const CAP_MEM_READ: u64 = 1 << 0;
pub const CAP_MEM_WRITE: u64 = 1 << 1;
pub const CAP_NET_IO: u64 = 1 << 2;
pub const CAP_DMA: u64 = 1 << 3;
pub const CAP_MMIO: u64 = 1 << 4;

// ---------------------------------------------------------------------------
// Error Type
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BpDispatchError {
    pub code: String,
    pub message: String,
}

impl BpDispatchError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

impl fmt::Display for BpDispatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for BpDispatchError {}

// ---------------------------------------------------------------------------
// Part A: Block-Parameter SSA -> Flat IR -> Real x86-64 Machine Code
// ---------------------------------------------------------------------------

/// Compiled x86-64 machine-code artifact lowered from a `ValidatedBlockParamFn`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledBpX86Fn {
    pub name: String,
    pub param_count: usize,
    pub frame_bytes: u32,
    pub split_edge_count: usize,
    pub cycle_temp_count: usize,
    pub total_copy_count: usize,
    pub block_offsets: BTreeMap<String, usize>,
    pub code: Vec<u8>,
    pub code_blake3_hex: String,
}

/// Architectural execution result from `execute_x86_64_bp_code`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct X86ExecResult {
    pub return_value: i64,
    pub instructions_executed: usize,
}

struct X86Emitter {
    asm: TypedAsmProgram<LapInst>,
    slots: BTreeMap<String, i32>,
    block_labels: BTreeMap<String, LabelId>,
}

impl X86Emitter {
    fn new(slots: BTreeMap<String, i32>, flat: &FlatLoweredFn) -> Self {
        let mut asm = TypedAsmProgram::new();
        let mut block_labels = BTreeMap::new();
        for block in &flat.blocks {
            let label = asm.new_label();
            block_labels.insert(block.label.clone(), label);
        }
        Self {
            asm,
            slots,
            block_labels,
        }
    }

    fn slot_disp(&self, name: &str) -> Result<i32, BpDispatchError> {
        self.slots.get(name).copied().ok_or_else(|| {
            BpDispatchError::new(
                E_BP_LOWER_UNKNOWN_VAR,
                format!("unknown SSA variable `{name}` during x86-64 lowering"),
            )
        })
    }

    fn block_label(&self, target_label: &str) -> Result<LabelId, BpDispatchError> {
        self.block_labels.get(target_label).copied().ok_or_else(|| {
            BpDispatchError::new(
                E_BP_LOWER_UNKNOWN_BLOCK,
                format!("unknown branch target block `{target_label}`"),
            )
        })
    }

    fn emit_inst(&mut self, inst: LapInst) {
        self.asm.push(inst);
    }

    fn emit_base(&mut self, inst: RegAllocInst) {
        self.asm.push(LapInst::base(inst));
    }

    /// `mov r64, [rbp + disp32]` via LAP typed instruction.
    fn emit_load_slot(&mut self, reg: Gpr, name: &str) -> Result<(), BpDispatchError> {
        let disp32 = self.slot_disp(name)?;
        self.emit_inst(LapInst::LoadRbpDisp32 { dst: reg, disp32 });
        Ok(())
    }

    /// `mov [rbp + disp32], r64` via LAP typed instruction.
    fn emit_store_slot(&mut self, name: &str, reg: Gpr) -> Result<(), BpDispatchError> {
        let disp32 = self.slot_disp(name)?;
        self.emit_inst(LapInst::StoreRbpDisp32 { disp32, src: reg });
        Ok(())
    }

    /// `movabs r64, imm64` via LAP typed instruction.
    fn emit_mov_imm64(&mut self, reg: Gpr, imm: i64) {
        self.emit_base(RegAllocInst::MovImm64 {
            dst: reg,
            imm: imm as u64,
        });
    }

    /// Load a `BpOperand` into `reg`.
    fn emit_load_operand(&mut self, reg: Gpr, op: &BpOperand) -> Result<(), BpDispatchError> {
        match op {
            BpOperand::Var(name) => self.emit_load_slot(reg, name),
            BpOperand::Imm(imm) => {
                self.emit_mov_imm64(reg, *imm);
                Ok(())
            }
        }
    }

    /// Emit `jmp rel32` targeting `target_label`.
    fn emit_jmp(&mut self, target_label: &str) -> Result<(), BpDispatchError> {
        let target = self.block_label(target_label)?;
        self.asm.jmp(target);
        Ok(())
    }

    /// Emit `jne rel32` targeting `target_label`.
    fn emit_jne(&mut self, target_label: &str) -> Result<(), BpDispatchError> {
        let target = self.block_label(target_label)?;
        self.asm.jcc(CondCode::Ne, target);
        Ok(())
    }

    /// Emit `cmp rax, rcx; setcc al; movzx rax, al`.
    fn emit_cmp_setcc(&mut self, cc: CondCode) {
        self.emit_base(RegAllocInst::CmpRR {
            lhs: Gpr::Rax,
            rhs: Gpr::Rcx,
        });
        self.emit_base(RegAllocInst::SetccAl(cc));
        self.emit_inst(LapInst::MovzxAl64 { dst: Gpr::Rax });
    }

    /// Emit total, `#DE`-free signed 64-bit `Div` or `Rem` (`rax = dividend`, `rcx = divisor`):
    /// - `rcx == 0` -> `rax = 0`
    /// - `rax == i64::MIN && rcx == -1` -> `rax = i64::MIN` (`Div`) or `0` (`Rem`)
    /// - otherwise -> `cqo; idiv rcx` (and `mov rax, rdx` for `Rem`).
    fn emit_div_or_rem(&mut self, is_rem: bool) {
        let div_zero = self.asm.new_label();
        let do_idiv = self.asm.new_label();
        let done = self.asm.new_label();

        // Guard 1: test rcx, rcx; je div_zero
        self.emit_base(RegAllocInst::TestSelf(Gpr::Rcx));
        self.asm.jcc(CondCode::Eq, div_zero);

        // Guard 2: if rcx == -1 && rax == i64::MIN, avoid x86-64 idiv #DE trap.
        self.emit_mov_imm64(Gpr::Rdx, -1);
        self.emit_base(RegAllocInst::CmpRR {
            lhs: Gpr::Rcx,
            rhs: Gpr::Rdx,
        });
        self.asm.jcc(CondCode::Ne, do_idiv);

        self.emit_mov_imm64(Gpr::Rdx, i64::MIN);
        self.emit_base(RegAllocInst::CmpRR {
            lhs: Gpr::Rax,
            rhs: Gpr::Rdx,
        });
        self.asm.jcc(CondCode::Ne, do_idiv);

        // Overflow path: rax == i64::MIN && rcx == -1
        if is_rem {
            self.emit_mov_imm64(Gpr::Rax, 0);
        }
        // For Div, rax is already i64::MIN.
        self.asm.jmp(done);

        // div_zero:
        self.asm.bind_label(div_zero);
        self.emit_mov_imm64(Gpr::Rax, 0);
        self.asm.jmp(done);

        // do_idiv:
        self.asm.bind_label(do_idiv);
        self.emit_inst(LapInst::Cqo);
        self.emit_inst(LapInst::Idiv64(Gpr::Rcx));
        if is_rem {
            self.emit_base(RegAllocInst::MovRR {
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            });
        }

        // done:
        self.asm.bind_label(done);
    }
}

/// Assign deterministic `[rbp - 8*(idx+1)]` stack slots to every variable in a `FlatLoweredFn`.
fn assign_stack_slots(flat: &FlatLoweredFn) -> (BTreeMap<String, i32>, u32) {
    let mut slots: BTreeMap<String, i32> = BTreeMap::new();
    let mut alloc = |name: &str| {
        if !slots.contains_key(name) {
            let idx = slots.len() as i32;
            slots.insert(name.to_string(), -8 * (idx + 1));
        }
    };

    for p in &flat.params {
        alloc(&p.name);
    }
    for block in &flat.blocks {
        for inst in &block.insts {
            alloc(&inst.dst);
        }
        for copy in &block.edge_copies {
            alloc(&copy.dst);
        }
    }

    let raw_bytes = (slots.len() as u32) * 8;
    // Align stack frame to 16 bytes.
    let frame_bytes = (raw_bytes + 15) & !15;
    (slots, frame_bytes)
}

/// Lower a `ValidatedBlockParamFn` through `lower_block_params_to_parallel_copies`
/// and emit real x86-64 machine code.
pub fn lower_bp_fn_to_x86_64(
    validated: &ValidatedBlockParamFn,
) -> Result<CompiledBpX86Fn, BpDispatchError> {
    let flat = lower_block_params_to_parallel_copies(validated.func()).map_err(|e| {
        BpDispatchError {
            code: e.code,
            message: e.message,
        }
    })?;
    lower_flat_fn_to_x86_64(&flat)
}

/// Emit real x86-64 machine code from a `FlatLoweredFn` via LAP typed instructions.
pub fn lower_flat_fn_to_x86_64(flat: &FlatLoweredFn) -> Result<CompiledBpX86Fn, BpDispatchError> {
    // SysV AMD64 ABI register parameter order: rdi, rsi, rdx, rcx, r8, r9.
    const SYSV_PARAM_REGS: [Gpr; 6] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];
    if flat.params.len() > SYSV_PARAM_REGS.len() {
        return Err(BpDispatchError::new(
            E_BP_LOWER_TOO_MANY_PARAMS,
            format!(
                "function `{}` has {} parameters, exceeding SysV 6-register limit",
                flat.name,
                flat.params.len()
            ),
        ));
    }

    let (slots, frame_bytes) = assign_stack_slots(flat);
    let mut em = X86Emitter::new(slots, flat);

    // Function prologue:
    //   push rbp
    //   mov rbp, rsp
    //   sub rsp, frame_bytes
    em.emit_base(RegAllocInst::PushReg(Gpr::Rbp));
    em.emit_base(RegAllocInst::MovRR {
        dst: Gpr::Rbp,
        src: Gpr::Rsp,
    });
    if frame_bytes > 0 {
        em.emit_base(RegAllocInst::AluRI32 {
            op: AluOp::Sub,
            dst: Gpr::Rsp,
            imm32: frame_bytes as i32,
        });
    }

    // Spill incoming SysV ABI parameter registers into their stack slots.
    for (idx, param) in flat.params.iter().enumerate() {
        em.emit_store_slot(&param.name, SYSV_PARAM_REGS[idx])?;
    }

    for block in &flat.blocks {
        let blk_label = em.block_label(&block.label)?;
        em.asm.bind_label(blk_label);

        // Lower block body instructions.
        for inst in &block.insts {
            match &inst.kind {
                BpInstKind::Const { value } => {
                    em.emit_mov_imm64(Gpr::Rax, *value);
                    em.emit_store_slot(&inst.dst, Gpr::Rax)?;
                }
                BpInstKind::Mov { src } => {
                    em.emit_load_operand(Gpr::Rax, src)?;
                    em.emit_store_slot(&inst.dst, Gpr::Rax)?;
                }
                BpInstKind::BinOp { op, lhs, rhs } => {
                    em.emit_load_operand(Gpr::Rax, lhs)?;
                    em.emit_load_operand(Gpr::Rcx, rhs)?;
                    match op {
                        BpBinOp::Add => em.emit_base(RegAllocInst::AluRR {
                            op: AluOp::Add,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        }),
                        BpBinOp::Sub => em.emit_base(RegAllocInst::AluRR {
                            op: AluOp::Sub,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        }),
                        BpBinOp::Mul => em.emit_base(RegAllocInst::ImulRR {
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        }),
                        BpBinOp::Div => em.emit_div_or_rem(false),
                        BpBinOp::Rem => em.emit_div_or_rem(true),
                        BpBinOp::And => em.emit_base(RegAllocInst::AluRR {
                            op: AluOp::Band,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        }),
                        BpBinOp::Or => em.emit_base(RegAllocInst::AluRR {
                            op: AluOp::Bor,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        }),
                        BpBinOp::Xor => em.emit_base(RegAllocInst::AluRR {
                            op: AluOp::Bxor,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        }),
                        BpBinOp::Shl => em.emit_base(RegAllocInst::ShiftCl {
                            op: ShiftOp::Shl,
                            dst: Gpr::Rax,
                        }),
                        BpBinOp::Shr => em.emit_base(RegAllocInst::ShiftCl {
                            op: ShiftOp::Shr,
                            dst: Gpr::Rax,
                        }),
                        BpBinOp::Eq => em.emit_cmp_setcc(CondCode::Eq),
                        BpBinOp::Ne => em.emit_cmp_setcc(CondCode::Ne),
                        BpBinOp::Lt => em.emit_cmp_setcc(CondCode::Slt),
                        BpBinOp::Le => em.emit_cmp_setcc(CondCode::Sle),
                        BpBinOp::Gt => em.emit_cmp_setcc(CondCode::Sgt),
                        BpBinOp::Ge => em.emit_cmp_setcc(CondCode::Sge),
                    }
                    em.emit_store_slot(&inst.dst, Gpr::Rax)?;
                }
                BpInstKind::Select {
                    cond,
                    then_val,
                    else_val,
                } => {
                    em.emit_load_operand(Gpr::Rax, cond)?;
                    em.emit_load_operand(Gpr::Rcx, then_val)?;
                    em.emit_load_operand(Gpr::Rdx, else_val)?;
                    em.emit_base(RegAllocInst::TestSelf(Gpr::Rax));
                    em.emit_inst(LapInst::Cmovcc64 {
                        cc: CondCode::Ne,
                        dst: Gpr::Rdx,
                        src: Gpr::Rcx,
                    });
                    em.emit_store_slot(&inst.dst, Gpr::Rdx)?;
                }
            }
        }

        // Lower sequentialized parallel copies (preserves cyclic swaps `%a <-> %b`).
        for copy in &block.edge_copies {
            em.emit_load_operand(Gpr::Rax, &copy.src)?;
            em.emit_store_slot(&copy.dst, Gpr::Rax)?;
        }

        // Lower terminator.
        match &block.term {
            FlatTerminator::Br { target } => {
                em.emit_jmp(target)?;
            }
            FlatTerminator::Cbr {
                cond,
                then_target,
                else_target,
            } => {
                em.emit_load_operand(Gpr::Rax, cond)?;
                em.emit_base(RegAllocInst::TestSelf(Gpr::Rax));
                em.emit_jne(then_target)?;
                em.emit_jmp(else_target)?;
            }
            FlatTerminator::Ret { value } => {
                em.emit_load_operand(Gpr::Rax, value)?;
                // Epilogue: mov rsp, rbp; pop rbp; ret
                em.emit_base(RegAllocInst::MovRR {
                    dst: Gpr::Rsp,
                    src: Gpr::Rbp,
                });
                em.emit_base(RegAllocInst::PopReg(Gpr::Rbp));
                em.emit_base(RegAllocInst::Ret);
            }
        }
    }

    let encoded = em
        .asm
        .encode_leaf(BranchRelaxPolicy::FixedRel32)
        .map_err(|err| match err {
            X86ExtEncodeError::Base(X86EncodeError::BranchOutOfRange { disp, .. }) => {
                BpDispatchError::new(
                    E_BP_LOWER_REL32_OVERFLOW,
                    format!("branch displacement {disp} overflows rel32"),
                )
            }
            other => BpDispatchError::new(
                E_BP_LOWER_REL32_OVERFLOW,
                format!("LAP x86-64 encoding error: {other}"),
            ),
        })?;

    let mut block_offsets: BTreeMap<String, usize> = BTreeMap::new();
    for (name, label) in &em.block_labels {
        let off = encoded.label_offset(*label).map_err(|_| {
            BpDispatchError::new(
                E_BP_LOWER_UNKNOWN_BLOCK,
                format!("unknown branch target block `{name}`"),
            )
        })?;
        block_offsets.insert(name.clone(), off);
    }

    let code_blake3_hex = blake3::hash(&encoded.bytes).to_hex().to_string();

    Ok(CompiledBpX86Fn {
        name: flat.name.clone(),
        param_count: flat.params.len(),
        frame_bytes,
        split_edge_count: flat.split_edge_count,
        cycle_temp_count: flat.cycle_temp_count,
        total_copy_count: flat.total_copy_count,
        block_offsets,
        code: encoded.bytes,
        code_blake3_hex,
    })
}

/// Safe, exact byte-level x86-64 architectural decoder & executor for compiled
/// `CompiledBpX86Fn` machine bytes (zero `unsafe`, verifies emitted bytes directly).
pub fn execute_x86_64_bp_code(
    compiled: &CompiledBpX86Fn,
    args: &[i64],
    step_budget: usize,
) -> Result<X86ExecResult, BpDispatchError> {
    if args.len() != compiled.param_count {
        return Err(BpDispatchError::new(
            E_BP_EXEC_ARG_ARITY,
            format!(
                "expected {} arguments for `{}`, got {}",
                compiled.param_count,
                compiled.name,
                args.len()
            ),
        ));
    }

    const SYSV_PARAM_REGS: [usize; 6] = [7, 6, 2, 1, 8, 9];
    // Registers: 0=rax, 1=rcx, 2=rdx, 4=rsp, 5=rbp, 6=rsi, 7=rdi, 8=r8, 9=r9
    let mut regs = [0i64; 16];
    let mut stack: BTreeMap<i64, i64> = BTreeMap::new();
    regs[4] = 0x10_0000; // initial rsp
    regs[5] = 0x20_0000; // caller rbp sentinel
    for (i, &val) in args.iter().enumerate() {
        regs[SYSV_PARAM_REGS[i]] = val;
    }

    let code = &compiled.code;
    let mut ip: usize = 0;
    let mut zf = false;
    let mut sf = false;
    let mut of = false;
    let mut steps: usize = 0;

    let read_i32 = |buf: &[u8], pos: usize| -> Result<i32, BpDispatchError> {
        let slice = buf
            .get(pos..pos + 4)
            .ok_or_else(|| BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated imm32/disp32"))?;
        Ok(i32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    };
    let read_i64 = |buf: &[u8], pos: usize| -> Result<i64, BpDispatchError> {
        let slice = buf
            .get(pos..pos + 8)
            .ok_or_else(|| BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated imm64"))?;
        Ok(i64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    };

    loop {
        if steps >= step_budget {
            return Err(BpDispatchError::new(
                E_BP_EXEC_STEP_BUDGET,
                format!("x86-64 execution exceeded step budget {step_budget}"),
            ));
        }
        let b0 = *code.get(ip).ok_or_else(|| {
            BpDispatchError::new(E_BP_EXEC_OOB_IP, format!("ip {ip} out of bounds"))
        })?;
        steps += 1;

        match b0 {
            // push rbp
            0x55 => {
                regs[4] -= 8;
                stack.insert(regs[4], regs[5]);
                ip += 1;
            }
            // pop rbp
            0x5D => {
                regs[5] = stack.get(&regs[4]).copied().unwrap_or(0);
                regs[4] += 8;
                ip += 1;
            }
            // ret
            0xC3 => {
                return Ok(X86ExecResult {
                    return_value: regs[0],
                    instructions_executed: steps,
                });
            }
            // jmp rel32
            0xE9 => {
                let rel = read_i32(code, ip + 1)?;
                let next = (ip + 5) as isize + (rel as isize);
                ip = usize::try_from(next).map_err(|_| {
                    BpDispatchError::new(E_BP_EXEC_OOB_IP, format!("negative jmp target {next}"))
                })?;
            }
            // 0x0F two-byte opcodes: je rel32, jne rel32, setcc al
            0x0F => {
                let b1 = *code.get(ip + 1).ok_or_else(|| {
                    BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated 0x0F opcode")
                })?;
                match b1 {
                    0x84 | 0x85 => {
                        let rel = read_i32(code, ip + 2)?;
                        let taken = if b1 == 0x84 { zf } else { !zf };
                        if taken {
                            let next = (ip + 6) as isize + (rel as isize);
                            ip = usize::try_from(next).map_err(|_| {
                                BpDispatchError::new(
                                    E_BP_EXEC_OOB_IP,
                                    format!("negative jcc target {next}"),
                                )
                            })?;
                        } else {
                            ip += 6;
                        }
                    }
                    0x94 | 0x95 | 0x9C | 0x9D | 0x9E | 0x9F => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated setcc")
                        })?;
                        if modrm != 0xC0 {
                            return Err(BpDispatchError::new(
                                E_BP_EXEC_INVALID_OPCODE,
                                format!("unexpected setcc modrm 0x{modrm:02x}"),
                            ));
                        }
                        let cond = match b1 {
                            0x94 => zf,               // sete
                            0x95 => !zf,              // setne
                            0x9C => sf != of,         // setl
                            0x9D => sf == of,         // setge
                            0x9E => zf || (sf != of), // setle
                            0x9F => !zf && (sf == of), // setg
                            _ => false,
                        };
                        regs[0] = (regs[0] & !0xFF) | i64::from(cond);
                        ip += 3;
                    }
                    _ => {
                        return Err(BpDispatchError::new(
                            E_BP_EXEC_INVALID_OPCODE,
                            format!("unsupported 0x0F 0x{b1:02x} at ip={ip}"),
                        ));
                    }
                }
            }
            // REX.W (0x48) or REX.WR (0x4C)
            0x48 | 0x4C => {
                let rex_r = if b0 == 0x4C { 8usize } else { 0usize };
                let op = *code.get(ip + 1).ok_or_else(|| {
                    BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated REX instruction")
                })?;
                match op {
                    // movabs r64, imm64
                    0xB8..=0xBF => {
                        let reg = (op - 0xB8) as usize;
                        regs[reg] = read_i64(code, ip + 2)?;
                        ip += 10;
                    }
                    // mov r64, [rbp + disp32]
                    0x8B => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated mov load")
                        })?;
                        let reg = (((modrm >> 3) & 0x07) as usize) | rex_r;
                        let disp = read_i32(code, ip + 3)?;
                        let addr = regs[5] + i64::from(disp);
                        regs[reg] = stack.get(&addr).copied().unwrap_or(0);
                        ip += 7;
                    }
                    // mov [rbp + disp32], r64 OR mov rbp, rsp OR mov rsp, rbp OR mov rax, rdx
                    0x89 => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated mov store")
                        })?;
                        match modrm {
                            0xE5 => {
                                regs[5] = regs[4]; // mov rbp, rsp
                                ip += 3;
                            }
                            0xEC => {
                                regs[4] = regs[5]; // mov rsp, rbp
                                ip += 3;
                            }
                            0xD0 => {
                                regs[0] = regs[2]; // mov rax, rdx
                                ip += 3;
                            }
                            _ if (modrm & 0xC7) == 0x85 => {
                                let reg = (((modrm >> 3) & 0x07) as usize) | rex_r;
                                let disp = read_i32(code, ip + 3)?;
                                let addr = regs[5] + i64::from(disp);
                                stack.insert(addr, regs[reg]);
                                ip += 7;
                            }
                            _ => {
                                return Err(BpDispatchError::new(
                                    E_BP_EXEC_INVALID_OPCODE,
                                    format!("unsupported 0x89 modrm 0x{modrm:02x} at ip={ip}"),
                                ));
                            }
                        }
                    }
                    // sub rsp, imm32
                    0x81 => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated sub rsp")
                        })?;
                        if modrm != 0xEC {
                            return Err(BpDispatchError::new(
                                E_BP_EXEC_INVALID_OPCODE,
                                format!("unsupported 0x81 modrm 0x{modrm:02x}"),
                            ));
                        }
                        let imm = read_i32(code, ip + 3)?;
                        regs[4] = regs[4].wrapping_sub(i64::from(imm));
                        ip += 7;
                    }
                    // add rax, rcx
                    0x01 => {
                        regs[0] = regs[0].wrapping_add(regs[1]);
                        ip += 3;
                    }
                    // sub rax, rcx
                    0x29 => {
                        regs[0] = regs[0].wrapping_sub(regs[1]);
                        ip += 3;
                    }
                    // and rax, rcx
                    0x21 => {
                        regs[0] &= regs[1];
                        ip += 3;
                    }
                    // or rax, rcx
                    0x09 => {
                        regs[0] |= regs[1];
                        ip += 3;
                    }
                    // xor rax, rcx
                    0x31 => {
                        regs[0] ^= regs[1];
                        ip += 3;
                    }
                    // cmp r/m64, r64 (0xC8: rax,rcx; 0xD0: rax,rdx; 0xD1: rcx,rdx)
                    0x39 => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated cmp")
                        })?;
                        let (lhs, rhs) = match modrm {
                            0xC8 => (regs[0], regs[1]),
                            0xD0 => (regs[0], regs[2]),
                            0xD1 => (regs[1], regs[2]),
                            _ => {
                                return Err(BpDispatchError::new(
                                    E_BP_EXEC_INVALID_OPCODE,
                                    format!("unsupported 0x39 modrm 0x{modrm:02x} at ip={ip}"),
                                ));
                            }
                        };
                        let (diff, overflow) = lhs.overflowing_sub(rhs);
                        zf = diff == 0;
                        sf = diff < 0;
                        of = overflow;
                        ip += 3;
                    }
                    // test r/m64, r64 (0xC0: rax,rax; 0xC9: rcx,rcx)
                    0x85 => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated test")
                        })?;
                        let res = match modrm {
                            0xC0 => regs[0],
                            0xC9 => regs[1],
                            _ => {
                                return Err(BpDispatchError::new(
                                    E_BP_EXEC_INVALID_OPCODE,
                                    format!("unsupported 0x85 modrm 0x{modrm:02x} at ip={ip}"),
                                ));
                            }
                        };
                        zf = res == 0;
                        sf = res < 0;
                        of = false;
                        ip += 3;
                    }
                    // cqo
                    0x99 => {
                        regs[2] = if regs[0] < 0 { -1 } else { 0 };
                        ip += 2;
                    }
                    // idiv rcx (faithful x86-64 #DE trap on divisor==0 or i64::MIN / -1)
                    0xF7 => {
                        let divisor = regs[1];
                        let dividend = regs[0];
                        if divisor == 0 || (dividend == i64::MIN && divisor == -1) {
                            return Err(BpDispatchError::new(
                                E_BP_EXEC_DIV_BY_ZERO,
                                "x86-64 idiv #DE trap (div by zero or i64::MIN / -1)",
                            ));
                        }
                        regs[0] = dividend.wrapping_div(divisor);
                        regs[2] = dividend.wrapping_rem(divisor);
                        ip += 3;
                    }
                    // shl rax, cl (0xE0) / shr rax, cl (0xE8, logical) / sar rax, cl (0xF8, arithmetic)
                    0xD3 => {
                        let modrm = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated shift")
                        })?;
                        let shift = (regs[1] as u32) & 63;
                        match modrm {
                            0xE0 => regs[0] = regs[0].wrapping_shl(shift),
                            0xE8 => regs[0] = ((regs[0] as u64).wrapping_shr(shift)) as i64,
                            0xF8 => regs[0] = regs[0].wrapping_shr(shift),
                            _ => {
                                return Err(BpDispatchError::new(
                                    E_BP_EXEC_INVALID_OPCODE,
                                    format!("unsupported 0xD3 modrm 0x{modrm:02x}"),
                                ));
                            }
                        }
                        ip += 3;
                    }
                    // 0x48 0x0F ... (imul, cmovne, movzx)
                    0x0F => {
                        let op2 = *code.get(ip + 2).ok_or_else(|| {
                            BpDispatchError::new(E_BP_EXEC_OOB_IP, "truncated 0x48 0x0F")
                        })?;
                        match op2 {
                            0xAF => {
                                regs[0] = regs[0].wrapping_mul(regs[1]);
                                ip += 4;
                            }
                            0x45 => {
                                if !zf {
                                    regs[2] = regs[1];
                                }
                                ip += 4;
                            }
                            0xB6 => {
                                regs[0] &= 0xFF;
                                ip += 4;
                            }
                            _ => {
                                return Err(BpDispatchError::new(
                                    E_BP_EXEC_INVALID_OPCODE,
                                    format!("unsupported 0x48 0x0F 0x{op2:02x} at ip={ip}"),
                                ));
                            }
                        }
                    }
                    _ => {
                        return Err(BpDispatchError::new(
                            E_BP_EXEC_INVALID_OPCODE,
                            format!("unsupported REX opcode 0x{op:02x} at ip={ip}"),
                        ));
                    }
                }
            }
            _ => {
                return Err(BpDispatchError::new(
                    E_BP_EXEC_INVALID_OPCODE,
                    format!("unsupported opcode 0x{b0:02x} at ip={ip}"),
                ));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Part B: Zero-Symbol O(1) BLAKE3 Contract-Slot Dispatch Table
// ---------------------------------------------------------------------------

/// Portable contract descriptor governing a dispatchable slot.
/// Zero `..` wildcards permitted in digest or subsumption checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractDescriptor {
    pub contract_id: [u8; 32],
    pub spec_id: [u8; 32],
    pub max_stack_bytes: u32,
    pub max_step_budget: u64,
    pub capabilities: u64,
    pub requires_isa_mask: u32,
}

impl ContractDescriptor {
    /// Directional contract subsumption (`self ⊑ old`):
    /// `self` may hot-swap in for `old` iff it preserves `spec_id`, does not increase
    /// stack or step budgets, and requests no new capabilities or ISA features.
    pub fn subsumes(&self, old: &Self) -> Result<(), BpDispatchError> {
        let Self {
            contract_id: _,
            spec_id: new_spec,
            max_stack_bytes: new_stack,
            max_step_budget: new_steps,
            capabilities: new_caps,
            requires_isa_mask: new_isa,
        } = self;
        let Self {
            contract_id: _,
            spec_id: old_spec,
            max_stack_bytes: old_stack,
            max_step_budget: old_steps,
            capabilities: old_caps,
            requires_isa_mask: old_isa,
        } = old;

        if new_spec != old_spec {
            return Err(BpDispatchError::new(
                E_SLOT_SUBSUMPTION_VIOLATION,
                "hot-swap spec_id mismatch: new implementation does not satisfy the same pure spec",
            ));
        }
        if new_stack > old_stack {
            return Err(BpDispatchError::new(
                E_SLOT_SUBSUMPTION_VIOLATION,
                format!("hot-swap stack growth: {new_stack} > {old_stack}"),
            ));
        }
        if new_steps > old_steps {
            return Err(BpDispatchError::new(
                E_SLOT_SUBSUMPTION_VIOLATION,
                format!("hot-swap step budget growth: {new_steps} > {old_steps}"),
            ));
        }
        if (*new_caps & !*old_caps) != 0 {
            return Err(BpDispatchError::new(
                E_SLOT_SUBSUMPTION_VIOLATION,
                format!(
                    "hot-swap capability escalation: new=0x{new_caps:x} old=0x{old_caps:x}"
                ),
            ));
        }
        if (*new_isa & !*old_isa) != 0 {
            return Err(BpDispatchError::new(
                E_SLOT_SUBSUMPTION_VIOLATION,
                format!("hot-swap ISA requirement escalation: new=0x{new_isa:x} old=0x{old_isa:x}"),
            ));
        }
        Ok(())
    }
}

/// Immutable executable RX image owning the exact machine-code bytes.
///
/// Hands out private-constructor [`VerifiedImageRange`] handles whose `(offset, len, blake3)`
/// triple is derived strictly from the exact same immutable byte slice inside this image,
/// making detached `(cert, code_slice, code_offset)` tuples a compile-time impossibility.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedExecutableImage {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
}

impl VerifiedExecutableImage {
    /// Construct an immutable executable image and compute its whole-image BLAKE3 digest.
    pub fn new(bytes: Vec<u8>) -> Self {
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Self {
            bytes,
            image_blake3,
        }
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Derive a bound [`VerifiedImageRange`] handle from `[offset .. offset + len]` of this
    /// immutable image. Fails closed with `E_SLOT_IMAGE_RANGE_OOB` if out of bounds.
    pub fn range(&self, offset: u32, len: u32) -> Result<VerifiedImageRange, BpDispatchError> {
        let start = offset as usize;
        let end = start.checked_add(len as usize).ok_or_else(|| {
            BpDispatchError::new(
                E_SLOT_IMAGE_RANGE_OOB,
                format!("image range overflow: offset={offset}, len={len}"),
            )
        })?;
        let slice = self.bytes.get(start..end).ok_or_else(|| {
            BpDispatchError::new(
                E_SLOT_IMAGE_RANGE_OOB,
                format!(
                    "image range [{}..{}) out of bounds for image len {}",
                    start,
                    end,
                    self.bytes.len()
                ),
            )
        })?;
        let blake3 = *blake3::hash(slice).as_bytes();
        Ok(VerifiedImageRange {
            image_blake3: self.image_blake3,
            offset,
            len,
            blake3,
        })
    }
}

/// Private-constructor handle binding an exact `(offset, len, blake3)` range inside an immutable
/// [`VerifiedExecutableImage`]. Intentionally does NOT derive `Deserialize` so callers cannot
/// forge a detached `(offset, blake3)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedImageRange {
    image_blake3: [u8; 32],
    offset: u32,
    len: u32,
    blake3: [u8; 32],
}

impl VerifiedImageRange {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn offset(&self) -> u32 {
        self.offset
    }

    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn blake3(&self) -> [u8; 32] {
        self.blake3
    }
}

/// Verified implementation certificate carrying an externally certified proof digest
/// (`impl_cert_blake3`) that binds a `ContractDescriptor` to an exact RX machine-code
/// range `(code_offset, code_len, code_blake3)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImplCert {
    pub contract: ContractDescriptor,
    pub code_blake3: [u8; 32],
    pub code_offset: u32,
    pub code_len: u32,
    pub impl_cert_blake3: [u8; 32],
}

impl ImplCert {
    /// Compute the canonical BLAKE3 digest of an `ImplCert` over every field (zero `..` wildcards).
    pub fn compute_digest(
        contract: &ContractDescriptor,
        code_blake3: &[u8; 32],
        code_offset: u32,
        code_len: u32,
    ) -> [u8; 32] {
        let ContractDescriptor {
            contract_id,
            spec_id,
            max_stack_bytes,
            max_step_budget,
            capabilities,
            requires_isa_mask,
        } = contract;

        let mut hasher = blake3::Hasher::new();
        hasher.update(IMPL_CERT_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(contract_id);
        hasher.update(spec_id);
        hasher.update(&max_stack_bytes.to_le_bytes());
        hasher.update(&max_step_budget.to_le_bytes());
        hasher.update(&capabilities.to_le_bytes());
        hasher.update(&requires_isa_mask.to_le_bytes());
        hasher.update(code_blake3);
        hasher.update(&code_offset.to_le_bytes());
        hasher.update(&code_len.to_le_bytes());
        *hasher.finalize().as_bytes()
    }

    /// Construct an `ImplCert` bound to a [`VerifiedImageRange`] from an immutable RX image.
    pub fn from_verified_range(contract: ContractDescriptor, range: &VerifiedImageRange) -> Self {
        let code_blake3 = range.blake3();
        let code_offset = range.offset();
        let code_len = range.len();
        let impl_cert_blake3 =
            Self::compute_digest(&contract, &code_blake3, code_offset, code_len);
        Self {
            contract,
            code_blake3,
            code_offset,
            code_len,
            impl_cert_blake3,
        }
    }

    /// Fail-closed verification of offset, length, machine-code BLAKE3, and canonical
    /// `impl_cert_blake3` against a bound [`VerifiedImageRange`].
    pub fn verify_range(&self, range: &VerifiedImageRange) -> Result<(), BpDispatchError> {
        let Self {
            contract,
            code_blake3,
            code_offset,
            code_len,
            impl_cert_blake3,
        } = self;

        if *code_offset != range.offset() {
            return Err(BpDispatchError::new(
                E_SLOT_OFFSET_MISMATCH,
                format!(
                    "code offset mismatch: cert expects 0x{:x}, verified image range is at 0x{:x}",
                    code_offset,
                    range.offset()
                ),
            ));
        }
        if *code_len != range.len() {
            return Err(BpDispatchError::new(
                E_SLOT_HASH_MISMATCH,
                format!(
                    "code length mismatch: cert expects {code_len}, verified image range len is {}",
                    range.len()
                ),
            ));
        }
        if *code_blake3 != range.blake3() {
            return Err(BpDispatchError::new(
                E_SLOT_HASH_MISMATCH,
                "machine code BLAKE3 mismatch against ImplCert",
            ));
        }
        let expected_cert_hash =
            Self::compute_digest(contract, code_blake3, *code_offset, *code_len);
        if expected_cert_hash != *impl_cert_blake3 {
            return Err(BpDispatchError::new(
                E_SLOT_HASH_MISMATCH,
                "ImplCert canonical BLAKE3 digest mismatch",
            ));
        }
        Ok(())
    }
}

/// One slot in the read-only W^X `ContractSlotTable`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlotEntry {
    pub slot_index: u16,
    pub generation: u64,
    pub cert: ImplCert,
    pub stub_bytes: [u8; SLOT_STUB_SIZE],
}

/// Receipt emitted after a successful atomic `hot_swap_slot`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HotSwapReceipt {
    pub slot_index: u16,
    pub new_generation: u64,
    pub old_table_blake3: [u8; 32],
    pub new_table_blake3: [u8; 32],
}

/// Encode an 8-byte direct PC-relative `call rel32` (`0xE8`) stub via LAP typed instructions:
/// `call rel32; ret; int3; int3`.
fn encode_direct_call_stub(
    stub_offset: u32,
    target_code_offset: u32,
) -> Result<[u8; SLOT_STUB_SIZE], BpDispatchError> {
    let next_ip = i64::from(stub_offset) + 5;
    let rel = i64::from(target_code_offset) - next_ip;
    let rel32 = i32::try_from(rel).map_err(|_| {
        BpDispatchError::new(
            E_SLOT_REL32_OVERFLOW,
            format!("stub target displacement {rel} overflows rel32"),
        )
    })?;
    let bytes = encode_stream(&[
        RegAllocInst::CallRel32 { rel32 },
        RegAllocInst::Ret,
        RegAllocInst::Int3,
        RegAllocInst::Int3,
    ])
    .map_err(|e| BpDispatchError::new(E_SLOT_REL32_OVERFLOW, format!("LAP stub encode failed: {e}")))?;
    let mut out = [0u8; SLOT_STUB_SIZE];
    out.copy_from_slice(&bytes);
    Ok(out)
}

/// Private-constructor handle proving that a dispatch slot's emitted `0xE8 rel32` stub
/// resolves to a verified [`VerifiedImageRange`] inside a specific [`VerifiedExecutableImage`]
/// instance and generation. Intentionally does NOT derive `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedDispatchEntry {
    image_blake3: [u8; 32],
    image_generation: u64,
    range: VerifiedImageRange,
    cert: ImplCert,
}

impl AdmittedDispatchEntry {
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn range(&self) -> &VerifiedImageRange {
        &self.range
    }

    pub fn cert(&self) -> &ImplCert {
        &self.cert
    }
}

/// Deterministic, read-only W^X, zero-symbol $O(1)$ BLAKE3 Contract-Slot Dispatch Table
/// bound to a specific [`VerifiedExecutableImage`] instance and generation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractSlotTable {
    bound_image_blake3: [u8; 32],
    image_generation: u64,
    stub_base_offset: u32,
    slots: Vec<SlotEntry>,
    contract_to_slot: BTreeMap<[u8; 32], u16>,
}

impl ContractSlotTable {
    /// Create a new empty dispatch table bound to `image` and `image_generation`, rooted at
    /// `stub_base_offset` inside that image. Fails closed if `stub_base_offset` is out of bounds.
    pub fn for_image(
        image: &VerifiedExecutableImage,
        image_generation: u64,
        stub_base_offset: u32,
    ) -> Result<Self, BpDispatchError> {
        if (stub_base_offset as usize) >= image.len() {
            return Err(BpDispatchError::new(
                E_SLOT_IMAGE_RANGE_OOB,
                format!(
                    "stub_base_offset 0x{stub_base_offset:x} out of bounds for image len 0x{:x}",
                    image.len()
                ),
            ));
        }
        Ok(Self {
            bound_image_blake3: image.image_blake3(),
            image_generation,
            stub_base_offset,
            slots: Vec::new(),
            contract_to_slot: BTreeMap::new(),
        })
    }

    pub fn bound_image_blake3(&self) -> [u8; 32] {
        self.bound_image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Register a verified `ImplCert` + bound [`VerifiedImageRange`] at load time, returning its
    /// fixed `u16` slot. Fails closed with `E_SLOT_IMAGE_MISMATCH` if `range` comes from a
    /// different image than the one this table is bound to.
    pub fn register_slot(
        &mut self,
        cert: ImplCert,
        range: &VerifiedImageRange,
    ) -> Result<u16, BpDispatchError> {
        if range.image_blake3() != self.bound_image_blake3 {
            return Err(BpDispatchError::new(
                E_SLOT_IMAGE_MISMATCH,
                "VerifiedImageRange does not belong to this ContractSlotTable's bound image",
            ));
        }
        if self.slots.len() >= MAX_SLOTS {
            return Err(BpDispatchError::new(
                E_SLOT_TABLE_FULL,
                format!("dispatch table reached MAX_SLOTS ({MAX_SLOTS})"),
            ));
        }
        cert.verify_range(range)?;
        if self.contract_to_slot.contains_key(&cert.contract.contract_id) {
            return Err(BpDispatchError::new(
                E_SLOT_DUPLICATE_CONTRACT,
                "contract_id already registered in dispatch table",
            ));
        }

        let slot_index = self.slots.len() as u16;
        let stub_offset = self
            .stub_base_offset
            .checked_add(u32::from(slot_index) * (SLOT_STUB_SIZE as u32))
            .ok_or_else(|| {
                BpDispatchError::new(E_SLOT_REL32_OVERFLOW, "stub_base_offset overflow")
            })?;
        let stub_bytes = encode_direct_call_stub(stub_offset, range.offset())?;

        let contract_id = cert.contract.contract_id;
        self.slots.push(SlotEntry {
            slot_index,
            generation: 1,
            cert,
            stub_bytes,
        });
        self.contract_to_slot.insert(contract_id, slot_index);
        Ok(slot_index)
    }

    /// Resolve a 32-byte BLAKE3 `contract_id` ONCE at load time into its fixed `u16` slot index.
    pub fn resolve_slot(&self, contract_id: &[u8; 32]) -> Result<u16, BpDispatchError> {
        self.contract_to_slot.get(contract_id).copied().ok_or_else(|| {
            BpDispatchError::new(E_SLOT_NOT_FOUND, "contract_id not found in dispatch table")
        })
    }

    /// $O(1)$ runtime dispatch lookup by fixed `u16` slot index (direct array indexing).
    pub fn dispatch_slot(&self, slot: u16) -> Result<&SlotEntry, BpDispatchError> {
        self.slots.get(slot as usize).ok_or_else(|| {
            BpDispatchError::new(
                E_SLOT_OUT_OF_BOUNDS,
                format!("slot {slot} out of bounds (len={})", self.slots.len()),
            )
        })
    }

    /// Atomically hot-swap `slot` with `new_cert` + bound `new_range` after verifying:
    /// 1. `new_range.image_blake3() == self.bound_image_blake3` (`E_SLOT_IMAGE_MISMATCH`),
    /// 2. Exact `code_offset`, `code_len`, `code_blake3`, and canonical `impl_cert_blake3`
    ///    against the immutable `VerifiedImageRange` (`E_SLOT_OFFSET_MISMATCH` / `E_SLOT_HASH_MISMATCH`), and
    /// 3. Directional contract subsumption `c_new ⊑ c_old` (`E_SLOT_SUBSUMPTION_VIOLATION`).
    pub fn hot_swap_slot(
        &mut self,
        slot: u16,
        new_cert: ImplCert,
        new_range: &VerifiedImageRange,
    ) -> Result<HotSwapReceipt, BpDispatchError> {
        if new_range.image_blake3() != self.bound_image_blake3 {
            return Err(BpDispatchError::new(
                E_SLOT_IMAGE_MISMATCH,
                "hot-swap VerifiedImageRange does not belong to this ContractSlotTable's bound image",
            ));
        }
        let idx = slot as usize;
        if idx >= self.slots.len() {
            return Err(BpDispatchError::new(
                E_SLOT_OUT_OF_BOUNDS,
                format!("slot {slot} out of bounds (len={})", self.slots.len()),
            ));
        }

        // Fail-closed: verify offset/digest and directional subsumption BEFORE mutating anything.
        new_cert.verify_range(new_range)?;
        new_cert.contract.subsumes(&self.slots[idx].cert.contract)?;

        let stub_offset = self
            .stub_base_offset
            .checked_add(u32::from(slot) * (SLOT_STUB_SIZE as u32))
            .ok_or_else(|| {
                BpDispatchError::new(E_SLOT_REL32_OVERFLOW, "stub_base_offset overflow")
            })?;
        let new_stub_bytes = encode_direct_call_stub(stub_offset, new_range.offset())?;
        let old_table_blake3 = self.table_blake3();

        let old_contract_id = self.slots[idx].cert.contract.contract_id;
        let new_contract_id = new_cert.contract.contract_id;
        if new_contract_id != old_contract_id
            && self.contract_to_slot.contains_key(&new_contract_id)
        {
            return Err(BpDispatchError::new(
                E_SLOT_DUPLICATE_CONTRACT,
                "hot-swap new contract_id collides with another slot",
            ));
        }

        self.contract_to_slot.remove(&old_contract_id);
        self.contract_to_slot.insert(new_contract_id, slot);
        let entry = &mut self.slots[idx];
        entry.generation += 1;
        entry.cert = new_cert;
        entry.stub_bytes = new_stub_bytes;
        let new_generation = entry.generation;

        let new_table_blake3 = self.table_blake3();
        Ok(HotSwapReceipt {
            slot_index: slot,
            new_generation,
            old_table_blake3,
            new_table_blake3,
        })
    }

    /// Verify that `slot_index`'s ACTUAL mapped 8-byte stub in `image` at `stub_offset` matches
    /// `entry.stub_bytes`, decodes as a direct `0xE8 rel32; ret` instruction, and resolves to
    /// `range.offset()` inside `image`.
    pub fn verify_stub_resolution(
        &self,
        slot_index: u16,
        image: &VerifiedExecutableImage,
    ) -> Result<AdmittedDispatchEntry, BpDispatchError> {
        if image.image_blake3() != self.bound_image_blake3 {
            return Err(BpDispatchError::new(
                E_SLOT_IMAGE_MISMATCH,
                "verify_stub_resolution image does not match ContractSlotTable bound image",
            ));
        }
        let entry = self.dispatch_slot(slot_index)?;
        let stub_offset = self
            .stub_base_offset
            .checked_add(u32::from(slot_index) * (SLOT_STUB_SIZE as u32))
            .ok_or_else(|| {
                BpDispatchError::new(E_SLOT_REL32_OVERFLOW, "stub_base_offset overflow")
            })?;
        let stub_start = stub_offset as usize;
        let stub_end = stub_start.checked_add(SLOT_STUB_SIZE).ok_or_else(|| {
            BpDispatchError::new(E_SLOT_IMAGE_RANGE_OOB, "stub byte range overflow")
        })?;
        let actual_stub = image.bytes().get(stub_start..stub_end).ok_or_else(|| {
            BpDispatchError::new(
                E_SLOT_IMAGE_RANGE_OOB,
                format!(
                    "stub range [0x{stub_start:x}..0x{stub_end:x}) out of bounds for image len {}",
                    image.len()
                ),
            )
        })?;
        if actual_stub != entry.stub_bytes {
            return Err(BpDispatchError::new(
                E_SLOT_HASH_MISMATCH,
                format!(
                    "mapped image stub bytes at 0x{stub_offset:x} disagree with slot {slot_index} stub_bytes"
                ),
            ));
        }
        if actual_stub[0] != 0xE8 || actual_stub[5] != 0xC3 {
            return Err(BpDispatchError::new(
                E_SLOT_INDIRECT_GADGET_DETECTED,
                format!("slot {slot_index} mapped stub is not a direct call rel32 + ret"),
            ));
        }
        let rel32 = i32::from_le_bytes([
            actual_stub[1],
            actual_stub[2],
            actual_stub[3],
            actual_stub[4],
        ]);
        let resolved_target = i64::from(stub_offset) + 5 + i64::from(rel32);
        let resolved_u32 = u32::try_from(resolved_target).map_err(|_| {
            BpDispatchError::new(
                E_SLOT_OFFSET_MISMATCH,
                format!("stub resolved target {resolved_target} out of u32 range"),
            )
        })?;
        let range = image.range(entry.cert.code_offset, entry.cert.code_len)?;
        entry.cert.verify_range(&range)?;
        if resolved_u32 != range.offset() {
            return Err(BpDispatchError::new(
                E_SLOT_OFFSET_MISMATCH,
                format!(
                    "stub at 0x{stub_offset:x} resolves to 0x{resolved_u32:x}, expected 0x{:x}",
                    range.offset()
                ),
            ));
        }
        Ok(AdmittedDispatchEntry {
            image_blake3: self.bound_image_blake3,
            image_generation: self.image_generation,
            range,
            cert: entry.cert.clone(),
        })
    }

    /// Deterministic BLAKE3 digest over the entire dispatch table for single-pass boot verification.
    pub fn table_blake3(&self) -> [u8; 32] {
        let Self {
            bound_image_blake3,
            image_generation,
            stub_base_offset,
            slots,
            contract_to_slot: _,
        } = self;

        let mut hasher = blake3::Hasher::new();
        hasher.update(SLOT_TABLE_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(bound_image_blake3);
        hasher.update(&image_generation.to_le_bytes());
        hasher.update(&stub_base_offset.to_le_bytes());
        hasher.update(&(slots.len() as u32).to_le_bytes());
        for entry in slots {
            let SlotEntry {
                slot_index,
                generation,
                cert,
                stub_bytes,
            } = entry;
            hasher.update(&slot_index.to_le_bytes());
            hasher.update(&generation.to_le_bytes());
            hasher.update(&cert.impl_cert_blake3);
            hasher.update(stub_bytes);
        }
        *hasher.finalize().as_bytes()
    }

    /// Audit every stub in the table: assert direct PC-relative `call rel32` (`0xE8`), `ret` (`0xC3`),
    /// and ZERO `0xFF /2` or `0xFF /4` indirect call/jmp gadgets.
    pub fn audit_zero_indirect_gadgets(&self) -> Result<usize, BpDispatchError> {
        for entry in &self.slots {
            let b = &entry.stub_bytes;
            if b[0] != 0xE8 || b[5] != 0xC3 {
                return Err(BpDispatchError::new(
                    E_SLOT_INDIRECT_GADGET_DETECTED,
                    format!(
                        "slot {} stub does not match direct call rel32 + ret template",
                        entry.slot_index
                    ),
                ));
            }
            for win in b.windows(2) {
                if win[0] == 0xFF {
                    let reg_ext = (win[1] >> 3) & 0x07;
                    if reg_ext == 2 || reg_ext == 4 {
                        return Err(BpDispatchError::new(
                            E_SLOT_INDIRECT_GADGET_DETECTED,
                            format!(
                                "slot {} contains forbidden indirect call/jmp gadget 0xFF 0x{:02x}",
                                entry.slot_index, win[1]
                            ),
                        ));
                    }
                }
            }
        }
        Ok(self.slots.len())
    }
}

// ---------------------------------------------------------------------------
// Unit Tests (>= 12 comprehensive tests)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::block_params::{
        DEFAULT_EVAL_STEP_BUDGET, eval_block_param_fn, parse_block_param_fn,
        validate_block_param_fn,
    };

    fn compile_src(src: &str) -> (ValidatedBlockParamFn, CompiledBpX86Fn) {
        let parsed = parse_block_param_fn(src).expect("parse block-param fn");
        let validated = validate_block_param_fn(&parsed).expect("validate block-param fn");
        let compiled = lower_bp_fn_to_x86_64(&validated).expect("lower to x86-64");
        (validated, compiled)
    }

    fn make_contract(
        tag: &str,
        spec_tag: &str,
        max_stack_bytes: u32,
        max_step_budget: u64,
        capabilities: u64,
        requires_isa_mask: u32,
    ) -> ContractDescriptor {
        ContractDescriptor {
            contract_id: *blake3::hash(tag.as_bytes()).as_bytes(),
            spec_id: *blake3::hash(spec_tag.as_bytes()).as_bytes(),
            max_stack_bytes,
            max_step_budget,
            capabilities,
            requires_isa_mask,
        }
    }

    #[test]
    fn test_01_straight_line_arith_x86_parity() {
        let src = r#"
            fn arith(%a: i64, %b: i64) -> i64 {
            entry:
                %s = add %a, %b
                %d = sub %a, %b
                %p = mul %s, %d
                ret %p
            }
        "#;
        let (validated, compiled) = compile_src(src);
        for (a, b) in [(10, 3), (-7, 5), (0, 0), (1000, -42)] {
            let ref_res = eval_block_param_fn(validated.func(), &[a, b], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval ref");
            let x86_res =
                execute_x86_64_bp_code(&compiled, &[a, b], 10_000).expect("exec x86-64");
            assert_eq!(x86_res.return_value, ref_res.return_value);
        }
    }

    #[test]
    fn test_02_branch_and_select_x86_parity() {
        let src = r#"
            fn clamp_max(%x: i64, %limit: i64) -> i64 {
            entry:
                %gt = gt %x, %limit
                cbr %gt, over(%limit), under(%x)
            over(%v1: i64):
                br done(%v1)
            under(%v2: i64):
                br done(%v2)
            done(%res: i64):
                ret %res
            }
        "#;
        let (validated, compiled) = compile_src(src);
        for (x, lim) in [(5, 10), (15, 10), (10, 10), (-5, -10)] {
            let ref_res = eval_block_param_fn(validated.func(), &[x, lim], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval ref");
            let x86_res =
                execute_x86_64_bp_code(&compiled, &[x, lim], 10_000).expect("exec x86-64");
            assert_eq!(x86_res.return_value, ref_res.return_value);
        }
    }

    #[test]
    fn test_03_loop_sum_x86_parity() {
        let src = r#"
            fn sum_to_n(%n: i64) -> i64 {
            entry:
                %zero = const 0
                br loop(%zero, %zero)
            loop(%i: i64, %acc: i64):
                %done = ge %i, %n
                cbr %done, exit(%acc), body(%i, %acc)
            body(%bi: i64, %bacc: i64):
                %next_acc = add %bacc, %bi
                %one = const 1
                %next_i = add %bi, %one
                br loop(%next_i, %next_acc)
            exit(%out: i64):
                ret %out
            }
        "#;
        let (validated, compiled) = compile_src(src);
        for n in [0, 1, 5, 20] {
            let ref_res = eval_block_param_fn(validated.func(), &[n], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval ref");
            let x86_res = execute_x86_64_bp_code(&compiled, &[n], 50_000).expect("exec x86-64");
            assert_eq!(x86_res.return_value, ref_res.return_value);
        }
    }

    #[test]
    fn test_04_cyclic_swap_loop_preserves_values() {
        // Explicit cyclic swap `%a <-> %b` on every iteration!
        let src = r#"
            fn cyclic_swap(%a: i64, %b: i64, %iters: i64) -> i64 {
            entry:
                br loop(%a, %b, %iters)
            loop(%x: i64, %y: i64, %k: i64):
                %z = const 0
                %done = le %k, %z
                cbr %done, exit(%x), step(%x, %y, %k)
            step(%sx: i64, %sy: i64, %sk: i64):
                %one = const 1
                %nk = sub %sk, %one
                br loop(%sy, %sx, %nk)
            exit(%res: i64):
                ret %res
            }
        "#;
        let (validated, compiled) = compile_src(src);
        for (a, b, iters) in [(11, 99, 0), (11, 99, 1), (11, 99, 2), (11, 99, 7)] {
            let ref_res =
                eval_block_param_fn(validated.func(), &[a, b, iters], DEFAULT_EVAL_STEP_BUDGET)
                    .expect("eval ref");
            let x86_res =
                execute_x86_64_bp_code(&compiled, &[a, b, iters], 50_000).expect("exec x86-64");
            assert_eq!(x86_res.return_value, ref_res.return_value);
        }
    }

    #[test]
    fn test_05_bitwise_div_rem_and_select_parity() {
        let src = r#"
            fn ops(%a: i64, %b: i64) -> i64 {
            entry:
                %q = div %a, %b
                %r = rem %a, %b
                %x = xor %q, %r
                %sh = shl %x, 2
                %sr = shr %sh, 1
                %cond = gt %a, %b
                %sel = select %cond, %sr, %q
                ret %sel
            }
        "#;
        let (validated, compiled) = compile_src(src);
        for (a, b) in [(42, 5), (7, 13), (-25, 4)] {
            let ref_res = eval_block_param_fn(validated.func(), &[a, b], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval ref");
            let x86_res =
                execute_x86_64_bp_code(&compiled, &[a, b], 10_000).expect("exec x86-64");
            assert_eq!(x86_res.return_value, ref_res.return_value);
        }
    }

    fn make_image_with_slices(slices: &[(u32, &[u8])]) -> VerifiedExecutableImage {
        let max_end = slices
            .iter()
            .map(|(off, code)| (*off as usize) + code.len())
            .max()
            .unwrap_or(0);
        let mut buf = vec![0xCCu8; max_end.max(0x6000)];
        for (off, code) in slices {
            let start = *off as usize;
            buf[start..start + code.len()].copy_from_slice(code);
        }
        VerifiedExecutableImage::new(buf)
    }

    #[test]
    fn test_06_o1_slot_registration_and_resolution() {
        let c0 = make_contract("fn/hash/v1", "spec/hash", 64, 500, CAP_PURE, 0x01);
        let c1 = make_contract("fn/cksum/v1", "spec/cksum", 128, 1000, CAP_MEM_READ, 0x01);
        let code0 = vec![0x48, 0x31, 0xC0, 0xC3];
        let code1 = vec![0x48, 0x89, 0xF8, 0xC3];
        let img = make_image_with_slices(&[(0x4000, &code0), (0x4100, &code1)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let r0 = img.range(0x4000, code0.len() as u32).unwrap();
        let r1 = img.range(0x4100, code1.len() as u32).unwrap();

        let s0 = table
            .register_slot(ImplCert::from_verified_range(c0.clone(), &r0), &r0)
            .expect("reg s0");
        let s1 = table
            .register_slot(ImplCert::from_verified_range(c1.clone(), &r1), &r1)
            .expect("reg s1");

        assert_eq!(s0, 0);
        assert_eq!(s1, 1);
        assert_eq!(table.resolve_slot(&c0.contract_id).unwrap(), 0);
        assert_eq!(table.resolve_slot(&c1.contract_id).unwrap(), 1);
        assert_eq!(table.dispatch_slot(0).unwrap().cert.code_offset, 0x4000);
        assert_eq!(table.dispatch_slot(1).unwrap().cert.code_offset, 0x4100);
    }

    #[test]
    fn test_07_direct_call_rel32_stub_zero_indirect_gadgets() {
        let c = make_contract("fn/direct/v1", "spec/direct", 64, 200, CAP_PURE, 0x01);
        let code = vec![0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
        let img = make_image_with_slices(&[(0x5000, &code)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x2000).unwrap();
        let r = img.range(0x5000, code.len() as u32).unwrap();
        let slot = table
            .register_slot(ImplCert::from_verified_range(c, &r), &r)
            .expect("reg");

        let entry = table.dispatch_slot(slot).unwrap();
        // Stub at 0x2000 -> next_ip = 0x2005 -> target = 0x5000 -> rel32 = 0x2FFB
        assert_eq!(entry.stub_bytes[0], 0xE8);
        assert_eq!(entry.stub_bytes[5], 0xC3);
        let rel = i32::from_le_bytes([
            entry.stub_bytes[1],
            entry.stub_bytes[2],
            entry.stub_bytes[3],
            entry.stub_bytes[4],
        ]);
        assert_eq!(rel, 0x5000 - 0x2005);
        assert_eq!(table.audit_zero_indirect_gadgets().unwrap(), 1);
    }

    #[test]
    fn test_08_live_hot_swap_with_directional_subsumption() {
        let c_old = make_contract(
            "fn/kv/v1",
            "spec/kv",
            256,
            2000,
            CAP_MEM_READ | CAP_MEM_WRITE,
            0x03,
        );
        let code_old = vec![0x90, 0xC3];
        let code_new = vec![0x48, 0x31, 0xC0, 0xC3];
        let img = make_image_with_slices(&[(0x3000, &code_old), (0x3800, &code_new)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let r_old = img.range(0x3000, code_old.len() as u32).unwrap();
        let r_new = img.range(0x3800, code_new.len() as u32).unwrap();

        let slot = table
            .register_slot(ImplCert::from_verified_range(c_old, &r_old), &r_old)
            .expect("reg old");

        // Stronger new contract: smaller stack, smaller step budget, fewer caps, fewer ISA bits.
        let c_new = make_contract("fn/kv/v2", "spec/kv", 128, 1500, CAP_MEM_READ, 0x01);
        let receipt = table
            .hot_swap_slot(
                slot,
                ImplCert::from_verified_range(c_new.clone(), &r_new),
                &r_new,
            )
            .expect("hot swap");

        assert_eq!(receipt.slot_index, slot);
        assert_eq!(receipt.new_generation, 2);
        assert_ne!(receipt.old_table_blake3, receipt.new_table_blake3);
        assert_eq!(table.resolve_slot(&c_new.contract_id).unwrap(), slot);
        assert_eq!(table.dispatch_slot(slot).unwrap().cert.code_offset, 0x3800);
        assert_eq!(table.audit_zero_indirect_gadgets().unwrap(), 1);
    }

    #[test]
    fn test_09_hot_swap_rejects_capability_escalation() {
        let c_old = make_contract("fn/pure/v1", "spec/pure", 64, 500, CAP_PURE, 0x01);
        let code_old = vec![0xC3];
        let code_new = vec![0x90, 0xC3];
        let img = make_image_with_slices(&[(0x3000, &code_old), (0x3100, &code_new)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let r_old = img.range(0x3000, code_old.len() as u32).unwrap();
        let r_new = img.range(0x3100, code_new.len() as u32).unwrap();

        let slot = table
            .register_slot(ImplCert::from_verified_range(c_old, &r_old), &r_old)
            .expect("reg");

        let c_escalated = make_contract("fn/pure/v2", "spec/pure", 64, 500, CAP_DMA, 0x01);
        let err = table
            .hot_swap_slot(
                slot,
                ImplCert::from_verified_range(c_escalated, &r_new),
                &r_new,
            )
            .unwrap_err();
        assert_eq!(err.code, E_SLOT_SUBSUMPTION_VIOLATION);
        assert_eq!(table.dispatch_slot(slot).unwrap().generation, 1);
    }

    #[test]
    fn test_10_hot_swap_rejects_stack_and_spec_violation() {
        let c_old = make_contract("fn/a/v1", "spec/a", 128, 1000, CAP_MEM_READ, 0x01);
        let code_old = vec![0xC3];
        let img = make_image_with_slices(&[
            (0x3000, &code_old),
            (0x3100, &code_old),
            (0x3200, &code_old),
        ]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let r_old = img.range(0x3000, code_old.len() as u32).unwrap();
        let r1 = img.range(0x3100, code_old.len() as u32).unwrap();
        let r2 = img.range(0x3200, code_old.len() as u32).unwrap();

        let slot = table
            .register_slot(ImplCert::from_verified_range(c_old, &r_old), &r_old)
            .expect("reg");

        // Stack growth rejected.
        let c_big_stack = make_contract("fn/a/v2", "spec/a", 256, 1000, CAP_MEM_READ, 0x01);
        let err1 = table
            .hot_swap_slot(
                slot,
                ImplCert::from_verified_range(c_big_stack, &r1),
                &r1,
            )
            .unwrap_err();
        assert_eq!(err1.code, E_SLOT_SUBSUMPTION_VIOLATION);

        // Spec mismatch rejected.
        let c_other_spec = make_contract("fn/a/v3", "spec/other", 64, 500, CAP_PURE, 0x01);
        let err2 = table
            .hot_swap_slot(
                slot,
                ImplCert::from_verified_range(c_other_spec, &r2),
                &r2,
            )
            .unwrap_err();
        assert_eq!(err2.code, E_SLOT_SUBSUMPTION_VIOLATION);
    }

    #[test]
    fn test_11_tampered_code_or_cert_rejected_fail_closed() {
        let c = make_contract("fn/t/v1", "spec/t", 64, 500, CAP_PURE, 0x01);
        let code = vec![0x48, 0x31, 0xC0, 0xC3];
        let img = make_image_with_slices(&[(0x3000, &code)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let range = img.range(0x3000, code.len() as u32).unwrap();
        let cert = ImplCert::from_verified_range(c, &range);

        // 1-bit tamper in immutable image bytes at the same offset -> cross-image rejected.
        let mut tampered_code = code.clone();
        tampered_code[0] ^= 0x01;
        let tampered_img = make_image_with_slices(&[(0x3000, &tampered_code)]);
        let tampered_range = tampered_img.range(0x3000, tampered_code.len() as u32).unwrap();
        let err = table
            .register_slot(cert.clone(), &tampered_range)
            .unwrap_err();
        assert_eq!(err.code, E_SLOT_IMAGE_MISMATCH);

        // 1-bit tamper in cert digest.
        let mut tampered_cert = cert;
        tampered_cert.impl_cert_blake3[0] ^= 0x80;
        let err2 = table.register_slot(tampered_cert, &range).unwrap_err();
        assert_eq!(err2.code, E_SLOT_HASH_MISMATCH);
    }

    #[test]
    fn test_12_deterministic_table_blake3_boot_digest() {
        let build = || {
            let c0 = make_contract("fn/0", "spec/0", 64, 100, CAP_PURE, 0x01);
            let c1 = make_contract("fn/1", "spec/1", 64, 200, CAP_MEM_READ, 0x01);
            let code0 = vec![0xC3];
            let code1 = vec![0x90, 0xC3];
            let img = make_image_with_slices(&[(0x4000, &code0), (0x4100, &code1)]);
            let mut t = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
            let r0 = img.range(0x4000, code0.len() as u32).unwrap();
            let r1 = img.range(0x4100, code1.len() as u32).unwrap();
            t.register_slot(ImplCert::from_verified_range(c0, &r0), &r0)
                .unwrap();
            t.register_slot(ImplCert::from_verified_range(c1, &r1), &r1)
                .unwrap();
            t
        };
        let t1 = build();
        let t2 = build();
        assert_eq!(t1.table_blake3(), t2.table_blake3());
    }

    #[test]
    fn test_13_end_to_end_bp_fn_registered_and_hot_swapped_in_slot_table() {
        let src_v1 = r#"
            fn double_v1(%x: i64) -> i64 {
            entry:
                %r = add %x, %x
                ret %r
            }
        "#;
        let src_v2 = r#"
            fn double_v2(%x: i64) -> i64 {
            entry:
                %r = shl %x, 1
                ret %r
            }
        "#;
        let (v1, c1) = compile_src(src_v1);
        let (v2, c2) = compile_src(src_v2);

        // Parity check both versions against reference evaluator.
        for x in [-17, 0, 21, 1024] {
            let r1 = eval_block_param_fn(v1.func(), &[x], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            let r2 = eval_block_param_fn(v2.func(), &[x], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            assert_eq!(r1.return_value, r2.return_value);
            assert_eq!(
                execute_x86_64_bp_code(&c1, &[x], 1000).unwrap().return_value,
                r1.return_value
            );
            assert_eq!(
                execute_x86_64_bp_code(&c2, &[x], 1000).unwrap().return_value,
                r2.return_value
            );
        }

        let desc1 = make_contract("fn/double/v1", "spec/double", 64, 100, CAP_PURE, 0x01);
        let desc2 = make_contract("fn/double/v2", "spec/double", 64, 80, CAP_PURE, 0x01);
        let img = make_image_with_slices(&[(0x4000, &c1.code), (0x4200, &c2.code)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let r1 = img.range(0x4000, c1.code.len() as u32).unwrap();
        let r2 = img.range(0x4200, c2.code.len() as u32).unwrap();

        let slot = table
            .register_slot(ImplCert::from_verified_range(desc1, &r1), &r1)
            .expect("register v1");
        let receipt = table
            .hot_swap_slot(slot, ImplCert::from_verified_range(desc2, &r2), &r2)
            .expect("hot-swap v2");
        assert_eq!(receipt.new_generation, 2);
        assert_eq!(table.audit_zero_indirect_gadgets().unwrap(), 1);
    }

    #[test]
    fn test_14_arith_boundary_parity_shr_div_rem_no_trap() {
        // Logical right shift (`shr`): -2 >> 1 == i64::MAX, i64::MIN >> 63 == 1
        let shr_src = r#"
            fn do_shr(%a: i64, %b: i64) -> i64 {
            entry:
                %r = shr %a, %b
                ret %r
            }
        "#;
        let (shr_val, shr_x86) = compile_src(shr_src);
        for (a, b, expected) in [(-2i64, 1i64, i64::MAX), (i64::MIN, 63, 1)] {
            let ref_res =
                eval_block_param_fn(shr_val.func(), &[a, b], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            let x86_res = execute_x86_64_bp_code(&shr_x86, &[a, b], 10_000).unwrap();
            assert_eq!(ref_res.return_value, expected);
            assert_eq!(x86_res.return_value, expected);
        }

        // Total signed Div: i64::MIN / -1 == i64::MIN, 42 / 0 == 0 (zero #DE trap)
        let div_src = r#"
            fn do_div(%a: i64, %b: i64) -> i64 {
            entry:
                %r = div %a, %b
                ret %r
            }
        "#;
        let (div_val, div_x86) = compile_src(div_src);
        for (a, b, expected) in [(i64::MIN, -1i64, i64::MIN), (42, 0, 0), (-42, 7, -6)] {
            let ref_res =
                eval_block_param_fn(div_val.func(), &[a, b], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            let x86_res = execute_x86_64_bp_code(&div_x86, &[a, b], 10_000).unwrap();
            assert_eq!(ref_res.return_value, expected);
            assert_eq!(x86_res.return_value, expected);
        }

        // Total signed Rem: i64::MIN % -1 == 0, 42 % 0 == 0 (zero #DE trap)
        let rem_src = r#"
            fn do_rem(%a: i64, %b: i64) -> i64 {
            entry:
                %r = rem %a, %b
                ret %r
            }
        "#;
        let (rem_val, rem_x86) = compile_src(rem_src);
        for (a, b, expected) in [(i64::MIN, -1i64, 0i64), (42, 0, 0), (-43, 7, -1)] {
            let ref_res =
                eval_block_param_fn(rem_val.func(), &[a, b], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            let x86_res = execute_x86_64_bp_code(&rem_x86, &[a, b], 10_000).unwrap();
            assert_eq!(ref_res.return_value, expected);
            assert_eq!(x86_res.return_value, expected);
        }
    }

    #[test]
    fn test_15_verified_image_range_offset_mismatch_and_oob_fail_closed() {
        let c = make_contract("fn/off/v1", "spec/off", 64, 500, CAP_PURE, 0x01);
        let code = vec![0x48, 0x31, 0xC0, 0xC3];
        // Identical bytes placed at two different offsets inside the immutable image.
        let img = make_image_with_slices(&[(0x3000, &code), (0x3400, &code)]);
        let mut table = ContractSlotTable::for_image(&img, 1, 0x1000).unwrap();
        let r_3000 = img.range(0x3000, code.len() as u32).unwrap();
        let r_3400 = img.range(0x3400, code.len() as u32).unwrap();

        // Cert bound to 0x3000 must fail closed when presented with range at 0x3400.
        let cert_3000 = ImplCert::from_verified_range(c, &r_3000);
        let err = table.register_slot(cert_3000, &r_3400).unwrap_err();
        assert_eq!(err.code, E_SLOT_OFFSET_MISMATCH);

        // Out-of-bounds image range fails closed.
        let oob_err = img.range(img.len() as u32, 4).unwrap_err();
        assert_eq!(oob_err.code, E_SLOT_IMAGE_RANGE_OOB);
    }

    #[test]
    fn test_16_cross_image_range_rejected_and_stub_resolution_verified() {
        let c = make_contract("fn/bound/v1", "spec/bound", 64, 500, CAP_PURE, 0x01);
        let code_a = vec![0x48, 0x31, 0xC0, 0xC3];
        let code_b = vec![0x48, 0x89, 0xF8, 0xC3];
        let expected_stub = encode_direct_call_stub(0x1000, 0x3000).expect("encode stub");
        let img_a = make_image_with_slices(&[(0x1000, &expected_stub), (0x3000, &code_a)]);
        let img_b = make_image_with_slices(&[(0x1000, &expected_stub), (0x3000, &code_b)]);

        let mut table = ContractSlotTable::for_image(&img_a, 42, 0x1000).unwrap();
        let r_a = img_a.range(0x3000, code_a.len() as u32).unwrap();
        let r_b = img_b.range(0x3000, code_b.len() as u32).unwrap();

        // Registering a range from img_b into a table bound to img_a MUST fail closed.
        let cross_err = table
            .register_slot(ImplCert::from_verified_range(c.clone(), &r_b), &r_b)
            .unwrap_err();
        assert_eq!(cross_err.code, E_SLOT_IMAGE_MISMATCH);

        // Registering from img_a succeeds and verify_stub_resolution reads & checks actual mapped stub bytes.
        let slot = table
            .register_slot(ImplCert::from_verified_range(c.clone(), &r_a), &r_a)
            .expect("register from bound image");
        let admitted = table
            .verify_stub_resolution(slot, &img_a)
            .expect("stub resolves inside bound image");
        assert_eq!(admitted.image_blake3(), img_a.image_blake3());
        assert_eq!(admitted.image_generation(), 42);
        assert_eq!(admitted.range().offset(), 0x3000);
        assert_eq!(admitted.cert().contract.contract_id, c.contract_id);

        // verify_stub_resolution against img_b fails closed with E_SLOT_IMAGE_MISMATCH.
        let wrong_img_err = table.verify_stub_resolution(slot, &img_b).unwrap_err();
        assert_eq!(wrong_img_err.code, E_SLOT_IMAGE_MISMATCH);

        // Negative control: image with tampered stub byte at 0x1000 MUST fail closed with E_SLOT_HASH_MISMATCH.
        let mut tampered_stub = expected_stub;
        tampered_stub[1] ^= 0x01;
        let img_tampered = make_image_with_slices(&[(0x1000, &tampered_stub), (0x3000, &code_a)]);
        let mut tampered_table = ContractSlotTable::for_image(&img_tampered, 42, 0x1000).unwrap();
        let r_t = img_tampered.range(0x3000, code_a.len() as u32).unwrap();
        let slot_t = tampered_table
            .register_slot(ImplCert::from_verified_range(c, &r_t), &r_t)
            .expect("register slot in tampered image");
        let stub_err = tampered_table
            .verify_stub_resolution(slot_t, &img_tampered)
            .unwrap_err();
        assert_eq!(stub_err.code, E_SLOT_HASH_MISMATCH);
    }
}
