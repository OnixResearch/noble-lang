//! Compact `TargetBackendKit` Trait & ISA Register-File Specifications (`r[LOWRA-KITS-01]`).
//!
//! Decouples target-independent `shared_ra` (liveness, lifetime-hole linear-scan,
//! spill-frame layout, cycle-safe parallel-copy resolution, guard-dominated fact
//! propagation, and `locations/v2` construction) from compact per-ISA backend kits
//! (`x86_64`, `aarch64`, `riscv64`) strictly over constructor-audited typed LAP enums.
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - Untrusted compiler output ONLY (`trust_role = "untrusted_compiler_zero_lean_emission"`,
//!   `execution_admitted = false`).
//! - ZERO `Deserialize` on lowered artifacts/witnesses, ZERO Lean tactics.

use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldSsaProgram};
use serde::Serialize;

use super::facts::ElisionReport;
use super::mir::{MirFunc, MirInst, RegClass, VReg};
use super::parallel_copy::{CopyLoc, ResolvedMove};
use super::regalloc::RegAllocResult;
use super::SharedRaError;

/// Closed enum of supported native ISA targets for `shared_ra` backend kits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetIsa {
    X86_64,
    Aarch64,
    Riscv64,
}

impl TargetIsa {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
        }
    }
}

/// Target-independent physical register descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct PhysReg {
    pub class: RegClass,
    pub encoding: u8,
    pub name: &'static str,
}

impl PhysReg {
    const fn new(class: RegClass, encoding: u8, name: &'static str) -> Self {
        Self {
            class,
            encoding,
            name,
        }
    }

    pub const fn gpr(encoding: u8, name: &'static str) -> Self {
        Self::new(RegClass::Gpr, encoding, name)
    }

    pub const fn fp_simd(encoding: u8, name: &'static str) -> Self {
        Self::new(RegClass::FpSimd, encoding, name)
    }

    pub const fn flags(encoding: u8, name: &'static str) -> Self {
        Self::new(RegClass::Flags, encoding, name)
    }
}

/// Fixed-register constraint kind required by an ISA on a specific MIR instruction operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FixedRegOperandRole {
    ShiftCount,
    MulDivAcc,
    MulDivHigh,
    CallArg(u8),
    CallRet,
}

/// One fixed-register requirement reported by [`TargetBackendKit::fixed_reg_constraints`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct FixedRegRequirement {
    pub vreg: VReg,
    pub role: FixedRegOperandRole,
    pub required_reg: PhysReg,
}

/// ABI & architectural register-file descriptor provided by each `TargetBackendKit`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegFileSpec {
    pub isa: TargetIsa,
    pub abi_name: &'static str,
    pub pointer_bytes: u8,
    pub stack_alignment: usize,
    /// ABI argument registers in parameter order (`0..arg_regs.len()`).
    pub arg_regs: Vec<PhysReg>,
    /// ABI return value register.
    pub ret_reg: PhysReg,
    /// Allocatable caller-saved registers (preferred for non-call-crossing intervals).
    pub caller_saved_pool: Vec<PhysReg>,
    /// Allocatable callee-saved registers (required for call-crossing intervals; pushed only if used).
    pub callee_saved_pool: Vec<PhysReg>,
    /// Dedicated scratch registers strictly disjoint from `caller_saved_pool` and `callee_saved_pool`.
    pub scratch_regs: Vec<PhysReg>,
    /// Optional frame-pointer register (`rbp` on x86-64, `x29` on AArch64, `s0` on RV64).
    pub frame_pointer: Option<PhysReg>,
    /// Hardware stack pointer register (`rsp`, `sp`, `x2`).
    pub stack_pointer: PhysReg,
    /// Optional fixed shift-count register (e.g. `rcx` on x86-64; `None` on AArch64/RV64).
    pub fixed_shift_count_reg: Option<PhysReg>,
}

impl RegFileSpec {
    /// Validate that caller-saved, callee-saved, and scratch pools are pairwise disjoint.
    pub fn validate(&self) -> Result<(), SharedRaError> {
        if self.scratch_regs.is_empty() {
            return Err(SharedRaError::InvalidKit {
                detail: format!(
                    "kit {} ({}) must reserve at least 1 scratch register",
                    self.isa.as_str(),
                    self.abi_name
                ),
            });
        }
        let pairs: [(&[PhysReg], &str, &[PhysReg], &str); 3] = [
            (
                &self.caller_saved_pool,
                "caller_saved",
                &self.callee_saved_pool,
                "callee_saved pools",
            ),
            (
                &self.caller_saved_pool,
                "caller_saved",
                &self.scratch_regs,
                "scratch_regs",
            ),
            (
                &self.callee_saved_pool,
                "callee_saved",
                &self.scratch_regs,
                "scratch_regs",
            ),
        ];
        for (lhs, lhs_name, rhs, rhs_name) in pairs {
            for &r in lhs {
                if rhs.contains(&r) {
                    return Err(SharedRaError::InvalidKit {
                        detail: format!(
                            "kit {} register {} appears in both {lhs_name} and {rhs_name}",
                            self.isa.as_str(),
                            r.name
                        ),
                    });
                }
            }
        }
        Ok(())
    }

    pub fn is_callee_saved(&self, reg: PhysReg) -> bool {
        self.callee_saved_pool.contains(&reg)
    }
}

pub(crate) fn decode_phys_reg<R, E: std::fmt::Display>(
    isa: TargetIsa,
    label: &str,
    r: PhysReg,
    decode: impl FnOnce(u8) -> Result<R, E>,
) -> Result<R, SharedRaError> {
    decode(r.encoding).map_err(|e| SharedRaError::EncodeFailed {
        isa,
        detail: format!("invalid {label} encoding {}: {e}", r.encoding),
    })
}

pub(crate) fn call_fixed_reg_constraints(
    args: &[VReg],
    dst: VReg,
    arg_regs: &[PhysReg],
    ret_reg: PhysReg,
) -> Vec<FixedRegRequirement> {
    let mut reqs: Vec<FixedRegRequirement> = args
        .iter()
        .enumerate()
        .filter_map(|(i, &arg)| {
            arg_regs.get(i).map(|&required_reg| FixedRegRequirement {
                vreg: arg,
                role: FixedRegOperandRole::CallArg(i as u8),
                required_reg,
            })
        })
        .collect();
    reqs.push(FixedRegRequirement {
        vreg: dst,
        role: FixedRegOperandRole::CallRet,
        required_reg: ret_reg,
    });
    reqs
}

pub(crate) fn apply_resolved_moves(
    moves: Vec<ResolvedMove>,
    mut emit_move: impl FnMut(CopyLoc, CopyLoc) -> Result<(), SharedRaError>,
) -> Result<(), SharedRaError> {
    moves
        .into_iter()
        .try_for_each(|ResolvedMove::Copy { dst, src }| emit_move(dst, src))
}

pub(crate) fn parse_builtin_store_world_ssa(
    source: &str,
) -> Result<StoreWorldSsaProgram, SharedRaError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    parse_store_world_ssa(source, &reg).map_err(|e| SharedRaError::ParseFailed {
        detail: format!("{}: {}", e.code, e.message),
    })
}

/// Emitted byte offsets of one structured loop (for `locations/v2` construction).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct EmittedLoopOffset {
    pub ordinal: usize,
    pub head_offset: usize,
    pub exit_offset: usize,
    pub iter_slot: usize,
    pub count_slot: usize,
}

/// Untrusted machine-code artifact emitted by a [`TargetBackendKit`].
///
/// Strictly untrusted (`execution_admitted: false`), ZERO `Deserialize`, ZERO Lean emission.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoweredMachineCode {
    pub isa: TargetIsa,
    pub abi_name: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub text_bytes: Vec<u8>,
    pub text_blake3: String,
    pub inst_count: usize,
    pub epilogue_offset: usize,
    pub loop_offsets: Vec<EmittedLoopOffset>,
    pub frame_bytes: usize,
    pub peak_stack_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub lap_roundtrip_verified: bool,
    pub elision_report: ElisionReport,
    pub alloc_result: RegAllocResult,
}

/// Compact per-ISA backend trait driven by target-independent `shared_ra`.
pub trait TargetBackendKit {
    /// Target ISA tag (`X86_64`, `Aarch64`, `Riscv64`).
    fn isa(&self) -> TargetIsa;

    /// Architectural register file, ABI calling convention, and callee-saved masks.
    fn reg_file(&self) -> RegFileSpec;

    /// Report any ISA-specific fixed-register operand requirements for `inst`.
    fn fixed_reg_constraints(&self, inst: &MirInst) -> Vec<FixedRegRequirement>;

    /// Perform typed LAP instruction selection, prologue/epilogue emission, edge parallel-copy
    /// lowering, symbolic branch resolution, and bidirectional LAP roundtrip verification.
    fn emit_lowered(
        &self,
        func: &MirFunc,
        alloc: &RegAllocResult,
        elision: ElisionReport,
    ) -> Result<LoweredMachineCode, SharedRaError>;

    /// Decode and re-encode `bytes` through the ISA's bidirectional typed LAP codec,
    /// returning the decoded instruction count on bit-exact parity.
    fn verify_encoded_roundtrip(&self, bytes: &[u8]) -> Result<usize, SharedRaError>;
}
