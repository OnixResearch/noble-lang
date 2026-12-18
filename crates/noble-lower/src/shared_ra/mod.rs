//! Target-Independent Shared Register Allocator, Value-Pinned Fact Propagation, and
//! Compact Per-ISA Backend Kits (`r[LOWRA-CORE-01]`, `r[LOWRA-FACTS-01]`, `r[LOWRA-KITS-01]`).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - Lives strictly inside untrusted `noble-lower` (`#![forbid(unsafe_code)]`, ZERO `#[allow]`).
//! - Emits ONLY raw machine bytes + data-only `locations/v2` hints & elision witnesses.
//! - NEVER emits Lean source, proof tactics, or admission verdicts (`execution_admitted: false`).
//! - Deterministic `BTreeMap`/`BTreeSet`/`Vec` iteration throughout for byte-identical output.

use std::fmt;

use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldSsaProgram};
use serde::Serialize;

use crate::store_world_locations::LocationReport;

pub mod facts;
pub mod kit;
pub mod kits;
pub mod liveness;
pub mod mir;
pub mod parallel_copy;
pub mod pgo_inline;
pub mod regalloc;
pub mod simd_kit;
pub mod spill;
pub mod superopt;

use facts::{apply_fact_elisions, ElisionReport, FactEnvironment};
use kit::{LoweredMachineCode, TargetBackendKit, TargetIsa};
use kits::X86_64BackendKit;
use liveness::analyze_liveness;
use mir::MirFunc;
use regalloc::{allocate_registers, build_locations_v2_report, RegAllocPolicy};
use superopt::{superoptimize_mir, SuperoptRewriteWitness};

/// Structured fail-closed error type for the `shared_ra` pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SharedRaError {
    InvalidMir {
        detail: String,
    },
    InvalidKit {
        detail: String,
    },
    UnguardedFact {
        detail: String,
    },
    ForgedFact {
        detail: String,
    },
    ParallelCopyInvalid {
        code: &'static str,
        detail: String,
    },
    FrameTooLarge {
        frame_bytes: usize,
        max_bytes: usize,
    },
    AllocVerificationFailed {
        detail: String,
    },
    EncodeFailed {
        isa: TargetIsa,
        detail: String,
    },
    LapRoundtripFailed {
        isa: TargetIsa,
        detail: String,
    },
    UnsupportedOp {
        op: &'static str,
        detail: String,
    },
    LocationsReportFailed {
        detail: String,
    },
    ParseFailed {
        detail: String,
    },
}

impl SharedRaError {
    /// Stable machine-checkable error code (`E_LOWRA_*`).
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InvalidMir { .. } => "E_LOWRA_INVALID_MIR",
            Self::InvalidKit { .. } => "E_LOWRA_INVALID_KIT",
            Self::UnguardedFact { .. } => facts::E_LOWRA_UNGUARDED_FACT,
            Self::ForgedFact { .. } => facts::E_LOWRA_FORGED_FACT,
            Self::ParallelCopyInvalid { code, .. } => code,
            Self::FrameTooLarge { .. } => "E_LOWRA_FRAME_TOO_LARGE",
            Self::AllocVerificationFailed { .. } => "E_LOWRA_ALLOC_VERIFY_FAILED",
            Self::EncodeFailed { .. } => "E_LOWRA_ENCODE_FAILED",
            Self::LapRoundtripFailed { .. } => "E_LOWRA_LAP_ROUNDTRIP_FAILED",
            Self::UnsupportedOp { .. } => "E_LOWRA_UNSUPPORTED_OP",
            Self::LocationsReportFailed { .. } => "E_LOWRA_LOCATIONS_FAILED",
            Self::ParseFailed { .. } => "E_LOWRA_PARSE_FAILED",
        }
    }
}

impl fmt::Display for SharedRaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidMir { detail } => write!(f, "{}: {detail}", self.code()),
            Self::InvalidKit { detail } => write!(f, "{}: {detail}", self.code()),
            Self::UnguardedFact { detail } => write!(f, "{}: {detail}", self.code()),
            Self::ForgedFact { detail } => write!(f, "{}: {detail}", self.code()),
            Self::ParallelCopyInvalid { detail, .. } => write!(f, "{}: {detail}", self.code()),
            Self::FrameTooLarge {
                frame_bytes,
                max_bytes,
            } => write!(
                f,
                "{}: spill frame {frame_bytes} B exceeds maximum {max_bytes} B",
                self.code()
            ),
            Self::AllocVerificationFailed { detail } => write!(f, "{}: {detail}", self.code()),
            Self::EncodeFailed { isa, detail } => {
                write!(f, "{} [{}]: {detail}", self.code(), isa.as_str())
            }
            Self::LapRoundtripFailed { isa, detail } => {
                write!(f, "{} [{}]: {detail}", self.code(), isa.as_str())
            }
            Self::UnsupportedOp { op, detail } => {
                write!(f, "{}: unsupported `{op}`: {detail}", self.code())
            }
            Self::LocationsReportFailed { detail } => write!(f, "{}: {detail}", self.code()),
            Self::ParseFailed { detail } => write!(f, "{}: {detail}", self.code()),
        }
    }
}

impl std::error::Error for SharedRaError {}

/// Complete compiled `StoreWorld` artifact produced by `shared_ra` + `X86_64BackendKit`,
/// carrying raw x86-64 bytes, `locations/v2` report, and data-only elision witnesses.
///
/// Strictly untrusted (`execution_admitted: false`), ZERO `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SharedRaStoreWorldArtifact {
    pub lowered: LoweredMachineCode,
    pub locations: LocationReport,
}

/// Run the full `shared_ra` compilation pipeline over a `MirFunc` for any [`TargetBackendKit`]:
/// 1. Validate MIR invariants.
/// 2. Optionally run guard-dominated fact elision (if `facts` is `Some`).
/// 3. Run exact CFG liveness & lifetime-hole analysis.
/// 4. Run hole-aware linear-scan register allocation + spill-frame planning + soundness check.
/// 5. Emit typed LAP machine code + verify bidirectional roundtrip.
pub fn compile_mir_with_kit<K: TargetBackendKit>(
    func: &MirFunc,
    kit: &K,
    policy: RegAllocPolicy,
    facts_env: Option<&FactEnvironment>,
) -> Result<LoweredMachineCode, SharedRaError> {
    func.validate()?;
    let mut lowered_mir = func.clone();
    let elision = match facts_env {
        Some(env) => apply_fact_elisions(&mut lowered_mir, env)?,
        None => ElisionReport::empty(),
    };
    let liveness = analyze_liveness(&lowered_mir);
    let reg_file = kit.reg_file();
    let alloc = allocate_registers(&lowered_mir, &liveness, &reg_file, policy)?;
    kit.emit_lowered(&lowered_mir, &alloc, elision)
}

/// Compile a parsed leaf `StoreWorldSsaProgram` via `shared_ra` + `X86_64BackendKit`,
/// producing native x86-64 bytes AND a `noble-store-world-locations/v2` [`LocationReport`].
pub fn compile_store_world_with_shared_ra(
    prog: &StoreWorldSsaProgram,
    policy: RegAllocPolicy,
) -> Result<SharedRaStoreWorldArtifact, SharedRaError> {
    let mir = MirFunc::from_store_world_program(prog)?;
    let kit = X86_64BackendKit;
    let lowered = compile_mir_with_kit(&mir, &kit, policy, None)?;
    let locations = build_locations_v2_report(
        prog,
        &mir,
        &lowered.alloc_result,
        &lowered.text_bytes,
        lowered.epilogue_offset,
        &lowered.loop_offsets,
    )?;
    Ok(SharedRaStoreWorldArtifact { lowered, locations })
}

/// Run the full `shared_ra` + bounded e-graph MIR superoptimizer pipeline over a `MirFunc`
/// for any [`TargetBackendKit`], returning both lowered bytes and the data-only
/// [`SuperoptRewriteWitness`].
pub fn compile_mir_superoptimized_with_kit<K: TargetBackendKit>(
    func: &MirFunc,
    kit: &K,
    policy: RegAllocPolicy,
    facts_env: Option<&FactEnvironment>,
) -> Result<(LoweredMachineCode, SuperoptRewriteWitness), SharedRaError> {
    let (opt_mir, witness) = superoptimize_mir(func, facts_env)?;
    let liveness = analyze_liveness(&opt_mir);
    let reg_file = kit.reg_file();
    let alloc = allocate_registers(&opt_mir, &liveness, &reg_file, policy)?;
    let lowered = kit.emit_lowered(&opt_mir, &alloc, witness.elision_report.clone())?;
    Ok((lowered, witness))
}

/// Parse and compile a `.nssa` `StoreWorld` source string via `shared_ra` + `X86_64BackendKit`.
pub fn compile_store_world_ssa_with_shared_ra(
    source: &str,
    policy: RegAllocPolicy,
) -> Result<SharedRaStoreWorldArtifact, SharedRaError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(source, &reg).map_err(|e| SharedRaError::ParseFailed {
        detail: format!("{}: {}", e.code, e.message),
    })?;
    compile_store_world_with_shared_ra(&prog, policy)
}
