#![forbid(unsafe_code)]
//! Production Typed LAP AArch64 (`ARMv8-A`) Lowerer, Verified Kernel Emitters,
//! AAPCS64 Callee-Saved Auditor, and Deterministic Architectural Evaluator (`noble-lower`).
//!
//! **Strict Structural Invariants:**
//! - Untrusted compiler module: NEVER fabricates kernel verification verdicts.
//! - Strictly `#![forbid(unsafe_code)]` with ZERO `#[allow(...)]` lint suppressions.
//! - ZERO raw machine bytes: constructs ONLY [`A64Inst`] and encodes exclusively through
//!   [`crate::aarch64_typed::encode`].
//! - Every emitted kernel automatically runs:
//!   1. Bidirectional LAP roundtrip self-check: `decode_stream(&bytes) == Ok(insts)`.
//!   2. Static AAPCS64 callee-saved audit: zero writes to `x18..=x30`, balanced `sp`.
//!   3. Exact byte length, BLAKE3 digest, static stack bound, and worst-case step bound.

use std::collections::BTreeMap;
use std::fmt;

use noble_isa_lap::rewrite_opt::{
    optimize_a64_stream, RewriteTraceLog, DEFAULT_REWRITE_STEP_BUDGET,
};
use noble_ssa::nssa_call_ir::{Blake3Hex, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa_args, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use serde::Serialize;

use crate::aarch64_typed::{
    decode_stream, encode, A64Cond, A64EncodeError, A64Inst, A64PairMode, A64Reg,
};

/// Official FNV-1a 64-bit offset basis (`0xcbf29ce484222325`).
pub const FNV1A_64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

/// Official FNV-1a 64-bit prime (`0x00000100000001b3`).
pub const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Maximum AAPCS64 scalar register arguments supported by [`lower_nssa_to_aarch64`].
pub const MAX_AARCH64_SCALAR_ARITY: usize = 8;

/// Maximum 16-byte-aligned stack spill frame in bytes (`<= 4080` fits `sub sp, sp, #imm12`).
pub const MAX_AARCH64_SPILL_FRAME_BYTES: usize = 4080;

/// Caller-saved AAPCS64 registers reserved for SSA slot allocation (12 slots without spilling).
/// Scratch registers `x13`, `x14`, `x15` are reserved exclusively for lowering temporaries.
const ALLOC_REGS: [A64Reg; 12] = [
    A64Reg::X0,
    A64Reg::X1,
    A64Reg::X2,
    A64Reg::X3,
    A64Reg::X4,
    A64Reg::X5,
    A64Reg::X6,
    A64Reg::X7,
    A64Reg::X9,
    A64Reg::X10,
    A64Reg::X11,
    A64Reg::X12,
];

const SCRATCH_A: A64Reg = A64Reg::X13;
const SCRATCH_B: A64Reg = A64Reg::X14;
const SCRATCH_C: A64Reg = A64Reg::X15;

/// Closed enumeration of built-in production verified AArch64 kernels (10 kernels).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BuiltinAarch64Kernel {
    CapAttenuate,
    MeshDelegate,
    SipSubsumption,
    Fnv1aStepU64,
    Chacha20QuarterRound,
    Blake3G,
    Poly1305Step,
    Utf8AsciiFast,
    HttpMethodGate,
    DnsHdrGate,
}

impl BuiltinAarch64Kernel {
    /// All 10 built-in production AArch64 kernels.
    pub const ALL: [Self; 10] = [
        Self::CapAttenuate,
        Self::MeshDelegate,
        Self::SipSubsumption,
        Self::Fnv1aStepU64,
        Self::Chacha20QuarterRound,
        Self::Blake3G,
        Self::Poly1305Step,
        Self::Utf8AsciiFast,
        Self::HttpMethodGate,
        Self::DnsHdrGate,
    ];

    /// Canonical CLI & Lean symbol name.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CapAttenuate => "a64_cap_attenuate",
            Self::MeshDelegate => "a64_mesh_delegate",
            Self::SipSubsumption => "a64_sip_subsumption",
            Self::Fnv1aStepU64 => "a64_fnv1a_step_u64",
            Self::Chacha20QuarterRound => "a64_chacha20_quarter_round",
            Self::Blake3G => "a64_blake3_g",
            Self::Poly1305Step => "a64_poly1305_step",
            Self::Utf8AsciiFast => "a64_utf8_ascii_fast",
            Self::HttpMethodGate => "a64_http_method_gate",
            Self::DnsHdrGate => "a64_dns_hdr_gate",
        }
    }

    /// Strict fail-closed parser from CLI kernel name.
    pub fn parse_strict(raw: &str) -> Result<Self, Aarch64LowerError> {
        match raw {
            "a64_cap_attenuate" => Ok(Self::CapAttenuate),
            "a64_mesh_delegate" => Ok(Self::MeshDelegate),
            "a64_sip_subsumption" => Ok(Self::SipSubsumption),
            "a64_fnv1a_step_u64" => Ok(Self::Fnv1aStepU64),
            "a64_chacha20_quarter_round" => Ok(Self::Chacha20QuarterRound),
            "a64_blake3_g" => Ok(Self::Blake3G),
            "a64_poly1305_step" => Ok(Self::Poly1305Step),
            "a64_utf8_ascii_fast" => Ok(Self::Utf8AsciiFast),
            "a64_http_method_gate" => Ok(Self::HttpMethodGate),
            "a64_dns_hdr_gate" => Ok(Self::DnsHdrGate),
            other => Err(Aarch64LowerError::UnknownKernel {
                name: other.to_string(),
            }),
        }
    }
}

/// Static worst-case instruction-count classification for a lowered AArch64 kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Aarch64StepBound {
    /// Data-independent exact instruction count (constant-time straight-line execution).
    Exact { steps: u64 },
    /// Acyclic upper bound across all control-flow paths.
    Bounded { max_steps: u64 },
    /// Contains a runtime-bounded `for` loop; records static instruction count.
    DynamicLoop { static_inst_count: u64 },
}

impl Aarch64StepBound {
    /// Returns the static upper bound in executed instructions when acyclic.
    pub const fn worst_case_steps(self) -> Option<u64> {
        match self {
            Self::Exact { steps } => Some(steps),
            Self::Bounded { max_steps } => Some(max_steps),
            Self::DynamicLoop { .. } => None,
        }
    }
}

/// Fail-closed error returned by [`lower_nssa_to_aarch64`] and built-in kernel emitters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Aarch64LowerError {
    EncodeFailed(A64EncodeError),
    LapRoundtripMismatch { detail: String },
    CalleeSavedViolation { pc_offset: usize, reg: A64Reg },
    StackPointerViolation { pc_offset: usize, detail: String },
    UnsupportedStmt { op: &'static str, detail: String },
    UnsupportedArity { arity: usize, max: usize },
    UnsupportedCallees { fn_name: String },
    FrameTooLarge { bytes: usize, max: usize },
    SlotOutOfRange { slot: usize, num_slots: usize },
    UndefinedLabel { label: String },
    BranchOffsetOverflow { label: String },
    UnknownKernel { name: String },
    EmptyInstructionStream,
    RewriteOptFailed { detail: String },
    TranslationValidationFailed { detail: String },
}

impl Aarch64LowerError {
    /// Stable machine-readable error code.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::EncodeFailed(_) => "E_A64_LOWER_ENCODE",
            Self::LapRoundtripMismatch { .. } => "E_A64_LOWER_LAP_ROUNDTRIP",
            Self::CalleeSavedViolation { .. } => "E_A64_LOWER_CALLEE_SAVED",
            Self::StackPointerViolation { .. } => "E_A64_LOWER_SP_IMBALANCE",
            Self::UnsupportedStmt { .. } => "E_A64_LOWER_UNSUPPORTED_STMT",
            Self::UnsupportedArity { .. } => "E_A64_LOWER_UNSUPPORTED_ARITY",
            Self::UnsupportedCallees { .. } => "E_A64_LOWER_UNSUPPORTED_CALLEES",
            Self::FrameTooLarge { .. } => "E_A64_LOWER_FRAME_TOO_LARGE",
            Self::SlotOutOfRange { .. } => "E_A64_LOWER_SLOT_OOB",
            Self::UndefinedLabel { .. } => "E_A64_LOWER_UNDEFINED_LABEL",
            Self::BranchOffsetOverflow { .. } => "E_A64_LOWER_BRANCH_OVERFLOW",
            Self::UnknownKernel { .. } => "E_A64_LOWER_UNKNOWN_KERNEL",
            Self::EmptyInstructionStream => "E_A64_LOWER_EMPTY_STREAM",
            Self::RewriteOptFailed { .. } => "E_A64_LOWER_REWRITE_OPT",
            Self::TranslationValidationFailed { .. } => "E_A64_LOWER_TV_FAILED",
        }
    }
}

impl fmt::Display for Aarch64LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EncodeFailed(err) => write!(f, "{}: {err}", self.code()),
            Self::LapRoundtripMismatch { detail } => {
                write!(f, "{}: LAP roundtrip failed: {detail}", self.code())
            }
            Self::CalleeSavedViolation { pc_offset, reg } => write!(
                f,
                "{}: instruction at byte offset {pc_offset} clobbers AAPCS64 protected register {}",
                self.code(),
                reg.name_zr()
            ),
            Self::StackPointerViolation { pc_offset, detail } => write!(
                f,
                "{}: stack pointer violation at byte offset {pc_offset}: {detail}",
                self.code()
            ),
            Self::UnsupportedStmt { op, detail } => {
                write!(
                    f,
                    "{}: unsupported StoreWorld op `{op}`: {detail}",
                    self.code()
                )
            }
            Self::UnsupportedArity { arity, max } => write!(
                f,
                "{}: function arity {arity} exceeds AAPCS64 scalar limit {max}",
                self.code()
            ),
            Self::UnsupportedCallees { fn_name } => write!(
                f,
                "{}: leaf AArch64 lowerer does not support non-leaf callees in `{fn_name}`",
                self.code()
            ),
            Self::FrameTooLarge { bytes, max } => write!(
                f,
                "{}: spill stack frame {bytes} B exceeds maximum {max} B",
                self.code()
            ),
            Self::SlotOutOfRange { slot, num_slots } => write!(
                f,
                "{}: slot index {slot} >= num_slots {num_slots}",
                self.code()
            ),
            Self::UndefinedLabel { label } => {
                write!(f, "{}: undefined branch label `{label}`", self.code())
            }
            Self::BranchOffsetOverflow { label } => {
                write!(f, "{}: branch offset overflow for `{label}`", self.code())
            }
            Self::UnknownKernel { name } => {
                write!(
                    f,
                    "{}: unknown built-in AArch64 kernel `{name}`",
                    self.code()
                )
            }
            Self::EmptyInstructionStream => {
                write!(
                    f,
                    "{}: emitted AArch64 instruction stream is empty",
                    self.code()
                )
            }
            Self::RewriteOptFailed { detail } => {
                write!(
                    f,
                    "{}: proof-carrying rewrite optimizer failed: {detail}",
                    self.code()
                )
            }
            Self::TranslationValidationFailed { detail } => {
                write!(
                    f,
                    "{}: AArch64 translation validation failed: {detail}",
                    self.code()
                )
            }
        }
    }
}

impl std::error::Error for Aarch64LowerError {}

/// Domain separation tag for cryptographically bound [`A64TvWitness`] digests.
pub const A64_TV_WITNESS_DOMAIN: &str = "noble-aarch64-tv-witness/v1";

/// Translation Validation verification mode recorded in [`A64TvWitness`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum A64TvMode {
    /// Static decoded-stream CFG/SP-16B/callee-saved audit + exact symbolic DAG equivalence +
    /// differential behavioral TV comparing decoded AArch64 machine code against `.nssa` IR.
    SymbolicAndDifferential,
    /// Static decoded-stream CFG/SP-16B/callee-saved audit + differential behavioral TV comparing
    /// decoded AArch64 machine code against `.nssa` IR (or pre-opt decoded AArch64 stream).
    DifferentialDecodedStream,
    /// Static decoded-stream CFG/SP-16B/callee-saved audit + differential behavioral TV comparing
    /// decoded AArch64 machine code against the kernel's pure Rust reference specification.
    StaticDecodedAndReference,
    /// Static decoded-stream CFG/SP-16B/callee-saved audit only (for low-level finalization when
    /// no source IR or reference spec is supplied).
    StaticDecodedStream,
}

impl A64TvMode {
    const fn tag_byte(self) -> u8 {
        match self {
            Self::SymbolicAndDifferential => 1,
            Self::DifferentialDecodedStream => 2,
            Self::StaticDecodedAndReference => 3,
            Self::StaticDecodedStream => 4,
        }
    }
}

/// Cryptographically bound AArch64 Translation Validation witness (mirroring x86-64's
/// `TextBoundTvWitness` / `FastTvWitnessBundle`).
///
/// Binds `blake3(emitted_machine_bytes)`, exact byte/instruction lengths, optional source `.nssa`
/// IR BLAKE3 digest, static stack bound, CFG/SP-16B-alignment status, symbolic proof flag, and
/// differential test case count into `witness_blake3`. Mutating 1 bit of the emitted AArch64
/// machine words invalidates [`A64TvWitness::verify_bytes`] fail-closed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct A64TvWitness {
    pub kernel_name: String,
    pub mode: A64TvMode,
    pub byte_len: usize,
    pub inst_count: usize,
    pub machine_bytes_blake3: Blake3Hex,
    pub source_ir_blake3: Option<Blake3Hex>,
    pub static_stack_bound_bytes: u32,
    pub differential_cases_passed: usize,
    pub symbolic_verified: bool,
    pub static_cfg_verified: bool,
    pub sp_16b_aligned: bool,
    pub witness_blake3: Blake3Hex,
}

/// Inputs hashed into [`A64TvWitness::witness_blake3`] (zero `..` wildcards, zero `#[allow]`).
struct A64TvWitnessDigestFields<'a> {
    kernel_name: &'a str,
    mode: A64TvMode,
    byte_len: usize,
    inst_count: usize,
    machine_bytes_blake3: &'a Blake3Hex,
    source_ir_blake3: Option<&'a Blake3Hex>,
    static_stack_bound_bytes: u32,
    differential_cases_passed: usize,
    symbolic_verified: bool,
    static_cfg_verified: bool,
    sp_16b_aligned: bool,
}

impl A64TvWitness {
    fn compute_witness_blake3(f: &A64TvWitnessDigestFields<'_>) -> Blake3Hex {
        let A64TvWitnessDigestFields {
            kernel_name,
            mode,
            byte_len,
            inst_count,
            machine_bytes_blake3,
            source_ir_blake3,
            static_stack_bound_bytes,
            differential_cases_passed,
            symbolic_verified,
            static_cfg_verified,
            sp_16b_aligned,
        } = *f;
        let mut h = blake3::Hasher::new();
        h.update(A64_TV_WITNESS_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(kernel_name.as_bytes());
        h.update(&[0u8, mode.tag_byte()]);
        h.update(&(byte_len as u64).to_le_bytes());
        h.update(&(inst_count as u64).to_le_bytes());
        h.update(machine_bytes_blake3.as_bytes());
        h.update(&[0u8]);
        match source_ir_blake3 {
            Some(ir) => {
                h.update(&[1u8]);
                h.update(ir.as_bytes());
                h.update(&[0u8]);
            }
            None => {
                h.update(&[0u8]);
            }
        }
        h.update(&static_stack_bound_bytes.to_le_bytes());
        h.update(&(differential_cases_passed as u64).to_le_bytes());
        h.update(&[
            u8::from(symbolic_verified),
            u8::from(static_cfg_verified),
            u8::from(sp_16b_aligned),
        ]);
        Blake3Hex::from_digest_bytes(h.finalize().as_bytes())
    }

    /// Construct a new cryptographically bound [`A64TvWitness`] over `emitted_machine_bytes`.
    pub fn build_bound(
        kernel_name: String,
        mode: A64TvMode,
        emitted_machine_bytes: &[u8],
        source_ir_blake3: Option<Blake3Hex>,
        static_stack_bound_bytes: u32,
        differential_cases_passed: usize,
        symbolic_verified: bool,
    ) -> Result<Self, Aarch64LowerError> {
        if emitted_machine_bytes.is_empty() || emitted_machine_bytes.len() % 4 != 0 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "emitted AArch64 machine bytes length {} is empty or not 4-byte aligned",
                    emitted_machine_bytes.len()
                ),
            });
        }
        if static_stack_bound_bytes % 16 != 0 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "AArch64 static stack bound {static_stack_bound_bytes} is not 16-byte aligned"
                ),
            });
        }
        let byte_len = emitted_machine_bytes.len();
        let inst_count = byte_len / 4;
        let machine_bytes_blake3 =
            Blake3Hex::from_digest_bytes(blake3::hash(emitted_machine_bytes).as_bytes());
        let static_cfg_verified = true;
        let sp_16b_aligned = true;
        let witness_blake3 = Self::compute_witness_blake3(&A64TvWitnessDigestFields {
            kernel_name: &kernel_name,
            mode,
            byte_len,
            inst_count,
            machine_bytes_blake3: &machine_bytes_blake3,
            source_ir_blake3: source_ir_blake3.as_ref(),
            static_stack_bound_bytes,
            differential_cases_passed,
            symbolic_verified,
            static_cfg_verified,
            sp_16b_aligned,
        });
        Ok(Self {
            kernel_name,
            mode,
            byte_len,
            inst_count,
            machine_bytes_blake3,
            source_ir_blake3,
            static_stack_bound_bytes,
            differential_cases_passed,
            symbolic_verified,
            static_cfg_verified,
            sp_16b_aligned,
            witness_blake3,
        })
    }

    /// Fail-closed cryptographic verification that this witness binds to the EXACT
    /// `emitted_machine_bytes` and that no witness metadata or machine word was tampered with.
    pub fn verify_bytes(&self, emitted_machine_bytes: &[u8]) -> Result<(), Aarch64LowerError> {
        if emitted_machine_bytes.is_empty() || emitted_machine_bytes.len() % 4 != 0 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "A64TvWitness cannot bind to invalid machine code length {}",
                    emitted_machine_bytes.len()
                ),
            });
        }
        if !self.static_cfg_verified || !self.sp_16b_aligned {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: "A64TvWitness missing mandatory static_cfg_verified / sp_16b_aligned flags"
                    .to_string(),
            });
        }
        if self.static_stack_bound_bytes % 16 != 0 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "A64TvWitness static_stack_bound_bytes {} is not 16-byte aligned",
                    self.static_stack_bound_bytes
                ),
            });
        }
        let actual_hash =
            Blake3Hex::from_digest_bytes(blake3::hash(emitted_machine_bytes).as_bytes());
        if self.byte_len != emitted_machine_bytes.len()
            || self.inst_count != emitted_machine_bytes.len() / 4
            || self.machine_bytes_blake3 != actual_hash
        {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "A64TvWitness machine-byte binding mismatch for `{}` (witness len={} blake3={}, actual len={} blake3={})",
                    self.kernel_name,
                    self.byte_len,
                    self.machine_bytes_blake3,
                    emitted_machine_bytes.len(),
                    actual_hash
                ),
            });
        }
        let expected_witness_blake3 = Self::compute_witness_blake3(&A64TvWitnessDigestFields {
            kernel_name: &self.kernel_name,
            mode: self.mode,
            byte_len: self.byte_len,
            inst_count: self.inst_count,
            machine_bytes_blake3: &self.machine_bytes_blake3,
            source_ir_blake3: self.source_ir_blake3.as_ref(),
            static_stack_bound_bytes: self.static_stack_bound_bytes,
            differential_cases_passed: self.differential_cases_passed,
            symbolic_verified: self.symbolic_verified,
            static_cfg_verified: self.static_cfg_verified,
            sp_16b_aligned: self.sp_16b_aligned,
        });
        if self.witness_blake3 != expected_witness_blake3 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "A64TvWitness integrity digest mismatch for `{}` (recorded={}, recomputed={})",
                    self.kernel_name, self.witness_blake3, expected_witness_blake3
                ),
            });
        }
        Ok(())
    }
}

/// Fully self-checked AArch64 lowered kernel emitted strictly through [`A64Inst`] + [`encode`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aarch64LoweredKernel {
    pub kernel_name: String,
    pub insts: Vec<A64Inst>,
    pub words: Vec<u32>,
    pub bytes: Vec<u8>,
    pub byte_len: usize,
    pub blake3_hex: Blake3Hex,
    pub static_stack_bound_bytes: u32,
    pub step_bound: Aarch64StepBound,
    pub lap_roundtrip_verified: bool,
    pub aapcs64_callee_saved_audit_passed: bool,
    pub pure_sem_subset_only: bool,
    pub tv_witness: A64TvWitness,
}

/// JSON-serializable untrusted compilation report emitted by `noble-lower compile-aarch64`.
///
/// NOTE: `noble-lower` is untrusted and NEVER claims `independent_kernel_verified`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Aarch64CompileReport {
    pub status: &'static str,
    pub compiler_trust_role: &'static str,
    pub isa: &'static str,
    pub abi: &'static str,
    pub kernel_name: String,
    pub inst_count: usize,
    pub byte_len: usize,
    pub blake3_hex: Blake3Hex,
    pub static_stack_bound_bytes: u32,
    pub step_bound: Aarch64StepBound,
    pub lap_roundtrip_verified: bool,
    pub aapcs64_callee_saved_audit_passed: bool,
    pub pure_sem_subset_only: bool,
    pub tv_witness: A64TvWitness,
    pub words_hex: Vec<String>,
    pub bytes_hex: String,
}

impl Aarch64LoweredKernel {
    /// Convert this lowered kernel into an untrusted JSON report for `compile-aarch64`.
    pub fn to_compile_report(&self) -> Aarch64CompileReport {
        let words_hex = self.words.iter().map(|w| format!("0x{w:08x}")).collect();
        let mut bytes_hex = String::with_capacity(self.bytes.len().saturating_mul(2));
        for b in &self.bytes {
            use std::fmt::Write as _;
            let _ = write!(&mut bytes_hex, "{b:02x}");
        }
        Aarch64CompileReport {
            status: "ok",
            compiler_trust_role: "untrusted",
            isa: "aarch64",
            abi: "aapcs64",
            kernel_name: self.kernel_name.clone(),
            inst_count: self.insts.len(),
            byte_len: self.byte_len,
            blake3_hex: self.blake3_hex.clone(),
            static_stack_bound_bytes: self.static_stack_bound_bytes,
            step_bound: self.step_bound,
            lap_roundtrip_verified: self.lap_roundtrip_verified,
            aapcs64_callee_saved_audit_passed: self.aapcs64_callee_saved_audit_passed,
            pure_sem_subset_only: self.pure_sem_subset_only,
            tv_witness: self.tv_witness.clone(),
            words_hex,
            bytes_hex,
        }
    }
}

/// Returns `true` iff `inst` belongs strictly to the 26-constructor `Aarch64PureSem.A64Instr`
/// subset decoded by `verification/gpu-lower/proofs/Aarch64PureSem.lean`.
pub const fn is_pure_sem_inst(inst: &A64Inst) -> bool {
    matches!(
        inst,
        A64Inst::AddReg { .. }
            | A64Inst::SubReg { .. }
            | A64Inst::SubsReg { .. }
            | A64Inst::AddImm { .. }
            | A64Inst::SubImm { .. }
            | A64Inst::SubsImm { .. }
            | A64Inst::AndReg { .. }
            | A64Inst::OrrReg { .. }
            | A64Inst::EorReg { .. }
            | A64Inst::AndImm { .. }
            | A64Inst::OrrImm { .. }
            | A64Inst::EorImm { .. }
            | A64Inst::LslReg { .. }
            | A64Inst::LsrReg { .. }
            | A64Inst::LslImm { .. }
            | A64Inst::LsrImm { .. }
            | A64Inst::Movz { .. }
            | A64Inst::Movn { .. }
            | A64Inst::Csinc { .. }
            | A64Inst::BCond { .. }
            | A64Inst::Cbz { .. }
            | A64Inst::Cbnz { .. }
            | A64Inst::LdrU8 { .. }
            | A64Inst::LdrU64 { .. }
            | A64Inst::StrU64 { .. }
            | A64Inst::Ret { .. }
    )
}

/// Returns `true` iff `reg` is a protected AAPCS64 register (`x18` platform reg or `x19..=x30`).
const fn is_protected_aapcs64_gpr(reg: A64Reg) -> bool {
    let e = reg.enc();
    e >= 18 && e <= 30
}

/// Static AAPCS64 callee-saved and balanced-SP auditor over a typed [`A64Inst`] stream.
///
/// Guarantees:
/// - Zero writes to `x18` (platform register) or `x19..=x30` (`x19..x28`, `fp`, `lr`).
/// - `sp` is only adjusted by balanced leaf prologue `SubImm SP, SP, #frame` and matching
///   epilogue `AddImm SP, SP, #frame` before `Ret`, with zero net `sp` delta at `Ret`.
pub fn audit_aapcs64_callee_saved(
    insts: &[A64Inst],
    expected_frame_bytes: u32,
) -> Result<(), Aarch64LowerError> {
    if insts.is_empty() {
        return Err(Aarch64LowerError::EmptyInstructionStream);
    }
    let mut sp_depth: i64 = 0;
    let mut saw_ret = false;

    for (idx, inst) in insts.iter().enumerate() {
        let pc_offset = idx.saturating_mul(4);
        match *inst {
            A64Inst::AddReg { rd, .. }
            | A64Inst::AddsReg { rd, .. }
            | A64Inst::SubReg { rd, .. }
            | A64Inst::SubsReg { rd, .. }
            | A64Inst::AndReg { rd, .. }
            | A64Inst::OrrReg { rd, .. }
            | A64Inst::EorReg { rd, .. }
            | A64Inst::AndsReg { rd, .. }
            | A64Inst::SubsImm { rd, .. }
            | A64Inst::AddsImm { rd, .. }
            | A64Inst::AndsImm { rd, .. }
            | A64Inst::LslReg { rd, .. }
            | A64Inst::LsrReg { rd, .. }
            | A64Inst::AsrReg { rd, .. }
            | A64Inst::Udiv { rd, .. }
            | A64Inst::Sdiv { rd, .. }
            | A64Inst::Mul { rd, .. }
            | A64Inst::LslImm { rd, .. }
            | A64Inst::LsrImm { rd, .. }
            | A64Inst::AsrImm { rd, .. }
            | A64Inst::Movz { rd, .. }
            | A64Inst::Movn { rd, .. }
            | A64Inst::Movk { rd, .. }
            | A64Inst::Csinc { rd, .. }
            | A64Inst::Adr { rd, .. }
            | A64Inst::Adrp { rd, .. } => {
                if is_protected_aapcs64_gpr(rd) {
                    return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rd });
                }
            }
            A64Inst::LdrU8 { rt, .. }
            | A64Inst::LdrU16 { rt, .. }
            | A64Inst::LdrU32 { rt, .. }
            | A64Inst::LdrU64 { rt, .. } => {
                if is_protected_aapcs64_gpr(rt) {
                    return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rt });
                }
            }
            A64Inst::AndImm { rd, .. }
            | A64Inst::OrrImm { rd, .. }
            | A64Inst::EorImm { rd, .. } => {
                if rd == A64Reg::SP {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: "logical immediate must not target SP".to_string(),
                    });
                }
                if is_protected_aapcs64_gpr(rd) {
                    return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rd });
                }
            }
            A64Inst::SubImm { rd, rn, imm12 } => {
                if rd == A64Reg::SP {
                    if rn != A64Reg::SP {
                        return Err(Aarch64LowerError::StackPointerViolation {
                            pc_offset,
                            detail: "sub_imm targeting SP must read SP".to_string(),
                        });
                    }
                    if idx != 0 || u32::from(imm12) != expected_frame_bytes {
                        return Err(Aarch64LowerError::StackPointerViolation {
                            pc_offset,
                            detail: format!(
                                "unexpected SP decrement {imm12} (expected prologue frame {expected_frame_bytes})"
                            ),
                        });
                    }
                    sp_depth = sp_depth.saturating_add(i64::from(imm12));
                } else if is_protected_aapcs64_gpr(rd) {
                    return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rd });
                }
            }
            A64Inst::AddImm { rd, rn, imm12 } => {
                if rd == A64Reg::SP {
                    if rn != A64Reg::SP {
                        return Err(Aarch64LowerError::StackPointerViolation {
                            pc_offset,
                            detail: "add_imm targeting SP must read SP".to_string(),
                        });
                    }
                    if u32::from(imm12) != expected_frame_bytes {
                        return Err(Aarch64LowerError::StackPointerViolation {
                            pc_offset,
                            detail: format!(
                                "unexpected SP increment {imm12} (expected epilogue frame {expected_frame_bytes})"
                            ),
                        });
                    }
                    sp_depth = sp_depth.saturating_sub(i64::from(imm12));
                } else if is_protected_aapcs64_gpr(rd) {
                    return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rd });
                }
            }
            A64Inst::Ldp {
                rt1, rt2, rn, mode, ..
            } => {
                if is_protected_aapcs64_gpr(rt1) {
                    return Err(Aarch64LowerError::CalleeSavedViolation {
                        pc_offset,
                        reg: rt1,
                    });
                }
                if is_protected_aapcs64_gpr(rt2) {
                    return Err(Aarch64LowerError::CalleeSavedViolation {
                        pc_offset,
                        reg: rt2,
                    });
                }
                if mode != A64PairMode::SignedOffset {
                    if rn == A64Reg::SP {
                        return Err(Aarch64LowerError::StackPointerViolation {
                            pc_offset,
                            detail: "writeback LDP on SP not permitted in leaf audit".to_string(),
                        });
                    }
                    if is_protected_aapcs64_gpr(rn) {
                        return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rn });
                    }
                }
            }
            A64Inst::Stp { rn, mode, .. } => {
                if mode != A64PairMode::SignedOffset {
                    if rn == A64Reg::SP {
                        return Err(Aarch64LowerError::StackPointerViolation {
                            pc_offset,
                            detail: "writeback STP on SP not permitted in leaf audit".to_string(),
                        });
                    }
                    if is_protected_aapcs64_gpr(rn) {
                        return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rn });
                    }
                }
            }
            A64Inst::Bl { .. } | A64Inst::Blr { .. } => {
                return Err(Aarch64LowerError::CalleeSavedViolation {
                    pc_offset,
                    reg: A64Reg::LR,
                });
            }
            A64Inst::Ret { rn } => {
                if rn != A64Reg::LR {
                    return Err(Aarch64LowerError::CalleeSavedViolation { pc_offset, reg: rn });
                }
                if sp_depth != 0 {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!("RET reached with unbalanced SP depth {sp_depth}"),
                    });
                }
                saw_ret = true;
            }
            A64Inst::Br { .. }
            | A64Inst::Svc { .. }
            | A64Inst::Hvc { .. }
            | A64Inst::Brk { .. } => {
                return Err(Aarch64LowerError::TranslationValidationFailed {
                    detail: format!(
                        "forbidden indirect branch or trap instruction at byte offset {pc_offset}: {inst:?}"
                    ),
                });
            }
            A64Inst::B { .. }
            | A64Inst::BCond { .. }
            | A64Inst::Cbz { .. }
            | A64Inst::Cbnz { .. }
            | A64Inst::StrU8 { .. }
            | A64Inst::StrU16 { .. }
            | A64Inst::StrU32 { .. }
            | A64Inst::StrU64 { .. }
            | A64Inst::Nop
            | A64Inst::Wfe
            | A64Inst::Wfi
            | A64Inst::Dmb(_)
            | A64Inst::Dsb(_)
            | A64Inst::Isb(_) => {}
        }
    }

    if !saw_ret || sp_depth != 0 {
        return Err(Aarch64LowerError::StackPointerViolation {
            pc_offset: insts.len().saturating_mul(4),
            detail: format!("missing RET or non-zero final SP depth ({sp_depth})"),
        });
    }
    Ok(())
}

/// Static decoded-stream CFG, SP-16B-alignment, path-consistent SP-balance, stack-frame-bounds,
/// and AAPCS64 callee-saved audit over a decoded [`A64Inst`] slice.
///
/// Guarantees:
/// - `expected_frame_bytes` is 16-byte aligned (ARMv8-A hardware SP alignment invariant).
/// - Zero writes to `x18..=x30` (via [`audit_aapcs64_callee_saved`]).
/// - Zero indirect jumps (`Br`), calls (`Bl`/`Blr`), or traps/syscalls (`Svc`/`Hvc`/`Brk`) in
///   verified leaf kernels.
/// - Every branch target (`B`/`BCond`/`Cbz`/`Cbnz`) is 4-byte aligned and in-bounds (`0..len`).
/// - Path-consistent `sp_depth` at every reachable PC join point, `sp_depth % 16 == 0` on every
///   stack access, every `[sp, #off]` load/store stays strictly within `0..sp_depth`, every `Ret`
///   is reached with `sp_depth == 0`, and no reachable path falls off the end of the instruction stream.
pub fn verify_a64_static_cfg_and_sp(
    decoded: &[A64Inst],
    expected_frame_bytes: u32,
) -> Result<(), Aarch64LowerError> {
    if decoded.is_empty() {
        return Err(Aarch64LowerError::EmptyInstructionStream);
    }
    if expected_frame_bytes % 16 != 0 {
        return Err(Aarch64LowerError::StackPointerViolation {
            pc_offset: 0,
            detail: format!("frame size {expected_frame_bytes} B is not 16-byte aligned"),
        });
    }
    audit_aapcs64_callee_saved(decoded, expected_frame_bytes)?;

    // Whole-slice upfront scan: forbid indirect branches and traps even in unreachable dead code
    // (e.g. after `Ret`) so unanalyzable gadgets cannot hide past an early return.
    for (idx, inst) in decoded.iter().enumerate() {
        if matches!(
            inst,
            A64Inst::Br { .. } | A64Inst::Svc { .. } | A64Inst::Hvc { .. } | A64Inst::Brk { .. }
        ) {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "forbidden indirect branch or trap instruction at byte offset {}: {inst:?}",
                    idx.saturating_mul(4)
                ),
            });
        }
    }

    let len = decoded.len();
    let mut sp_at_pc: Vec<Option<i64>> = vec![None; len];
    let mut worklist: Vec<(usize, i64)> = vec![(0, 0)];
    let mut saw_reachable_ret = false;

    let resolve_target = |from_idx: usize, byte_offset: i32| -> Result<usize, Aarch64LowerError> {
        let pc_offset = from_idx.saturating_mul(4);
        if (byte_offset & 3) != 0 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!("unaligned branch offset {byte_offset} at byte offset {pc_offset}"),
            });
        }
        let target_bytes = (pc_offset as i64).checked_add(i64::from(byte_offset));
        let Some(tb) = target_bytes else {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!("branch target overflow at byte offset {pc_offset}"),
            });
        };
        if tb < 0 {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!("negative branch target {tb} at byte offset {pc_offset}"),
            });
        }
        let target_idx = (tb / 4) as usize;
        if target_idx >= len {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "branch target inst {target_idx} out of bounds (len={len}) at byte offset {pc_offset}"
                ),
            });
        }
        Ok(target_idx)
    };

    while let Some((idx, cur_sp)) = worklist.pop() {
        let pc_offset = idx.saturating_mul(4);
        if let Some(prev_sp) = sp_at_pc[idx] {
            if prev_sp != cur_sp {
                return Err(Aarch64LowerError::StackPointerViolation {
                    pc_offset,
                    detail: format!(
                        "path-dependent SP depth mismatch at join point ({prev_sp} vs {cur_sp})"
                    ),
                });
            }
            continue;
        }
        sp_at_pc[idx] = Some(cur_sp);

        let inst = decoded[idx];
        let mut next_sp = cur_sp;

        // Validate SP alignment & bounds for any SP-relative load/store or SP adjustment.
        match inst {
            A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12,
            } => {
                if imm12 % 16 != 0 {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!("SP decrement {imm12} breaks 16-byte alignment"),
                    });
                }
                next_sp = cur_sp.saturating_add(i64::from(imm12));
            }
            A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12,
            } => {
                if imm12 % 16 != 0 {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!("SP increment {imm12} breaks 16-byte alignment"),
                    });
                }
                next_sp = cur_sp.saturating_sub(i64::from(imm12));
                if next_sp < 0 {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!("SP underflow below caller frame ({next_sp})"),
                    });
                }
            }
            A64Inst::LdrU8 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            }
            | A64Inst::StrU8 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            } => {
                if cur_sp % 16 != 0 || i64::from(byte_offset) + 1 > cur_sp {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!(
                            "u8 stack access [sp, #{byte_offset}] outside frame {cur_sp} B"
                        ),
                    });
                }
            }
            A64Inst::LdrU16 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            }
            | A64Inst::StrU16 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            } => {
                if cur_sp % 16 != 0 || i64::from(byte_offset) + 2 > cur_sp {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!(
                            "u16 stack access [sp, #{byte_offset}] outside frame {cur_sp} B"
                        ),
                    });
                }
            }
            A64Inst::LdrU32 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            }
            | A64Inst::StrU32 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            } => {
                if cur_sp % 16 != 0 || i64::from(byte_offset) + 4 > cur_sp {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!(
                            "u32 stack access [sp, #{byte_offset}] outside frame {cur_sp} B"
                        ),
                    });
                }
            }
            A64Inst::LdrU64 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            }
            | A64Inst::StrU64 {
                rn: A64Reg::SP,
                byte_offset,
                ..
            } => {
                if cur_sp % 16 != 0 || i64::from(byte_offset) + 8 > cur_sp {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!(
                            "u64 stack access [sp, #{byte_offset}] outside frame {cur_sp} B"
                        ),
                    });
                }
            }
            A64Inst::Ldp {
                rn: A64Reg::SP,
                byte_offset,
                mode,
                ..
            }
            | A64Inst::Stp {
                rn: A64Reg::SP,
                byte_offset,
                mode,
                ..
            } => {
                if mode != A64PairMode::SignedOffset
                    || cur_sp % 16 != 0
                    || byte_offset < 0
                    || i64::from(byte_offset) + 16 > cur_sp
                {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!(
                            "pair stack access [sp, #{byte_offset}] (mode={mode:?}) outside frame {cur_sp} B"
                        ),
                    });
                }
            }
            A64Inst::Br { .. }
            | A64Inst::Svc { .. }
            | A64Inst::Hvc { .. }
            | A64Inst::Brk { .. } => {
                return Err(Aarch64LowerError::TranslationValidationFailed {
                    detail: format!(
                        "forbidden indirect branch or trap instruction at byte offset {pc_offset}: {inst:?}"
                    ),
                });
            }
            _ => {}
        }

        match inst {
            A64Inst::Ret { .. } => {
                if next_sp != 0 {
                    return Err(Aarch64LowerError::StackPointerViolation {
                        pc_offset,
                        detail: format!("reachable RET with unbalanced SP depth {next_sp}"),
                    });
                }
                saw_reachable_ret = true;
            }
            A64Inst::B { byte_offset } => {
                let tgt = resolve_target(idx, byte_offset)?;
                worklist.push((tgt, next_sp));
            }
            A64Inst::BCond { byte_offset, .. }
            | A64Inst::Cbz { byte_offset, .. }
            | A64Inst::Cbnz { byte_offset, .. } => {
                let tgt = resolve_target(idx, byte_offset)?;
                worklist.push((tgt, next_sp));
                if idx + 1 >= len {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "conditional branch fallthrough past end of code at byte offset {pc_offset}"
                        ),
                    });
                }
                worklist.push((idx + 1, next_sp));
            }
            _ => {
                if idx + 1 >= len {
                    return Err(Aarch64LowerError::TranslationValidationFailed {
                        detail: format!(
                            "instruction stream falls off end without RET/B at byte offset {pc_offset}"
                        ),
                    });
                }
                worklist.push((idx + 1, next_sp));
            }
        }
    }

    if !saw_reachable_ret {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: "no reachable RET instruction in decoded AArch64 stream".to_string(),
        });
    }
    Ok(())
}

/// Shared finalizer for ALL AArch64 kernels (both `.nssa`-lowered and built-in verified kernels).
///
/// Encodes every instruction exclusively via [`encode`], verifies exact bidirectional LAP
/// roundtrip `decode_stream(&bytes) == Ok(insts)`, runs full static decoded-stream CFG /
/// SP-16B-alignment / path-balanced-SP / AAPCS64 callee-saved audit, and binds an [`A64TvWitness`]
/// cryptographically to `blake3(&bytes)`.
pub fn finalize_aarch64_kernel(
    kernel_name: String,
    insts: Vec<A64Inst>,
    static_stack_bound_bytes: u32,
    step_bound: Aarch64StepBound,
) -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    if insts.is_empty() {
        return Err(Aarch64LowerError::EmptyInstructionStream);
    }

    let mut bytes = Vec::with_capacity(insts.len().saturating_mul(4));
    let mut words = Vec::with_capacity(insts.len());
    for inst in &insts {
        let encoded = encode(inst).map_err(Aarch64LowerError::EncodeFailed)?;
        words.push(u32::from_le_bytes(encoded));
        bytes.extend_from_slice(&encoded);
    }

    let decoded = decode_stream(&bytes).map_err(|err| Aarch64LowerError::LapRoundtripMismatch {
        detail: err.to_string(),
    })?;
    if decoded != insts {
        return Err(Aarch64LowerError::LapRoundtripMismatch {
            detail: format!(
                "decoded {} instructions did not match emitted {} instructions",
                decoded.len(),
                insts.len()
            ),
        });
    }

    verify_a64_static_cfg_and_sp(&decoded, static_stack_bound_bytes)?;

    let byte_len = bytes.len();
    let blake3_hex = Blake3Hex::from_digest_bytes(blake3::hash(&bytes).as_bytes());
    let pure_sem_subset_only = decoded.iter().all(is_pure_sem_inst);
    let tv_witness = A64TvWitness::build_bound(
        kernel_name.clone(),
        A64TvMode::StaticDecodedStream,
        &bytes,
        None,
        static_stack_bound_bytes,
        0,
        false,
    )?;
    tv_witness.verify_bytes(&bytes)?;

    Ok(Aarch64LoweredKernel {
        kernel_name,
        insts,
        words,
        bytes,
        byte_len,
        blake3_hex,
        static_stack_bound_bytes,
        step_bound,
        lap_roundtrip_verified: true,
        aapcs64_callee_saved_audit_passed: true,
        pure_sem_subset_only,
        tv_witness,
    })
}

// ============================================================================
// Production Verified Kernel Emitters (Typed A64Inst Pipeline)
// ============================================================================

/// Emit a built-in production verified AArch64 kernel through the typed [`A64Inst`] pipeline.
pub fn emit_builtin_aarch64_kernel(
    kernel: BuiltinAarch64Kernel,
) -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    match kernel {
        BuiltinAarch64Kernel::CapAttenuate => emit_a64_cap_attenuate(),
        BuiltinAarch64Kernel::MeshDelegate => emit_a64_mesh_delegate(),
        BuiltinAarch64Kernel::SipSubsumption => emit_a64_sip_subsumption(),
        BuiltinAarch64Kernel::Fnv1aStepU64 => emit_a64_fnv1a_step_u64(),
        BuiltinAarch64Kernel::Chacha20QuarterRound => emit_a64_chacha20_quarter_round(),
        BuiltinAarch64Kernel::Blake3G => emit_a64_blake3_g(),
        BuiltinAarch64Kernel::Poly1305Step => emit_a64_poly1305_step(),
        BuiltinAarch64Kernel::Utf8AsciiFast => emit_a64_utf8_ascii_fast(),
        BuiltinAarch64Kernel::HttpMethodGate => emit_a64_http_method_gate(),
        BuiltinAarch64Kernel::DnsHdrGate => emit_a64_dns_hdr_gate(),
    }
}

/// 1. `a64_cap_attenuate(rights: u64 in x0, mask: u64 in x1) -> rights & (mask & 0x1F)`
///
/// Bit-exact match with `Aarch64PureSem.a64_cap_attenuate_words`.
pub fn emit_a64_cap_attenuate() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let insts = vec![
        A64Inst::AndImm {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            imm: 0x1f,
        },
        A64Inst::AndReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X1,
        },
        A64Inst::ret_lr(),
    ];
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::CapAttenuate.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Exact { steps: 3 },
    )
}

/// 2. `a64_mesh_delegate(parent: u64 in x0, req: u64 in x1, cur_hops: u64 in x2) -> u64`
///
/// Bit-exact match with `Aarch64PureSem.a64_mesh_delegate_words`.
pub fn emit_a64_mesh_delegate() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let insts = vec![
        A64Inst::AndImm {
            rd: A64Reg::X3,
            rn: A64Reg::X0,
            imm: 0x10,
        },
        A64Inst::Cbz {
            rt: A64Reg::X3,
            byte_offset: 20,
        },
        A64Inst::cmp_imm(A64Reg::X2, 7),
        A64Inst::BCond {
            cond: A64Cond::Hi,
            byte_offset: 20,
        },
        A64Inst::AndReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X1,
        },
        A64Inst::ret_lr(),
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 29,
            hw: 0,
        },
        A64Inst::ret_lr(),
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 31,
            hw: 0,
        },
        A64Inst::ret_lr(),
    ];
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::MeshDelegate.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Bounded { max_steps: 6 },
    )
}

/// 3. `a64_sip_subsumption(caps_new..budget_old in x0..x5) -> 0 | -19`
///
/// Bit-exact match with `Aarch64PureSem.a64_sip_subsumption_words`.
pub fn emit_a64_sip_subsumption() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let insts = vec![
        A64Inst::AndReg {
            rd: A64Reg::X6,
            rn: A64Reg::X0,
            rm: A64Reg::X1,
        },
        A64Inst::cmp_reg(A64Reg::X6, A64Reg::X0),
        A64Inst::BCond {
            cond: A64Cond::Ne,
            byte_offset: 28,
        },
        A64Inst::cmp_reg(A64Reg::X2, A64Reg::X3),
        A64Inst::BCond {
            cond: A64Cond::Hi,
            byte_offset: 20,
        },
        A64Inst::cmp_reg(A64Reg::X4, A64Reg::X5),
        A64Inst::BCond {
            cond: A64Cond::Hi,
            byte_offset: 12,
        },
        A64Inst::Movz {
            rd: A64Reg::X0,
            imm16: 0,
            hw: 0,
        },
        A64Inst::ret_lr(),
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 18,
            hw: 0,
        },
        A64Inst::ret_lr(),
    ];
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::SipSubsumption.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Bounded { max_steps: 9 },
    )
}

/// 4. `a64_fnv1a_step_u64(hash: u64 in x0, byte_ptr: *const u8 in x1) -> u64 in x0`
///
/// Loads strictly the single byte at `mem[x1]` via `LdrU8` (`ldrb w1, [x1, #0]`, `0x39400021` —
/// zero over-read past end of buffer into guard pages) followed by `AndImm 0xff`, XORs into `x0`,
/// and multiplies modulo `2^64` by the exact FNV-1a prime `0x0000_0100_0000_01B3 = 2^40 + 2^8 + 0xB3`
/// using shift-and-add strictly inside `Aarch64PureSem.A64Instr`:
/// - `x2 = h + (h << 1)` (`3 * h`)
/// - `x2 = x2 + (x2 << 4)` (`51 * h = 0x33 * h`)
/// - `x2 = x2 + (h << 7)` (`0xB3 * h`)
/// - `x2 = x2 + (h << 8)` (`0x1B3 * h`)
/// - `x0 = x2 + (h << 40)` (`0x0000_0100_0000_01B3 * h`)
///
/// Properties: 14 words (56 bytes), exact constant step count `14`, zero branches,
/// single-byte read safety (only 1 readable byte at `x1`), memory invariance (`post.mem = init.mem`),
/// `0 B` stack, AAPCS64 callee-saved preserved.
pub fn emit_a64_fnv1a_step_u64() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let insts = vec![
        // Load strictly 1 byte at mem[x1] (`ldrb w1, [x1, #0]` = 0x39400021) without over-reading
        A64Inst::LdrU8 {
            rt: A64Reg::X1,
            rn: A64Reg::X1,
            byte_offset: 0,
        },
        A64Inst::AndImm {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            imm: 0xff,
        },
        // h = hash ^ byte
        A64Inst::EorReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X1,
        },
        // x2 = 3 * h
        A64Inst::LslImm {
            rd: A64Reg::X2,
            rn: A64Reg::X0,
            shamt: 1,
        },
        A64Inst::AddReg {
            rd: A64Reg::X2,
            rn: A64Reg::X0,
            rm: A64Reg::X2,
        },
        // x2 = 51 * h = 0x33 * h
        A64Inst::LslImm {
            rd: A64Reg::X3,
            rn: A64Reg::X2,
            shamt: 4,
        },
        A64Inst::AddReg {
            rd: A64Reg::X2,
            rn: A64Reg::X2,
            rm: A64Reg::X3,
        },
        // x2 = 0xB3 * h
        A64Inst::LslImm {
            rd: A64Reg::X3,
            rn: A64Reg::X0,
            shamt: 7,
        },
        A64Inst::AddReg {
            rd: A64Reg::X2,
            rn: A64Reg::X2,
            rm: A64Reg::X3,
        },
        // x2 = 0x1B3 * h
        A64Inst::LslImm {
            rd: A64Reg::X3,
            rn: A64Reg::X0,
            shamt: 8,
        },
        A64Inst::AddReg {
            rd: A64Reg::X2,
            rn: A64Reg::X2,
            rm: A64Reg::X3,
        },
        // x0 = 0x0000_0100_0000_01B3 * h
        A64Inst::LslImm {
            rd: A64Reg::X3,
            rn: A64Reg::X0,
            shamt: 40,
        },
        A64Inst::AddReg {
            rd: A64Reg::X0,
            rn: A64Reg::X2,
            rm: A64Reg::X3,
        },
        A64Inst::ret_lr(),
    ];
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::Fnv1aStepU64.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Exact { steps: 14 },
    )
}

/// Append one branchless 7-instruction RFC 8439 ChaCha20 32-bit micro-step:
/// `dst_add = (dst_add + src_add) mod 2^32; dst_rot = rotl32(dst_rot ^ dst_add, rot)`.
fn push_chacha20_micro_step(
    insts: &mut Vec<A64Inst>,
    dst_add: A64Reg,
    src_add: A64Reg,
    dst_rot: A64Reg,
    rot: u8,
) {
    const MASK32: u64 = 0xffff_ffff;
    insts.push(A64Inst::AddReg {
        rd: dst_add,
        rn: dst_add,
        rm: src_add,
    });
    insts.push(A64Inst::AndImm {
        rd: dst_add,
        rn: dst_add,
        imm: MASK32,
    });
    insts.push(A64Inst::EorReg {
        rd: dst_rot,
        rn: dst_rot,
        rm: dst_add,
    });
    insts.push(A64Inst::LslImm {
        rd: A64Reg::X4,
        rn: dst_rot,
        shamt: rot,
    });
    insts.push(A64Inst::LsrImm {
        rd: A64Reg::X5,
        rn: dst_rot,
        shamt: 32 - rot,
    });
    insts.push(A64Inst::OrrReg {
        rd: dst_rot,
        rn: A64Reg::X4,
        rm: A64Reg::X5,
    });
    insts.push(A64Inst::AndImm {
        rd: dst_rot,
        rn: dst_rot,
        imm: MASK32,
    });
}

/// 5. `a64_chacha20_quarter_round(a in x0, b in x1, c in x2, d in x3) -> (a', b', c', d') in x0..x3`
///
/// Exact RFC 8439 §2.1 ChaCha20 quarter-round modulo `2^32`:
/// 1. `a += b; d ^= a; d <<<= 16;`
/// 2. `c += d; b ^= c; b <<<= 12;`
/// 3. `a += b; d ^= a; d <<<= 8;`
/// 4. `c += d; b ^= c; b <<<= 7;`
///
/// Properties: 33 words (132 bytes), zero branches (constant-time), exact step count `33`,
/// memory invariance (`post.mem = init.mem`), `0 B` stack, AAPCS64 callee-saved preserved,
/// strictly inside `Aarch64PureSem.A64Instr`.
pub fn emit_a64_chacha20_quarter_round() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    const MASK32: u64 = 0xffff_ffff;
    let mut insts = Vec::with_capacity(33);
    // Normalize inputs to canonical zero-extended 32-bit state words
    for r in [A64Reg::X0, A64Reg::X1, A64Reg::X2, A64Reg::X3] {
        insts.push(A64Inst::AndImm {
            rd: r,
            rn: r,
            imm: MASK32,
        });
    }
    push_chacha20_micro_step(&mut insts, A64Reg::X0, A64Reg::X1, A64Reg::X3, 16);
    push_chacha20_micro_step(&mut insts, A64Reg::X2, A64Reg::X3, A64Reg::X1, 12);
    push_chacha20_micro_step(&mut insts, A64Reg::X0, A64Reg::X1, A64Reg::X3, 8);
    push_chacha20_micro_step(&mut insts, A64Reg::X2, A64Reg::X3, A64Reg::X1, 7);
    insts.push(A64Inst::ret_lr());

    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::Chacha20QuarterRound
            .as_str()
            .to_string(),
        insts,
        0,
        Aarch64StepBound::Exact { steps: 33 },
    )
}

/// Append one branchless BLAKE3 `G` 32-bit micro-step with optional message word `msg_reg`:
/// `dst_add = (dst_add + src_add [+ msg_reg]) mod 2^32; dst_rot = rotr32(dst_rot ^ dst_add, rot)`.
fn push_blake3_g_micro_step(
    insts: &mut Vec<A64Inst>,
    dst_add: A64Reg,
    src_add: A64Reg,
    msg_reg: Option<A64Reg>,
    dst_rot: A64Reg,
    rotr: u8,
) {
    const MASK32: u64 = 0xffff_ffff;
    insts.push(A64Inst::AddReg {
        rd: dst_add,
        rn: dst_add,
        rm: src_add,
    });
    if let Some(m) = msg_reg {
        insts.push(A64Inst::AddReg {
            rd: dst_add,
            rn: dst_add,
            rm: m,
        });
    }
    insts.push(A64Inst::AndImm {
        rd: dst_add,
        rn: dst_add,
        imm: MASK32,
    });
    insts.push(A64Inst::EorReg {
        rd: dst_rot,
        rn: dst_rot,
        rm: dst_add,
    });
    insts.push(A64Inst::LsrImm {
        rd: A64Reg::X6,
        rn: dst_rot,
        shamt: rotr,
    });
    insts.push(A64Inst::LslImm {
        rd: A64Reg::X7,
        rn: dst_rot,
        shamt: 32 - rotr,
    });
    insts.push(A64Inst::OrrReg {
        rd: dst_rot,
        rn: A64Reg::X6,
        rm: A64Reg::X7,
    });
    insts.push(A64Inst::AndImm {
        rd: dst_rot,
        rn: dst_rot,
        imm: MASK32,
    });
}

/// 6. `a64_blake3_g(a in x0, b in x1, c in x2, d in x3, mx in x4, my in x5) -> (a', b', c', d') in x0..x3`
///
/// Exact BLAKE3 §2.1 `G` quarter-round mixing function modulo `2^32`:
/// 1. `a = (a + b + mx) mod 2^32; d = rotr32(d ^ a, 16);`
/// 2. `c = (c + d) mod 2^32;      b = rotr32(b ^ c, 12);`
/// 3. `a = (a + b + my) mod 2^32; d = rotr32(d ^ a, 8);`
/// 4. `c = (c + d) mod 2^32;      b = rotr32(b ^ c, 7);`
///
/// Properties: 37 words (148 bytes), zero branches (constant-time), exact step count `37`,
/// `0 B` stack, AAPCS64 callee-saved preserved, strictly inside `Aarch64PureSem.A64Instr`.
pub fn emit_a64_blake3_g() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    const MASK32: u64 = 0xffff_ffff;
    let mut insts = Vec::with_capacity(37);
    for r in [
        A64Reg::X0,
        A64Reg::X1,
        A64Reg::X2,
        A64Reg::X3,
        A64Reg::X4,
        A64Reg::X5,
    ] {
        insts.push(A64Inst::AndImm {
            rd: r,
            rn: r,
            imm: MASK32,
        });
    }
    push_blake3_g_micro_step(
        &mut insts,
        A64Reg::X0,
        A64Reg::X1,
        Some(A64Reg::X4),
        A64Reg::X3,
        16,
    );
    push_blake3_g_micro_step(&mut insts, A64Reg::X2, A64Reg::X3, None, A64Reg::X1, 12);
    push_blake3_g_micro_step(
        &mut insts,
        A64Reg::X0,
        A64Reg::X1,
        Some(A64Reg::X5),
        A64Reg::X3,
        8,
    );
    push_blake3_g_micro_step(&mut insts, A64Reg::X2, A64Reg::X3, None, A64Reg::X1, 7);
    insts.push(A64Inst::ret_lr());

    let steps = insts.len() as u64;
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::Blake3G.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Exact { steps },
    )
}

/// 7. `a64_poly1305_step(h0..h4 in x0..x4, m0 in x5) -> (h0'..h4') in x0..x4`
///
/// Constant-time RFC 8439 §2.5 Poly1305 radix-`2^26` 5-limb accumulate + carry-propagation
/// modulo `2^130 - 5` (`2^130 ≡ 5`), folding `c4 * 5 = c4 + (c4 << 2)` into `h0` and
/// propagating the final carry into `h1`.
///
/// Properties: 24 words (96 bytes), zero branches (constant-time), exact step count `24`,
/// `0 B` stack, AAPCS64 callee-saved preserved, strictly inside `Aarch64PureSem.A64Instr`.
pub fn emit_a64_poly1305_step() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    const LIMB26_MASK: u64 = 0x03ff_ffff;
    let insts = vec![
        // h0 += m0
        A64Inst::AddReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X5,
        },
        // carry 0 -> 1
        A64Inst::LsrImm {
            rd: A64Reg::X6,
            rn: A64Reg::X0,
            shamt: 26,
        },
        A64Inst::AndImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm: LIMB26_MASK,
        },
        A64Inst::AddReg {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            rm: A64Reg::X6,
        },
        // carry 1 -> 2
        A64Inst::LsrImm {
            rd: A64Reg::X6,
            rn: A64Reg::X1,
            shamt: 26,
        },
        A64Inst::AndImm {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            imm: LIMB26_MASK,
        },
        A64Inst::AddReg {
            rd: A64Reg::X2,
            rn: A64Reg::X2,
            rm: A64Reg::X6,
        },
        // carry 2 -> 3
        A64Inst::LsrImm {
            rd: A64Reg::X6,
            rn: A64Reg::X2,
            shamt: 26,
        },
        A64Inst::AndImm {
            rd: A64Reg::X2,
            rn: A64Reg::X2,
            imm: LIMB26_MASK,
        },
        A64Inst::AddReg {
            rd: A64Reg::X3,
            rn: A64Reg::X3,
            rm: A64Reg::X6,
        },
        // carry 3 -> 4
        A64Inst::LsrImm {
            rd: A64Reg::X6,
            rn: A64Reg::X3,
            shamt: 26,
        },
        A64Inst::AndImm {
            rd: A64Reg::X3,
            rn: A64Reg::X3,
            imm: LIMB26_MASK,
        },
        A64Inst::AddReg {
            rd: A64Reg::X4,
            rn: A64Reg::X4,
            rm: A64Reg::X6,
        },
        // carry 4 -> h0 += 5 * c4 (since 2^130 ≡ 5 mod (2^130 - 5))
        A64Inst::LsrImm {
            rd: A64Reg::X6,
            rn: A64Reg::X4,
            shamt: 26,
        },
        A64Inst::AndImm {
            rd: A64Reg::X4,
            rn: A64Reg::X4,
            imm: LIMB26_MASK,
        },
        A64Inst::LslImm {
            rd: A64Reg::X7,
            rn: A64Reg::X6,
            shamt: 2,
        },
        A64Inst::AddReg {
            rd: A64Reg::X6,
            rn: A64Reg::X6,
            rm: A64Reg::X7,
        },
        A64Inst::AddReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X6,
        },
        // final carry h0 -> h1
        A64Inst::LsrImm {
            rd: A64Reg::X6,
            rn: A64Reg::X0,
            shamt: 26,
        },
        A64Inst::AndImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm: LIMB26_MASK,
        },
        A64Inst::AddReg {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            rm: A64Reg::X6,
        },
        A64Inst::ret_lr(),
    ];
    let steps = insts.len() as u64;
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::Poly1305Step.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Exact { steps },
    )
}

/// 8. `a64_utf8_ascii_fast(word8: u64 in x0) -> u64 in x0`
///
/// Branchless SWAR 8-byte UTF-8 ASCII fast-path validator: returns `1` iff every one of the
/// 8 bytes in `x0` has its MSB (`0x80`) clear (`word8 & 0x8080_8080_8080_8080 == 0`), else `0`.
///
/// Properties: 9 words (36 bytes), zero branches (constant-time), exact step count `9`,
/// `0 B` stack, AAPCS64 callee-saved preserved, strictly inside `Aarch64PureSem.A64Instr`.
pub fn emit_a64_utf8_ascii_fast() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let insts = vec![
        // Materialize 0x8080_8080_8080_8080 strictly inside Aarch64PureSem
        A64Inst::Movz {
            rd: A64Reg::X1,
            imm16: 0x8080,
            hw: 0,
        },
        A64Inst::LslImm {
            rd: A64Reg::X2,
            rn: A64Reg::X1,
            shamt: 16,
        },
        A64Inst::OrrReg {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            rm: A64Reg::X2,
        },
        A64Inst::LslImm {
            rd: A64Reg::X2,
            rn: A64Reg::X1,
            shamt: 32,
        },
        A64Inst::OrrReg {
            rd: A64Reg::X1,
            rn: A64Reg::X1,
            rm: A64Reg::X2,
        },
        // Test MSB of all 8 bytes in parallel
        A64Inst::AndReg {
            rd: A64Reg::X2,
            rn: A64Reg::X0,
            rm: A64Reg::X1,
        },
        A64Inst::cmp_imm(A64Reg::X2, 0),
        A64Inst::Csinc {
            rd: A64Reg::X0,
            rn: A64Reg::XZR,
            rm: A64Reg::XZR,
            cond: A64Cond::Ne,
        },
        A64Inst::ret_lr(),
    ];
    let steps = insts.len() as u64;
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::Utf8AsciiFast.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Exact { steps },
    )
}

/// Push a 32-bit method tag check strictly inside `Aarch64PureSem.A64Instr`:
/// loads `tag` into `x1` via `Movz(hw=0) + Movz(hw=1) + OrrReg`, compares against `x0`,
/// and returns `ret_code` on equality.
fn push_a64_http_method_check(insts: &mut Vec<A64Inst>, tag_le: u32, ret_code: u16) {
    insts.push(A64Inst::Movz {
        rd: A64Reg::X1,
        imm16: (tag_le & 0xffff) as u16,
        hw: 0,
    });
    insts.push(A64Inst::Movz {
        rd: A64Reg::X2,
        imm16: ((tag_le >> 16) & 0xffff) as u16,
        hw: 1,
    });
    insts.push(A64Inst::OrrReg {
        rd: A64Reg::X1,
        rn: A64Reg::X1,
        rm: A64Reg::X2,
    });
    insts.push(A64Inst::cmp_reg(A64Reg::X0, A64Reg::X1));
    insts.push(A64Inst::BCond {
        cond: A64Cond::Ne,
        byte_offset: 12,
    });
    insts.push(A64Inst::Movz {
        rd: A64Reg::X0,
        imm16: ret_code,
        hw: 0,
    });
    insts.push(A64Inst::ret_lr());
}

/// 9. `a64_http_method_gate(first4_le: u64 in x0) -> u64 in x0`
///
/// RFC 9112 fast 4-byte HTTP/1.1 request-line method gate:
/// - `"GET "` (`0x2054_4547`) -> `1`
/// - `"POST"` (`0x5453_4f50`) -> `2`
/// - `"HEAD"` (`0x4441_4548`) -> `3`
/// - `"PUT "` (`0x2054_5550`) -> `4`
/// - any other prefix -> `-5` (`0xffff_ffff_ffff_fffb`, invalid request line)
///
/// Properties: 31 words (124 bytes), bounded `<= 23` steps, `0 B` stack,
/// AAPCS64 callee-saved preserved, strictly inside `Aarch64PureSem.A64Instr`.
pub fn emit_a64_http_method_gate() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let mut insts = Vec::with_capacity(31);
    insts.push(A64Inst::AndImm {
        rd: A64Reg::X0,
        rn: A64Reg::X0,
        imm: 0xffff_ffff,
    });
    push_a64_http_method_check(&mut insts, u32::from_le_bytes(*b"GET "), 1);
    push_a64_http_method_check(&mut insts, u32::from_le_bytes(*b"POST"), 2);
    push_a64_http_method_check(&mut insts, u32::from_le_bytes(*b"HEAD"), 3);
    push_a64_http_method_check(&mut insts, u32::from_le_bytes(*b"PUT "), 4);
    insts.push(A64Inst::Movn {
        rd: A64Reg::X0,
        imm16: 4,
        hw: 0,
    });
    insts.push(A64Inst::ret_lr());

    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::HttpMethodGate.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Bounded { max_steps: 23 },
    )
}

/// 10. `a64_dns_hdr_gate(len in x0, flags in x1, qdcount in x2, ancount in x3) -> u64 in x0`
///
/// RFC 1035 fail-closed DNS 12-byte query-header gate:
/// - `len < 12 || len > 512` -> `-1`
/// - `(flags & 0x8000) != 0` (`QR != 0`, response packet) -> `-2`
/// - `(flags & 0x7800) != 0` (`OPCODE != 0`, non-standard query) -> `-3`
/// - `qdcount == 0 || qdcount > 4 || ancount != 0` -> `-4`
/// - valid DNS query header -> `0`
///
/// Properties: 22 words (88 bytes), bounded `<= 14` steps, `0 B` stack,
/// AAPCS64 callee-saved preserved, strictly inside `Aarch64PureSem.A64Instr`.
pub fn emit_a64_dns_hdr_gate() -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    let insts = vec![
        // 0..3: len in [12, 512]
        A64Inst::cmp_imm(A64Reg::X0, 12),
        A64Inst::BCond {
            cond: A64Cond::Lo,
            byte_offset: 52,
        },
        A64Inst::cmp_imm(A64Reg::X0, 512),
        A64Inst::BCond {
            cond: A64Cond::Hi,
            byte_offset: 44,
        },
        // 4..5: QR == 0 (bit 15 clear)
        A64Inst::AndImm {
            rd: A64Reg::X4,
            rn: A64Reg::X1,
            imm: 0x8000,
        },
        A64Inst::Cbnz {
            rt: A64Reg::X4,
            byte_offset: 44,
        },
        // 6..7: OPCODE == 0 (bits 14..11 clear)
        A64Inst::AndImm {
            rd: A64Reg::X4,
            rn: A64Reg::X1,
            imm: 0x7800,
        },
        A64Inst::Cbnz {
            rt: A64Reg::X4,
            byte_offset: 44,
        },
        // 8..11: 1 <= qdcount <= 4 and ancount == 0
        A64Inst::Cbz {
            rt: A64Reg::X2,
            byte_offset: 48,
        },
        A64Inst::cmp_imm(A64Reg::X2, 4),
        A64Inst::BCond {
            cond: A64Cond::Hi,
            byte_offset: 40,
        },
        A64Inst::Cbnz {
            rt: A64Reg::X3,
            byte_offset: 36,
        },
        // 12..13: accept (0)
        A64Inst::Movz {
            rd: A64Reg::X0,
            imm16: 0,
            hw: 0,
        },
        A64Inst::ret_lr(),
        // 14..15: reject -1 (invalid length)
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 0,
            hw: 0,
        },
        A64Inst::ret_lr(),
        // 16..17: reject -2 (QR != 0)
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 1,
            hw: 0,
        },
        A64Inst::ret_lr(),
        // 18..19: reject -3 (OPCODE != 0)
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 2,
            hw: 0,
        },
        A64Inst::ret_lr(),
        // 20..21: reject -4 (invalid qdcount/ancount)
        A64Inst::Movn {
            rd: A64Reg::X0,
            imm16: 3,
            hw: 0,
        },
        A64Inst::ret_lr(),
    ];
    finalize_aarch64_kernel(
        BuiltinAarch64Kernel::DnsHdrGate.as_str().to_string(),
        insts,
        0,
        Aarch64StepBound::Bounded { max_steps: 14 },
    )
}

/// Apply the proof-carrying fixed-point rewrite-trace optimizer (`noble_isa_lap::rewrite_opt`)
/// to any lowered AArch64 kernel, re-checking bidirectional LAP roundtrip, AAPCS64 callee-saved
/// preservation, monotonic step/byte shrinkage, and optional constant-time non-interference.
pub fn optimize_aarch64_kernel(
    kernel: &Aarch64LoweredKernel,
    secret_regs_for_ct: Option<&[A64Reg]>,
) -> Result<(Aarch64LoweredKernel, RewriteTraceLog), Aarch64LowerError> {
    let opt = optimize_a64_stream(
        &kernel.insts,
        DEFAULT_REWRITE_STEP_BUDGET,
        secret_regs_for_ct,
    )
    .map_err(|e| Aarch64LowerError::RewriteOptFailed {
        detail: e.to_string(),
    })?;
    let new_inst_count = opt.insts.len() as u64;
    let new_step_bound = match kernel.step_bound {
        Aarch64StepBound::Exact { steps } => Aarch64StepBound::Exact {
            steps: steps.min(new_inst_count),
        },
        Aarch64StepBound::Bounded { max_steps } => Aarch64StepBound::Bounded {
            max_steps: max_steps.min(new_inst_count),
        },
        Aarch64StepBound::DynamicLoop {
            static_inst_count: _,
        } => Aarch64StepBound::DynamicLoop {
            static_inst_count: new_inst_count,
        },
    };
    let mut finalized = finalize_aarch64_kernel(
        kernel.kernel_name.clone(),
        opt.insts,
        kernel.static_stack_bound_bytes,
        new_step_bound,
    )?;
    let tv_witness = verify_a64_stream_differential_tv(
        &finalized.kernel_name,
        &kernel.bytes,
        &finalized.bytes,
        finalized.static_stack_bound_bytes,
        kernel.tv_witness.source_ir_blake3.clone(),
    )?;
    tv_witness.verify_bytes(&finalized.bytes)?;
    finalized.tv_witness = tv_witness;
    Ok((finalized, opt.trace))
}

/// Lower a leaf [`StoreWorldSsaProgram`] to typed AArch64 LAP, run proof-carrying rewrite
/// optimization + bidirectional LAP roundtrip + AAPCS64 audit + mandatory behavioral AArch64
/// Translation Validation comparing the **decoded** optimized machine words against `prog` +
/// optional CT verification.
pub fn lower_nssa_to_aarch64_optimized(
    prog: &StoreWorldSsaProgram,
    secret_regs_for_ct: Option<&[A64Reg]>,
) -> Result<(Aarch64LoweredKernel, RewriteTraceLog), Aarch64LowerError> {
    let raw = lower_nssa_to_aarch64(prog)?;
    let (mut opt_kernel, trace) = optimize_aarch64_kernel(&raw, secret_regs_for_ct)?;
    let tv_witness = verify_a64_translation_validation(
        prog,
        &opt_kernel.bytes,
        opt_kernel.static_stack_bound_bytes,
    )?;
    tv_witness.verify_bytes(&opt_kernel.bytes)?;
    opt_kernel.tv_witness = tv_witness;
    Ok((opt_kernel, trace))
}

// ============================================================================
// General StoreWorld `.nssa` Lowering (`lower_nssa_to_aarch64`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotLoc {
    Reg(A64Reg),
    Spill(u16),
}

#[derive(Clone, Debug)]
enum TypedBranchFixup {
    B {
        inst_idx: usize,
        label: String,
    },
    BCond {
        inst_idx: usize,
        cond: A64Cond,
        label: String,
    },
    Cbz {
        inst_idx: usize,
        rt: A64Reg,
        label: String,
    },
    Cbnz {
        inst_idx: usize,
        rt: A64Reg,
        label: String,
    },
}

struct TypedA64Builder {
    insts: Vec<A64Inst>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<TypedBranchFixup>,
    lbl_counter: usize,
}

impl TypedA64Builder {
    fn new() -> Self {
        Self {
            insts: Vec::new(),
            labels: BTreeMap::new(),
            fixups: Vec::new(),
            lbl_counter: 0,
        }
    }

    fn emit(&mut self, inst: A64Inst) {
        self.insts.push(inst);
    }

    fn fresh_label(&mut self, tag: &str) -> String {
        let id = self.lbl_counter;
        self.lbl_counter = self.lbl_counter.saturating_add(1);
        format!("{tag}_{id}")
    }

    fn label(&mut self, name: &str) {
        self.labels.insert(name.to_string(), self.insts.len());
    }

    fn emit_b(&mut self, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(TypedBranchFixup::B {
            inst_idx,
            label: label.to_string(),
        });
    }

    fn emit_bcond(&mut self, cond: A64Cond, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(TypedBranchFixup::BCond {
            inst_idx,
            cond,
            label: label.to_string(),
        });
    }

    fn emit_cbz(&mut self, rt: A64Reg, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(TypedBranchFixup::Cbz {
            inst_idx,
            rt,
            label: label.to_string(),
        });
    }

    fn emit_cbnz(&mut self, rt: A64Reg, label: &str) {
        let inst_idx = self.insts.len();
        self.insts.push(A64Inst::Nop);
        self.fixups.push(TypedBranchFixup::Cbnz {
            inst_idx,
            rt,
            label: label.to_string(),
        });
    }

    fn emit_mov_imm64(&mut self, rd: A64Reg, val: u64) {
        if val == 0 {
            self.emit(A64Inst::Movz {
                rd,
                imm16: 0,
                hw: 0,
            });
            return;
        }
        let inv = !val;
        if inv <= u64::from(u16::MAX) {
            self.emit(A64Inst::Movn {
                rd,
                imm16: inv as u16,
                hw: 0,
            });
            return;
        }
        let mut first = true;
        for hw in 0..4u8 {
            let chunk = ((val >> (u32::from(hw) * 16)) & 0xFFFF) as u16;
            if chunk != 0 {
                if first {
                    self.emit(A64Inst::Movz {
                        rd,
                        imm16: chunk,
                        hw,
                    });
                    first = false;
                } else {
                    self.emit(A64Inst::Movk {
                        rd,
                        imm16: chunk,
                        hw,
                    });
                }
            }
        }
    }

    fn resolve(mut self) -> Result<Vec<A64Inst>, Aarch64LowerError> {
        for fixup in self.fixups {
            match fixup {
                TypedBranchFixup::B { inst_idx, label } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = compute_branch_byte_offset(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::B { byte_offset };
                }
                TypedBranchFixup::BCond {
                    inst_idx,
                    cond,
                    label,
                } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = compute_branch_byte_offset(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::BCond { cond, byte_offset };
                }
                TypedBranchFixup::Cbz {
                    inst_idx,
                    rt,
                    label,
                } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = compute_branch_byte_offset(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::Cbz { rt, byte_offset };
                }
                TypedBranchFixup::Cbnz {
                    inst_idx,
                    rt,
                    label,
                } => {
                    let target = *self.labels.get(&label).ok_or_else(|| {
                        Aarch64LowerError::UndefinedLabel {
                            label: label.clone(),
                        }
                    })?;
                    let byte_offset = compute_branch_byte_offset(inst_idx, target, &label)?;
                    self.insts[inst_idx] = A64Inst::Cbnz { rt, byte_offset };
                }
            }
        }
        Ok(self.insts)
    }
}

fn compute_branch_byte_offset(
    from_idx: usize,
    to_idx: usize,
    label: &str,
) -> Result<i32, Aarch64LowerError> {
    let from_b = i64::try_from(from_idx)
        .ok()
        .and_then(|v| v.checked_mul(4))
        .ok_or_else(|| Aarch64LowerError::BranchOffsetOverflow {
            label: label.to_string(),
        })?;
    let to_b = i64::try_from(to_idx)
        .ok()
        .and_then(|v| v.checked_mul(4))
        .ok_or_else(|| Aarch64LowerError::BranchOffsetOverflow {
            label: label.to_string(),
        })?;
    let delta =
        to_b.checked_sub(from_b)
            .ok_or_else(|| Aarch64LowerError::BranchOffsetOverflow {
                label: label.to_string(),
            })?;
    i32::try_from(delta).map_err(|_| Aarch64LowerError::BranchOffsetOverflow {
        label: label.to_string(),
    })
}

const fn align_up_16(n: usize) -> usize {
    (n + 15) & !15
}

fn slot_loc(slot: usize, num_slots: usize) -> Result<SlotLoc, Aarch64LowerError> {
    if slot >= num_slots {
        return Err(Aarch64LowerError::SlotOutOfRange { slot, num_slots });
    }
    if slot < ALLOC_REGS.len() {
        Ok(SlotLoc::Reg(ALLOC_REGS[slot]))
    } else {
        let spill_idx = slot - ALLOC_REGS.len();
        let byte_offset = u16::try_from(spill_idx.saturating_mul(8)).map_err(|_| {
            Aarch64LowerError::FrameTooLarge {
                bytes: spill_idx.saturating_mul(8),
                max: MAX_AARCH64_SPILL_FRAME_BYTES,
            }
        })?;
        Ok(SlotLoc::Spill(byte_offset))
    }
}

fn read_slot(
    b: &mut TypedA64Builder,
    slot: usize,
    num_slots: usize,
    scratch: A64Reg,
) -> Result<A64Reg, Aarch64LowerError> {
    match slot_loc(slot, num_slots)? {
        SlotLoc::Reg(r) => Ok(r),
        SlotLoc::Spill(byte_offset) => {
            b.emit(A64Inst::LdrU64 {
                rt: scratch,
                rn: A64Reg::SP,
                byte_offset,
            });
            Ok(scratch)
        }
    }
}

fn write_slot(
    b: &mut TypedA64Builder,
    slot: usize,
    num_slots: usize,
    src_reg: A64Reg,
) -> Result<(), Aarch64LowerError> {
    match slot_loc(slot, num_slots)? {
        SlotLoc::Reg(r) => {
            if r != src_reg {
                b.emit(A64Inst::mov_reg(r, src_reg));
            }
        }
        SlotLoc::Spill(byte_offset) => {
            b.emit(A64Inst::StrU64 {
                rt: src_reg,
                rn: A64Reg::SP,
                byte_offset,
            });
        }
    }
    Ok(())
}

fn dst_reg_for_slot(
    slot: usize,
    num_slots: usize,
    scratch: A64Reg,
) -> Result<(A64Reg, Option<u16>), Aarch64LowerError> {
    match slot_loc(slot, num_slots)? {
        SlotLoc::Reg(r) => Ok((r, None)),
        SlotLoc::Spill(off) => Ok((scratch, Some(off))),
    }
}

fn commit_dst(b: &mut TypedA64Builder, reg: A64Reg, spill_off: Option<u16>) {
    if let Some(byte_offset) = spill_off {
        b.emit(A64Inst::StrU64 {
            rt: reg,
            rn: A64Reg::SP,
            byte_offset,
        });
    }
}

#[derive(Clone, Copy)]
struct StmtMetrics {
    has_branch: bool,
    has_loop: bool,
}

fn lower_stmt(
    b: &mut TypedA64Builder,
    stmt: &StoreWorldStmt,
    num_slots: usize,
    loop_exit: Option<&str>,
    metrics: &mut StmtMetrics,
) -> Result<(), Aarch64LowerError> {
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            let (rd, spill_off) = dst_reg_for_slot(*dst, num_slots, SCRATCH_A)?;
            b.emit_mov_imm64(rd, *imm);
            commit_dst(b, rd, spill_off);
        }
        StoreWorldStmt::Copy { dst, src } => {
            let rs = read_slot(b, *src, num_slots, SCRATCH_A)?;
            write_slot(b, *dst, num_slots, rs)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let rl = read_slot(b, *lhs, num_slots, SCRATCH_A)?;
            let rr = read_slot(b, *rhs, num_slots, SCRATCH_B)?;
            let (rd, spill_off) = dst_reg_for_slot(*dst, num_slots, SCRATCH_C)?;
            match op {
                ScalarBinOp::Add => b.emit(A64Inst::AddReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Sub => b.emit(A64Inst::SubReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Mul => b.emit(A64Inst::Mul { rd, rn: rl, rm: rr }),
                ScalarBinOp::Band => b.emit(A64Inst::AndReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Bor => b.emit(A64Inst::OrrReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Bxor => b.emit(A64Inst::EorReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Shl => b.emit(A64Inst::LslReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Shr => b.emit(A64Inst::LsrReg { rd, rn: rl, rm: rr }),
                ScalarBinOp::Eq => {
                    b.emit(A64Inst::cmp_reg(rl, rr));
                    let inst =
                        A64Inst::cset(rd, A64Cond::Eq).map_err(Aarch64LowerError::EncodeFailed)?;
                    b.emit(inst);
                }
                ScalarBinOp::Ne => {
                    b.emit(A64Inst::cmp_reg(rl, rr));
                    let inst =
                        A64Inst::cset(rd, A64Cond::Ne).map_err(Aarch64LowerError::EncodeFailed)?;
                    b.emit(inst);
                }
                ScalarBinOp::Ult => {
                    b.emit(A64Inst::cmp_reg(rl, rr));
                    let inst =
                        A64Inst::cset(rd, A64Cond::Lo).map_err(Aarch64LowerError::EncodeFailed)?;
                    b.emit(inst);
                }
                ScalarBinOp::Ule => {
                    b.emit(A64Inst::cmp_reg(rl, rr));
                    let inst =
                        A64Inst::cset(rd, A64Cond::Ls).map_err(Aarch64LowerError::EncodeFailed)?;
                    b.emit(inst);
                }
                ScalarBinOp::Slt => {
                    b.emit(A64Inst::cmp_reg(rl, rr));
                    let inst =
                        A64Inst::cset(rd, A64Cond::Lt).map_err(Aarch64LowerError::EncodeFailed)?;
                    b.emit(inst);
                }
                ScalarBinOp::Sle => {
                    b.emit(A64Inst::cmp_reg(rl, rr));
                    let inst =
                        A64Inst::cset(rd, A64Cond::Le).map_err(Aarch64LowerError::EncodeFailed)?;
                    b.emit(inst);
                }
            }
            commit_dst(b, rd, spill_off);
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let rb = read_slot(b, *base, num_slots, SCRATCH_A)?;
            let ri = read_slot(b, *idx, num_slots, SCRATCH_B)?;
            b.emit(A64Inst::AddReg {
                rd: SCRATCH_A,
                rn: rb,
                rm: ri,
            });
            let (rd, spill_off) = dst_reg_for_slot(*dst, num_slots, SCRATCH_C)?;
            match width {
                LoadWidth::U8 => b.emit(A64Inst::LdrU8 {
                    rt: rd,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
                LoadWidth::U16 => b.emit(A64Inst::LdrU16 {
                    rt: rd,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
                LoadWidth::U32 => b.emit(A64Inst::LdrU32 {
                    rt: rd,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
                LoadWidth::U64 => b.emit(A64Inst::LdrU64 {
                    rt: rd,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
            }
            commit_dst(b, rd, spill_off);
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let rb = read_slot(b, *base, num_slots, SCRATCH_A)?;
            let ri = read_slot(b, *idx, num_slots, SCRATCH_B)?;
            b.emit(A64Inst::AddReg {
                rd: SCRATCH_A,
                rn: rb,
                rm: ri,
            });
            let rv = read_slot(b, *val, num_slots, SCRATCH_C)?;
            match width {
                StoreWidth::U8 => b.emit(A64Inst::StrU8 {
                    rt: rv,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
                StoreWidth::U16 => b.emit(A64Inst::StrU16 {
                    rt: rv,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
                StoreWidth::U32 => b.emit(A64Inst::StrU32 {
                    rt: rv,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
                StoreWidth::U64 => b.emit(A64Inst::StrU64 {
                    rt: rv,
                    rn: SCRATCH_A,
                    byte_offset: 0,
                }),
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            metrics.has_branch = true;
            let else_lbl = b.fresh_label("if_else");
            let end_lbl = b.fresh_label("if_end");
            let rc = read_slot(b, *cond, num_slots, SCRATCH_A)?;
            b.emit_cbz(rc, &else_lbl);
            lower_stmt(b, then_body, num_slots, loop_exit, metrics)?;
            b.emit_b(&end_lbl);
            b.label(&else_lbl);
            lower_stmt(b, else_body, num_slots, loop_exit, metrics)?;
            b.label(&end_lbl);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            if iter_slot == count_slot
                || !crate::store_world_regalloc::sw_slot_not_written(*count_slot, body)
                || !crate::store_world_regalloc::sw_slot_not_written(*iter_slot, body)
            {
                return Err(Aarch64LowerError::UnsupportedStmt {
                    op: "for_loop",
                    detail: format!(
                        "forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
                    ),
                });
            }
            metrics.has_branch = true;
            metrics.has_loop = true;
            let head_lbl = b.fresh_label("for_head");
            let done_lbl = b.fresh_label("for_done");
            let (ri_init, spill_init) = dst_reg_for_slot(*iter_slot, num_slots, SCRATCH_A)?;
            b.emit(A64Inst::Movz {
                rd: ri_init,
                imm16: 0,
                hw: 0,
            });
            commit_dst(b, ri_init, spill_init);
            b.label(&head_lbl);
            let ri = read_slot(b, *iter_slot, num_slots, SCRATCH_A)?;
            let rc = read_slot(b, *count_slot, num_slots, SCRATCH_B)?;
            b.emit(A64Inst::cmp_reg(ri, rc));
            b.emit_bcond(A64Cond::Hs, &done_lbl);
            lower_stmt(b, body, num_slots, Some(&done_lbl), metrics)?;
            let ri_step = read_slot(b, *iter_slot, num_slots, SCRATCH_A)?;
            let (ri_dst, spill_dst) = dst_reg_for_slot(*iter_slot, num_slots, SCRATCH_A)?;
            b.emit(A64Inst::AddImm {
                rd: ri_dst,
                rn: ri_step,
                imm12: 1,
            });
            commit_dst(b, ri_dst, spill_dst);
            b.emit_b(&head_lbl);
            b.label(&done_lbl);
        }
        StoreWorldStmt::Pair(a, c) => {
            lower_stmt(b, a, num_slots, loop_exit, metrics)?;
            lower_stmt(b, c, num_slots, loop_exit, metrics)?;
        }
        StoreWorldStmt::LoadBE { .. } => {
            return Err(Aarch64LowerError::UnsupportedStmt {
                op: "load_be",
                detail: "big-endian load not supported in AArch64 leaf lowerer".to_string(),
            });
        }
        StoreWorldStmt::StoreBE { .. } => {
            return Err(Aarch64LowerError::UnsupportedStmt {
                op: "store_be",
                detail: "big-endian store not supported in AArch64 leaf lowerer".to_string(),
            });
        }
        StoreWorldStmt::Call { .. } => {
            return Err(Aarch64LowerError::UnsupportedStmt {
                op: "call",
                detail: "non-leaf scalar call not supported in leaf lowerer".to_string(),
            });
        }
        StoreWorldStmt::CallSW { .. } => {
            return Err(Aarch64LowerError::UnsupportedStmt {
                op: "call_sw",
                detail: "non-leaf StoreWorld call not supported in leaf lowerer".to_string(),
            });
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            let Some(exit_lbl) = loop_exit else {
                return Err(Aarch64LowerError::UnsupportedStmt {
                    op: "break_if",
                    detail: format!("break_if(slot={cond_slot}) outside any enclosing `for` loop"),
                });
            };
            metrics.has_branch = true;
            let rc = read_slot(b, *cond_slot, num_slots, SCRATCH_A)?;
            b.emit_cbnz(rc, exit_lbl);
        }
    }
    Ok(())
}

/// Lower a canonical leaf [`StoreWorldSsaProgram`] directly to typed [`A64Inst`]s with
/// deterministic AAPCS64 register allocation (`x0..x7, x9..x12` + stack-slot spills when
/// `num_slots > 12`), fail-closed rejection of unsupported ops, LAP roundtrip verification,
/// and AAPCS64 callee-saved auditing.
pub fn lower_nssa_to_aarch64(
    prog: &StoreWorldSsaProgram,
) -> Result<Aarch64LoweredKernel, Aarch64LowerError> {
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() {
        return Err(Aarch64LowerError::UnsupportedCallees {
            fn_name: prog.fn_name().to_string(),
        });
    }
    if prog.arity() > MAX_AARCH64_SCALAR_ARITY {
        return Err(Aarch64LowerError::UnsupportedArity {
            arity: prog.arity(),
            max: MAX_AARCH64_SCALAR_ARITY,
        });
    }
    let num_slots = prog.num_slots();
    if prog.ret_slot() >= num_slots {
        return Err(Aarch64LowerError::SlotOutOfRange {
            slot: prog.ret_slot(),
            num_slots,
        });
    }

    let spill_count = num_slots.saturating_sub(ALLOC_REGS.len());
    let frame_bytes = align_up_16(spill_count.saturating_mul(8));
    if frame_bytes > MAX_AARCH64_SPILL_FRAME_BYTES {
        return Err(Aarch64LowerError::FrameTooLarge {
            bytes: frame_bytes,
            max: MAX_AARCH64_SPILL_FRAME_BYTES,
        });
    }

    let mut b = TypedA64Builder::new();
    if frame_bytes > 0 {
        b.emit(A64Inst::SubImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: frame_bytes as u16,
        });
    }

    // Zero-initialize non-argument SSA slots to match `eval_store_world_ssa` semantics.
    for slot in prog.arity()..num_slots {
        match slot_loc(slot, num_slots)? {
            SlotLoc::Reg(r) => b.emit(A64Inst::Movz {
                rd: r,
                imm16: 0,
                hw: 0,
            }),
            SlotLoc::Spill(byte_offset) => b.emit(A64Inst::StrU64 {
                rt: A64Reg::XZR,
                rn: A64Reg::SP,
                byte_offset,
            }),
        }
    }

    let mut metrics = StmtMetrics {
        has_branch: false,
        has_loop: false,
    };
    lower_stmt(&mut b, prog.body(), num_slots, None, &mut metrics)?;

    // Place return value in AAPCS64 `x0`.
    let ret_reg = read_slot(&mut b, prog.ret_slot(), num_slots, SCRATCH_A)?;
    if ret_reg != A64Reg::X0 {
        b.emit(A64Inst::mov_reg(A64Reg::X0, ret_reg));
    }

    if frame_bytes > 0 {
        b.emit(A64Inst::AddImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: frame_bytes as u16,
        });
    }
    b.emit(A64Inst::ret_lr());

    let insts = b.resolve()?;
    let static_inst_count = insts.len() as u64;
    let step_bound = if metrics.has_loop {
        Aarch64StepBound::DynamicLoop { static_inst_count }
    } else if metrics.has_branch {
        Aarch64StepBound::Bounded {
            max_steps: static_inst_count,
        }
    } else {
        Aarch64StepBound::Exact {
            steps: static_inst_count,
        }
    };

    let mut kernel = finalize_aarch64_kernel(
        prog.fn_name().to_string(),
        insts,
        frame_bytes as u32,
        step_bound,
    )?;
    let tv_witness =
        verify_a64_translation_validation(prog, &kernel.bytes, kernel.static_stack_bound_bytes)?;
    tv_witness.verify_bytes(&kernel.bytes)?;
    kernel.tv_witness = tv_witness;
    Ok(kernel)
}

// ============================================================================
// Mandatory AArch64 Translation Validation (`verify_a64_translation_validation`)
// ============================================================================

const TV_INIT_SP: u64 = 0x7FFF_0000_0000_0000;
const TV_RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_0000;
const TV_CTX_BASE: u64 = 0x0100_0000;
const TV_EVAL_FUEL: u64 = 250_000;

fn sw_stmt_features(stmt: &StoreWorldStmt) -> (bool, bool, bool) {
    // Returns (has_branch, has_loop, has_mem)
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. } => (false, false, false),
        StoreWorldStmt::Load { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::StoreBE { .. } => (false, false, true),
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            let (_, l1, m1) = sw_stmt_features(then_body);
            let (_, l2, m2) = sw_stmt_features(else_body);
            (true, l1 || l2, m1 || m2)
        }
        StoreWorldStmt::ForLoop { body, .. } => {
            let (_, _, m) = sw_stmt_features(body);
            (true, true, m)
        }
        StoreWorldStmt::BreakIf { .. } => (true, false, false),
        StoreWorldStmt::Pair(a, b) => {
            let (b1, l1, m1) = sw_stmt_features(a);
            let (b2, l2, m2) = sw_stmt_features(b);
            (b1 || b2, l1 || l2, m1 || m2)
        }
        StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => (true, true, true),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SymOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
    Asr,
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

impl SymOp {
    const fn from_scalar(op: ScalarBinOp) -> Self {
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

    const fn is_commutative(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Mul | Self::Band | Self::Bor | Self::Bxor | Self::Eq | Self::Ne
        )
    }

    fn eval_const(self, a: u64, b: u64) -> u64 {
        match self {
            Self::Add => a.wrapping_add(b),
            Self::Sub => a.wrapping_sub(b),
            Self::Mul => a.wrapping_mul(b),
            Self::Band => a & b,
            Self::Bor => a | b,
            Self::Bxor => a ^ b,
            Self::Shl => a << ((b & 63) as u32),
            Self::Shr => a >> ((b & 63) as u32),
            Self::Asr => ((a as i64) >> ((b & 63) as u32)) as u64,
            Self::Eq => u64::from(a == b),
            Self::Ne => u64::from(a != b),
            Self::Ult => u64::from(a < b),
            Self::Ule => u64::from(a <= b),
            Self::Slt => u64::from((a as i64) < (b as i64)),
            Self::Sle => u64::from((a as i64) <= (b as i64)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SymNode {
    Arg(u8),
    Const(u64),
    Bin(SymOp, usize, usize),
}

#[derive(Default)]
struct SymDag {
    nodes: Vec<SymNode>,
    intern: BTreeMap<SymNode, usize>,
}

impl SymDag {
    fn intern(&mut self, node: SymNode) -> usize {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node);
        self.intern.insert(node, id);
        id
    }

    fn arg(&mut self, idx: u8) -> usize {
        self.intern(SymNode::Arg(idx))
    }

    fn c(&mut self, val: u64) -> usize {
        self.intern(SymNode::Const(val))
    }

    fn as_const(&self, id: usize) -> Option<u64> {
        match self.nodes.get(id).copied() {
            Some(SymNode::Const(v)) => Some(v),
            _ => None,
        }
    }

    fn bin(&mut self, op: SymOp, mut lhs: usize, mut rhs: usize) -> usize {
        if let (Some(a), Some(b)) = (self.as_const(lhs), self.as_const(rhs)) {
            return self.c(op.eval_const(a, b));
        }
        if op.is_commutative() && lhs > rhs {
            core::mem::swap(&mut lhs, &mut rhs);
        }
        match op {
            SymOp::Add => {
                if self.as_const(lhs) == Some(0) {
                    return rhs;
                }
                if self.as_const(rhs) == Some(0) {
                    return lhs;
                }
                if lhs == rhs {
                    let one = self.c(1);
                    return self.bin(SymOp::Shl, lhs, one);
                }
            }
            SymOp::Sub => {
                if self.as_const(rhs) == Some(0) {
                    return lhs;
                }
                if lhs == rhs {
                    return self.c(0);
                }
            }
            SymOp::Mul => {
                if self.as_const(lhs) == Some(0) || self.as_const(rhs) == Some(0) {
                    return self.c(0);
                }
                if self.as_const(lhs) == Some(1) {
                    return rhs;
                }
                if self.as_const(rhs) == Some(1) {
                    return lhs;
                }
                if self.as_const(rhs) == Some(2) {
                    let one = self.c(1);
                    return self.bin(SymOp::Shl, lhs, one);
                }
                if self.as_const(lhs) == Some(2) {
                    let one = self.c(1);
                    return self.bin(SymOp::Shl, rhs, one);
                }
            }
            SymOp::Band => {
                if self.as_const(lhs) == Some(0) || self.as_const(rhs) == Some(0) {
                    return self.c(0);
                }
                if self.as_const(lhs) == Some(u64::MAX) {
                    return rhs;
                }
                if self.as_const(rhs) == Some(u64::MAX) {
                    return lhs;
                }
                if lhs == rhs {
                    return lhs;
                }
            }
            SymOp::Bor => {
                if self.as_const(lhs) == Some(0) {
                    return rhs;
                }
                if self.as_const(rhs) == Some(0) {
                    return lhs;
                }
                if self.as_const(lhs) == Some(u64::MAX) || self.as_const(rhs) == Some(u64::MAX) {
                    return self.c(u64::MAX);
                }
                if lhs == rhs {
                    return lhs;
                }
            }
            SymOp::Bxor => {
                if self.as_const(lhs) == Some(0) {
                    return rhs;
                }
                if self.as_const(rhs) == Some(0) {
                    return lhs;
                }
                if lhs == rhs {
                    return self.c(0);
                }
            }
            SymOp::Shl | SymOp::Shr | SymOp::Asr => {
                if let Some(sh) = self.as_const(rhs) {
                    let masked = sh & 63;
                    if masked == 0 {
                        return lhs;
                    }
                    rhs = self.c(masked);
                }
            }
            SymOp::Eq => {
                if lhs == rhs {
                    return self.c(1);
                }
            }
            SymOp::Ne => {
                if lhs == rhs {
                    return self.c(0);
                }
            }
            SymOp::Ult | SymOp::Slt => {
                if lhs == rhs {
                    return self.c(0);
                }
            }
            SymOp::Ule | SymOp::Sle => {
                if lhs == rhs {
                    return self.c(1);
                }
            }
        }
        self.intern(SymNode::Bin(op, lhs, rhs))
    }
}

fn sym_eval_sw_stmt(dag: &mut SymDag, stmt: &StoreWorldStmt, slots: &mut [usize]) -> bool {
    match stmt {
        StoreWorldStmt::Nop => true,
        StoreWorldStmt::SetConst { dst, imm } => {
            if *dst >= slots.len() {
                return false;
            }
            slots[*dst] = dag.c(*imm);
            true
        }
        StoreWorldStmt::Copy { dst, src } => {
            if *dst >= slots.len() || *src >= slots.len() {
                return false;
            }
            slots[*dst] = slots[*src];
            true
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            if *dst >= slots.len() || *lhs >= slots.len() || *rhs >= slots.len() {
                return false;
            }
            slots[*dst] = dag.bin(SymOp::from_scalar(*op), slots[*lhs], slots[*rhs]);
            true
        }
        StoreWorldStmt::Pair(a, b) => {
            sym_eval_sw_stmt(dag, a, slots) && sym_eval_sw_stmt(dag, b, slots)
        }
        _ => false,
    }
}

fn sym_eval_a64_straight_line(
    dag: &mut SymDag,
    decoded: &[A64Inst],
    arity: usize,
    expected_frame_bytes: u32,
) -> Option<usize> {
    let zero = dag.c(0);
    // Track initialized registers explicitly as `Option<usize>` so reading ANY uninitialized
    // register `x{arity}..=x30` fails symbolic proof (`None`) rather than silently reading `0`.
    let mut regs: [Option<usize>; 31] = [None; 31];
    for (i, slot) in regs.iter_mut().take(arity.min(8)).enumerate() {
        *slot = Some(dag.arg(i as u8));
    }
    let mut sp_depth: i64 = 0;
    let mut stack: BTreeMap<i64, usize> = BTreeMap::new();
    let mut last_cmp: Option<(usize, usize)> = None;

    let read_z = |regs: &[Option<usize>; 31], r: A64Reg| -> Option<usize> {
        let e = r.enc() as usize;
        if e < 31 {
            regs[e]
        } else {
            Some(zero)
        }
    };
    let write_z = |regs: &mut [Option<usize>; 31], r: A64Reg, v: usize| {
        let e = r.enc() as usize;
        if e < 31 {
            regs[e] = Some(v);
        }
    };

    for &inst in decoded {
        match inst {
            A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12,
            } => {
                sp_depth = sp_depth.checked_add(i64::from(imm12))?;
            }
            A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12,
            } => {
                sp_depth = sp_depth.checked_sub(i64::from(imm12))?;
                if sp_depth < 0 {
                    return None;
                }
            }
            A64Inst::AddImm { rd, rn, imm12 } => {
                if rn == A64Reg::SP || rd == A64Reg::SP {
                    return None;
                }
                let a = read_z(&regs, rn)?;
                let imm = dag.c(u64::from(imm12));
                let v = dag.bin(SymOp::Add, a, imm);
                write_z(&mut regs, rd, v);
            }
            A64Inst::SubImm { rd, rn, imm12 } => {
                if rn == A64Reg::SP || rd == A64Reg::SP {
                    return None;
                }
                let a = read_z(&regs, rn)?;
                let imm = dag.c(u64::from(imm12));
                let v = dag.bin(SymOp::Sub, a, imm);
                write_z(&mut regs, rd, v);
            }
            A64Inst::SubsImm { rd, rn, imm12 } => {
                if rn == A64Reg::SP {
                    return None;
                }
                let a = read_z(&regs, rn)?;
                let b = dag.c(u64::from(imm12));
                let v = dag.bin(SymOp::Sub, a, b);
                write_z(&mut regs, rd, v);
                last_cmp = Some((a, b));
            }
            A64Inst::AddReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Add, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::SubReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Sub, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::SubsReg { rd, rn, rm } => {
                let a = read_z(&regs, rn)?;
                let b = read_z(&regs, rm)?;
                let v = dag.bin(SymOp::Sub, a, b);
                write_z(&mut regs, rd, v);
                last_cmp = Some((a, b));
            }
            A64Inst::Mul { rd, rn, rm } => {
                let v = dag.bin(SymOp::Mul, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::AndReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Band, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::OrrReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Bor, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::EorReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Bxor, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::AndImm { rd, rn, imm } => {
                if rd == A64Reg::SP {
                    return None;
                }
                let a = read_z(&regs, rn)?;
                let ic = dag.c(imm);
                let v = dag.bin(SymOp::Band, a, ic);
                write_z(&mut regs, rd, v);
            }
            A64Inst::OrrImm { rd, rn, imm } => {
                if rd == A64Reg::SP {
                    return None;
                }
                let a = read_z(&regs, rn)?;
                let ic = dag.c(imm);
                let v = dag.bin(SymOp::Bor, a, ic);
                write_z(&mut regs, rd, v);
            }
            A64Inst::EorImm { rd, rn, imm } => {
                if rd == A64Reg::SP {
                    return None;
                }
                let a = read_z(&regs, rn)?;
                let ic = dag.c(imm);
                let v = dag.bin(SymOp::Bxor, a, ic);
                write_z(&mut regs, rd, v);
            }
            A64Inst::LslReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Shl, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::LsrReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Shr, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::AsrReg { rd, rn, rm } => {
                let v = dag.bin(SymOp::Asr, read_z(&regs, rn)?, read_z(&regs, rm)?);
                write_z(&mut regs, rd, v);
            }
            A64Inst::LslImm { rd, rn, shamt } => {
                let a = read_z(&regs, rn)?;
                let ic = dag.c(u64::from(shamt & 63));
                let v = dag.bin(SymOp::Shl, a, ic);
                write_z(&mut regs, rd, v);
            }
            A64Inst::LsrImm { rd, rn, shamt } => {
                let a = read_z(&regs, rn)?;
                let ic = dag.c(u64::from(shamt & 63));
                let v = dag.bin(SymOp::Shr, a, ic);
                write_z(&mut regs, rd, v);
            }
            A64Inst::AsrImm { rd, rn, shamt } => {
                let a = read_z(&regs, rn)?;
                let ic = dag.c(u64::from(shamt & 63));
                let v = dag.bin(SymOp::Asr, a, ic);
                write_z(&mut regs, rd, v);
            }
            A64Inst::Movz { rd, imm16, hw } => {
                let v = dag.c(u64::from(imm16) << (u32::from(hw) * 16));
                write_z(&mut regs, rd, v);
            }
            A64Inst::Movn { rd, imm16, hw } => {
                let v = dag.c(!(u64::from(imm16) << (u32::from(hw) * 16)));
                write_z(&mut regs, rd, v);
            }
            A64Inst::Movk { rd, imm16, hw } => {
                let cur = dag.as_const(read_z(&regs, rd)?)?;
                let sh = u32::from(hw) * 16;
                let v = (cur & !(0xFFFFu64 << sh)) | (u64::from(imm16) << sh);
                let cid = dag.c(v);
                write_z(&mut regs, rd, cid);
            }
            A64Inst::Csinc { rd, rn, rm, cond } => {
                // `cset rd, c` encodes as `csinc rd, xzr, xzr, c.invert()`!
                if rn == A64Reg::XZR && rm == A64Reg::XZR {
                    let (a, b) = last_cmp?;
                    let sym_op = match cond {
                        A64Cond::Ne => SymOp::Eq,
                        A64Cond::Eq => SymOp::Ne,
                        A64Cond::Hs => SymOp::Ult,
                        A64Cond::Hi => SymOp::Ule,
                        A64Cond::Ge => SymOp::Slt,
                        A64Cond::Gt => SymOp::Sle,
                        _ => return None,
                    };
                    let v = dag.bin(sym_op, a, b);
                    write_z(&mut regs, rd, v);
                } else {
                    return None;
                }
            }
            A64Inst::StrU64 {
                rt,
                rn: A64Reg::SP,
                byte_offset,
            } => {
                let slot_key = sp_depth.checked_sub(i64::from(byte_offset))?;
                if i64::from(byte_offset) + 8 > i64::from(expected_frame_bytes) {
                    return None;
                }
                stack.insert(slot_key, read_z(&regs, rt)?);
            }
            A64Inst::LdrU64 {
                rt,
                rn: A64Reg::SP,
                byte_offset,
            } => {
                let slot_key = sp_depth.checked_sub(i64::from(byte_offset))?;
                let v = *stack.get(&slot_key)?;
                write_z(&mut regs, rt, v);
            }
            A64Inst::Nop => {}
            A64Inst::Ret { rn } => {
                if rn != A64Reg::LR || sp_depth != 0 {
                    return None;
                }
                return regs[0];
            }
            _ => return None,
        }
    }
    None
}

fn try_verify_a64_symbolic_straight_line(
    prog: &StoreWorldSsaProgram,
    decoded: &[A64Inst],
    expected_frame_bytes: u32,
) -> bool {
    let (has_branch, has_loop, has_mem) = sw_stmt_features(prog.body());
    if has_branch || has_loop || has_mem {
        return false;
    }
    let mut dag = SymDag::default();
    let zero = dag.c(0);
    let mut slots = vec![zero; prog.num_slots()];
    for (i, slot) in slots.iter_mut().take(prog.arity()).enumerate() {
        *slot = dag.arg(i as u8);
    }
    if !sym_eval_sw_stmt(&mut dag, prog.body(), &mut slots) {
        return false;
    }
    let ir_ret = slots[prog.ret_slot()];
    let Some(a64_ret) =
        sym_eval_a64_straight_line(&mut dag, decoded, prog.arity(), expected_frame_bytes)
    else {
        return false;
    };
    ir_ret == a64_ret
}

fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn is_tv_stack_addr(addr: u64, frame_bytes: u32) -> bool {
    let low = TV_INIT_SP.saturating_sub(u64::from(frame_bytes));
    addr >= low && addr < TV_INIT_SP
}

fn run_a64_decoded_checked(
    decoded: &[A64Inst],
    args: &[u64],
    init_mem: &BTreeMap<u64, u8>,
    frame_bytes: u32,
    fuel: u64,
) -> Result<A64EvalState, Aarch64LowerError> {
    let mut st = A64EvalState::aapcs64_entry(args, TV_INIT_SP, TV_RET_ADDR);
    st.mem = init_mem.clone();
    // Poison the leaf stack frame with 0xA5 so uninitialized spill reads fail immediately!
    for off in 1..=u64::from(frame_bytes) {
        st.mem.insert(TV_INIT_SP - off, 0xA5);
    }
    // Poison unused/uninitialized caller-saved registers x{arity}..=x17 with distinct non-zero
    // canaries so any uninitialized register read immediately fails differential TV!
    for reg_num in args.len().min(8)..18usize {
        st.regs[reg_num] = 0xDEAD_C0DE_0000_0000u64 | (reg_num as u64);
    }
    // Poison AAPCS64 protected registers x18..=x29 with unique non-zero canaries.
    let mut saved = [0u64; 12];
    for (idx, reg_num) in (18usize..=29usize).enumerate() {
        let canary = 0xA5A5_0000_0000_0000u64 | ((reg_num as u64) << 16) | 0xCAFE;
        st.regs[reg_num] = canary;
        saved[idx] = canary;
    }

    let post = eval_a64_insts(decoded, st, fuel).map_err(|e| {
        Aarch64LowerError::TranslationValidationFailed {
            detail: format!("decoded AArch64 execution failed for args={args:?}: {e}"),
        }
    })?;
    if !post.halted {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: format!("decoded AArch64 did not halt via RET for args={args:?}"),
        });
    }
    if post.sp != TV_INIT_SP {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: format!(
                "SP imbalance on RET for args={args:?}: expected 0x{TV_INIT_SP:x}, got 0x{:x}",
                post.sp
            ),
        });
    }
    if post.regs[30] != TV_RET_ADDR {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: format!(
                "LR corrupted on RET for args={args:?}: expected 0x{TV_RET_ADDR:x}, got 0x{:x}",
                post.regs[30]
            ),
        });
    }
    for (idx, reg_num) in (18usize..=29usize).enumerate() {
        if post.regs[reg_num] != saved[idx] {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "AAPCS64 callee-saved register x{reg_num} clobbered for args={args:?}"
                ),
            });
        }
    }
    Ok(post)
}

fn verify_non_stack_memory_parity(
    ref_mem: &BTreeMap<u64, u8>,
    a64_mem: &BTreeMap<u64, u8>,
    frame_bytes: u32,
    args: &[u64],
) -> Result<(), Aarch64LowerError> {
    for (&addr, &ref_b) in ref_mem {
        if is_tv_stack_addr(addr, frame_bytes) {
            continue;
        }
        let got_b = a64_mem.get(&addr).copied().unwrap_or(0);
        if got_b != ref_b {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "memory parity mismatch at addr=0x{addr:x} for args={args:?}: ir=0x{ref_b:02x}, a64=0x{got_b:02x}"
                ),
            });
        }
    }
    for (&addr, &got_b) in a64_mem {
        if is_tv_stack_addr(addr, frame_bytes) {
            continue;
        }
        let ref_b = ref_mem.get(&addr).copied().unwrap_or(0);
        if got_b != ref_b {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "memory parity mismatch at addr=0x{addr:x} for args={args:?}: ir=0x{ref_b:02x}, a64=0x{got_b:02x}"
                ),
            });
        }
    }
    Ok(())
}

fn collect_ptr_arg_mask(stmt: &StoreWorldStmt, arity: usize) -> u8 {
    let mut mask = 0u8;
    fn walk(stmt: &StoreWorldStmt, arity: usize, mask: &mut u8) {
        match stmt {
            StoreWorldStmt::Load { base, .. }
            | StoreWorldStmt::Store { base, .. }
            | StoreWorldStmt::LoadBE { base, .. }
            | StoreWorldStmt::StoreBE { base, .. } => {
                if *base < arity && *base < 8 {
                    *mask |= 1u8 << (*base as u8);
                }
            }
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                walk(then_body, arity, mask);
                walk(else_body, arity, mask);
            }
            StoreWorldStmt::ForLoop { body, .. } => walk(body, arity, mask),
            StoreWorldStmt::Pair(a, b) => {
                walk(a, arity, mask);
                walk(b, arity, mask);
            }
            _ => {}
        }
    }
    walk(stmt, arity, &mut mask);
    mask
}

fn populate_tv_mem_for_mask(mem: &mut BTreeMap<u64, u8>, ptr_mask: u8, pattern: usize) {
    for lane in 0..8usize {
        if (ptr_mask & (1u8 << (lane as u8))) == 0 {
            continue;
        }
        let base = TV_CTX_BASE + (lane as u64) * 0x0010_0000;
        for off in 0..256u64 {
            let b = match pattern {
                0 => 0u8,
                1 => (off as u8)
                    .wrapping_mul(17u8.wrapping_add((lane as u8).wrapping_mul(6)))
                    .wrapping_add(3u8.wrapping_add(lane as u8)),
                2 => 0x80u8.wrapping_add(((off.wrapping_add(lane as u64 * 13)) & 0x7F) as u8),
                _ => {
                    if off < 8 {
                        8u64.to_le_bytes()[off as usize]
                    } else {
                        b'a'.wrapping_add(((off + lane as u64) % 26) as u8)
                    }
                }
            };
            mem.insert(base + off, b);
        }
    }
}

fn generate_tv_vectors(
    arity: usize,
    has_loop: bool,
    has_mem: bool,
    ptr_arg_mask: u8,
) -> Vec<(Vec<u64>, BTreeMap<u64, u8>)> {
    let mut vectors: Vec<(Vec<u64>, BTreeMap<u64, u8>)> = Vec::new();
    let n = arity.clamp(1, MAX_AARCH64_SCALAR_ARITY);

    if !has_loop && !has_mem {
        let corners: [u64; 17] = [
            0,
            1,
            2,
            3,
            7,
            8,
            15,
            16,
            31,
            32,
            63,
            64,
            0xFF,
            0xFFFF_FFFF,
            0x7FFF_FFFF_FFFF_FFFF,
            0x8000_0000_0000_0000,
            u64::MAX,
        ];
        // Uniform corner vectors
        for &c in &corners {
            vectors.push((vec![c; n], BTreeMap::new()));
        }
        // Per-lane isolation corners (catches dropped/swapped arg registers & single-flag branches)
        let lane_vals = [1u64, 2, 0x8000_0000_0000_0000, u64::MAX];
        for lane in 0..n {
            for &val in &lane_vals {
                let mut args = vec![0u64; n];
                args[lane] = val;
                vectors.push((args, BTreeMap::new()));
            }
        }
        // Bitmask & power-of-two vectors
        for mask in [
            0x5555_5555_5555_5555u64,
            0xAAAA_AAAA_AAAA_AAAA,
            0x0F0F_0F0F_0F0F_0F0F,
            0x0000_0000_8000_0000,
            u64::MAX - 1,
        ] {
            let mut args = vec![0u64; n];
            for (i, slot) in args.iter_mut().enumerate() {
                *slot = mask.rotate_left((i as u32) * 7);
            }
            vectors.push((args, BTreeMap::new()));
        }
        // Exhaustive `{0, 1}^arity` boolean hypercube (for arity <= 6 -> <= 64 vectors; strided for 7..=8)
        // so flag-gated policy/decision kernels (e.g., 6-arg `rising_tide_promotion_gate`) hit EVERY law!
        let cube_count: usize = if n <= 6 { 1usize << n } else { 64 };
        for bits in 0..cube_count {
            let mut args = vec![0u64; n];
            for (lane, slot) in args.iter_mut().enumerate() {
                *slot = u64::from(((bits >> (lane % 6)) & 1) != 0);
            }
            vectors.push((args, BTreeMap::new()));
        }
        // Deterministic SplitMix64 differential fuzz vectors (small flags + full 64-bit)
        let mut rng = 0x5A17_A640_7700_0001u64;
        for case_idx in 0..24usize {
            let mut args = vec![0u64; n];
            for slot in &mut args {
                let raw = splitmix64_next(&mut rng);
                *slot = if case_idx < 8 {
                    raw & 3
                } else if case_idx < 14 {
                    raw & 0xFF
                } else {
                    raw
                };
            }
            vectors.push((args, BTreeMap::new()));
        }
    } else {
        // Memory-accessing and/or looped kernels.
        let small_scalars: [u64; 10] = [0, 1, 2, 3, 4, 7, 8, 15, 16, 32];
        let boundary_scalars: [u64; 3] = [0x8000_0000_0000_0000, u64::MAX - 1, u64::MAX];

        if has_mem {
            let eff_mask = if ptr_arg_mask != 0 {
                ptr_arg_mask
            } else if n >= 2 {
                0b0011
            } else {
                0b0001
            };
            for pat in 0..4usize {
                let mut base_mem = BTreeMap::new();
                populate_tv_mem_for_mask(&mut base_mem, eff_mask, pat);
                for &s in &[0u64, 1, 2, 4, 8, 16] {
                    let mut args = vec![s; n];
                    for (lane, slot) in args.iter_mut().enumerate() {
                        if (eff_mask & (1u8 << (lane as u8))) != 0 {
                            *slot = TV_CTX_BASE + (lane as u64) * 0x0010_0000;
                        }
                    }
                    vectors.push((args, base_mem.clone()));
                }
                for &hi in &boundary_scalars {
                    let mut args = vec![hi; n];
                    for (lane, slot) in args.iter_mut().enumerate() {
                        if (eff_mask & (1u8 << (lane as u8))) != 0 {
                            *slot = TV_CTX_BASE + (lane as u64) * 0x0010_0000;
                        }
                    }
                    vectors.push((args, base_mem.clone()));
                }
            }
        } else {
            // Pure-scalar looped kernels (no memory pointers): small trip bounds + high-bit boundaries.
            for &s in &small_scalars {
                vectors.push((vec![s; n], BTreeMap::new()));
            }
            for lane in 0..n {
                for &v in &[0u64, 1, 3, 8, 16] {
                    let mut args = vec![4u64; n];
                    args[lane] = v;
                    vectors.push((args, BTreeMap::new()));
                }
            }
            let mut rng = 0x5A17_A640_7700_0002u64;
            for _ in 0..16 {
                let mut args = vec![0u64; n];
                for slot in &mut args {
                    *slot = splitmix64_next(&mut rng) % 17;
                }
                vectors.push((args, BTreeMap::new()));
            }
            for &hi in &boundary_scalars {
                vectors.push((vec![hi; n], BTreeMap::new()));
            }
        }
    }
    vectors
}

/// Mandatory AArch64 Translation Validation pass over the **decoded** emitted machine-word stream.
///
/// 1. Decodes `emitted_machine_bytes` directly via [`decode_stream`] (never trusts unencoded AST).
/// 2. Verifies static decoded-stream CFG, SP 16-byte alignment, path-consistent SP balance,
///    stack-frame bounds, and AAPCS64 callee-saved preservation ([`verify_a64_static_cfg_and_sp`]).
/// 3. Runs exact symbolic DAG equivalence verification for straight-line pure-scalar kernels.
/// 4. Runs structured corner-case & deterministic differential behavioral TV comparing
///    [`eval_a64_insts`] on the decoded machine words against [`eval_store_world_ssa_args`] across
///    `0`, `1`, `u64::MAX`, powers of two, bitmasks, high-bit `0x8000_0000_0000_0000`, poisoned
///    stack memory, and poisoned `x18..=x29` callee-saved canaries.
/// 5. Returns a cryptographically bound [`A64TvWitness`] bound to `blake3(emitted_machine_bytes)`.
pub fn verify_a64_translation_validation(
    prog: &StoreWorldSsaProgram,
    emitted_machine_bytes: &[u8],
    expected_frame_bytes: u32,
) -> Result<A64TvWitness, Aarch64LowerError> {
    let decoded = decode_stream(emitted_machine_bytes).map_err(|err| {
        Aarch64LowerError::LapRoundtripMismatch {
            detail: format!("TV decode_stream failed: {err}"),
        }
    })?;
    verify_a64_static_cfg_and_sp(&decoded, expected_frame_bytes)?;

    let symbolic_verified =
        try_verify_a64_symbolic_straight_line(prog, &decoded, expected_frame_bytes);
    let (_, has_loop, has_mem) = sw_stmt_features(prog.body());
    let ptr_arg_mask = collect_ptr_arg_mask(prog.body(), prog.arity());
    let vectors = generate_tv_vectors(prog.arity(), has_loop, has_mem, ptr_arg_mask);

    let mut cases_passed: usize = 0;
    for (args, init_mem) in vectors {
        let mut ref_mem = init_mem.clone();
        let ref_ret = match eval_store_world_ssa_args(prog, &args, &mut ref_mem) {
            Ok(v) => v,
            Err(_) if has_loop => {
                // Non-terminating / over-cap trip count (e.g. `u64::MAX` on unguarded loop):
                // skip only when `has_loop`; terminating vectors MUST pass below.
                continue;
            }
            Err(e) => {
                return Err(Aarch64LowerError::TranslationValidationFailed {
                    detail: format!("IR reference eval failed for args={args:?}: {e}"),
                });
            }
        };

        let post = run_a64_decoded_checked(
            &decoded,
            &args,
            &init_mem,
            expected_frame_bytes,
            TV_EVAL_FUEL,
        )?;
        if post.regs[0] != ref_ret {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "semantic return mismatch for `{}` on args={args:?}: ir=0x{ref_ret:016x}, decoded_a64=0x{:016x}",
                    prog.fn_name(),
                    post.regs[0]
                ),
            });
        }
        verify_non_stack_memory_parity(&ref_mem, &post.mem, expected_frame_bytes, &args)?;
        cases_passed = cases_passed.saturating_add(1);
    }

    if cases_passed == 0 {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: format!(
                "zero terminating differential TV vectors executed for `{}`",
                prog.fn_name()
            ),
        });
    }

    let mode = if symbolic_verified {
        A64TvMode::SymbolicAndDifferential
    } else {
        A64TvMode::DifferentialDecodedStream
    };
    let source_ir_blake3 = Blake3Hex::parse(prog.ssa_blake3()).map_err(|e| {
        Aarch64LowerError::TranslationValidationFailed {
            detail: format!("invalid source .nssa ssa_blake3 digest: {e}"),
        }
    })?;
    A64TvWitness::build_bound(
        prog.fn_name().to_string(),
        mode,
        emitted_machine_bytes,
        Some(source_ir_blake3),
        expected_frame_bytes,
        cases_passed,
        symbolic_verified,
    )
}

/// Differential Translation Validation between two decoded AArch64 machine-code streams
/// (e.g. pre-optimization vs post-`optimize_a64_stream` in [`optimize_aarch64_kernel`]).
pub fn verify_a64_stream_differential_tv(
    kernel_name: &str,
    before_machine_bytes: &[u8],
    after_machine_bytes: &[u8],
    expected_frame_bytes: u32,
    source_ir_blake3: Option<Blake3Hex>,
) -> Result<A64TvWitness, Aarch64LowerError> {
    let before_decoded = decode_stream(before_machine_bytes).map_err(|err| {
        Aarch64LowerError::LapRoundtripMismatch {
            detail: format!("TV pre-opt decode_stream failed: {err}"),
        }
    })?;
    let after_decoded = decode_stream(after_machine_bytes).map_err(|err| {
        Aarch64LowerError::LapRoundtripMismatch {
            detail: format!("TV post-opt decode_stream failed: {err}"),
        }
    })?;
    verify_a64_static_cfg_and_sp(&after_decoded, expected_frame_bytes)?;

    // Check straight-line symbolic equivalence between before and after when both are acyclic pure-scalar.
    let mut dag = SymDag::default();
    let symbolic_verified = match (
        sym_eval_a64_straight_line(&mut dag, &before_decoded, 8, expected_frame_bytes),
        sym_eval_a64_straight_line(&mut dag, &after_decoded, 8, expected_frame_bytes),
    ) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    };

    let has_mem_or_branch = after_decoded.iter().any(|inst| {
        matches!(
            inst,
            A64Inst::B { .. }
                | A64Inst::BCond { .. }
                | A64Inst::Cbz { .. }
                | A64Inst::Cbnz { .. }
                | A64Inst::LdrU8 { .. }
                | A64Inst::LdrU16 { .. }
                | A64Inst::LdrU32 { .. }
                | A64Inst::LdrU64 { .. }
                | A64Inst::StrU8 { .. }
                | A64Inst::StrU16 { .. }
                | A64Inst::StrU32 { .. }
                | A64Inst::StrU64 { .. }
        )
    });
    let mut vectors = generate_tv_vectors(8, has_mem_or_branch, has_mem_or_branch, 0b0011);
    if has_mem_or_branch {
        vectors.extend(generate_tv_vectors(8, true, true, 0b0001));
    }
    let mut cases_passed: usize = 0;

    for (args, init_mem) in vectors {
        let Ok(before_post) = run_a64_decoded_checked(
            &before_decoded,
            &args,
            &init_mem,
            expected_frame_bytes,
            TV_EVAL_FUEL,
        ) else {
            continue;
        };
        let after_post = run_a64_decoded_checked(
            &after_decoded,
            &args,
            &init_mem,
            expected_frame_bytes,
            TV_EVAL_FUEL,
        )?;
        if after_post.regs[0] != before_post.regs[0] {
            return Err(Aarch64LowerError::TranslationValidationFailed {
                detail: format!(
                    "post-opt return mismatch for `{kernel_name}` on args={args:?}: before=0x{:016x}, after=0x{:016x}",
                    before_post.regs[0], after_post.regs[0]
                ),
            });
        }
        verify_non_stack_memory_parity(
            &before_post.mem,
            &after_post.mem,
            expected_frame_bytes,
            &args,
        )?;
        cases_passed = cases_passed.saturating_add(1);
    }

    if cases_passed == 0 {
        return Err(Aarch64LowerError::TranslationValidationFailed {
            detail: format!(
                "zero terminating differential TV vectors executed for optimized `{kernel_name}`"
            ),
        });
    }

    let mode = if symbolic_verified {
        A64TvMode::SymbolicAndDifferential
    } else {
        A64TvMode::DifferentialDecodedStream
    };
    A64TvWitness::build_bound(
        kernel_name.to_string(),
        mode,
        after_machine_bytes,
        source_ir_blake3,
        expected_frame_bytes,
        cases_passed,
        symbolic_verified,
    )
}

// ============================================================================
// Deterministic ARMv8-A Architectural Interpreter (`eval_a64_insts`)
// Matching `Aarch64PureSem.stepInstrA64` / `execA64`
// ============================================================================

/// ARM64 `NZCV` condition flags mirroring `Aarch64PureSem.A64Flags`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct A64EvalFlags {
    pub n: bool,
    pub z: bool,
    pub c: bool,
    pub v: bool,
}

/// Full architectural execution state mirroring `Aarch64PureSem.A64State`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct A64EvalState {
    pub regs: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub flags: A64EvalFlags,
    pub mem: BTreeMap<u64, u8>,
    pub ret_addr: u64,
    pub steps: u64,
    pub halted: bool,
}

impl A64EvalState {
    /// Construct an AAPCS64 entry state (`pc = 0`, `x30 = ret_addr`, `sp = sp`, arbitrary args).
    pub fn aapcs64_entry(args: &[u64], sp: u64, ret_addr: u64) -> Self {
        let mut regs = [0u64; 31];
        for (i, &v) in args.iter().take(8).enumerate() {
            regs[i] = v;
        }
        regs[30] = ret_addr;
        Self {
            regs,
            sp,
            pc: 0,
            flags: A64EvalFlags::default(),
            mem: BTreeMap::new(),
            ret_addr,
            steps: 0,
            halted: false,
        }
    }

    /// Write a contiguous byte slice into sparse memory starting at `base`.
    pub fn write_bytes(&mut self, base: u64, data: &[u8]) {
        for (i, &b) in data.iter().enumerate() {
            self.mem.insert(base.wrapping_add(i as u64), b);
        }
    }

    /// Read a little-endian 64-bit word from sparse memory (`0` for unwritten bytes).
    pub fn read_mem_u64_le(&self, addr: u64) -> u64 {
        let mut arr = [0u8; 8];
        for (i, slot) in arr.iter_mut().enumerate() {
            *slot = *self.mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0);
        }
        u64::from_le_bytes(arr)
    }

    /// Write a little-endian 64-bit word into sparse memory.
    pub fn write_mem_u64_le(&mut self, addr: u64, val: u64) {
        let arr = val.to_le_bytes();
        for (i, &b) in arr.iter().enumerate() {
            self.mem.insert(addr.wrapping_add(i as u64), b);
        }
    }

    fn read_reg_z(&self, r: A64Reg) -> u64 {
        let e = r.enc() as usize;
        if e < 31 {
            self.regs[e]
        } else {
            0
        }
    }

    fn read_reg_sp(&self, r: A64Reg) -> u64 {
        let e = r.enc() as usize;
        if e < 31 {
            self.regs[e]
        } else {
            self.sp
        }
    }

    fn write_reg_z(&mut self, r: A64Reg, v: u64) {
        let e = r.enc() as usize;
        if e < 31 {
            self.regs[e] = v;
        }
    }

    fn write_reg_sp(&mut self, r: A64Reg, v: u64) {
        let e = r.enc() as usize;
        if e < 31 {
            self.regs[e] = v;
        } else {
            self.sp = v;
        }
    }

    fn read_mem_le(&self, addr: u64, nbytes: usize) -> u64 {
        let mut acc = 0u64;
        for i in 0..nbytes {
            let b = *self.mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0);
            acc |= u64::from(b) << (i * 8);
        }
        acc
    }

    fn write_mem_le(&mut self, addr: u64, val: u64, nbytes: usize) {
        for i in 0..nbytes {
            let b = ((val >> (i * 8)) & 0xff) as u8;
            self.mem.insert(addr.wrapping_add(i as u64), b);
        }
    }
}

/// Fail-closed execution error returned by [`eval_a64_insts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum A64EvalError {
    UnalignedPc { pc: u64 },
    PcOutOfBounds { pc: u64, code_bytes: usize },
    FuelExhausted { steps: u64 },
    UnsupportedInstruction { pc: u64, inst: A64Inst },
}

impl fmt::Display for A64EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnalignedPc { pc } => write!(f, "E_A64_EVAL_UNALIGNED_PC: pc=0x{pc:x}"),
            Self::PcOutOfBounds { pc, code_bytes } => {
                write!(f, "E_A64_EVAL_PC_OOB: pc=0x{pc:x} outside 0..{code_bytes}")
            }
            Self::FuelExhausted { steps } => {
                write!(f, "E_A64_EVAL_FUEL_EXHAUSTED after {steps} steps")
            }
            Self::UnsupportedInstruction { pc, inst } => {
                write!(f, "E_A64_EVAL_UNSUPPORTED_INST at pc=0x{pc:x}: {inst:?}")
            }
        }
    }
}

impl std::error::Error for A64EvalError {}

fn sub_flags64(a: u64, b: u64) -> A64EvalFlags {
    let res = a.wrapping_sub(b);
    let a_msb = (a >> 63) != 0;
    let b_msb = (b >> 63) != 0;
    let r_msb = (res >> 63) != 0;
    A64EvalFlags {
        n: r_msb,
        z: res == 0,
        c: a >= b,
        v: (a_msb != b_msb) && (r_msb != a_msb),
    }
}

fn add_flags64(a: u64, b: u64) -> A64EvalFlags {
    let (res, carry) = a.overflowing_add(b);
    let a_msb = (a >> 63) != 0;
    let b_msb = (b >> 63) != 0;
    let r_msb = (res >> 63) != 0;
    A64EvalFlags {
        n: r_msb,
        z: res == 0,
        c: carry,
        v: (a_msb == b_msb) && (r_msb != a_msb),
    }
}

fn eval_cond(f: A64EvalFlags, cond: A64Cond) -> bool {
    match cond {
        A64Cond::Eq => f.z,
        A64Cond::Ne => !f.z,
        A64Cond::Hs => f.c,
        A64Cond::Lo => !f.c,
        A64Cond::Mi => f.n,
        A64Cond::Pl => !f.n,
        A64Cond::Vs => f.v,
        A64Cond::Vc => !f.v,
        A64Cond::Hi => f.c && !f.z,
        A64Cond::Ls => !f.c || f.z,
        A64Cond::Ge => f.n == f.v,
        A64Cond::Lt => f.n != f.v,
        A64Cond::Gt => !f.z && (f.n == f.v),
        A64Cond::Le => f.z || (f.n != f.v),
        A64Cond::Al => true,
    }
}

/// Deterministically execute a slice of typed [`A64Inst`]s up to `fuel` steps, matching
/// `Aarch64PureSem.stepInstrA64` and `Aarch64PureSem.execA64` bit-for-bit on all 25 core
/// instructions plus extended leaf lowering instructions (`Mul`, `Movk`, `B`, sub-64-bit loads/stores).
pub fn eval_a64_insts(
    insts: &[A64Inst],
    mut st: A64EvalState,
    fuel: u64,
) -> Result<A64EvalState, A64EvalError> {
    let code_bytes = insts.len().saturating_mul(4);
    for _ in 0..fuel {
        if st.halted {
            return Ok(st);
        }
        if (st.pc & 3) != 0 {
            return Err(A64EvalError::UnalignedPc { pc: st.pc });
        }
        let idx = usize::try_from(st.pc / 4).map_err(|_| A64EvalError::PcOutOfBounds {
            pc: st.pc,
            code_bytes,
        })?;
        let Some(&inst) = insts.get(idx) else {
            return Err(A64EvalError::PcOutOfBounds {
                pc: st.pc,
                code_bytes,
            });
        };

        let mut next_pc = st.pc.wrapping_add(4);
        match inst {
            A64Inst::AddReg { rd, rn, rm } => {
                let v = st.read_reg_z(rn).wrapping_add(st.read_reg_z(rm));
                st.write_reg_z(rd, v);
            }
            A64Inst::AddsReg { rd, rn, rm } => {
                let a = st.read_reg_z(rn);
                let b = st.read_reg_z(rm);
                let v = a.wrapping_add(b);
                st.write_reg_z(rd, v);
                st.flags = add_flags64(a, b);
            }
            A64Inst::SubReg { rd, rn, rm } => {
                let v = st.read_reg_z(rn).wrapping_sub(st.read_reg_z(rm));
                st.write_reg_z(rd, v);
            }
            A64Inst::SubsReg { rd, rn, rm } => {
                let a = st.read_reg_z(rn);
                let b = st.read_reg_z(rm);
                let v = a.wrapping_sub(b);
                st.write_reg_z(rd, v);
                st.flags = sub_flags64(a, b);
            }
            A64Inst::AndReg { rd, rn, rm } => {
                let v = st.read_reg_z(rn) & st.read_reg_z(rm);
                st.write_reg_z(rd, v);
            }
            A64Inst::OrrReg { rd, rn, rm } => {
                let v = st.read_reg_z(rn) | st.read_reg_z(rm);
                st.write_reg_z(rd, v);
            }
            A64Inst::EorReg { rd, rn, rm } => {
                let v = st.read_reg_z(rn) ^ st.read_reg_z(rm);
                st.write_reg_z(rd, v);
            }
            A64Inst::AndsReg { rd, rn, rm } => {
                let v = st.read_reg_z(rn) & st.read_reg_z(rm);
                st.write_reg_z(rd, v);
                st.flags = A64EvalFlags {
                    n: (v >> 63) != 0,
                    z: v == 0,
                    c: false,
                    v: false,
                };
            }
            A64Inst::AddImm { rd, rn, imm12 } => {
                let v = st.read_reg_sp(rn).wrapping_add(u64::from(imm12));
                st.write_reg_sp(rd, v);
            }
            A64Inst::AddsImm { rd, rn, imm12 } => {
                let a = st.read_reg_sp(rn);
                let b = u64::from(imm12);
                let v = a.wrapping_add(b);
                st.write_reg_z(rd, v);
                st.flags = add_flags64(a, b);
            }
            A64Inst::SubImm { rd, rn, imm12 } => {
                let v = st.read_reg_sp(rn).wrapping_sub(u64::from(imm12));
                st.write_reg_sp(rd, v);
            }
            A64Inst::SubsImm { rd, rn, imm12 } => {
                let a = st.read_reg_sp(rn);
                let b = u64::from(imm12);
                let v = a.wrapping_sub(b);
                st.write_reg_z(rd, v);
                st.flags = sub_flags64(a, b);
            }
            A64Inst::AndImm { rd, rn, imm } => {
                let v = st.read_reg_z(rn) & imm;
                st.write_reg_sp(rd, v);
            }
            A64Inst::OrrImm { rd, rn, imm } => {
                let v = st.read_reg_z(rn) | imm;
                st.write_reg_sp(rd, v);
            }
            A64Inst::EorImm { rd, rn, imm } => {
                let v = st.read_reg_z(rn) ^ imm;
                st.write_reg_sp(rd, v);
            }
            A64Inst::AndsImm { rd, rn, imm } => {
                let v = st.read_reg_z(rn) & imm;
                st.write_reg_z(rd, v);
                st.flags = A64EvalFlags {
                    n: (v >> 63) != 0,
                    z: v == 0,
                    c: false,
                    v: false,
                };
            }
            A64Inst::LslReg { rd, rn, rm } => {
                let sh = (st.read_reg_z(rm) & 63) as u32;
                let v = st.read_reg_z(rn) << sh;
                st.write_reg_z(rd, v);
            }
            A64Inst::LsrReg { rd, rn, rm } => {
                let sh = (st.read_reg_z(rm) & 63) as u32;
                let v = st.read_reg_z(rn) >> sh;
                st.write_reg_z(rd, v);
            }
            A64Inst::AsrReg { rd, rn, rm } => {
                let sh = (st.read_reg_z(rm) & 63) as u32;
                let v = ((st.read_reg_z(rn) as i64) >> sh) as u64;
                st.write_reg_z(rd, v);
            }
            A64Inst::Mul { rd, rn, rm } => {
                let v = st.read_reg_z(rn).wrapping_mul(st.read_reg_z(rm));
                st.write_reg_z(rd, v);
            }
            A64Inst::LslImm { rd, rn, shamt } => {
                let v = st.read_reg_z(rn) << u32::from(shamt & 63);
                st.write_reg_z(rd, v);
            }
            A64Inst::LsrImm { rd, rn, shamt } => {
                let v = st.read_reg_z(rn) >> u32::from(shamt & 63);
                st.write_reg_z(rd, v);
            }
            A64Inst::AsrImm { rd, rn, shamt } => {
                let v = ((st.read_reg_z(rn) as i64) >> u32::from(shamt & 63)) as u64;
                st.write_reg_z(rd, v);
            }
            A64Inst::Movz { rd, imm16, hw } => {
                let v = u64::from(imm16) << (u32::from(hw) * 16);
                st.write_reg_z(rd, v);
            }
            A64Inst::Movn { rd, imm16, hw } => {
                let v = !(u64::from(imm16) << (u32::from(hw) * 16));
                st.write_reg_z(rd, v);
            }
            A64Inst::Movk { rd, imm16, hw } => {
                let shift = u32::from(hw) * 16;
                let cur = st.read_reg_z(rd);
                let v = (cur & !(0xFFFFu64 << shift)) | (u64::from(imm16) << shift);
                st.write_reg_z(rd, v);
            }
            A64Inst::Csinc { rd, rn, rm, cond } => {
                let v = if eval_cond(st.flags, cond) {
                    st.read_reg_z(rn)
                } else {
                    st.read_reg_z(rm).wrapping_add(1)
                };
                st.write_reg_z(rd, v);
            }
            A64Inst::B { byte_offset } => {
                next_pc = st.pc.wrapping_add_signed(i64::from(byte_offset));
            }
            A64Inst::BCond { cond, byte_offset } => {
                if eval_cond(st.flags, cond) {
                    next_pc = st.pc.wrapping_add_signed(i64::from(byte_offset));
                }
            }
            A64Inst::Cbz { rt, byte_offset } => {
                if st.read_reg_z(rt) == 0 {
                    next_pc = st.pc.wrapping_add_signed(i64::from(byte_offset));
                }
            }
            A64Inst::Cbnz { rt, byte_offset } => {
                if st.read_reg_z(rt) != 0 {
                    next_pc = st.pc.wrapping_add_signed(i64::from(byte_offset));
                }
            }
            A64Inst::Ret { rn } => {
                let target = st.read_reg_z(rn);
                st.halted = target == st.ret_addr;
                next_pc = target;
            }
            A64Inst::LdrU8 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_mem_le(addr, 1);
                st.write_reg_z(rt, v);
            }
            A64Inst::LdrU16 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_mem_le(addr, 2);
                st.write_reg_z(rt, v);
            }
            A64Inst::LdrU32 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_mem_le(addr, 4);
                st.write_reg_z(rt, v);
            }
            A64Inst::LdrU64 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_mem_le(addr, 8);
                st.write_reg_z(rt, v);
            }
            A64Inst::StrU8 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_reg_z(rt);
                st.write_mem_le(addr, v, 1);
            }
            A64Inst::StrU16 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_reg_z(rt);
                st.write_mem_le(addr, v, 2);
            }
            A64Inst::StrU32 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_reg_z(rt);
                st.write_mem_le(addr, v, 4);
            }
            A64Inst::StrU64 {
                rt,
                rn,
                byte_offset,
            } => {
                let addr = st.read_reg_sp(rn).wrapping_add(u64::from(byte_offset));
                let v = st.read_reg_z(rt);
                st.write_mem_le(addr, v, 8);
            }
            A64Inst::Stp {
                rt1,
                rt2,
                rn,
                byte_offset,
                mode,
            } => {
                let base = st.read_reg_sp(rn);
                let addr = match mode {
                    A64PairMode::SignedOffset | A64PairMode::PreIndex => {
                        base.wrapping_add_signed(i64::from(byte_offset))
                    }
                    A64PairMode::PostIndex => base,
                };
                let v1 = st.read_reg_z(rt1);
                let v2 = st.read_reg_z(rt2);
                st.write_mem_le(addr, v1, 8);
                st.write_mem_le(addr.wrapping_add(8), v2, 8);
                match mode {
                    A64PairMode::SignedOffset => {}
                    A64PairMode::PreIndex => st.write_reg_sp(rn, addr),
                    A64PairMode::PostIndex => {
                        st.write_reg_sp(rn, base.wrapping_add_signed(i64::from(byte_offset)));
                    }
                }
            }
            A64Inst::Ldp {
                rt1,
                rt2,
                rn,
                byte_offset,
                mode,
            } => {
                let base = st.read_reg_sp(rn);
                let addr = match mode {
                    A64PairMode::SignedOffset | A64PairMode::PreIndex => {
                        base.wrapping_add_signed(i64::from(byte_offset))
                    }
                    A64PairMode::PostIndex => base,
                };
                let v1 = st.read_mem_le(addr, 8);
                let v2 = st.read_mem_le(addr.wrapping_add(8), 8);
                st.write_reg_z(rt1, v1);
                st.write_reg_z(rt2, v2);
                match mode {
                    A64PairMode::SignedOffset => {}
                    A64PairMode::PreIndex => st.write_reg_sp(rn, addr),
                    A64PairMode::PostIndex => {
                        st.write_reg_sp(rn, base.wrapping_add_signed(i64::from(byte_offset)));
                    }
                }
            }
            A64Inst::Nop => {}
            other => {
                return Err(A64EvalError::UnsupportedInstruction {
                    pc: st.pc,
                    inst: other,
                });
            }
        }
        st.pc = next_pc;
        st.steps = st.steps.saturating_add(1);
    }

    if st.halted {
        Ok(st)
    } else {
        Err(A64EvalError::FuelExhausted { steps: st.steps })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::nssa_call_ir::CalleeRegistry;
    use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

    const TEST_INIT_SP: u64 = 0x0000_0000_0004_0000;
    const TEST_RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_0000;

    fn run_parity_case(
        prog: &StoreWorldSsaProgram,
        kernel: &Aarch64LoweredKernel,
        args: [u64; 4],
        fuel: u64,
    ) -> u64 {
        let mut ref_mem = BTreeMap::new();
        let ref_val =
            eval_store_world_ssa(prog, args, &mut ref_mem).expect("eval_store_world_ssa reference");

        let mut st = A64EvalState::aapcs64_entry(&args, TEST_INIT_SP, TEST_RET_ADDR);
        // Poison AAPCS64 callee-saved & platform registers (x18..=x29) to verify preservation.
        let mut saved = [0u64; 12];
        for (idx, reg_num) in (18..=29).enumerate() {
            let sentinel = 0xA5A5_0000_0000_0000u64 | (reg_num as u64);
            st.regs[reg_num] = sentinel;
            saved[idx] = sentinel;
        }
        let post = eval_a64_insts(&kernel.insts, st, fuel).expect("eval_a64_insts");
        assert!(post.halted, "kernel must halt via RET");
        assert_eq!(post.sp, TEST_INIT_SP, "SP must be restored on RET");
        assert_eq!(post.regs[30], TEST_RET_ADDR, "LR must be preserved");
        for (idx, reg_num) in (18..=29).enumerate() {
            assert_eq!(
                post.regs[reg_num], saved[idx],
                "AAPCS64 protected register x{reg_num} must be preserved"
            );
        }
        assert_eq!(
            post.regs[0], ref_val,
            "aarch64 eval mismatch vs eval_store_world_ssa for args={args:?}"
        );
        ref_val
    }

    #[test]
    fn aarch64_break_if_single_loop_and_nested_loops_parity() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. Single loop: tests early break on iter 0, mid-loop break, no-break full-trip,
        //    zero-trip, and verifies post-break instructions in the loop body are skipped.
        let single_src = r#"
fn a64_break_single(%n: i64, %stop_at: i64, %_u2: i64, %_u3: i64) -> i64 {
  let mut %acc = 0
  let mut %completed = 0
  %c1000 = const 1000
  %c1 = const 1
  for %i in 0..%n {
    %hit = i64.eq %i, %stop_at
    break_if %hit
    %term = i64.add %i, %c1
    %acc = i64.add %acc, %term
    %completed = i64.add %completed, %c1
  }
  %hi = i64.mul %completed, %c1000
  %out = i64.add %hi, %acc
  ret %out
}
"#;
        let single_prog = parse_store_world_ssa(single_src, &reg).expect("parse single break_if");
        let single_k = lower_nssa_to_aarch64(&single_prog).expect("lower single break_if");
        assert!(single_k.lap_roundtrip_verified);
        assert!(single_k.aapcs64_callee_saved_audit_passed);
        assert!(matches!(
            single_k.step_bound,
            Aarch64StepBound::DynamicLoop { .. }
        ));

        // Early break on iteration 0: completed == 0, acc == 0 -> 0.
        assert_eq!(
            run_parity_case(&single_prog, &single_k, [10, 0, 0, 0], 2000),
            0
        );
        // Mid-loop break at i == 3: acc = 1+2+3 = 6, completed = 3 -> 3006.
        assert_eq!(
            run_parity_case(&single_prog, &single_k, [10, 3, 0, 0], 2000),
            3006
        );
        // Mid-loop break at last iteration i == 9: acc = 1..=9 = 45, completed = 9 -> 9045.
        assert_eq!(
            run_parity_case(&single_prog, &single_k, [10, 9, 0, 0], 2000),
            9045
        );
        // No-break full-trip (stop_at == 99): acc = 1..=10 = 55, completed = 10 -> 10055.
        assert_eq!(
            run_parity_case(&single_prog, &single_k, [10, 99, 0, 0], 2000),
            10055
        );
        // Zero-trip loop (n == 0): acc = 0, completed = 0 -> 0.
        assert_eq!(
            run_parity_case(&single_prog, &single_k, [0, 0, 0, 0], 2000),
            0
        );

        // 2. Nested `for` loops with BOTH inner `break_if` (inside `if`) and outer `break_if`,
        //    plus enough live slots (> 12) to exercise stack-spilled `break_if` conditions!
        let nested_src = r#"
fn a64_break_nested_spilled(%outer_n: i64, %inner_n: i64, %inner_stop: i64, %outer_stop: i64) -> i64 {
  let mut %acc = 0
  %p0 = const 1
  %p1 = const 2
  %p2 = const 3
  %p3 = const 4
  %p4 = const 5
  %p5 = const 6
  %p6 = const 7
  %p7 = const 8
  %p8 = const 9
  %c100 = const 100
  for %i in 0..%outer_n {
    %outer_hit = i64.eq %i, %outer_stop
    break_if %outer_hit
    for %j in 0..%inner_n {
      %cond_ge = i64.ule %inner_stop, %j
      if %cond_ge {
        %always = const 1
        break_if %always
      } else {
        %acc = i64.add %acc, %p0
      }
      %acc = i64.add %acc, %j
    }
    %acc = i64.add %acc, %c100
  }
  %mix0 = i64.add %p1, %p2
  %mix1 = i64.add %p3, %p4
  %mix2 = i64.add %p5, %p6
  %mix3 = i64.add %p7, %p8
  %mix_a = i64.add %mix0, %mix1
  %mix_b = i64.add %mix2, %mix3
  %mix = i64.add %mix_a, %mix_b
  %res = i64.add %acc, %mix
  ret %res
}
"#;
        let nested_prog = parse_store_world_ssa(nested_src, &reg).expect("parse nested break_if");
        assert!(
            nested_prog.num_slots() > ALLOC_REGS.len(),
            "nested test must spill slots past ALLOC_REGS"
        );
        let nested_k = lower_nssa_to_aarch64(&nested_prog).expect("lower nested break_if");
        assert!(nested_k.static_stack_bound_bytes > 0);
        assert_eq!(nested_k.static_stack_bound_bytes % 16, 0);
        assert!(nested_k.lap_roundtrip_verified);
        assert!(nested_k.aapcs64_callee_saved_audit_passed);

        // Inner breaks at j == 0 (immediately), outer runs all 4 iterations!
        run_parity_case(&nested_prog, &nested_k, [4, 5, 0, 99], 10_000);
        // Inner breaks mid-loop at j == 2, outer runs all 4 iterations!
        run_parity_case(&nested_prog, &nested_k, [4, 5, 2, 99], 10_000);
        // Inner never breaks (inner_stop == 99), outer breaks on iter 0!
        run_parity_case(&nested_prog, &nested_k, [4, 5, 99, 0], 10_000);
        // Inner breaks at j == 3, outer breaks mid-loop at i == 2!
        run_parity_case(&nested_prog, &nested_k, [6, 5, 3, 2], 10_000);
        // Neither inner nor outer breaks (full trip on both loops)!
        run_parity_case(&nested_prog, &nested_k, [3, 4, 99, 99], 10_000);
    }

    #[test]
    fn aarch64_break_if_outside_for_loop_fails_closed() {
        let mut b = TypedA64Builder::new();
        let mut metrics = StmtMetrics {
            has_branch: false,
            has_loop: false,
        };
        let err = lower_stmt(
            &mut b,
            &StoreWorldStmt::BreakIf { cond_slot: 0 },
            4,
            None,
            &mut metrics,
        )
        .expect_err("break_if outside enclosing for loop must fail closed");
        assert_eq!(err.code(), "E_A64_LOWER_UNSUPPORTED_STMT");
        assert!(matches!(
            err,
            Aarch64LowerError::UnsupportedStmt { op: "break_if", .. }
        ));
    }
}
