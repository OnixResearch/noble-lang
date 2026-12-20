#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Zero-Trust Content-Addressed `spec_id` Superoptimization Market Core.
//!
//! Pillar #5 of Noble v2.0:
//! - Applications pin a [`FrozenSpecId`] (`[u8; 32]`), never a mutable package name or version tag.
//! - Permissionless superoptimizers compete for `(FrozenSpecId, TargetIsa)` slots by submitting
//!   `.npkg` v3 artifacts verified by live `#![no_std]` `NoStdLeanKernel` CIC replay.
//! - [`VerifiedCandidateCert`] has strictly PRIVATE fields, ZERO `Deserialize`, ZERO `Default`,
//!   and is minted SOLELY by [`admit_candidate`] after checking:
//!   1. Exact `spec_id`, `contract_id`, and `abi_id` constant-time binding,
//!   2. Non-dev SP 800-208 LMS/HSS authentication (rejecting `DEV_CI_LMS_PUBKEY_BLAKE3` with
//!      `E_RELEASE_DEV_KEY_FORBIDDEN`) or keyless pinned-spec proof-replay binding,
//!   3. `statement_bound == true`, `code_bound == true` (theorems about the exact candidate
//!      bytes with consumer-pinned definitions) AND `nld1_replayed == true` derived strictly from
//!      a sealed [`VerifiedReplayEvidence`] constructed from [`NpkgV3SpecVerifiedView`],
//!   4. Monotonic non-widening subtype verification via [`VerifiedNstoUpgradeCert`]
//!      (`candidate.peak_stack_bytes <= incumbent.peak_stack_bytes`,
//!      `candidate.fuel_bound <= incumbent.fuel_bound`, contravariant inputs, covariant outputs).
//! - [`SpecMarketIndex`] enforces deterministic bounded-capacity Pareto / strict-improvement
//!   tournament selection (`MinLatency`, `MinCodeBytes`, `ParetoDominates`), strictly monotonic
//!   generations (`gen + 1`), and bounded rollback history.
//!
//! Security & TCB Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` wildcards.

use alloc::{
    collections::BTreeMap,
    format,
    string::String,
    vec::Vec,
};
use core::fmt;

use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    enforce_release_hss_key_custody, enforce_release_lms_key_custody, NpkgV3SpecVerifiedView,
    ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3, E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::pqc_lms::{
    ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature,
    LmsPublicKey, LmsSignature,
};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    RefinementCalleeContract, E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

use crate::core::{encode_hex_lower, Blake3Hex32, SpecId};
use crate::nsto_subtype_edges::VerifiedNstoUpgradeCert;

/// Domain separator for canonical `VerifiedCandidateCert` BLAKE3 commitment.
pub const SPEC_MARKET_CERT_DOMAIN: &str = "noble-spec-market-cert/v1";

/// Domain separator for canonical LMS/HSS candidate admission signing message.
///
/// Binds `spec_id`, `contract_id`, `abi_id`, `artifact_blake3`, `exec_text_blake3`,
/// `proof_table_blake3`, `target_isa`, verified `exec_text_len`/`code_bytes`,
/// `consumer_measured_latency_ns`, `peak_stack_bytes`, `fuel_bound`, and
/// `callee_contract_id` inside `admit_candidate` so signatures can never be replayed
/// across candidates or tampered metrics.
pub const SPEC_MARKET_CANDIDATE_SIG_DOMAIN: &str = "noble-spec-market-candidate-sig/v1";

/// Domain separator for canonical LMS/HSS leaf-assembly candidate admission signing message.
///
/// Distinct from [`SPEC_MARKET_CANDIDATE_SIG_DOMAIN`] so a `PureNssa` signature can NEVER be
/// replayed onto a `VerifiedLeafAsm` candidate. Binds all candidate digests, verified `code_bytes`,
/// `perf`, `fuel_bound`, `callee_contract_id`, AND all 4 red-team leaf-assembly guards
/// (`red_zone_bytes == 0`, `abi_max_stack_bytes`, `arbitrary_stack_mem0_proved`,
/// `refinement_proof_kind`, `independent_kernel_verified`, `zen5_prot_none_calls >= 5_000`,
/// `cpuid_fallback`, `portable_encodings_verified`, `vendor_nan_payload_free`).
pub const SPEC_MARKET_LEAF_ASM_SIG_DOMAIN: &str = "noble-spec-market-leaf-asm-sig/v1";

/// Domain separator for sealed [`LeafAsmProofBinding`] BLAKE3 commitment.
pub const SPEC_MARKET_LEAF_ASM_BINDING_DOMAIN: &str = "noble-spec-market-leaf-asm-binding/v1";

/// Minimum mandatory live AMD Zen 5 `PROT_NONE` guard-page hardware verification calls
/// required to admit any `VerifiedLeafAsm` candidate.
pub const MIN_LEAF_ASM_ZEN5_PROT_NONE_CALLS: u64 = 5_000;

/// Validated CPUID / hardware ISA feature mask bits for [`CpuidFallbackTarget`].
pub const CPUID_FEAT_X86_AVX2: u64 = 1 << 0;
pub const CPUID_FEAT_X86_BMI2: u64 = 1 << 1;
pub const CPUID_FEAT_X86_FMA: u64 = 1 << 2;
pub const CPUID_FEAT_X86_AESNI: u64 = 1 << 3;
pub const CPUID_FEAT_X86_PCLMULQDQ: u64 = 1 << 4;
pub const CPUID_FEAT_X86_SHA_NI: u64 = 1 << 5;
pub const CPUID_FEAT_X86_AVX512F: u64 = 1 << 6;
pub const CPUID_FEAT_X86_AVX512VL: u64 = 1 << 7;
pub const CPUID_FEAT_X86_AVX512BW: u64 = 1 << 8;
pub const CPUID_FEAT_X86_AVX512DQ: u64 = 1 << 9;
pub const CPUID_FEAT_X86_AVX512VNNI: u64 = 1 << 10;
pub const CPUID_FEAT_X86_VAES: u64 = 1 << 11;
pub const CPUID_FEAT_X86_VPCLMULQDQ: u64 = 1 << 12;
pub const CPUID_FEAT_X86_GFNI: u64 = 1 << 13;
pub const CPUID_FEAT_X86_64_VALID_MASK: u64 = (1 << 14) - 1;

pub const CPUID_FEAT_AARCH64_NEON: u64 = 1 << 16;
pub const CPUID_FEAT_AARCH64_AES: u64 = 1 << 17;
pub const CPUID_FEAT_AARCH64_SHA3: u64 = 1 << 18;
pub const CPUID_FEAT_AARCH64_SVE2: u64 = 1 << 19;
pub const CPUID_FEAT_AARCH64_VALID_MASK: u64 = 0xF << 16;

pub const CPUID_FEAT_RISCV64_RVV: u64 = 1 << 24;
pub const CPUID_FEAT_RISCV64_ZBB: u64 = 1 << 25;
pub const CPUID_FEAT_RISCV64_ZBC: u64 = 1 << 26;
pub const CPUID_FEAT_RISCV64_ZKND: u64 = 1 << 27;
pub const CPUID_FEAT_RISCV64_VALID_MASK: u64 = 0xF << 24;

pub const CPUID_FEAT_ALL_KNOWN_MASK: u64 =
    CPUID_FEAT_X86_64_VALID_MASK | CPUID_FEAT_AARCH64_VALID_MASK | CPUID_FEAT_RISCV64_VALID_MASK;

/// Domain separator for `SpecMarketIndex` slot state digest.
pub const SPEC_MARKET_SLOT_DOMAIN: &str = "noble-spec-market-slot/v1";

/// Hard capacity cap on distinct `(FrozenSpecId, TargetIsa)` market slots (zero unbounded growth).
pub const MAX_MARKET_SLOTS: usize = 256;

/// Hard capacity cap on retained rollback history entries per slot (zero unbounded growth).
pub const MAX_ROLLBACK_HISTORY_PER_SLOT: usize = 16;

/// Fail-closed error codes emitted by the `spec_id` superoptimization market core.
pub const E_MARKET_INVALID_DIGEST: &str = "E_MARKET_INVALID_DIGEST";
pub const E_MARKET_SPEC_ID_MISMATCH: &str = "E_MARKET_SPEC_ID_MISMATCH";
pub const E_MARKET_CONTRACT_OR_ABI_MISMATCH: &str = "E_MARKET_CONTRACT_OR_ABI_MISMATCH";
pub const E_MARKET_STATEMENT_UNBOUND: &str = "E_MARKET_STATEMENT_UNBOUND";
/// Candidate refused: its theorems were not bound to the exact candidate bytes and the
/// consumer's pinned definitions (audit C1/C2).
pub const E_MARKET_CODE_UNBOUND: &str = "E_MARKET_CODE_UNBOUND";
pub const E_MARKET_NLD1_NOT_REPLAYED: &str = "E_MARKET_NLD1_NOT_REPLAYED";
pub const E_MARKET_AUTH_FAILED: &str = "E_MARKET_AUTH_FAILED";
pub const E_MARKET_DEV_KEY_FORBIDDEN: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const E_MARKET_STACK_BELOW_PROVEN: &str = "E_MARKET_STACK_BELOW_PROVEN";
pub const E_MARKET_CODE_BYTES_INVALID: &str = "E_MARKET_CODE_BYTES_INVALID";
pub const E_MARKET_CONTRACT_RESOURCE_MISMATCH: &str = "E_MARKET_CONTRACT_RESOURCE_MISMATCH";
pub const E_MARKET_STACK_WIDENED: &str = "E_MARKET_STACK_WIDENED";
pub const E_MARKET_FUEL_WIDENED: &str = "E_MARKET_FUEL_WIDENED";
pub const E_MARKET_SUBTYPE_VARIANCE_VIOLATION: &str = E_NSTO_SUBTYPE_VARIANCE_VIOLATION;
pub const E_MARKET_NOT_STRICTLY_IMPROVING: &str = "E_MARKET_NOT_STRICTLY_IMPROVING";
pub const E_MARKET_OBJECTIVE_MISMATCH: &str = "E_MARKET_OBJECTIVE_MISMATCH";
pub const E_MARKET_CAPACITY_EXCEEDED: &str = "E_MARKET_CAPACITY_EXCEEDED";
pub const E_MARKET_INVALID_CAPACITY: &str = "E_MARKET_INVALID_CAPACITY";
pub const E_MARKET_GENERATION_OVERFLOW: &str = "E_MARKET_GENERATION_OVERFLOW";
pub const E_MARKET_SLOT_NOT_FOUND: &str = "E_MARKET_SLOT_NOT_FOUND";
pub const E_MARKET_NO_ROLLBACK_HISTORY: &str = "E_MARKET_NO_ROLLBACK_HISTORY";
pub const E_MARKET_DUPLICATE_ARTIFACT: &str = "E_MARKET_DUPLICATE_ARTIFACT";
pub const E_MARKET_ISA_MISMATCH: &str = "E_MARKET_ISA_MISMATCH";
pub const E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN: &str = "E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN";
pub const E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI: &str = "E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI";
pub const E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED: &str =
    "E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED";
pub const E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK: &str =
    "E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK";
pub const E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF: &str = "E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF";
pub const E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED: &str = "E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED";
pub const E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ: &str =
    "E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ";
pub const E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING: &str =
    "E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING";
pub const E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE: &str = "E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE";

/// Closed machine-readable error kind for `spec_id` superoptimization market operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecMarketErrorKind {
    InvalidDigest,
    SpecIdMismatch,
    ContractOrAbiMismatch,
    StatementUnbound,
    CodeUnbound,
    Nld1NotReplayed,
    AuthFailed,
    DevKeyForbidden,
    StackBelowProven,
    CodeBytesInvalid,
    ContractResourceMismatch,
    StackWidened,
    FuelWidened,
    SubtypeVarianceViolation,
    NotStrictlyImproving,
    ObjectiveMismatch,
    CapacityExceeded,
    InvalidCapacity,
    GenerationOverflow,
    SlotNotFound,
    NoRollbackHistory,
    DuplicateArtifact,
    IsaMismatch,
    LeafAsmRedZoneForbidden,
    LeafAsmStackExceedsAbi,
    LeafAsmArbitraryStackMem0Unproved,
    LeafAsmMissingCpuidFallback,
    LeafAsmTautologicalProof,
    LeafAsmKernelUnverified,
    LeafAsmInsufficientSiliconFuzz,
    LeafAsmNonPortableEncoding,
    LeafAsmVendorNanUnsafe,
}

impl SpecMarketErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::InvalidDigest => E_MARKET_INVALID_DIGEST,
            Self::SpecIdMismatch => E_MARKET_SPEC_ID_MISMATCH,
            Self::ContractOrAbiMismatch => E_MARKET_CONTRACT_OR_ABI_MISMATCH,
            Self::StatementUnbound => E_MARKET_STATEMENT_UNBOUND,
            Self::CodeUnbound => E_MARKET_CODE_UNBOUND,
            Self::Nld1NotReplayed => E_MARKET_NLD1_NOT_REPLAYED,
            Self::AuthFailed => E_MARKET_AUTH_FAILED,
            Self::DevKeyForbidden => E_MARKET_DEV_KEY_FORBIDDEN,
            Self::StackBelowProven => E_MARKET_STACK_BELOW_PROVEN,
            Self::CodeBytesInvalid => E_MARKET_CODE_BYTES_INVALID,
            Self::ContractResourceMismatch => E_MARKET_CONTRACT_RESOURCE_MISMATCH,
            Self::StackWidened => E_MARKET_STACK_WIDENED,
            Self::FuelWidened => E_MARKET_FUEL_WIDENED,
            Self::SubtypeVarianceViolation => E_MARKET_SUBTYPE_VARIANCE_VIOLATION,
            Self::NotStrictlyImproving => E_MARKET_NOT_STRICTLY_IMPROVING,
            Self::ObjectiveMismatch => E_MARKET_OBJECTIVE_MISMATCH,
            Self::CapacityExceeded => E_MARKET_CAPACITY_EXCEEDED,
            Self::InvalidCapacity => E_MARKET_INVALID_CAPACITY,
            Self::GenerationOverflow => E_MARKET_GENERATION_OVERFLOW,
            Self::SlotNotFound => E_MARKET_SLOT_NOT_FOUND,
            Self::NoRollbackHistory => E_MARKET_NO_ROLLBACK_HISTORY,
            Self::DuplicateArtifact => E_MARKET_DUPLICATE_ARTIFACT,
            Self::IsaMismatch => E_MARKET_ISA_MISMATCH,
            Self::LeafAsmRedZoneForbidden => E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN,
            Self::LeafAsmStackExceedsAbi => E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI,
            Self::LeafAsmArbitraryStackMem0Unproved => {
                E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED
            }
            Self::LeafAsmMissingCpuidFallback => E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK,
            Self::LeafAsmTautologicalProof => E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF,
            Self::LeafAsmKernelUnverified => E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED,
            Self::LeafAsmInsufficientSiliconFuzz => E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ,
            Self::LeafAsmNonPortableEncoding => E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING,
            Self::LeafAsmVendorNanUnsafe => E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE,
        }
    }
}

/// Structured fail-closed error returned by `spec_market` admission and tournament selection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecMarketError {
    pub kind: SpecMarketErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl SpecMarketError {
    pub fn new(kind: SpecMarketErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for SpecMarketError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for SpecMarketError {}

/// Immutable content-addressed Layer-1 specification identity (`spec_id`).
///
/// `FrozenSpecId` represents a frozen Dual-Spec Dossier identity that implementation agents
/// and permissionless superoptimizers may target but NEVER mutate.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FrozenSpecId([u8; 32]);

impl FrozenSpecId {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn from_spec_id(spec_id: &SpecId) -> Self {
        Self(*spec_id.as_digest().as_bytes())
    }

    pub fn parse_hex(s: &str) -> Result<Self, SpecMarketError> {
        let digest = Blake3Hex32::parse_hex(s).map_err(|e| {
            SpecMarketError::new(
                SpecMarketErrorKind::InvalidDigest,
                format!("invalid FrozenSpecId hex: {e}"),
            )
        })?;
        Ok(Self(*digest.as_bytes()))
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        encode_hex_lower(&self.0)
    }

    pub const fn to_spec_id(&self) -> SpecId {
        SpecId::from_digest(Blake3Hex32::from_bytes(self.0))
    }
}

impl fmt::Debug for FrozenSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FrozenSpecId({})", self.to_hex())
    }
}

impl fmt::Display for FrozenSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Closed hardware / execution target ISA enum for the `spec_id` superoptimization market.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetIsa {
    X86_64,
    Aarch64,
    Riscv64,
    Wasm32,
    Ecp5Rtl,
}

impl TargetIsa {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Wasm32 => "wasm32",
            Self::Ecp5Rtl => "ecp5_rtl",
        }
    }

    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 2,
            Self::Riscv64 => 3,
            Self::Wasm32 => 4,
            Self::Ecp5Rtl => 5,
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "x86_64" | "x86_64_baseline" | "x86_64_avx2" | "x86_64_avx512" => Some(Self::X86_64),
            "aarch64" => Some(Self::Aarch64),
            "riscv64" | "riscv64_rv64gc" => Some(Self::Riscv64),
            "wasm32" => Some(Self::Wasm32),
            "ecp5_rtl" => Some(Self::Ecp5Rtl),
            _ => None,
        }
    }

    pub const fn from_npkg_isa_profile(profile: NpkgCoreIsaProfile) -> Self {
        match profile {
            NpkgCoreIsaProfile::X86_64Baseline
            | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Avx512Vl => Self::X86_64,
            NpkgCoreIsaProfile::Aarch64Neon => Self::Aarch64,
            NpkgCoreIsaProfile::Riscv64 => Self::Riscv64,
            NpkgCoreIsaProfile::Wasm32 => Self::Wasm32,
        }
    }
}

/// Consumer-measured (or LMS/HSS-signed benchmark) performance and stack resource bounds.
///
/// `code_bytes` is intentionally ABSENT from this input struct: [`admit_candidate`] binds
/// `code_bytes` directly from the verified `.npkg` v3 `exec_text_len` so an untrusted
/// submitter can NEVER self-report a smaller code size.
/// `consumer_measured_latency_ns` and `peak_stack_bytes` are cryptographically bound into
/// [`canonical_candidate_signing_message`] along with `fuel_bound` and `callee_contract`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerMeasuredPerf {
    pub consumer_measured_latency_ns: u64,
    pub peak_stack_bytes: u32,
}

/// Verified deterministic performance and resource metrics attached to an admitted candidate.
///
/// - `consumer_measured_latency_ns`: explicitly labeled consumer-measured / signed-benchmark metric.
/// - `code_bytes`: derived strictly from verified `.npkg` v3 `exec_text_len` (never self-reported).
/// - `peak_stack_bytes`: checked `>= max_symbol_stack_bound`, matched to `callee_contract`, and
///   bound into the canonical LMS/HSS signing message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerfMetric {
    pub consumer_measured_latency_ns: u64,
    pub code_bytes: u32,
    pub peak_stack_bytes: u32,
}

/// Closed consumer objective function governing tournament winner promotion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectionObjective {
    /// Strictly lower consumer-measured latency (`candidate < incumbent`).
    MinLatency,
    /// Strictly smaller verified code footprint (`candidate.code_bytes < incumbent.code_bytes`).
    MinCodeBytes,
    /// Candidate is `<=` incumbent on EVERY dimension `(consumer_measured_latency_ns, code_bytes,
    /// peak_stack_bytes, fuel_bound)` and strictly `<` on at least one dimension.
    ParetoDominates,
}

impl SelectionObjective {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MinLatency => "min_latency",
            Self::MinCodeBytes => "min_code_bytes",
            Self::ParetoDominates => "pareto_dominates",
        }
    }

    pub const fn strictly_improves(
        self,
        candidate_perf: PerfMetric,
        candidate_fuel: u64,
        incumbent_perf: PerfMetric,
        incumbent_fuel: u64,
    ) -> bool {
        match self {
            Self::MinLatency => {
                candidate_perf.consumer_measured_latency_ns
                    < incumbent_perf.consumer_measured_latency_ns
            }
            Self::MinCodeBytes => candidate_perf.code_bytes < incumbent_perf.code_bytes,
            Self::ParetoDominates => {
                let no_regression = candidate_perf.consumer_measured_latency_ns
                    <= incumbent_perf.consumer_measured_latency_ns
                    && candidate_perf.code_bytes <= incumbent_perf.code_bytes
                    && candidate_perf.peak_stack_bytes <= incumbent_perf.peak_stack_bytes
                    && candidate_fuel <= incumbent_fuel;
                let strict_gain = candidate_perf.consumer_measured_latency_ns
                    < incumbent_perf.consumer_measured_latency_ns
                    || candidate_perf.code_bytes < incumbent_perf.code_bytes
                    || candidate_perf.peak_stack_bytes < incumbent_perf.peak_stack_bytes
                    || candidate_fuel < incumbent_fuel;
                no_regression && strict_gain
            }
        }
    }
}

/// Closed provenance tag recording which non-dev authentication path authorized a candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidateAuthKind {
    ProductionLmsSignature,
    ProductionHssSignature,
    PinnedSpecProofReplay,
}

impl CandidateAuthKind {
    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::ProductionLmsSignature => 1,
            Self::ProductionHssSignature => 2,
            Self::PinnedSpecProofReplay => 3,
        }
    }
}

/// Closed authentication proof supplied to [`admit_candidate`].
///
/// Production LMS/HSS arms enforce `ReleaseKeyCustodyProfile::ProductionRelease`, rejecting
/// [`DEV_CI_LMS_PUBKEY_BLAKE3`] fail-closed with [`E_MARKET_DEV_KEY_FORBIDDEN`], and ALWAYS
/// verify the signature over the canonical message reconstructed internally by [`admit_candidate`]
/// via [`canonical_candidate_signing_message`] (NEVER an untrusted caller-supplied message!).
#[derive(Clone, Debug)]
pub enum CandidateAuthProof<'a> {
    /// Non-dev 1-level SP 800-208 LMS signature over the internally reconstructed canonical message.
    PinnedLmsSignature {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    /// Non-dev 2-level SP 800-208 HSS signature over the internally reconstructed canonical message.
    PinnedHssSignature {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
    /// Keyless zero-trust mode pinned strictly to `(expected_spec_id, expected_artifact_blake3)`.
    PinnedSpecProofReplay {
        expected_spec_id: FrozenSpecId,
        expected_artifact_blake3: [u8; 32],
    },
}

/// Sealed, private-constructor replay witness extracted SOLELY from a live-replayed
/// [`NpkgV3SpecVerifiedView`].
///
/// Guarantees that `statement_bound` and `nld1_replayed` are NEVER self-reported booleans from
/// untrusted disk/wire JSON: they can ONLY come from [`noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_nld1`].
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReplayEvidence {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    exec_text_len: u64,
    max_symbol_stack_bound: u32,
    replayed_symbol_count: usize,
    statement_bound: bool,
    code_bound: bool,
    nld1_replayed: bool,
    observed_isas: Vec<TargetIsa>,
}

impl VerifiedReplayEvidence {
    /// Extract a sealed replay witness directly from a live `#![no_std]` `NoStdLeanKernel`
    /// [`NpkgV3SpecVerifiedView`].
    pub fn from_npkg_v3_view(view: &NpkgV3SpecVerifiedView<'_>) -> Self {
        let s = view.structure();
        let mut max_stack = 0u32;
        let mut observed_isas = Vec::with_capacity(s.proof_entries().len());
        for entry in s.proof_entries() {
            if entry.stack_bound_bytes() > max_stack {
                max_stack = entry.stack_bound_bytes();
            }
            let isa = TargetIsa::from_npkg_isa_profile(entry.isa_profile());
            if !observed_isas.contains(&isa) {
                observed_isas.push(isa);
            }
        }
        Self {
            spec_id: FrozenSpecId::from_bytes(*s.spec_id()),
            contract_id: *s.contract_id(),
            abi_id: *s.abi_id(),
            artifact_blake3: *s.artifact_blake3(),
            exec_text_blake3: *s.exec_text_blake3(),
            proof_table_blake3: *s.proof_table_blake3(),
            exec_text_len: s.exec_text_len(),
            max_symbol_stack_bound: max_stack,
            replayed_symbol_count: view.replayed_symbol_count(),
            statement_bound: view.statement_bound(),
            code_bound: view.code_bound(),
            nld1_replayed: view.live_replayed(),
            observed_isas,
        }
    }

    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn proof_table_blake3(&self) -> &[u8; 32] {
        &self.proof_table_blake3
    }

    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }

    pub const fn max_symbol_stack_bound(&self) -> u32 {
        self.max_symbol_stack_bound
    }

    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    pub const fn nld1_replayed(&self) -> bool {
        self.nld1_replayed
    }

    pub fn observed_isas(&self) -> &[TargetIsa] {
        &self.observed_isas
    }
}

/// Closed classification of the refinement proof attached to a leaf-assembly candidate.
///
/// Only [`RefinementProofKind::BehavioralSpecRefinement`] (full behavioral equivalence against
/// the frozen Layer-1 `spec_id`) is admissible. Tautological `bytes = bytes` proofs
/// ([`RefinementProofKind::StructuralBytesOnlyNonAdmissible`]) are rejected fail-closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefinementProofKind {
    /// Full behavioral refinement theorem relating decoded machine bytes to frozen `spec_id`.
    BehavioralSpecRefinement,
    /// Tautological structural-bytes-only (`bytes = bytes`) stub — ALWAYS rejected fail-closed!
    StructuralBytesOnlyNonAdmissible,
}

impl RefinementProofKind {
    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::BehavioralSpecRefinement => 1,
            Self::StructuralBytesOnlyNonAdmissible => 2,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BehavioralSpecRefinement => "behavioral_spec_refinement",
            Self::StructuralBytesOnlyNonAdmissible => "structural_bytes_only_non_admissible",
        }
    }
}

/// Private-constructor newtype guaranteeing a non-empty CPUID `isa_required` feature mask
/// paired with a pinned baseline fallback `impl_cert` digest for the exact same `spec_id`
/// (zero `SIGILL` on older CPUs).
///
/// Intentionally implements ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CpuidFallbackTarget {
    isa_required_mask: u64,
    fallback_spec_id: FrozenSpecId,
    fallback_impl_cert_blake3: [u8; 32],
}

impl CpuidFallbackTarget {
    /// Validate and construct a [`CpuidFallbackTarget`].
    ///
    /// Fails closed with [`E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK`] if `isa_required_mask`
    /// is empty (`0`), contains unknown reserved bits, or `fallback_impl_cert_blake3` is all-zero.
    pub fn new(
        isa_required_mask: u64,
        fallback_spec_id: FrozenSpecId,
        fallback_impl_cert_blake3: [u8; 32],
    ) -> Result<Self, SpecMarketError> {
        if isa_required_mask == 0 {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
                "leaf-asm candidate MUST declare a non-empty CPUID isa_required feature mask",
            ));
        }
        if (isa_required_mask & !CPUID_FEAT_ALL_KNOWN_MASK) != 0 {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
                format!(
                    "leaf-asm CPUID isa_required_mask (0x{isa_required_mask:016x}) contains unknown reserved bits"
                ),
            ));
        }
        let zero = [0u8; 32];
        if ct_root_eq(&fallback_impl_cert_blake3, &zero) {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
                "leaf-asm candidate MUST pin a non-zero baseline fallback impl_cert digest",
            ));
        }
        Ok(Self {
            isa_required_mask,
            fallback_spec_id,
            fallback_impl_cert_blake3,
        })
    }

    /// Construct a [`CpuidFallbackTarget`] directly from an already-admitted baseline
    /// [`CandidateOrigin::PureNssa`] incumbent certificate.
    ///
    /// Fails closed with [`E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK`] if `incumbent` is not a
    /// `PureNssa` baseline (preventing leaf-asm -> leaf-asm fallback chains that could `SIGILL`).
    pub fn from_pure_nssa_incumbent(
        isa_required_mask: u64,
        incumbent: &VerifiedCandidateCert,
    ) -> Result<Self, SpecMarketError> {
        match incumbent.origin() {
            CandidateOrigin::PureNssa => {
                Self::new(isa_required_mask, incumbent.spec_id(), *incumbent.cert_blake3())
            }
            CandidateOrigin::VerifiedLeafAsm(_) => Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
                "CPUID fallback target must be a baseline PureNssa impl_cert, not another VerifiedLeafAsm candidate",
            )),
        }
    }

    pub const fn isa_required_mask(&self) -> u64 {
        self.isa_required_mask
    }

    pub const fn fallback_spec_id(&self) -> FrozenSpecId {
        self.fallback_spec_id
    }

    pub const fn fallback_impl_cert_blake3(&self) -> &[u8; 32] {
        &self.fallback_impl_cert_blake3
    }
}

/// Private-constructor newtype proving cross-vendor encoding portability and NaN payload hygiene.
///
/// Both `portable_encodings_verified` and `vendor_nan_payload_free` are strictly `true` on every
/// constructible instance. Intentionally implements ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortableEncodingEvidence {
    portable_encodings_verified: bool,
    vendor_nan_payload_free: bool,
}

impl PortableEncodingEvidence {
    pub fn new(
        portable_encodings_verified: bool,
        vendor_nan_payload_free: bool,
    ) -> Result<Self, SpecMarketError> {
        if !portable_encodings_verified {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmNonPortableEncoding,
                "leaf-asm candidate refused: portable_encodings_verified must be true",
            ));
        }
        if !vendor_nan_payload_free {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmVendorNanUnsafe,
                "leaf-asm candidate refused: vendor_nan_payload_free must be true",
            ));
        }
        Ok(Self {
            portable_encodings_verified: true,
            vendor_nan_payload_free: true,
        })
    }

    pub const fn portable_encodings_verified(&self) -> bool {
        self.portable_encodings_verified
    }

    pub const fn vendor_nan_payload_free(&self) -> bool {
        self.vendor_nan_payload_free
    }
}

/// Sealed, private-constructor proof binding minted SOLELY inside [`admit_leaf_asm_candidate`]
/// after ALL 4 red-team leaf-assembly hard guards pass.
///
/// Intentionally implements ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafAsmProofBinding {
    red_zone_bytes: u32,
    abi_max_stack_bytes: u32,
    arbitrary_stack_mem0_proved: bool,
    refinement_proof_kind: RefinementProofKind,
    independent_kernel_verified: bool,
    zen5_prot_none_calls: u64,
    cpuid_fallback: CpuidFallbackTarget,
    portable_encoding: PortableEncodingEvidence,
    binding_blake3: [u8; 32],
}

impl LeafAsmProofBinding {
    pub const fn red_zone_bytes(&self) -> u32 {
        self.red_zone_bytes
    }

    pub const fn abi_max_stack_bytes(&self) -> u32 {
        self.abi_max_stack_bytes
    }

    pub const fn arbitrary_stack_mem0_proved(&self) -> bool {
        self.arbitrary_stack_mem0_proved
    }

    pub const fn refinement_proof_kind(&self) -> RefinementProofKind {
        self.refinement_proof_kind
    }

    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    pub const fn zen5_prot_none_calls(&self) -> u64 {
        self.zen5_prot_none_calls
    }

    pub const fn cpuid_fallback(&self) -> &CpuidFallbackTarget {
        &self.cpuid_fallback
    }

    pub const fn portable_encoding(&self) -> &PortableEncodingEvidence {
        &self.portable_encoding
    }

    pub const fn binding_blake3(&self) -> &[u8; 32] {
        &self.binding_blake3
    }
}

/// Closed provenance enum distinguishing pure `.nssa` binaries from externally verified
/// leaf-assembly candidates competing under the exact same frozen `spec_id` (with ZERO `.nssa`
/// inline `asm` syntax).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CandidateOrigin {
    PureNssa,
    VerifiedLeafAsm(LeafAsmProofBinding),
}

impl CandidateOrigin {
    pub const fn wire_byte(&self) -> u8 {
        match self {
            Self::PureNssa => 1,
            Self::VerifiedLeafAsm(_) => 2,
        }
    }

    pub const fn is_leaf_asm(&self) -> bool {
        match self {
            Self::PureNssa => false,
            Self::VerifiedLeafAsm(_) => true,
        }
    }
}

/// Closed production authentication proof required for [`admit_leaf_asm_candidate`].
///
/// Keyless `PinnedSpecProofReplay` is intentionally unrepresentable here: every leaf-assembly
/// candidate MUST be cryptographically signed by a non-dev production SP 800-208 LMS or HSS key
/// over the internally reconstructed [`SPEC_MARKET_LEAF_ASM_SIG_DOMAIN`] message.
#[derive(Clone, Debug)]
pub enum LeafAsmAuthProof<'a> {
    PinnedLmsSignature {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    PinnedHssSignature {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
}

/// Unvalidated leaf-assembly evidence claims supplied to [`admit_leaf_asm_candidate`].
///
/// Every field is verified fail-closed before minting a sealed [`LeafAsmProofBinding`] and is
/// cryptographically bound into [`SPEC_MARKET_LEAF_ASM_SIG_DOMAIN`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeafAsmEvidenceInput {
    pub red_zone_bytes: u32,
    pub abi_max_stack_bytes: u32,
    pub arbitrary_stack_mem0_proved: bool,
    pub refinement_proof_kind: RefinementProofKind,
    pub independent_kernel_verified: bool,
    pub zen5_prot_none_calls: u64,
    pub cpuid_fallback: Option<CpuidFallbackTarget>,
    pub portable_encodings_verified: bool,
    pub vendor_nan_payload_free: bool,
}

/// Complete admission request passed to [`admit_leaf_asm_candidate`] or
/// [`SpecMarketIndex::register_or_compete_leaf_asm`].
#[derive(Clone, Debug)]
pub struct LeafAsmAdmissionInput<'a> {
    pub expected_spec_id: FrozenSpecId,
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub target_isa: TargetIsa,
    pub consumer_perf: ConsumerMeasuredPerf,
    pub fuel_bound: u64,
    pub callee_contract: RefinementCalleeContract,
    pub replay_evidence: &'a VerifiedReplayEvidence,
    pub leaf_asm: LeafAsmEvidenceInput,
    pub auth: LeafAsmAuthProof<'a>,
}

/// Complete admission request passed to [`admit_candidate`] or [`SpecMarketIndex::register_or_compete`].
#[derive(Clone, Debug)]
pub struct CandidateAdmissionInput<'a> {
    pub expected_spec_id: FrozenSpecId,
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub target_isa: TargetIsa,
    pub consumer_perf: ConsumerMeasuredPerf,
    pub fuel_bound: u64,
    pub callee_contract: RefinementCalleeContract,
    pub replay_evidence: &'a VerifiedReplayEvidence,
    pub auth: CandidateAuthProof<'a>,
}

/// Sealed, private-constructor verified superoptimization market candidate certificate.
///
/// Constructible SOLELY by [`admit_candidate`] or [`admit_leaf_asm_candidate`]. Intentionally
/// implements ZERO `Deserialize` and ZERO `Default` to make unverified candidates unrepresentable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCandidateCert {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    target_isa: TargetIsa,
    perf: PerfMetric,
    fuel_bound: u64,
    statement_bound: bool,
    code_bound: bool,
    nld1_replayed: bool,
    replayed_symbol_count: usize,
    auth_kind: CandidateAuthKind,
    origin: CandidateOrigin,
    callee_contract: RefinementCalleeContract,
    upgrade_cert_blake3: Option<[u8; 32]>,
    cert_blake3: [u8; 32],
}

impl VerifiedCandidateCert {
    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn proof_table_blake3(&self) -> &[u8; 32] {
        &self.proof_table_blake3
    }

    pub const fn target_isa(&self) -> TargetIsa {
        self.target_isa
    }

    pub const fn perf(&self) -> PerfMetric {
        self.perf
    }

    pub const fn consumer_measured_latency_ns(&self) -> u64 {
        self.perf.consumer_measured_latency_ns
    }

    pub const fn latency_ns(&self) -> u64 {
        self.perf.consumer_measured_latency_ns
    }

    pub const fn code_bytes(&self) -> u32 {
        self.perf.code_bytes
    }

    pub const fn peak_stack_bytes(&self) -> u32 {
        self.perf.peak_stack_bytes
    }

    pub const fn fuel_bound(&self) -> u64 {
        self.fuel_bound
    }

    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    pub const fn nld1_replayed(&self) -> bool {
        self.nld1_replayed
    }

    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    pub const fn auth_kind(&self) -> CandidateAuthKind {
        self.auth_kind
    }

    pub const fn origin(&self) -> &CandidateOrigin {
        &self.origin
    }

    pub fn leaf_asm_binding(&self) -> Option<&LeafAsmProofBinding> {
        match &self.origin {
            CandidateOrigin::PureNssa => None,
            CandidateOrigin::VerifiedLeafAsm(binding) => Some(binding),
        }
    }

    pub fn callee_contract(&self) -> &RefinementCalleeContract {
        &self.callee_contract
    }

    pub const fn upgrade_cert_blake3(&self) -> Option<[u8; 32]> {
        self.upgrade_cert_blake3
    }

    pub const fn cert_blake3(&self) -> &[u8; 32] {
        &self.cert_blake3
    }

    pub fn cert_blake3_hex(&self) -> String {
        encode_hex_lower(&self.cert_blake3)
    }
}

fn derive_verified_code_bytes(exec_text_len: u64) -> Result<u32, SpecMarketError> {
    if exec_text_len == 0 {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::CodeBytesInvalid,
            "verified .npkg v3 exec_text_len must be > 0",
        ));
    }
    u32::try_from(exec_text_len).map_err(|_| {
        SpecMarketError::new(
            SpecMarketErrorKind::CodeBytesInvalid,
            format!(
                "verified .npkg v3 exec_text_len ({exec_text_len}) exceeds u32::MAX ({})",
                u32::MAX
            ),
        )
    })
}

/// Explicit canonical fields hashed into [`canonical_candidate_signing_message_from_parts`].
#[derive(Clone, Copy, Debug)]
pub struct CanonicalCandidateSigningParts<'a> {
    pub spec_id: FrozenSpecId,
    pub contract_id: &'a [u8; 32],
    pub abi_id: &'a [u8; 32],
    pub artifact_blake3: &'a [u8; 32],
    pub exec_text_blake3: &'a [u8; 32],
    pub proof_table_blake3: &'a [u8; 32],
    pub exec_text_len: u64,
    pub target_isa: TargetIsa,
    pub perf: PerfMetric,
    pub fuel_bound: u64,
    pub callee_contract_id: &'a [u8; 32],
}

/// Deterministically construct the canonical domain-separated signing message over exact
/// candidate digests, target ISA, verified `exec_text_len` / `code_bytes`, consumer-measured
/// performance metrics, `fuel_bound`, and canonical `callee_contract_id`.
///
/// Used internally by [`admit_candidate`] when verifying [`CandidateAuthProof::PinnedLmsSignature`]
/// and [`CandidateAuthProof::PinnedHssSignature`] so no signature can ever be replayed across
/// unrelated messages, candidates, or altered metrics.
pub fn canonical_candidate_signing_message_from_parts(
    parts: CanonicalCandidateSigningParts<'_>,
) -> Vec<u8> {
    let CanonicalCandidateSigningParts {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        exec_text_len,
        target_isa,
        perf,
        fuel_bound,
        callee_contract_id,
    } = parts;
    let PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    } = perf;
    let mut msg = Vec::with_capacity(SPEC_MARKET_CANDIDATE_SIG_DOMAIN.len() + 1 + 32 * 7 + 1 + 32);
    msg.extend_from_slice(SPEC_MARKET_CANDIDATE_SIG_DOMAIN.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(spec_id.as_bytes());
    msg.extend_from_slice(contract_id);
    msg.extend_from_slice(abi_id);
    msg.extend_from_slice(artifact_blake3);
    msg.extend_from_slice(exec_text_blake3);
    msg.extend_from_slice(proof_table_blake3);
    msg.push(target_isa.wire_byte());
    msg.extend_from_slice(&exec_text_len.to_le_bytes());
    msg.extend_from_slice(&consumer_measured_latency_ns.to_le_bytes());
    msg.extend_from_slice(&code_bytes.to_le_bytes());
    msg.extend_from_slice(&peak_stack_bytes.to_le_bytes());
    msg.extend_from_slice(&fuel_bound.to_le_bytes());
    msg.extend_from_slice(callee_contract_id);
    msg
}

/// Deterministically reconstruct the exact canonical LMS/HSS signing message for a candidate
/// directly from its [`VerifiedReplayEvidence`], [`TargetIsa`], [`ConsumerMeasuredPerf`],
/// `fuel_bound`, and [`RefinementCalleeContract`].
pub fn canonical_candidate_signing_message(
    replay_evidence: &VerifiedReplayEvidence,
    target_isa: TargetIsa,
    consumer_perf: ConsumerMeasuredPerf,
    fuel_bound: u64,
    callee_contract: &RefinementCalleeContract,
) -> Result<Vec<u8>, SpecMarketError> {
    let VerifiedReplayEvidence {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        exec_text_len,
        max_symbol_stack_bound: _,
        replayed_symbol_count: _,
        statement_bound: _,
        code_bound: _,
        nld1_replayed: _,
        observed_isas: _,
    } = replay_evidence;
    let code_bytes = derive_verified_code_bytes(*exec_text_len)?;
    let ConsumerMeasuredPerf {
        consumer_measured_latency_ns,
        peak_stack_bytes,
    } = consumer_perf;
    let perf = PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    };
    let callee_contract_id = callee_contract.canonical_contract_id().map_err(|e| {
        SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!("canonicalize callee_contract: {e}"),
        )
    })?;
    Ok(canonical_candidate_signing_message_from_parts(
        CanonicalCandidateSigningParts {
            spec_id: *spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            proof_table_blake3,
            exec_text_len: *exec_text_len,
            target_isa,
            perf,
            fuel_bound,
            callee_contract_id: &callee_contract_id,
        },
    ))
}

fn valid_cpuid_mask_for_isa(target_isa: TargetIsa) -> u64 {
    match target_isa {
        TargetIsa::X86_64 => CPUID_FEAT_X86_64_VALID_MASK,
        TargetIsa::Aarch64 => CPUID_FEAT_AARCH64_VALID_MASK,
        TargetIsa::Riscv64 => CPUID_FEAT_RISCV64_VALID_MASK,
        TargetIsa::Wasm32 | TargetIsa::Ecp5Rtl => 0,
    }
}

struct LeafAsmBindingParts<'a> {
    red_zone_bytes: u32,
    abi_max_stack_bytes: u32,
    arbitrary_stack_mem0_proved: bool,
    refinement_proof_kind: RefinementProofKind,
    independent_kernel_verified: bool,
    zen5_prot_none_calls: u64,
    cpuid_fallback: &'a CpuidFallbackTarget,
    portable_encoding: &'a PortableEncodingEvidence,
}

fn compute_leaf_asm_binding_blake3(parts: &LeafAsmBindingParts<'_>) -> [u8; 32] {
    let LeafAsmBindingParts {
        red_zone_bytes,
        abi_max_stack_bytes,
        arbitrary_stack_mem0_proved,
        refinement_proof_kind,
        independent_kernel_verified,
        zen5_prot_none_calls,
        cpuid_fallback,
        portable_encoding,
    } = parts;
    let CpuidFallbackTarget {
        isa_required_mask,
        fallback_spec_id,
        fallback_impl_cert_blake3,
    } = cpuid_fallback;
    let PortableEncodingEvidence {
        portable_encodings_verified,
        vendor_nan_payload_free,
    } = portable_encoding;
    let mut h = blake3::Hasher::new();
    h.update(SPEC_MARKET_LEAF_ASM_BINDING_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&red_zone_bytes.to_le_bytes());
    h.update(&abi_max_stack_bytes.to_le_bytes());
    h.update(&[u8::from(*arbitrary_stack_mem0_proved)]);
    h.update(&[refinement_proof_kind.wire_byte()]);
    h.update(&[u8::from(*independent_kernel_verified)]);
    h.update(&zen5_prot_none_calls.to_le_bytes());
    h.update(&isa_required_mask.to_le_bytes());
    h.update(fallback_spec_id.as_bytes());
    h.update(fallback_impl_cert_blake3);
    h.update(&[
        u8::from(*portable_encodings_verified),
        u8::from(*vendor_nan_payload_free),
    ]);
    *h.finalize().as_bytes()
}

/// Explicit canonical fields hashed into [`canonical_leaf_asm_signing_message_from_parts`].
#[derive(Clone, Copy, Debug)]
pub struct CanonicalLeafAsmSigningParts<'a> {
    pub base: CanonicalCandidateSigningParts<'a>,
    pub red_zone_bytes: u32,
    pub abi_max_stack_bytes: u32,
    pub arbitrary_stack_mem0_proved: bool,
    pub refinement_proof_kind: RefinementProofKind,
    pub independent_kernel_verified: bool,
    pub zen5_prot_none_calls: u64,
    pub cpuid_fallback: CpuidFallbackTarget,
    pub portable_encodings_verified: bool,
    pub vendor_nan_payload_free: bool,
}

/// Deterministically construct the canonical domain-separated signing message
/// (`noble-spec-market-leaf-asm-sig/v1`) binding all candidate digests, verified code size,
/// consumer-measured performance, stack/fuel bounds, `callee_contract_id`, AND all 4 red-team
/// leaf-assembly verification fields.
pub fn canonical_leaf_asm_signing_message_from_parts(
    parts: CanonicalLeafAsmSigningParts<'_>,
) -> Vec<u8> {
    let CanonicalLeafAsmSigningParts {
        base,
        red_zone_bytes,
        abi_max_stack_bytes,
        arbitrary_stack_mem0_proved,
        refinement_proof_kind,
        independent_kernel_verified,
        zen5_prot_none_calls,
        cpuid_fallback,
        portable_encodings_verified,
        vendor_nan_payload_free,
    } = parts;
    let CanonicalCandidateSigningParts {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        exec_text_len,
        target_isa,
        perf,
        fuel_bound,
        callee_contract_id,
    } = base;
    let PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    } = perf;
    let CpuidFallbackTarget {
        isa_required_mask,
        fallback_spec_id,
        fallback_impl_cert_blake3,
    } = cpuid_fallback;

    let mut msg = Vec::with_capacity(
        SPEC_MARKET_LEAF_ASM_SIG_DOMAIN.len() + 1 + 32 * 9 + 1 + 32 + 4 + 4 + 3 + 8 + 8 + 2,
    );
    msg.extend_from_slice(SPEC_MARKET_LEAF_ASM_SIG_DOMAIN.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(spec_id.as_bytes());
    msg.extend_from_slice(contract_id);
    msg.extend_from_slice(abi_id);
    msg.extend_from_slice(artifact_blake3);
    msg.extend_from_slice(exec_text_blake3);
    msg.extend_from_slice(proof_table_blake3);
    msg.push(target_isa.wire_byte());
    msg.extend_from_slice(&exec_text_len.to_le_bytes());
    msg.extend_from_slice(&consumer_measured_latency_ns.to_le_bytes());
    msg.extend_from_slice(&code_bytes.to_le_bytes());
    msg.extend_from_slice(&peak_stack_bytes.to_le_bytes());
    msg.extend_from_slice(&fuel_bound.to_le_bytes());
    msg.extend_from_slice(callee_contract_id);
    msg.extend_from_slice(&red_zone_bytes.to_le_bytes());
    msg.extend_from_slice(&abi_max_stack_bytes.to_le_bytes());
    msg.push(u8::from(arbitrary_stack_mem0_proved));
    msg.push(refinement_proof_kind.wire_byte());
    msg.push(u8::from(independent_kernel_verified));
    msg.extend_from_slice(&zen5_prot_none_calls.to_le_bytes());
    msg.extend_from_slice(&isa_required_mask.to_le_bytes());
    msg.extend_from_slice(fallback_spec_id.as_bytes());
    msg.extend_from_slice(&fallback_impl_cert_blake3);
    msg.push(u8::from(portable_encodings_verified));
    msg.push(u8::from(vendor_nan_payload_free));
    msg
}

/// Deterministically reconstruct the exact canonical LMS/HSS signing message
/// (`noble-spec-market-leaf-asm-sig/v1`) for a leaf-assembly candidate.
pub fn canonical_leaf_asm_signing_message(
    replay_evidence: &VerifiedReplayEvidence,
    target_isa: TargetIsa,
    consumer_perf: ConsumerMeasuredPerf,
    fuel_bound: u64,
    callee_contract: &RefinementCalleeContract,
    leaf_asm: &LeafAsmEvidenceInput,
) -> Result<Vec<u8>, SpecMarketError> {
    let VerifiedReplayEvidence {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        exec_text_len,
        max_symbol_stack_bound: _,
        replayed_symbol_count: _,
        statement_bound: _,
        code_bound: _,
        nld1_replayed: _,
        observed_isas: _,
    } = replay_evidence;
    let LeafAsmEvidenceInput {
        red_zone_bytes,
        abi_max_stack_bytes,
        arbitrary_stack_mem0_proved,
        refinement_proof_kind,
        independent_kernel_verified,
        zen5_prot_none_calls,
        cpuid_fallback,
        portable_encodings_verified,
        vendor_nan_payload_free,
    } = *leaf_asm;
    let cpuid_fallback = cpuid_fallback.ok_or_else(|| {
        SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
            "cannot build leaf-asm signing message without CpuidFallbackTarget",
        )
    })?;
    let code_bytes = derive_verified_code_bytes(*exec_text_len)?;
    let ConsumerMeasuredPerf {
        consumer_measured_latency_ns,
        peak_stack_bytes,
    } = consumer_perf;
    let perf = PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    };
    let callee_contract_id = callee_contract.canonical_contract_id().map_err(|e| {
        SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!("canonicalize callee_contract: {e}"),
        )
    })?;
    Ok(canonical_leaf_asm_signing_message_from_parts(
        CanonicalLeafAsmSigningParts {
            base: CanonicalCandidateSigningParts {
                spec_id: *spec_id,
                contract_id,
                abi_id,
                artifact_blake3,
                exec_text_blake3,
                proof_table_blake3,
                exec_text_len: *exec_text_len,
                target_isa,
                perf,
                fuel_bound,
                callee_contract_id: &callee_contract_id,
            },
            red_zone_bytes,
            abi_max_stack_bytes,
            arbitrary_stack_mem0_proved,
            refinement_proof_kind,
            independent_kernel_verified,
            zen5_prot_none_calls,
            cpuid_fallback,
            portable_encodings_verified,
            vendor_nan_payload_free,
        },
    ))
}

fn compute_candidate_cert_blake3(
    spec_id: FrozenSpecId,
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    exec_text_blake3: &[u8; 32],
    proof_table_blake3: &[u8; 32],
    target_isa: TargetIsa,
    perf: PerfMetric,
    fuel_bound: u64,
    statement_bound: bool,
    code_bound: bool,
    nld1_replayed: bool,
    replayed_symbol_count: usize,
    auth_kind: CandidateAuthKind,
    origin: &CandidateOrigin,
    callee_contract_id: &[u8; 32],
    upgrade_cert_blake3: Option<[u8; 32]>,
) -> [u8; 32] {
    let PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    } = perf;
    let mut hasher = blake3::Hasher::new();
    hasher.update(SPEC_MARKET_CERT_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(spec_id.as_bytes());
    hasher.update(contract_id);
    hasher.update(abi_id);
    hasher.update(artifact_blake3);
    hasher.update(exec_text_blake3);
    hasher.update(proof_table_blake3);
    hasher.update(&[target_isa.wire_byte()]);
    hasher.update(&consumer_measured_latency_ns.to_le_bytes());
    hasher.update(&code_bytes.to_le_bytes());
    hasher.update(&peak_stack_bytes.to_le_bytes());
    hasher.update(&fuel_bound.to_le_bytes());
    hasher.update(&[
        u8::from(statement_bound),
        u8::from(code_bound),
        u8::from(nld1_replayed),
    ]);
    hasher.update(&(replayed_symbol_count as u64).to_le_bytes());
    hasher.update(&[auth_kind.wire_byte()]);
    hasher.update(&[origin.wire_byte()]);
    match origin {
        CandidateOrigin::PureNssa => {}
        CandidateOrigin::VerifiedLeafAsm(binding) => {
            hasher.update(binding.binding_blake3());
        }
    }
    hasher.update(callee_contract_id);
    match upgrade_cert_blake3 {
        Some(cert_id) => {
            hasher.update(&[1u8]);
            hasher.update(&cert_id);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }
    *hasher.finalize().as_bytes()
}

/// Checks whether a raw 56-byte SP 800-208 LMS public key matches the forbidden CI dev key.
pub fn is_forbidden_dev_lms_pubkey(pubkey: &LmsPublicKey) -> bool {
    let digest = *blake3::hash(&pubkey.to_bytes()).as_bytes();
    ct_root_eq(&digest, &DEV_CI_LMS_PUBKEY_BLAKE3)
}

/// Sole constructor for [`VerifiedCandidateCert`].
///
/// Fail-closed admission enforces ALL invariants before minting a certificate:
/// 1. `statement_bound == true`, `code_bound == true` AND `nld1_replayed == true` from
///    [`VerifiedReplayEvidence`],
/// 2. Exact constant-time `spec_id`, `contract_id`, and `abi_id` equality,
/// 3. Target ISA consistency with replayed `.npkg` v3 proof entries (when present),
/// 4. Verified `code_bytes` derived strictly from `.npkg` v3 `exec_text_len` (never self-reported),
///    `peak_stack_bytes >= max_symbol_stack_bound`, and exact match against
///    `callee_contract.max_stack_bytes` / `callee_contract.max_insn_bound`,
/// 5. Non-dev LMS/HSS signature verification over the internally reconstructed canonical message
///    ([`canonical_candidate_signing_message_from_parts`], rejecting `DEV_CI_LMS_PUBKEY_BLAKE3`
///    with `E_RELEASE_DEV_KEY_FORBIDDEN` and rejecting any signature replay/metric forgery with
///    `E_MARKET_AUTH_FAILED`) or pinned-spec constant-time digest binding,
/// 6. When replacing an `incumbent`, strict monotonic non-widening subtype verification via
///    [`VerifiedNstoUpgradeCert::prove`] (`candidate.peak_stack_bytes <= incumbent.peak_stack_bytes`,
///    `candidate.fuel_bound <= incumbent.fuel_bound`, contravariant inputs, covariant outputs).
pub fn admit_candidate(
    incumbent: Option<&VerifiedCandidateCert>,
    input: CandidateAdmissionInput<'_>,
) -> Result<VerifiedCandidateCert, SpecMarketError> {
    let CandidateAdmissionInput {
        expected_spec_id,
        expected_contract_id,
        expected_abi_id,
        target_isa,
        consumer_perf,
        fuel_bound,
        callee_contract,
        replay_evidence,
        auth,
    } = input;

    let VerifiedReplayEvidence {
        spec_id: ev_spec_id,
        contract_id: ev_contract_id,
        abi_id: ev_abi_id,
        artifact_blake3: ev_artifact_blake3,
        exec_text_blake3: ev_exec_text_blake3,
        proof_table_blake3: ev_proof_table_blake3,
        exec_text_len: ev_exec_text_len,
        max_symbol_stack_bound: ev_max_symbol_stack_bound,
        replayed_symbol_count: ev_replayed_symbol_count,
        statement_bound: ev_statement_bound,
        code_bound: ev_code_bound,
        nld1_replayed: ev_nld1_replayed,
        observed_isas: ev_observed_isas,
    } = replay_evidence;

    if !*ev_nld1_replayed {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::Nld1NotReplayed,
            "candidate refused: embedded NLD1 proof was not live-replayed by NoStdLeanKernel",
        ));
    }
    if !*ev_statement_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::StatementUnbound,
            "candidate refused: consumer-owned statement binding (statement_bound == true) is mandatory",
        ));
    }
    if !*ev_code_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::CodeUnbound,
            "candidate refused: theorems must be bound to the exact candidate bytes and the consumer's pinned definitions (code_bound == true)",
        ));
    }

    if !ct_root_eq(ev_spec_id.as_bytes(), expected_spec_id.as_bytes()) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::SpecIdMismatch,
            format!(
                "candidate spec_id {} != expected frozen spec_id {}",
                ev_spec_id.to_hex(),
                expected_spec_id.to_hex()
            ),
        ));
    }
    if !ct_root_eq(ev_contract_id, &expected_contract_id) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractOrAbiMismatch,
            format!(
                "candidate contract_id {} != expected {}",
                encode_hex_lower(ev_contract_id),
                encode_hex_lower(&expected_contract_id)
            ),
        ));
    }
    if !ct_root_eq(ev_abi_id, &expected_abi_id) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractOrAbiMismatch,
            format!(
                "candidate abi_id {} != expected {}",
                encode_hex_lower(ev_abi_id),
                encode_hex_lower(&expected_abi_id)
            ),
        ));
    }

    if !ev_observed_isas.is_empty() && !ev_observed_isas.contains(&target_isa) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::IsaMismatch,
            format!(
                "candidate proof entries do not cover requested target ISA `{}`",
                target_isa.as_str()
            ),
        ));
    }

    // Bind `code_bytes` strictly from verified `.npkg` v3 `exec_text_len` (never self-reported!).
    let code_bytes = derive_verified_code_bytes(*ev_exec_text_len)?;
    let ConsumerMeasuredPerf {
        consumer_measured_latency_ns,
        peak_stack_bytes,
    } = consumer_perf;
    let perf = PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    };

    if peak_stack_bytes < *ev_max_symbol_stack_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::StackBelowProven,
            format!(
                "candidate claimed peak_stack_bytes ({peak_stack_bytes}) < proven symbol stack bound ({ev_max_symbol_stack_bound})"
            ),
        ));
    }
    if callee_contract.max_stack_bytes != peak_stack_bytes as u64
        || callee_contract.max_insn_bound != fuel_bound
    {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!(
                "callee_contract bounds (stack={}, insn={}) must match candidate metrics (peak_stack_bytes={}, fuel_bound={})",
                callee_contract.max_stack_bytes,
                callee_contract.max_insn_bound,
                peak_stack_bytes,
                fuel_bound
            ),
        ));
    }

    let callee_contract_id = callee_contract.canonical_contract_id().map_err(|e| {
        SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!("canonicalize callee_contract: {e}"),
        )
    })?;

    // Reconstruct the canonical domain-separated signing message strictly inside `admit_candidate`
    // from verified digests, ISA, verified `code_bytes`, consumer-measured latency, stack bound,
    // `fuel_bound`, and `callee_contract_id`. Never trust an arbitrary caller-supplied message!
    let canonical_signing_message = canonical_candidate_signing_message_from_parts(
        CanonicalCandidateSigningParts {
            spec_id: *ev_spec_id,
            contract_id: ev_contract_id,
            abi_id: ev_abi_id,
            artifact_blake3: ev_artifact_blake3,
            exec_text_blake3: ev_exec_text_blake3,
            proof_table_blake3: ev_proof_table_blake3,
            exec_text_len: *ev_exec_text_len,
            target_isa,
            perf,
            fuel_bound,
            callee_contract_id: &callee_contract_id,
        },
    );

    let auth_kind = match auth {
        CandidateAuthProof::PinnedLmsSignature { pubkey, signature } => {
            enforce_release_lms_key_custody(pubkey, ReleaseKeyCustodyProfile::ProductionRelease)
                .map_err(|e| {
                    SpecMarketError::new(SpecMarketErrorKind::DevKeyForbidden, e.message)
                })?;
            verify_lms_signature(pubkey, signature, &canonical_signing_message).map_err(|e| {
                SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    format!("LMS signature verification over canonical candidate message failed: {e}"),
                )
            })?;
            CandidateAuthKind::ProductionLmsSignature
        }
        CandidateAuthProof::PinnedHssSignature { pubkey, signature } => {
            enforce_release_hss_key_custody(pubkey, ReleaseKeyCustodyProfile::ProductionRelease)
                .map_err(|e| {
                    SpecMarketError::new(SpecMarketErrorKind::DevKeyForbidden, e.message)
                })?;
            verify_hss_signature(pubkey, &canonical_signing_message, signature).map_err(|e| {
                SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    format!("HSS signature verification over canonical candidate message failed: {e}"),
                )
            })?;
            CandidateAuthKind::ProductionHssSignature
        }
        CandidateAuthProof::PinnedSpecProofReplay {
            expected_spec_id: pinned_spec,
            expected_artifact_blake3: pinned_artifact,
        } => {
            if !ct_root_eq(pinned_spec.as_bytes(), ev_spec_id.as_bytes()) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::SpecIdMismatch,
                    "pinned-spec auth expected_spec_id mismatch",
                ));
            }
            if !ct_root_eq(&pinned_artifact, ev_artifact_blake3) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    "pinned-spec auth expected_artifact_blake3 mismatch",
                ));
            }
            CandidateAuthKind::PinnedSpecProofReplay
        }
    };

    let upgrade_cert_blake3 = match incumbent {
        Some(inc) => {
            if !ct_root_eq(inc.spec_id().as_bytes(), ev_spec_id.as_bytes()) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::SpecIdMismatch,
                    "candidate spec_id disagrees with incumbent spec_id",
                ));
            }
            if inc.target_isa() != target_isa {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::IsaMismatch,
                    format!(
                        "candidate ISA `{}` != incumbent ISA `{}`",
                        target_isa.as_str(),
                        inc.target_isa().as_str()
                    ),
                ));
            }
            if peak_stack_bytes > inc.peak_stack_bytes() {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::StackWidened,
                    format!(
                        "monotonic stack bound violated: candidate peak_stack_bytes ({peak_stack_bytes}) > incumbent ({})",
                        inc.peak_stack_bytes()
                    ),
                ));
            }
            if fuel_bound > inc.fuel_bound() {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::FuelWidened,
                    format!(
                        "monotonic fuel bound violated: candidate fuel_bound ({fuel_bound}) > incumbent ({})",
                        inc.fuel_bound()
                    ),
                ));
            }
            let upgrade_cert =
                VerifiedNstoUpgradeCert::prove(inc.callee_contract(), &callee_contract).map_err(
                    |e| {
                        SpecMarketError::new(
                            SpecMarketErrorKind::SubtypeVarianceViolation,
                            format!("monotonic non-widening subtype upgrade check failed: {e}"),
                        )
                    },
                )?;
            Some(upgrade_cert.certificate_blake3())
        }
        None => None,
    };

    let origin = CandidateOrigin::PureNssa;
    let cert_blake3 = compute_candidate_cert_blake3(
        *ev_spec_id,
        ev_contract_id,
        ev_abi_id,
        ev_artifact_blake3,
        ev_exec_text_blake3,
        ev_proof_table_blake3,
        target_isa,
        perf,
        fuel_bound,
        *ev_statement_bound,
        *ev_code_bound,
        *ev_nld1_replayed,
        *ev_replayed_symbol_count,
        auth_kind,
        &origin,
        &callee_contract_id,
        upgrade_cert_blake3,
    );

    Ok(VerifiedCandidateCert {
        spec_id: *ev_spec_id,
        contract_id: *ev_contract_id,
        abi_id: *ev_abi_id,
        artifact_blake3: *ev_artifact_blake3,
        exec_text_blake3: *ev_exec_text_blake3,
        proof_table_blake3: *ev_proof_table_blake3,
        target_isa,
        perf,
        fuel_bound,
        statement_bound: *ev_statement_bound,
        code_bound: *ev_code_bound,
        nld1_replayed: *ev_nld1_replayed,
        replayed_symbol_count: *ev_replayed_symbol_count,
        auth_kind,
        origin,
        callee_contract,
        upgrade_cert_blake3,
        cert_blake3,
    })
}

/// Sole constructor for a [`CandidateOrigin::VerifiedLeafAsm`] [`VerifiedCandidateCert`].
///
/// Enforces ALL 4 D4 red-team hard guards fail-closed BEFORE minting a certificate:
/// (a) Zero red-zone (`red_zone_bytes == 0`), concrete `peak_stack_bytes <= abi_max_stack_bytes`,
///     and `arbitrary_stack_mem0_proved == true` (Inv #17).
/// (b) Mandatory runtime `isa_required` CPUID feature mask valid for `target_isa` AND pinned
///     non-zero, non-self baseline fallback `impl_cert` digest for the exact same `spec_id`.
/// (c) Full behavioral refinement against frozen `spec_id` (rejecting tautological
///     `StructuralBytesOnlyNonAdmissible` / `bytes = bytes`), `independent_kernel_verified == true`,
///     AND `zen5_prot_none_calls >= 5_000`, bound inside the domain-separated non-dev SP 800-208
///     LMS/HSS signing message (`noble-spec-market-leaf-asm-sig/v1`).
/// (d) Cross-vendor portability & NaN hygiene (`portable_encodings_verified == true` AND
///     `vendor_nan_payload_free == true`).
pub fn admit_leaf_asm_candidate(
    incumbent: Option<&VerifiedCandidateCert>,
    input: LeafAsmAdmissionInput<'_>,
) -> Result<VerifiedCandidateCert, SpecMarketError> {
    let LeafAsmAdmissionInput {
        expected_spec_id,
        expected_contract_id,
        expected_abi_id,
        target_isa,
        consumer_perf,
        fuel_bound,
        callee_contract,
        replay_evidence,
        leaf_asm,
        auth,
    } = input;

    let VerifiedReplayEvidence {
        spec_id: ev_spec_id,
        contract_id: ev_contract_id,
        abi_id: ev_abi_id,
        artifact_blake3: ev_artifact_blake3,
        exec_text_blake3: ev_exec_text_blake3,
        proof_table_blake3: ev_proof_table_blake3,
        exec_text_len: ev_exec_text_len,
        max_symbol_stack_bound: ev_max_symbol_stack_bound,
        replayed_symbol_count: ev_replayed_symbol_count,
        statement_bound: ev_statement_bound,
        code_bound: ev_code_bound,
        nld1_replayed: ev_nld1_replayed,
        observed_isas: ev_observed_isas,
    } = replay_evidence;

    let LeafAsmEvidenceInput {
        red_zone_bytes,
        abi_max_stack_bytes,
        arbitrary_stack_mem0_proved,
        refinement_proof_kind,
        independent_kernel_verified,
        zen5_prot_none_calls,
        cpuid_fallback,
        portable_encodings_verified,
        vendor_nan_payload_free,
    } = leaf_asm;

    // 1. Live replay & 4-layer identity checks (identical to PureNssa admission).
    if !*ev_nld1_replayed {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::Nld1NotReplayed,
            "leaf-asm candidate refused: embedded NLD1 proof was not live-replayed by NoStdLeanKernel",
        ));
    }
    if !*ev_statement_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::StatementUnbound,
            "leaf-asm candidate refused: consumer-owned statement binding (statement_bound == true) is mandatory",
        ));
    }
    if !*ev_code_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::CodeUnbound,
            "leaf-asm candidate refused: theorems must be bound to the exact candidate bytes and the consumer's pinned definitions (code_bound == true)",
        ));
    }
    if !ct_root_eq(ev_spec_id.as_bytes(), expected_spec_id.as_bytes()) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::SpecIdMismatch,
            format!(
                "leaf-asm candidate spec_id {} != expected frozen spec_id {}",
                ev_spec_id.to_hex(),
                expected_spec_id.to_hex()
            ),
        ));
    }
    if !ct_root_eq(ev_contract_id, &expected_contract_id) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractOrAbiMismatch,
            format!(
                "leaf-asm candidate contract_id {} != expected {}",
                encode_hex_lower(ev_contract_id),
                encode_hex_lower(&expected_contract_id)
            ),
        ));
    }
    if !ct_root_eq(ev_abi_id, &expected_abi_id) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractOrAbiMismatch,
            format!(
                "leaf-asm candidate abi_id {} != expected {}",
                encode_hex_lower(ev_abi_id),
                encode_hex_lower(&expected_abi_id)
            ),
        ));
    }
    if !ev_observed_isas.is_empty() && !ev_observed_isas.contains(&target_isa) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::IsaMismatch,
            format!(
                "leaf-asm candidate proof entries do not cover requested target ISA `{}`",
                target_isa.as_str()
            ),
        ));
    }

    // Bind `code_bytes` strictly from verified `.npkg` v3 `exec_text_len`.
    let code_bytes = derive_verified_code_bytes(*ev_exec_text_len)?;
    let ConsumerMeasuredPerf {
        consumer_measured_latency_ns,
        peak_stack_bytes,
    } = consumer_perf;
    let perf = PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    };

    if peak_stack_bytes < *ev_max_symbol_stack_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::StackBelowProven,
            format!(
                "leaf-asm claimed peak_stack_bytes ({peak_stack_bytes}) < proven symbol stack bound ({ev_max_symbol_stack_bound})"
            ),
        ));
    }
    if callee_contract.max_stack_bytes != peak_stack_bytes as u64
        || callee_contract.max_insn_bound != fuel_bound
    {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!(
                "leaf-asm callee_contract bounds (stack={}, insn={}) must match candidate metrics (peak_stack_bytes={}, fuel_bound={})",
                callee_contract.max_stack_bytes,
                callee_contract.max_insn_bound,
                peak_stack_bytes,
                fuel_bound
            ),
        ));
    }

    // 2. Red-Team Guard (a): ZERO red-zone, concrete peak_stack_bytes <= abi.max_stack_bytes,
    //    and arbitrary_stack_mem0_proved == true (Inv #17).
    if red_zone_bytes != 0 {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmRedZoneForbidden,
            format!(
                "leaf-asm red_zone_bytes must be 0 (got {red_zone_bytes}); red-zone usage is forbidden in Ring-0/unikernel leaf assembly"
            ),
        ));
    }
    if peak_stack_bytes > abi_max_stack_bytes {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmStackExceedsAbi,
            format!(
                "leaf-asm peak_stack_bytes ({peak_stack_bytes}) exceeds abi.max_stack_bytes ({abi_max_stack_bytes})"
            ),
        ));
    }
    if !arbitrary_stack_mem0_proved {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmArbitraryStackMem0Unproved,
            "leaf-asm candidate refused: arbitrary_stack_mem0_proved must be true (Inv #17)",
        ));
    }

    // 3. Red-Team Guard (b): Mandatory runtime `isa_required` CPUID gate + fail-closed baseline
    //    fallback `impl_cert` digest for the exact same frozen `spec_id` (zero SIGILL).
    let cpuid_fallback = cpuid_fallback.ok_or_else(|| {
        SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
            "leaf-asm candidate refused: CpuidFallbackTarget is mandatory (zero SIGILL)",
        )
    })?;
    let valid_isa_mask = valid_cpuid_mask_for_isa(target_isa);
    if valid_isa_mask == 0
        || cpuid_fallback.isa_required_mask() == 0
        || (cpuid_fallback.isa_required_mask() & !valid_isa_mask) != 0
    {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
            format!(
                "leaf-asm CPUID isa_required_mask (0x{:016x}) is invalid for target ISA `{}`",
                cpuid_fallback.isa_required_mask(),
                target_isa.as_str()
            ),
        ));
    }
    if !ct_root_eq(
        cpuid_fallback.fallback_spec_id().as_bytes(),
        ev_spec_id.as_bytes(),
    ) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
            format!(
                "leaf-asm CPUID fallback spec_id {} != candidate frozen spec_id {}",
                cpuid_fallback.fallback_spec_id().to_hex(),
                ev_spec_id.to_hex()
            ),
        ));
    }
    let zero_digest = [0u8; 32];
    if ct_root_eq(cpuid_fallback.fallback_impl_cert_blake3(), &zero_digest)
        || ct_root_eq(cpuid_fallback.fallback_impl_cert_blake3(), ev_artifact_blake3)
    {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
            "leaf-asm CPUID fallback_impl_cert_blake3 must be non-zero and distinct from candidate artifact",
        ));
    }

    // 4. Red-Team Guard (c): Full behavioral refinement against frozen `spec_id`
    //    (rejecting tautological `bytes = bytes`), triple-kernel Lean 4.35 verification,
    //    AND >= 5,000 live Zen 5 PROT_NONE hardware fuzzing calls.
    match refinement_proof_kind {
        RefinementProofKind::BehavioralSpecRefinement => {}
        RefinementProofKind::StructuralBytesOnlyNonAdmissible => {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::LeafAsmTautologicalProof,
                "leaf-asm candidate refused: StructuralBytesOnlyNonAdmissible (bytes = bytes) is tautological and non-admissible",
            ));
        }
    }
    if !independent_kernel_verified {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmKernelUnverified,
            "leaf-asm candidate refused: independent_kernel_verified (triple-kernel Lean 4.35) must be true",
        ));
    }
    if zen5_prot_none_calls < MIN_LEAF_ASM_ZEN5_PROT_NONE_CALLS {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmInsufficientSiliconFuzz,
            format!(
                "leaf-asm candidate refused: zen5_prot_none_calls ({zen5_prot_none_calls}) < required minimum ({MIN_LEAF_ASM_ZEN5_PROT_NONE_CALLS})"
            ),
        ));
    }

    // 5. Red-Team Guard (d): Cross-vendor portability & NaN payload hygiene.
    let portable_encoding =
        PortableEncodingEvidence::new(portable_encodings_verified, vendor_nan_payload_free)?;

    let callee_contract_id = callee_contract.canonical_contract_id().map_err(|e| {
        SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!("canonicalize callee_contract: {e}"),
        )
    })?;

    // 6. Reconstruct canonical domain-separated `noble-spec-market-leaf-asm-sig/v1` message
    //    internally and verify non-dev production LMS or HSS signature.
    let canonical_leaf_sig_msg =
        canonical_leaf_asm_signing_message_from_parts(CanonicalLeafAsmSigningParts {
            base: CanonicalCandidateSigningParts {
                spec_id: *ev_spec_id,
                contract_id: ev_contract_id,
                abi_id: ev_abi_id,
                artifact_blake3: ev_artifact_blake3,
                exec_text_blake3: ev_exec_text_blake3,
                proof_table_blake3: ev_proof_table_blake3,
                exec_text_len: *ev_exec_text_len,
                target_isa,
                perf,
                fuel_bound,
                callee_contract_id: &callee_contract_id,
            },
            red_zone_bytes,
            abi_max_stack_bytes,
            arbitrary_stack_mem0_proved,
            refinement_proof_kind,
            independent_kernel_verified,
            zen5_prot_none_calls,
            cpuid_fallback,
            portable_encodings_verified: portable_encoding.portable_encodings_verified(),
            vendor_nan_payload_free: portable_encoding.vendor_nan_payload_free(),
        });

    let auth_kind = match auth {
        LeafAsmAuthProof::PinnedLmsSignature { pubkey, signature } => {
            enforce_release_lms_key_custody(pubkey, ReleaseKeyCustodyProfile::ProductionRelease)
                .map_err(|e| {
                    SpecMarketError::new(SpecMarketErrorKind::DevKeyForbidden, e.message)
                })?;
            verify_lms_signature(pubkey, signature, &canonical_leaf_sig_msg).map_err(|e| {
                SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    format!(
                        "leaf-asm LMS signature verification over `{SPEC_MARKET_LEAF_ASM_SIG_DOMAIN}` failed: {e}"
                    ),
                )
            })?;
            CandidateAuthKind::ProductionLmsSignature
        }
        LeafAsmAuthProof::PinnedHssSignature { pubkey, signature } => {
            enforce_release_hss_key_custody(pubkey, ReleaseKeyCustodyProfile::ProductionRelease)
                .map_err(|e| {
                    SpecMarketError::new(SpecMarketErrorKind::DevKeyForbidden, e.message)
                })?;
            verify_hss_signature(pubkey, &canonical_leaf_sig_msg, signature).map_err(|e| {
                SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    format!(
                        "leaf-asm HSS signature verification over `{SPEC_MARKET_LEAF_ASM_SIG_DOMAIN}` failed: {e}"
                    ),
                )
            })?;
            CandidateAuthKind::ProductionHssSignature
        }
    };

    // 7. When competing against an incumbent (e.g. PureNssa scalar baseline), enforce exact
    //    frozen spec_id + abi_id + target_isa parity and monotonic non-widening subtype upgrade.
    let upgrade_cert_blake3 = match incumbent {
        Some(inc) => {
            if !ct_root_eq(inc.spec_id().as_bytes(), ev_spec_id.as_bytes()) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::SpecIdMismatch,
                    "leaf-asm candidate spec_id disagrees with incumbent spec_id",
                ));
            }
            if !ct_root_eq(inc.abi_id(), ev_abi_id) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::ContractOrAbiMismatch,
                    "leaf-asm candidate abi_id disagrees with incumbent abi_id",
                ));
            }
            if inc.target_isa() != target_isa {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::IsaMismatch,
                    format!(
                        "leaf-asm candidate ISA `{}` != incumbent ISA `{}`",
                        target_isa.as_str(),
                        inc.target_isa().as_str()
                    ),
                ));
            }
            if peak_stack_bytes > inc.peak_stack_bytes() {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::StackWidened,
                    format!(
                        "leaf-asm monotonic stack bound violated: candidate peak_stack_bytes ({peak_stack_bytes}) > incumbent ({})",
                        inc.peak_stack_bytes()
                    ),
                ));
            }
            if fuel_bound > inc.fuel_bound() {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::FuelWidened,
                    format!(
                        "leaf-asm monotonic fuel bound violated: candidate fuel_bound ({fuel_bound}) > incumbent ({})",
                        inc.fuel_bound()
                    ),
                ));
            }
            let upgrade_cert =
                VerifiedNstoUpgradeCert::prove(inc.callee_contract(), &callee_contract).map_err(
                    |e| {
                        SpecMarketError::new(
                            SpecMarketErrorKind::SubtypeVarianceViolation,
                            format!(
                                "leaf-asm monotonic non-widening subtype upgrade check failed: {e}"
                            ),
                        )
                    },
                )?;
            Some(upgrade_cert.certificate_blake3())
        }
        None => None,
    };

    let binding_blake3 = compute_leaf_asm_binding_blake3(&LeafAsmBindingParts {
        red_zone_bytes,
        abi_max_stack_bytes,
        arbitrary_stack_mem0_proved,
        refinement_proof_kind,
        independent_kernel_verified,
        zen5_prot_none_calls,
        cpuid_fallback: &cpuid_fallback,
        portable_encoding: &portable_encoding,
    });
    let binding = LeafAsmProofBinding {
        red_zone_bytes,
        abi_max_stack_bytes,
        arbitrary_stack_mem0_proved,
        refinement_proof_kind,
        independent_kernel_verified,
        zen5_prot_none_calls,
        cpuid_fallback,
        portable_encoding,
        binding_blake3,
    };
    let origin = CandidateOrigin::VerifiedLeafAsm(binding);

    let cert_blake3 = compute_candidate_cert_blake3(
        *ev_spec_id,
        ev_contract_id,
        ev_abi_id,
        ev_artifact_blake3,
        ev_exec_text_blake3,
        ev_proof_table_blake3,
        target_isa,
        perf,
        fuel_bound,
        *ev_statement_bound,
        *ev_code_bound,
        *ev_nld1_replayed,
        *ev_replayed_symbol_count,
        auth_kind,
        &origin,
        &callee_contract_id,
        upgrade_cert_blake3,
    );

    if ct_root_eq(cpuid_fallback.fallback_impl_cert_blake3(), &cert_blake3) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::LeafAsmMissingCpuidFallback,
            "leaf-asm CPUID fallback_impl_cert_blake3 cannot self-reference candidate cert_blake3",
        ));
    }

    Ok(VerifiedCandidateCert {
        spec_id: *ev_spec_id,
        contract_id: *ev_contract_id,
        abi_id: *ev_abi_id,
        artifact_blake3: *ev_artifact_blake3,
        exec_text_blake3: *ev_exec_text_blake3,
        proof_table_blake3: *ev_proof_table_blake3,
        target_isa,
        perf,
        fuel_bound,
        statement_bound: *ev_statement_bound,
        code_bound: *ev_code_bound,
        nld1_replayed: *ev_nld1_replayed,
        replayed_symbol_count: *ev_replayed_symbol_count,
        auth_kind,
        origin,
        callee_contract,
        upgrade_cert_blake3,
        cert_blake3,
    })
}

/// Content-addressed key for a market slot: `(FrozenSpecId, TargetIsa)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MarketSlotKey {
    pub spec_id: FrozenSpecId,
    pub target_isa: TargetIsa,
}

impl MarketSlotKey {
    pub const fn new(spec_id: FrozenSpecId, target_isa: TargetIsa) -> Self {
        Self {
            spec_id,
            target_isa,
        }
    }
}

/// Bounded rollback history entry retained when a strictly better candidate wins a slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoricalWinner {
    pub generation: u64,
    pub cert: VerifiedCandidateCert,
}

/// Outcome returned when a candidate is admitted into [`SpecMarketIndex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MarketTournamentOutcome {
    InstalledInitial {
        key: MarketSlotKey,
        generation: u64,
        cert_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
    },
    Promoted {
        key: MarketSlotKey,
        old_generation: u64,
        new_generation: u64,
        old_cert_blake3: [u8; 32],
        new_cert_blake3: [u8; 32],
        new_artifact_blake3: [u8; 32],
        upgrade_cert_blake3: [u8; 32],
        evicted_oldest_artifact_blake3: Option<[u8; 32]>,
    },
}

/// Receipt emitted on a bounded atomic rollback inside [`SpecMarketIndex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarketRollbackReceipt {
    pub key: MarketSlotKey,
    pub previous_generation: u64,
    pub restored_from_generation: u64,
    pub new_generation: u64,
    pub rolled_back_artifact_blake3: [u8; 32],
    pub restored_cert_blake3: [u8; 32],
    pub restored_artifact_blake3: [u8; 32],
}

#[derive(Clone, Debug)]
struct MarketSlotEntry {
    objective: SelectionObjective,
    generation: u64,
    winner: VerifiedCandidateCert,
    history: Vec<HistoricalWinner>,
    rejected_count: u64,
}

/// Deterministic bounded-capacity Pareto / Strict-Improvement Superoptimization Market Index.
///
/// Tracks winning [`VerifiedCandidateCert`]s keyed strictly by `(FrozenSpecId, TargetIsa)` with:
/// - Hard capacity bounds (`MAX_MARKET_SLOTS = 256`, `MAX_ROLLBACK_HISTORY_PER_SLOT = 16`),
/// - Strict generation monotonicity (`gen + 1`, overflow fail-closed),
/// - Monotonic non-widening subtype checks via `nsto_subtype_edges`,
/// - Full rollback history of prior verified winners.
#[derive(Clone, Debug)]
pub struct SpecMarketIndex {
    slots: BTreeMap<MarketSlotKey, MarketSlotEntry>,
    max_slots: usize,
    max_rollback_history: usize,
}

impl Default for SpecMarketIndex {
    fn default() -> Self {
        Self::new()
    }
}

impl SpecMarketIndex {
    pub fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            max_slots: MAX_MARKET_SLOTS,
            max_rollback_history: MAX_ROLLBACK_HISTORY_PER_SLOT,
        }
    }

    /// Construct a bounded market index with explicit tighter capacity caps.
    ///
    /// Fails closed with [`E_MARKET_INVALID_CAPACITY`] if `max_slots` or `max_rollback_history`
    /// is `0` or exceeds the global hard maxima (`MAX_MARKET_SLOTS` / `MAX_ROLLBACK_HISTORY_PER_SLOT`)
    /// — never silently widening `0` to global maxima!
    pub fn with_caps(
        max_slots: usize,
        max_rollback_history: usize,
    ) -> Result<Self, SpecMarketError> {
        if max_slots == 0 || max_slots > MAX_MARKET_SLOTS {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::InvalidCapacity,
                format!(
                    "max_slots ({max_slots}) must be in 1..={MAX_MARKET_SLOTS}"
                ),
            ));
        }
        if max_rollback_history == 0 || max_rollback_history > MAX_ROLLBACK_HISTORY_PER_SLOT {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::InvalidCapacity,
                format!(
                    "max_rollback_history ({max_rollback_history}) must be in 1..={MAX_ROLLBACK_HISTORY_PER_SLOT}"
                ),
            ));
        }
        Ok(Self {
            slots: BTreeMap::new(),
            max_slots,
            max_rollback_history,
        })
    }

    pub const fn max_slots(&self) -> usize {
        self.max_slots
    }

    pub const fn max_rollback_history(&self) -> usize {
        self.max_rollback_history
    }

    /// Returns the total number of live references to `artifact_blake3` across ALL slots'
    /// active winners and bounded rollback history entries.
    pub fn artifact_reference_count(&self, artifact_blake3: &[u8; 32]) -> usize {
        let mut count = 0usize;
        for entry in self.slots.values() {
            if ct_root_eq(entry.winner.artifact_blake3(), artifact_blake3) {
                count = count.saturating_add(1);
            }
            for hist in &entry.history {
                if ct_root_eq(hist.cert.artifact_blake3(), artifact_blake3) {
                    count = count.saturating_add(1);
                }
            }
        }
        count
    }

    /// Returns `true` if `artifact_blake3` is currently referenced as the active winner
    /// OR in the rollback history of ANY slot.
    pub fn is_artifact_referenced(&self, artifact_blake3: &[u8; 32]) -> bool {
        self.artifact_reference_count(artifact_blake3) > 0
    }

    /// If promoting a new winner for `(spec_id, target_isa)` would evict the oldest entry from
    /// that slot's bounded rollback history, returns that oldest entry's `artifact_blake3`.
    pub fn slot_oldest_eviction_candidate(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<[u8; 32]> {
        let entry = self.slots.get(&MarketSlotKey::new(spec_id, target_isa))?;
        if entry.history.len() >= self.max_rollback_history {
            entry.history.first().map(|h| *h.cert.artifact_blake3())
        } else {
            None
        }
    }

    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub fn winner(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<&VerifiedCandidateCert> {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| &entry.winner)
    }

    pub fn slot_generation(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> Option<u64> {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.generation)
    }

    pub fn slot_objective(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<SelectionObjective> {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.objective)
    }

    pub fn rollback_depth(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> usize {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.history.len())
            .unwrap_or(0)
    }

    pub fn rejected_count(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> u64 {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.rejected_count)
            .unwrap_or(0)
    }

    /// Compute a canonical domain-separated BLAKE3 digest of a slot's active winner + generation.
    pub fn slot_state_blake3(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<[u8; 32]> {
        let entry = self.slots.get(&MarketSlotKey::new(spec_id, target_isa))?;
        let mut h = blake3::Hasher::new();
        h.update(SPEC_MARKET_SLOT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(spec_id.as_bytes());
        h.update(&[target_isa.wire_byte()]);
        h.update(&entry.generation.to_le_bytes());
        h.update(entry.winner.cert_blake3());
        h.update(&(entry.history.len() as u64).to_le_bytes());
        Some(*h.finalize().as_bytes())
    }

    /// Admit an initial winner for `(FrozenSpecId, TargetIsa)` at generation `1`, OR run a
    /// strict-improvement tournament against the current incumbent and promote to `gen + 1`.
    pub fn register_or_compete(
        &mut self,
        objective: SelectionObjective,
        input: CandidateAdmissionInput<'_>,
    ) -> Result<MarketTournamentOutcome, SpecMarketError> {
        let key = MarketSlotKey::new(input.expected_spec_id, input.target_isa);
        self.register_or_compete_with_admitter(objective, key, |inc| admit_candidate(inc, input))
    }

    /// Admit an initial [`CandidateOrigin::VerifiedLeafAsm`] winner for `(FrozenSpecId, TargetIsa)`
    /// at generation `1`, OR compete directly against an existing incumbent (including a scalar
    /// [`CandidateOrigin::PureNssa`] baseline under the exact same `spec_id` + `contract_id` +
    /// `abi_id`) in Pareto / strict-improvement tournament selection!
    pub fn register_or_compete_leaf_asm(
        &mut self,
        objective: SelectionObjective,
        input: LeafAsmAdmissionInput<'_>,
    ) -> Result<MarketTournamentOutcome, SpecMarketError> {
        let key = MarketSlotKey::new(input.expected_spec_id, input.target_isa);
        self.register_or_compete_with_admitter(objective, key, |inc| {
            admit_leaf_asm_candidate(inc, input)
        })
    }

    fn register_or_compete_with_admitter<F>(
        &mut self,
        objective: SelectionObjective,
        key: MarketSlotKey,
        admit: F,
    ) -> Result<MarketTournamentOutcome, SpecMarketError>
    where
        F: FnOnce(Option<&VerifiedCandidateCert>) -> Result<VerifiedCandidateCert, SpecMarketError>,
    {
        if let Some(existing) = self.slots.get_mut(&key) {
            if existing.objective != objective {
                existing.rejected_count = existing.rejected_count.saturating_add(1);
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::ObjectiveMismatch,
                    format!(
                        "slot objective `{}` cannot be overridden by `{}`",
                        existing.objective.as_str(),
                        objective.as_str()
                    ),
                ));
            }
            let candidate_cert = match admit(Some(&existing.winner)) {
                Ok(cert) => cert,
                Err(err) => {
                    existing.rejected_count = existing.rejected_count.saturating_add(1);
                    return Err(err);
                }
            };

            if ct_root_eq(
                existing.winner.artifact_blake3(),
                candidate_cert.artifact_blake3(),
            ) && ct_root_eq(
                existing.winner.exec_text_blake3(),
                candidate_cert.exec_text_blake3(),
            ) {
                existing.rejected_count = existing.rejected_count.saturating_add(1);
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::DuplicateArtifact,
                    "candidate artifact_blake3 and exec_text_blake3 are identical to current incumbent",
                ));
            }

            if !existing.objective.strictly_improves(
                candidate_cert.perf(),
                candidate_cert.fuel_bound(),
                existing.winner.perf(),
                existing.winner.fuel_bound(),
            ) {
                existing.rejected_count = existing.rejected_count.saturating_add(1);
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::NotStrictlyImproving,
                    format!(
                        "candidate does not strictly improve incumbent under `{}` (cand={:?}/fuel={} vs inc={:?}/fuel={})",
                        existing.objective.as_str(),
                        candidate_cert.perf(),
                        candidate_cert.fuel_bound(),
                        existing.winner.perf(),
                        existing.winner.fuel_bound()
                    ),
                ));
            }

            let old_generation = existing.generation;
            let new_generation = old_generation.checked_add(1).ok_or_else(|| {
                SpecMarketError::new(
                    SpecMarketErrorKind::GenerationOverflow,
                    "slot generation overflow",
                )
            })?;

            let upgrade_cert_blake3 = candidate_cert.upgrade_cert_blake3().ok_or_else(|| {
                SpecMarketError::new(
                    SpecMarketErrorKind::SubtypeVarianceViolation,
                    "missing upgrade_cert_blake3 on incumbent replacement",
                )
            })?;

            let old_cert_blake3 = *existing.winner.cert_blake3();
            let new_cert_blake3 = *candidate_cert.cert_blake3();
            let new_artifact_blake3 = *candidate_cert.artifact_blake3();

            let mut evicted_oldest_artifact_blake3 = None;
            if existing.history.len() >= self.max_rollback_history {
                let evicted = existing.history.remove(0);
                evicted_oldest_artifact_blake3 = Some(*evicted.cert.artifact_blake3());
            }
            let prev_winner = core::mem::replace(&mut existing.winner, candidate_cert);
            existing.history.push(HistoricalWinner {
                generation: old_generation,
                cert: prev_winner,
            });
            existing.generation = new_generation;

            Ok(MarketTournamentOutcome::Promoted {
                key,
                old_generation,
                new_generation,
                old_cert_blake3,
                new_cert_blake3,
                new_artifact_blake3,
                upgrade_cert_blake3,
                evicted_oldest_artifact_blake3,
            })
        } else {
            if self.slots.len() >= self.max_slots {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::CapacityExceeded,
                    format!(
                        "SpecMarketIndex reached hard capacity cap of {} slots",
                        self.max_slots
                    ),
                ));
            }
            let initial_cert = admit(None)?;
            let cert_blake3 = *initial_cert.cert_blake3();
            let artifact_blake3 = *initial_cert.artifact_blake3();
            self.slots.insert(
                key,
                MarketSlotEntry {
                    objective,
                    generation: 1,
                    winner: initial_cert,
                    history: Vec::new(),
                    rejected_count: 0,
                },
            );
            Ok(MarketTournamentOutcome::InstalledInitial {
                key,
                generation: 1,
                cert_blake3,
                artifact_blake3,
            })
        }
    }

    /// Atomically roll back a slot to the most recent prior verified winner in bounded history,
    /// preserving strict generation monotonicity (`gen + 1`).
    pub fn rollback(
        &mut self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Result<MarketRollbackReceipt, SpecMarketError> {
        let key = MarketSlotKey::new(spec_id, target_isa);
        let entry = self.slots.get_mut(&key).ok_or_else(|| {
            SpecMarketError::new(
                SpecMarketErrorKind::SlotNotFound,
                format!(
                    "no market slot registered for ({}, {})",
                    spec_id.to_hex(),
                    target_isa.as_str()
                ),
            )
        })?;
        let prior = entry.history.pop().ok_or_else(|| {
            SpecMarketError::new(
                SpecMarketErrorKind::NoRollbackHistory,
                "cannot rollback slot: rollback history is empty",
            )
        })?;
        let previous_generation = entry.generation;
        let new_generation = previous_generation.checked_add(1).ok_or_else(|| {
            SpecMarketError::new(
                SpecMarketErrorKind::GenerationOverflow,
                "slot generation overflow during rollback",
            )
        })?;
        let restored_cert_blake3 = *prior.cert.cert_blake3();
        let restored_artifact_blake3 = *prior.cert.artifact_blake3();
        let rolled_back_artifact_blake3 = *entry.winner.artifact_blake3();
        entry.winner = prior.cert;
        entry.generation = new_generation;
        Ok(MarketRollbackReceipt {
            key,
            previous_generation,
            restored_from_generation: prior.generation,
            new_generation,
            rolled_back_artifact_blake3,
            restored_cert_blake3,
            restored_artifact_blake3,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};
    use noble_verify_core::npkg_core::{NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, verify_npkg_v3_and_replay_nld1, NpkgV3Auth, NpkgV3BuildInputs,
        NpkgV3BuildSymbol, NpkgV3ReplayPolicy,
    };
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::DeltaCodeBinding;
    use noble_verify_core::pqc_lms::{
        shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        LMS_TREE_HEIGHT,
    };
    use noble_verify_core::vcgen_refine_pipeline::refinements::RefinePrimType;

    use crate::nsto_subtype_edges::parse_canonical_refined_type;

    const D_PBLC: [u8; 2] = [0x80, 0x80];
    const D_MESG: [u8; 2] = [0x81, 0x81];
    const D_LEAF: [u8; 2] = [0x82, 0x82];
    const D_INTR: [u8; 2] = [0x83, 0x83];

    fn shake256_32(input: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        shake256(input, &mut out);
        out
    }

    fn lmots_chain_step(
        tree_i: &[u8; 16],
        q_be: &[u8; 4],
        i: u16,
        j: u8,
        x: &[u8; 32],
    ) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(x);
        shake256_32(&buf)
    }

    fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
        let mut sum: u16 = 0;
        for &b in q_hash {
            sum = sum.wrapping_add(255u16.wrapping_sub(u16::from(b)));
        }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }

    struct MiniH5Signer {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: Vec<[u8; 32]>,
    }

    impl MiniH5Signer {
        fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn new(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let max_leaves: u32 = 32;
            let mut nodes = vec![[0u8; 32]; 64];
            for q in 0..max_leaves {
                let q_be = q.to_be_bytes();
                let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
                kc_in.extend_from_slice(&tree_i);
                kc_in.extend_from_slice(&q_be);
                kc_in.extend_from_slice(&D_PBLC);
                for i in 0..LMOTS_P {
                    let mut tmp = Self::derive_secret(&seed, &tree_i, q, i as u16);
                    for j in 0..255u8 {
                        tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    kc_in.extend_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                leaf_in[16..20].copy_from_slice(&(max_leaves + q).to_be_bytes());
                leaf_in[20..22].copy_from_slice(&D_LEAF);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[(max_leaves + q) as usize] = shake256_32(&leaf_in);
            }
            for r in (1..32usize).rev() {
                let mut intr_in = [0u8; 86];
                intr_in[0..16].copy_from_slice(&tree_i);
                intr_in[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr_in[20..22].copy_from_slice(&D_INTR);
                intr_in[22..54].copy_from_slice(&nodes[2 * r]);
                intr_in[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr_in);
            }
            Self {
                tree_i,
                seed,
                nodes,
            }
        }

        fn dev_ci_default() -> Self {
            let mut tree_i = [0u8; 16];
            for (i, b) in tree_i.iter_mut().enumerate() {
                *b = ((i * 11 + 3) & 0xff) as u8;
            }
            let mut seed = [0u8; 32];
            for (i, b) in seed.iter_mut().enumerate() {
                *b = ((i * 17 + 5) & 0xff) as u8;
            }
            Self::new(tree_i, seed)
        }

        fn public_key(&self) -> LmsPublicKey {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            LmsPublicKey::from_bytes(&raw).expect("valid H5 LMS pubkey")
        }

        fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
            let q_be = q.to_be_bytes();
            let mut q_in = Vec::with_capacity(54 + msg.len());
            q_in.extend_from_slice(&self.tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&D_MESG);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_hash = shake256_32(&q_in);
            let q_cksm = lmots_q_with_cksm(&q_hash);

            let mut sig_bytes = Vec::with_capacity(1292);
            sig_bytes.extend_from_slice(&q_be);
            sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig_bytes.extend_from_slice(&c);
            for (i, &a) in q_cksm.iter().enumerate() {
                let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                sig_bytes.extend_from_slice(&tmp);
            }
            sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_num = (32 + q) as usize;
            for _ in 0..LMS_TREE_HEIGHT {
                let sibling = if node_num % 2 == 1 {
                    node_num - 1
                } else {
                    node_num + 1
                };
                sig_bytes.extend_from_slice(&self.nodes[sibling]);
                node_num /= 2;
            }
            LmsSignature::from_bytes(&sig_bytes).expect("valid H5 LMS signature")
        }
    }

    /// Real Lean 4.35 code-bound fixture: every candidate's theorem is about its exact bytes
    /// against the consumer's pinned specification (audit C1/C2).
    struct TestFixture {
        code: &'static CodeBindFixture,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
        bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    }

    fn build_test_fixture() -> TestFixture {
        let code = CodeBindFixture::get();
        let (expected_stmts, bindings) = code
            .x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "noble_market_kernel")]);
        TestFixture {
            code,
            expected_stmts,
            bindings,
        }
    }

    /// Which consumer bindings the replay of a candidate runs with.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Binding {
        None,
        StatementOnly,
        Full,
    }

    fn make_replayed_evidence(
        fx: &TestFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        stack_bound: u32,
        binding: Binding,
    ) -> (Vec<u8>, VerifiedReplayEvidence) {
        let mut payload = vec![0u8; 64];
        let exec_digest = *blake3::hash(exec_text).as_bytes();
        payload[0..32].copy_from_slice(&exec_digest);
        payload[32..36].copy_from_slice(&stack_bound.to_le_bytes());
        let syms = [NpkgV3BuildSymbol {
            name: "noble_market_kernel",
            exec_offset: 0,
            size_bytes: exec_text.len() as u32,
            stack_bound_bytes: stack_bound,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: *spec_id.as_bytes(),
            target_root: X86_ROOT,
            nld1_bytes: &fx.code.proof_for(exec_text).nld1,
        }];
        let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: *spec_id.as_bytes(),
            contract_id,
            abi_id,
            metadata_bytes: b"{}",
            exec_text_bytes: exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build npkg v3");
        let policy = NpkgV3ReplayPolicy {
            base_checkpoint: &fx.code.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: match binding {
                Binding::None => None,
                Binding::StatementOnly | Binding::Full => Some(&fx.expected_stmts),
            },
            symbol_bindings: match binding {
                Binding::None | Binding::StatementOnly => None,
                Binding::Full => Some(&fx.bindings),
            },
            limits: fx.code.limits,
        };
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*spec_id.as_bytes()),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };
        let view = verify_npkg_v3_and_replay_nld1(&npkg, &auth, &policy).expect("replay v3");
        let evidence = VerifiedReplayEvidence::from_npkg_v3_view(&view);
        (npkg, evidence)
    }

    fn make_contract(
        in_pred: &str,
        out_pred: &str,
        max_stack_bytes: u64,
        max_insn_bound: u64,
    ) -> RefinementCalleeContract {
        RefinementCalleeContract {
            param_types: vec![parse_canonical_refined_type(RefinePrimType::U64, in_pred).unwrap()],
            return_type: parse_canonical_refined_type(RefinePrimType::U64, out_pred).unwrap(),
            max_stack_bytes,
            max_insn_bound,
        }
    }

    #[test]
    fn market_tournament_enforces_subtype_monotonicity_pareto_and_rollback() {
        let fx = build_test_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x42; 32]);
        let contract_id = [0x24; 32];
        let abi_id = [0x99; 32];

        let mut market = SpecMarketIndex::new();

        // v1 baseline: latency 500ns, verified code 64B, stack 128B, fuel 200
        let (_npkg1, ev1) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(64), 128, Binding::Full);
        let c1 = make_contract("self <= 100", "self <= 50", 128, 200);
        let out1 = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 500,
                        peak_stack_bytes: 128,
                    },
                    fuel_bound: 200,
                    callee_contract: c1,
                    replay_evidence: &ev1,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev1.artifact_blake3(),
                    },
                },
            )
            .expect("v1 install");
        assert!(matches!(
            out1,
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: 1,
                cert_blake3: _,
                artifact_blake3: _,
            }
        ));
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));
        assert_eq!(market.winner(spec_id, TargetIsa::X86_64).unwrap().code_bytes(), 64);

        // Negative: unbound statement (`expected_statements: None`) MUST fail closed
        let (_npkg_unbound, ev_unbound) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(32), 64, Binding::None);
        let c_fast = make_contract("self <= 200", "self <= 40", 64, 150);
        let err_unbound = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 200,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev_unbound,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_unbound.artifact_blake3(),
                    },
                },
            )
            .expect_err("unbound replay must be rejected");
        assert_eq!(err_unbound.code, E_MARKET_STATEMENT_UNBOUND);
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));

        // Negative (audit C1/C2): the statement matched, but the replay ran without consumer code
        // bindings, so nothing ties the theorem to these bytes or to the expected definitions.
        let (_npkg_stmt_only, ev_stmt_only) = make_replayed_evidence(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            Binding::StatementOnly,
        );
        assert!(ev_stmt_only.statement_bound() && !ev_stmt_only.code_bound());
        let err_code_unbound = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 200,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev_stmt_only,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_stmt_only.artifact_blake3(),
                    },
                },
            )
            .expect_err("statement-only replay must be rejected");
        assert_eq!(err_code_unbound.code, E_MARKET_CODE_UNBOUND);
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));

        // Negative: widened peak_stack_bytes (256 > 128) rejected fail-closed
        let (_npkg_wide_stack, ev_wide_stack) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 256, Binding::Full);
        let c_wide_stack = make_contract("self <= 200", "self <= 40", 256, 150);
        let err_stack = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 100,
                        peak_stack_bytes: 256,
                    },
                    fuel_bound: 150,
                    callee_contract: c_wide_stack,
                    replay_evidence: &ev_wide_stack,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_wide_stack.artifact_blake3(),
                    },
                },
            )
            .expect_err("widened stack must be rejected");
        assert_eq!(err_stack.code, E_MARKET_STACK_WIDENED);

        // Negative: widened fuel_bound (250 > 200) rejected fail-closed
        let (_npkg_wide_fuel, ev_wide_fuel) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(40), 64, Binding::Full);
        let c_wide_fuel = make_contract("self <= 200", "self <= 40", 64, 250);
        let err_fuel = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 100,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 250,
                    callee_contract: c_wide_fuel,
                    replay_evidence: &ev_wide_fuel,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_wide_fuel.artifact_blake3(),
                    },
                },
            )
            .expect_err("widened fuel must be rejected");
        assert_eq!(err_fuel.code, E_MARKET_FUEL_WIDENED);

        // Negative: weakened subtype variance (covariant output self <= 80 does NOT imply self <= 50)
        let (_npkg_bad_sub, ev_bad_sub) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(36), 64, Binding::Full);
        let c_bad_sub = make_contract("self <= 200", "self <= 80", 64, 150);
        let err_sub = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 150,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_bad_sub,
                    replay_evidence: &ev_bad_sub,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_bad_sub.artifact_blake3(),
                    },
                },
            )
            .expect_err("weakened subtype variance must be rejected");
        assert_eq!(err_sub.code, E_MARKET_SUBTYPE_VARIANCE_VIOLATION);

        // Negative: non-dominating candidate (faster latency 200ns, but larger verified code 80 > 64)
        let (_npkg_nondom, ev_nondom) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(80), 64, Binding::Full);
        let err_nondom = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 200,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev_nondom,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_nondom.artifact_blake3(),
                    },
                },
            )
            .expect_err("non-Pareto-dominating candidate must be rejected");
        assert_eq!(err_nondom.code, E_MARKET_NOT_STRICTLY_IMPROVING);

        // Positive: Pareto-dominating v2 with non-dev production LMS signature over canonical message
        let (_npkg2, ev2) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(32), 64, Binding::Full);
        let v2_perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 200,
            peak_stack_bytes: 64,
        };
        let canonical_msg_v2 = canonical_candidate_signing_message(
            &ev2,
            TargetIsa::X86_64,
            v2_perf,
            150,
            &c_fast,
        )
        .expect("canonical signing message");
        let prod_signer = MiniH5Signer::new([0x31; 16], [0x57; 32]);
        let prod_pk = prod_signer.public_key();
        assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
        let prod_sig = prod_signer.sign(0, [0x12; 32], &canonical_msg_v2);

        // First verify dev-CI key is rejected fail-closed with E_RELEASE_DEV_KEY_FORBIDDEN!
        let dev_signer = MiniH5Signer::dev_ci_default();
        let dev_pk = dev_signer.public_key();
        assert!(is_forbidden_dev_lms_pubkey(&dev_pk));
        let dev_sig = dev_signer.sign(0, [0x34; 32], &canonical_msg_v2);
        let err_dev = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: v2_perf,
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev2,
                    auth: CandidateAuthProof::PinnedLmsSignature {
                        pubkey: &dev_pk,
                        signature: &dev_sig,
                    },
                },
            )
            .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must be rejected");
        assert_eq!(err_dev.code, E_MARKET_DEV_KEY_FORBIDDEN);

        // Now promote with production non-dev LMS key
        let out2 = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: v2_perf,
                    fuel_bound: 150,
                    callee_contract: c_fast,
                    replay_evidence: &ev2,
                    auth: CandidateAuthProof::PinnedLmsSignature {
                        pubkey: &prod_pk,
                        signature: &prod_sig,
                    },
                },
            )
            .expect("v2 promotion");
        match out2 {
            MarketTournamentOutcome::Promoted {
                key: _,
                old_generation,
                new_generation,
                old_cert_blake3: _,
                new_cert_blake3: _,
                new_artifact_blake3: _,
                upgrade_cert_blake3: _,
                evicted_oldest_artifact_blake3: _,
            } => {
                assert_eq!(old_generation, 1);
                assert_eq!(new_generation, 2);
            }
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: _,
                cert_blake3: _,
                artifact_blake3: _,
            } => panic!("expected Promoted"),
        }
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(2));
        assert_eq!(market.rollback_depth(spec_id, TargetIsa::X86_64), 1);
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).unwrap().latency_ns(),
            200
        );
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).unwrap().code_bytes(),
            32
        );

        // Rollback restores v1 winner with strictly monotonic generation (2 -> 3)
        let rb = market
            .rollback(spec_id, TargetIsa::X86_64)
            .expect("rollback");
        assert_eq!(rb.previous_generation, 2);
        assert_eq!(rb.restored_from_generation, 1);
        assert_eq!(rb.new_generation, 3);
        assert_eq!(rb.rolled_back_artifact_blake3, *ev2.artifact_blake3());
        assert_eq!(rb.restored_artifact_blake3, *ev1.artifact_blake3());
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).unwrap().latency_ns(),
            500
        );
        assert_eq!(market.rollback_depth(spec_id, TargetIsa::X86_64), 0);
    }

    #[test]
    fn p0_lms_and_hss_signature_replay_forgery_rejected_fail_closed() {
        let fx = build_test_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x66; 32]);
        let contract_id = [0x77; 32];
        let abi_id = [0x88; 32];

        let (_npkg_a, ev_a) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 64, Binding::Full);
        let (_npkg_b, ev_b) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(40), 64, Binding::Full);
        assert_ne!(ev_a.artifact_blake3(), ev_b.artifact_blake3());

        let perf_a = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 400,
            peak_stack_bytes: 64,
        };
        let contract_a = make_contract("self <= 100", "self <= 50", 64, 200);
        let canonical_a = canonical_candidate_signing_message(
            &ev_a,
            TargetIsa::X86_64,
            perf_a,
            200,
            &contract_a,
        )
        .expect("canonical A");

        // 1. Real production LMS key signs an UNRELATED message -> MUST reject fail-closed!
        let prod_lms = MiniH5Signer::new([0x41; 16], [0x61; 32]);
        let prod_lms_pk = prod_lms.public_key();
        assert!(!is_forbidden_dev_lms_pubkey(&prod_lms_pk));
        let unrelated_sig = prod_lms.sign(0, [0x01; 32], b"unrelated-arbitrary-message");
        let err_unrelated = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &unrelated_sig,
                },
            },
        )
        .expect_err("LMS signature over unrelated message MUST be rejected");
        assert_eq!(err_unrelated.code, E_MARKET_AUTH_FAILED);

        // 2. Real production LMS key signs Candidate A -> replay on Candidate B (different artifact_blake3) MUST fail!
        let sig_a = prod_lms.sign(1, [0x02; 32], &canonical_a);
        let err_cross_artifact = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_b,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &sig_a,
                },
            },
        )
        .expect_err("replaying Candidate A LMS sig on Candidate B MUST fail closed");
        assert_eq!(err_cross_artifact.code, E_MARKET_AUTH_FAILED);

        // 3. Forging consumer_measured_latency_ns = 0 with Candidate A's signature MUST fail!
        let err_forged_latency = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 0,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &sig_a,
                },
            },
        )
        .expect_err("forging latency_ns = 0 under valid Candidate A LMS sig MUST fail closed");
        assert_eq!(err_forged_latency.code, E_MARKET_AUTH_FAILED);

        // 4. Forging fuel_bound = 1 (even updating callee_contract to match) under Candidate A's signature MUST fail!
        let contract_forged_fuel = make_contract("self <= 100", "self <= 50", 64, 1);
        let err_forged_fuel = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 1,
                callee_contract: contract_forged_fuel,
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &sig_a,
                },
            },
        )
        .expect_err("forging fuel_bound = 1 under valid Candidate A LMS sig MUST fail closed");
        assert_eq!(err_forged_fuel.code, E_MARKET_AUTH_FAILED);

        // 5. Real production 2-level HSS signature: positive on exact Candidate A, replay rejected on Candidate B / forged latency!
        let hss_root = MiniH5Signer::new([0x51; 16], [0x71; 32]);
        let hss_child = MiniH5Signer::new([0x52; 16], [0x72; 32]);
        let hss_pk = HssPublicKey::from_top_lms_pubkey(hss_root.public_key());
        let child_pk = hss_child.public_key();
        let sig0 = hss_root.sign(0, [0x03; 32], &child_pk.to_bytes());
        let sig1_a = hss_child.sign(0, [0x04; 32], &canonical_a);
        let hss_sig_a = HssSignature::from_parts(sig0, child_pk, sig1_a).expect("HSS sig A");

        let admitted_hss = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedHssSignature {
                    pubkey: &hss_pk,
                    signature: &hss_sig_a,
                },
            },
        )
        .expect("canonical HSS signature on Candidate A must succeed");
        assert_eq!(admitted_hss.auth_kind(), CandidateAuthKind::ProductionHssSignature);
        assert_eq!(admitted_hss.code_bytes(), 48);

        let err_hss_replay = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a,
                replay_evidence: &ev_b,
                auth: CandidateAuthProof::PinnedHssSignature {
                    pubkey: &hss_pk,
                    signature: &hss_sig_a,
                },
            },
        )
        .expect_err("replaying Candidate A HSS sig on Candidate B MUST fail closed");
        assert_eq!(err_hss_replay.code, E_MARKET_AUTH_FAILED);
    }

    #[test]
    fn market_enforces_bounded_slot_capacity_rejects_zero_caps_and_min_latency_objective() {
        // P1: with_caps(0, _) and with_caps(_, 0) MUST fail closed, never widen to MAX!
        assert_eq!(
            SpecMarketIndex::with_caps(0, 0).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(0, 2).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(2, 0).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(MAX_MARKET_SLOTS + 1, 1)
                .unwrap_err()
                .code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(1, MAX_ROLLBACK_HISTORY_PER_SLOT + 1)
                .unwrap_err()
                .code,
            E_MARKET_INVALID_CAPACITY
        );

        let fx = build_test_fixture();
        let contract_id = [0x11; 32];
        let abi_id = [0x22; 32];
        let mut market = SpecMarketIndex::with_caps(1, 2).expect("valid caps");

        let spec_a = FrozenSpecId::from_bytes([0xaa; 32]);
        let (_n1, ev1) =
            make_replayed_evidence(&fx, spec_a, contract_id, abi_id, &x86_nop_padded(48), 64, Binding::Full);
        let c1 = make_contract("self <= 10", "self <= 10", 64, 100);
        market
            .register_or_compete(
                SelectionObjective::MinLatency,
                CandidateAdmissionInput {
                    expected_spec_id: spec_a,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 400,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 100,
                    callee_contract: c1.clone(),
                    replay_evidence: &ev1,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_a,
                        expected_artifact_blake3: *ev1.artifact_blake3(),
                    },
                },
            )
            .expect("install slot A");

        // Second distinct slot exceeds max_slots=1 -> E_MARKET_CAPACITY_EXCEEDED
        let spec_b = FrozenSpecId::from_bytes([0xbb; 32]);
        let (_n2, ev2) =
            make_replayed_evidence(&fx, spec_b, contract_id, abi_id, &x86_nop_padded(48), 64, Binding::Full);
        let cap_err = market
            .register_or_compete(
                SelectionObjective::MinLatency,
                CandidateAdmissionInput {
                    expected_spec_id: spec_b,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 300,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 100,
                    callee_contract: c1,
                    replay_evidence: &ev2,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_b,
                        expected_artifact_blake3: *ev2.artifact_blake3(),
                    },
                },
            )
            .expect_err("slot capacity cap must fail closed");
        assert_eq!(cap_err.code, E_MARKET_CAPACITY_EXCEEDED);
    }

    #[test]
    fn d4_verified_avx512_leaf_asm_wins_pareto_over_pure_nssa_and_rolls_back() {
        let fx = build_test_fixture();
        // Frozen Layer-1 spec_id (e.g., BLAKE3 compress / Adler-32 kernel), Layer-2 contract_id, Layer-3 abi_id.
        let spec_id = FrozenSpecId::from_bytes(*blake3::hash(b"spec:blake3_compress:v1").as_bytes());
        let contract_id = *blake3::hash(b"contract:blake3_compress:v1").as_bytes();
        let abi_id = *blake3::hash(b"abi:x86_64_sysv_max256:v1").as_bytes();

        let mut market = SpecMarketIndex::new();

        // 1. Install scalar PureNssa baseline at generation 1 (latency 480ns, 96B code, 128B stack, 300 fuel).
        let (_n_scalar, ev_scalar) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(96), 128, Binding::Full);
        let c_scalar = make_contract("self <= 1024", "self <= 4096", 128, 300);
        let out_scalar = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 480,
                        peak_stack_bytes: 128,
                    },
                    fuel_bound: 300,
                    callee_contract: c_scalar,
                    replay_evidence: &ev_scalar,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_scalar.artifact_blake3(),
                    },
                },
            )
            .expect("install PureNssa scalar baseline");
        assert!(matches!(
            out_scalar,
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: 1,
                cert_blake3: _,
                artifact_blake3: _,
            }
        ));
        let scalar_winner = market.winner(spec_id, TargetIsa::X86_64).expect("scalar winner").clone();
        assert_eq!(scalar_winner.origin(), &CandidateOrigin::PureNssa);
        assert!(scalar_winner.leaf_asm_binding().is_none());

        // 2. Build verified AVX-512VL + AVX-512VNNI leaf-asm candidate competing under the EXACT SAME
        //    frozen spec_id + contract_id + abi_id (latency 85ns, 64B code, 64B stack, 120 fuel).
        let (_n_avx512, ev_avx512) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(64), 64, Binding::Full);
        let c_avx512 = make_contract("self <= 2048", "self <= 2048", 64, 120);
        let avx512_perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 85,
            peak_stack_bytes: 64,
        };
        let cpuid_fallback = CpuidFallbackTarget::from_pure_nssa_incumbent(
            CPUID_FEAT_X86_AVX512F | CPUID_FEAT_X86_AVX512VL | CPUID_FEAT_X86_AVX512VNNI,
            &scalar_winner,
        )
        .expect("pin scalar PureNssa baseline as CPUID fallback");

        let leaf_evidence = LeafAsmEvidenceInput {
            red_zone_bytes: 0,
            abi_max_stack_bytes: 256,
            arbitrary_stack_mem0_proved: true,
            refinement_proof_kind: RefinementProofKind::BehavioralSpecRefinement,
            independent_kernel_verified: true,
            zen5_prot_none_calls: 10_000,
            cpuid_fallback: Some(cpuid_fallback),
            portable_encodings_verified: true,
            vendor_nan_payload_free: true,
        };

        // Sign with non-dev production LMS key over `noble-spec-market-leaf-asm-sig/v1`.
        let leaf_sig_msg = canonical_leaf_asm_signing_message(
            &ev_avx512,
            TargetIsa::X86_64,
            avx512_perf,
            120,
            &c_avx512,
            &leaf_evidence,
        )
        .expect("canonical leaf-asm signing message");
        assert!(leaf_sig_msg.starts_with(SPEC_MARKET_LEAF_ASM_SIG_DOMAIN.as_bytes()));

        let prod_signer = MiniH5Signer::new([0xA1; 16], [0xB2; 32]);
        let prod_pk = prod_signer.public_key();
        assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
        let prod_sig = prod_signer.sign(0, [0x7E; 32], &leaf_sig_msg);

        // 3. Compete in Pareto tournament directly against PureNssa incumbent -> PROMOTED to gen 2!
        let out_avx512 = market
            .register_or_compete_leaf_asm(
                SelectionObjective::ParetoDominates,
                LeafAsmAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: avx512_perf,
                    fuel_bound: 120,
                    callee_contract: c_avx512.clone(),
                    replay_evidence: &ev_avx512,
                    leaf_asm: leaf_evidence,
                    auth: LeafAsmAuthProof::PinnedLmsSignature {
                        pubkey: &prod_pk,
                        signature: &prod_sig,
                    },
                },
            )
            .expect("verified AVX-512 leaf-asm must win Pareto tournament over scalar PureNssa");
        match out_avx512 {
            MarketTournamentOutcome::Promoted {
                key,
                old_generation,
                new_generation,
                old_cert_blake3,
                new_cert_blake3,
                new_artifact_blake3,
                upgrade_cert_blake3: _,
                evicted_oldest_artifact_blake3,
            } => {
                assert_eq!(key, MarketSlotKey::new(spec_id, TargetIsa::X86_64));
                assert_eq!(old_generation, 1);
                assert_eq!(new_generation, 2);
                assert_eq!(old_cert_blake3, *scalar_winner.cert_blake3());
                assert_ne!(new_cert_blake3, old_cert_blake3);
                assert_eq!(new_artifact_blake3, *ev_avx512.artifact_blake3());
                assert_eq!(evicted_oldest_artifact_blake3, None);
            }
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: _,
                cert_blake3: _,
                artifact_blake3: _,
            } => panic!("expected Promoted outcome when leaf-asm beats PureNssa"),
        }

        let avx512_winner = market.winner(spec_id, TargetIsa::X86_64).expect("leaf-asm winner");
        assert!(avx512_winner.origin().is_leaf_asm());
        assert_eq!(avx512_winner.latency_ns(), 85);
        assert_eq!(avx512_winner.code_bytes(), 64);
        let binding = avx512_winner.leaf_asm_binding().expect("sealed binding");
        assert_eq!(binding.red_zone_bytes(), 0);
        assert_eq!(binding.abi_max_stack_bytes(), 256);
        assert!(binding.arbitrary_stack_mem0_proved());
        assert_eq!(
            binding.refinement_proof_kind(),
            RefinementProofKind::BehavioralSpecRefinement
        );
        assert!(binding.independent_kernel_verified());
        assert_eq!(binding.zen5_prot_none_calls(), 10_000);
        assert_eq!(
            binding.cpuid_fallback().fallback_impl_cert_blake3(),
            scalar_winner.cert_blake3()
        );
        assert!(binding.portable_encoding().portable_encodings_verified());
        assert!(binding.portable_encoding().vendor_nan_payload_free());

        // Refusing to chain another VerifiedLeafAsm as a CPUID fallback prevents SIGILL loops.
        let chain_err = CpuidFallbackTarget::from_pure_nssa_incumbent(
            CPUID_FEAT_X86_AVX512VL,
            avx512_winner,
        )
        .expect_err("must reject VerifiedLeafAsm as CPUID fallback target");
        assert_eq!(chain_err.code, E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK);

        // 4. Verify 2-level production HSS signature also promotes an even faster leaf-asm (gen 2 -> 3).
        let (_n_avx512_v2, ev_avx512_v2) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 64, Binding::Full);
        let avx512_v2_perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 60,
            peak_stack_bytes: 64,
        };
        let leaf_v2_msg = canonical_leaf_asm_signing_message(
            &ev_avx512_v2,
            TargetIsa::X86_64,
            avx512_v2_perf,
            120,
            &c_avx512,
            &leaf_evidence,
        )
        .expect("leaf v2 msg");
        let hss_root = MiniH5Signer::new([0xC1; 16], [0xD1; 32]);
        let hss_child = MiniH5Signer::new([0xC2; 16], [0xD2; 32]);
        let hss_pk = HssPublicKey::from_top_lms_pubkey(hss_root.public_key());
        let child_pk = hss_child.public_key();
        let sig0 = hss_root.sign(0, [0x11; 32], &child_pk.to_bytes());
        let sig1 = hss_child.sign(0, [0x22; 32], &leaf_v2_msg);
        let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1).expect("HSS sig");

        let out_v2 = market
            .register_or_compete_leaf_asm(
                SelectionObjective::ParetoDominates,
                LeafAsmAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: avx512_v2_perf,
                    fuel_bound: 120,
                    callee_contract: c_avx512,
                    replay_evidence: &ev_avx512_v2,
                    leaf_asm: leaf_evidence,
                    auth: LeafAsmAuthProof::PinnedHssSignature {
                        pubkey: &hss_pk,
                        signature: &hss_sig,
                    },
                },
            )
            .expect("HSS-signed AVX-512 v2 promotes to gen 3");
        assert!(matches!(
            out_v2,
            MarketTournamentOutcome::Promoted {
                key: _,
                old_generation: 2,
                new_generation: 3,
                old_cert_blake3: _,
                new_cert_blake3: _,
                new_artifact_blake3: _,
                upgrade_cert_blake3: _,
                evicted_oldest_artifact_blake3: None,
            }
        ));
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).expect("v2").auth_kind(),
            CandidateAuthKind::ProductionHssSignature
        );

        // 5. Rollback twice cleanly restores scalar PureNssa baseline (gen 3 -> 4 -> 5).
        let _rb1 = market.rollback(spec_id, TargetIsa::X86_64).expect("rb1");
        let rb2 = market.rollback(spec_id, TargetIsa::X86_64).expect("rb2");
        assert_eq!(rb2.new_generation, 5);
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).expect("restored").origin(),
            &CandidateOrigin::PureNssa
        );
    }

    #[test]
    fn d4_leaf_asm_all_red_team_hard_guards_and_sig_tamper_fail_closed() {
        let fx = build_test_fixture();
        let spec_id = FrozenSpecId::from_bytes(*blake3::hash(b"spec:adler32_vnni:v1").as_bytes());
        let other_spec_id =
            FrozenSpecId::from_bytes(*blake3::hash(b"spec:other_kernel:v1").as_bytes());
        let contract_id = *blake3::hash(b"contract:adler32:v1").as_bytes();
        let abi_id = *blake3::hash(b"abi:adler32:v1").as_bytes();
        let baseline_cert_b3 = *blake3::hash(b"cert:adler32:pure_nssa_baseline").as_bytes();

        let (_npkg, ev) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 64, Binding::Full);
        let contract = make_contract("self <= 1000", "self <= 500", 64, 100);
        let perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 90,
            peak_stack_bytes: 64,
        };
        let valid_fallback = CpuidFallbackTarget::new(
            CPUID_FEAT_X86_AVX512VL | CPUID_FEAT_X86_AVX512VNNI,
            spec_id,
            baseline_cert_b3,
        )
        .expect("valid fallback");

        let valid_leaf = LeafAsmEvidenceInput {
            red_zone_bytes: 0,
            abi_max_stack_bytes: 128,
            arbitrary_stack_mem0_proved: true,
            refinement_proof_kind: RefinementProofKind::BehavioralSpecRefinement,
            independent_kernel_verified: true,
            zen5_prot_none_calls: MIN_LEAF_ASM_ZEN5_PROT_NONE_CALLS,
            cpuid_fallback: Some(valid_fallback),
            portable_encodings_verified: true,
            vendor_nan_payload_free: true,
        };

        let prod_signer = MiniH5Signer::new([0xE1; 16], [0xF1; 32]);
        let prod_pk = prod_signer.public_key();
        assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
        let valid_msg = canonical_leaf_asm_signing_message(
            &ev,
            TargetIsa::X86_64,
            perf,
            100,
            &contract,
            &valid_leaf,
        )
        .expect("valid leaf msg");
        let valid_sig = prod_signer.sign(0, [0x44; 32], &valid_msg);

        let submit_with = |leaf_asm: LeafAsmEvidenceInput,
                           perf_override: ConsumerMeasuredPerf,
                           sig: &LmsSignature,
                           pk: &LmsPublicKey| {
            admit_leaf_asm_candidate(
                None,
                LeafAsmAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: perf_override,
                    fuel_bound: 100,
                    callee_contract: contract.clone(),
                    replay_evidence: &ev,
                    leaf_asm,
                    auth: LeafAsmAuthProof::PinnedLmsSignature {
                        pubkey: pk,
                        signature: sig,
                    },
                },
            )
        };

        // Positive sanity: valid leaf-asm candidate admits cleanly.
        let ok_cert = submit_with(valid_leaf, perf, &valid_sig, &prod_pk)
            .expect("valid leaf-asm candidate must admit");
        assert!(ok_cert.origin().is_leaf_asm());

        // Guard (a.1): red_zone_bytes > 0 -> E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN
        let mut bad_rz = valid_leaf;
        bad_rz.red_zone_bytes = 128;
        assert_eq!(
            submit_with(bad_rz, perf, &valid_sig, &prod_pk).unwrap_err().code,
            E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN
        );

        // Guard (a.2): peak_stack_bytes > abi_max_stack_bytes -> E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI
        let mut bad_abi_stack = valid_leaf;
        bad_abi_stack.abi_max_stack_bytes = 32;
        assert_eq!(
            submit_with(bad_abi_stack, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI
        );

        // Guard (a.3): arbitrary_stack_mem0_proved == false -> E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED
        let mut bad_mem0 = valid_leaf;
        bad_mem0.arbitrary_stack_mem0_proved = false;
        assert_eq!(
            submit_with(bad_mem0, perf, &valid_sig, &prod_pk).unwrap_err().code,
            E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED
        );

        // Guard (b.1): missing CpuidFallbackTarget (None) -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        let mut missing_fb = valid_leaf;
        missing_fb.cpuid_fallback = None;
        assert_eq!(
            submit_with(missing_fb, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        );

        // Guard (b.2): empty isa_required_mask (0) & zero fallback digest rejected by private-ctor newtype!
        assert_eq!(
            CpuidFallbackTarget::new(0, spec_id, baseline_cert_b3)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        );
        assert_eq!(
            CpuidFallbackTarget::new(CPUID_FEAT_X86_AVX512VL, spec_id, [0u8; 32])
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        );

        // Guard (b.3): fallback pinned to wrong spec_id -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        let wrong_spec_fb =
            CpuidFallbackTarget::new(CPUID_FEAT_X86_AVX512VL, other_spec_id, baseline_cert_b3)
                .expect("constructible with other_spec_id");
        let mut bad_fb_spec = valid_leaf;
        bad_fb_spec.cpuid_fallback = Some(wrong_spec_fb);
        assert_eq!(
            submit_with(bad_fb_spec, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        );

        // Guard (b.4): cross-ISA CPUID feature mask (Aarch64 NEON bit on X86_64 candidate) -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        let cross_isa_fb =
            CpuidFallbackTarget::new(CPUID_FEAT_AARCH64_NEON, spec_id, baseline_cert_b3)
                .expect("valid aarch64 mask");
        let mut bad_fb_isa = valid_leaf;
        bad_fb_isa.cpuid_fallback = Some(cross_isa_fb);
        assert_eq!(
            submit_with(bad_fb_isa, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        );

        // Guard (b.5): self-referential fallback pointing to own artifact -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        let self_fb = CpuidFallbackTarget::new(
            CPUID_FEAT_X86_AVX512VL,
            spec_id,
            *ev.artifact_blake3(),
        )
        .expect("self artifact digest");
        let mut bad_self_fb = valid_leaf;
        bad_self_fb.cpuid_fallback = Some(self_fb);
        assert_eq!(
            submit_with(bad_self_fb, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
        );

        // Guard (c.1): tautological `bytes = bytes` stub -> E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF
        let mut bad_taut = valid_leaf;
        bad_taut.refinement_proof_kind = RefinementProofKind::StructuralBytesOnlyNonAdmissible;
        assert_eq!(
            submit_with(bad_taut, perf, &valid_sig, &prod_pk).unwrap_err().code,
            E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF
        );

        // Guard (c.2): independent_kernel_verified == false -> E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED
        let mut bad_kernel = valid_leaf;
        bad_kernel.independent_kernel_verified = false;
        assert_eq!(
            submit_with(bad_kernel, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED
        );

        // Guard (c.3): zen5_prot_none_calls < 5_000 (4_999) -> E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ
        let mut bad_fuzz = valid_leaf;
        bad_fuzz.zen5_prot_none_calls = 4_999;
        assert_eq!(
            submit_with(bad_fuzz, perf, &valid_sig, &prod_pk).unwrap_err().code,
            E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ
        );

        // Guard (d.1): portable_encodings_verified == false -> E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING
        let mut bad_port = valid_leaf;
        bad_port.portable_encodings_verified = false;
        assert_eq!(
            submit_with(bad_port, perf, &valid_sig, &prod_pk).unwrap_err().code,
            E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING
        );
        assert_eq!(
            PortableEncodingEvidence::new(false, true).unwrap_err().code,
            E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING
        );

        // Guard (d.2): vendor_nan_payload_free == false -> E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE
        let mut bad_nan = valid_leaf;
        bad_nan.vendor_nan_payload_free = false;
        assert_eq!(
            submit_with(bad_nan, perf, &valid_sig, &prod_pk).unwrap_err().code,
            E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE
        );
        assert_eq!(
            PortableEncodingEvidence::new(true, false).unwrap_err().code,
            E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE
        );

        // LMS Signature Tamper #1: bumping zen5_prot_none_calls (5000 -> 5001) under valid_sig -> E_MARKET_AUTH_FAILED
        let mut tampered_calls = valid_leaf;
        tampered_calls.zen5_prot_none_calls = 5_001;
        assert_eq!(
            submit_with(tampered_calls, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_AUTH_FAILED
        );

        // LMS Signature Tamper #2: swapping fallback_impl_cert_blake3 under valid_sig -> E_MARKET_AUTH_FAILED
        let mut tampered_fb = valid_leaf;
        tampered_fb.cpuid_fallback = Some(
            CpuidFallbackTarget::new(
                CPUID_FEAT_X86_AVX512VL | CPUID_FEAT_X86_AVX512VNNI,
                spec_id,
                *blake3::hash(b"cert:other_fallback").as_bytes(),
            )
            .expect("other fb"),
        );
        assert_eq!(
            submit_with(tampered_fb, perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_AUTH_FAILED
        );

        // LMS Signature Tamper #3: forging latency_ns (90 -> 1) under valid_sig -> E_MARKET_AUTH_FAILED
        let forged_perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 1,
            peak_stack_bytes: 64,
        };
        assert_eq!(
            submit_with(valid_leaf, forged_perf, &valid_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_AUTH_FAILED
        );

        // LMS Signature Tamper #4: cross-domain replay of PureNssa signature (`noble-spec-market-candidate-sig/v1`)
        // onto VerifiedLeafAsm (`noble-spec-market-leaf-asm-sig/v1`) -> E_MARKET_AUTH_FAILED
        let pure_nssa_msg =
            canonical_candidate_signing_message(&ev, TargetIsa::X86_64, perf, 100, &contract)
                .expect("pure nssa msg");
        let pure_nssa_sig = prod_signer.sign(1, [0x55; 32], &pure_nssa_msg);
        assert_eq!(
            submit_with(valid_leaf, perf, &pure_nssa_sig, &prod_pk)
                .unwrap_err()
                .code,
            E_MARKET_AUTH_FAILED
        );

        // Dev-CI LMS key rejected fail-closed with E_MARKET_DEV_KEY_FORBIDDEN!
        let dev_signer = MiniH5Signer::dev_ci_default();
        let dev_pk = dev_signer.public_key();
        let dev_sig = dev_signer.sign(0, [0x66; 32], &valid_msg);
        assert_eq!(
            submit_with(valid_leaf, perf, &dev_sig, &dev_pk)
                .unwrap_err()
                .code,
            E_MARKET_DEV_KEY_FORBIDDEN
        );
    }
}
