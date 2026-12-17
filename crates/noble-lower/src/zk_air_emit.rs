//! Noble v2.0 `.nssa ->` ZK-AIR Execution Proof Backend (Goldilocks STARK).
//!
//! Lowers bounded-loop, fixed-memory consumer-parsed `StoreWorldSsaProgram` kernels into an
//! Algebraic Intermediate Representation (AIR) step machine over the 64-bit Goldilocks prime
//! field (`p = 2^64 - 2^32 + 1 = 0xFFFF_FFFF_0000_0001`), generates execution traces, commits
//! coset low-degree extensions (LDE) via domain-separated BLAKE3 Merkle trees, and produces
//! Fiat-Shamir FRI low-degree execution proofs (`zk_prove`) verifiable by a standalone
//! verifier (`zk_verify`) with zero external cryptographic dependencies beyond `blake3`.
//!
//! ## Honest Soundness & Arithmetic Domain Disclosure
//! All security/soundness parameters are exposed explicitly via [`ZkAirSoundnessParams`]:
//! - Base field: 64-bit Goldilocks (`p = 2^64 - 2^32 + 1`), base-field Fiat-Shamir challenges
//!   (`challenge_field_bits = 64`), with explicit Schwartz-Zippel domain loss
//!   (`schwartz_zippel_domain_loss_bits = ceil(log2(M))` where `M = constraint_count + D + 2 * W`)
//!   subtracted from `64` so `conjectured_soundness_bits = min(64 - ceil(log2(M)), query_proximity_bits)`
//!   (strictly `< 64`, never claiming full 64-bit soundness over a 64-bit base field).
//! - Batched Trace + Composition FRI: every committed trace column `T_c(X)` (including `aux_inv`,
//!   `branch_nz`, registers, memory, and selectors) is degree-bounded `< N` alongside composition
//!   quotient `Q(X)` (`deg < 2*N`) via `(beta_lo_c + beta_hi_c * X^N) * T_c(X)` in FRI layer 0,
//!   preventing rational-pole unbounded-column forgeries.
//! - Arithmetic domain: [`AirArithmeticDomain::GoldilocksExactNonWrapping`]. Every `.nssa` `Add`,
//!   `Sub`, and `Mul` step executed by `generate_air_trace` / `zk_prove` is checked to stay strictly
//!   within `[0, GOLDILOCKS_P)` over `Z` (zero `mod 2^64` wraparound and zero `mod p` reduction),
//!   guaranteeing 100% agreement with `eval_store_world_ssa`; any overflow/underflow fails closed.
//!   The algebraic AIR constraints themselves enforce `F_p` (`mod GOLDILOCKS_P`) step transitions.
//! - Zero-knowledge blinding: `zero_knowledge_blinding = false`. This backend produces
//!   **transparent succinct computational-integrity STARK proofs** (execution correctness),
//!   NOT zero-knowledge witness-hiding proofs (no random trace blinding rows are added).
//!
//! This module lives in `noble-lower` (untrusted codegen/prover side) and obeys
//! `#![forbid(unsafe_code)]` with zero safety `#[allow]` suppressions.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_ssa::nssa_call_ir::{LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    MemRegionClass, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use serde::{Deserialize, Serialize};

/// 64-bit Goldilocks prime modulus: `p = 2^64 - 2^32 + 1 = 0xFFFF_FFFF_0000_0001`.
pub const GOLDILOCKS_P: u64 = 0xFFFF_FFFF_0000_0001;

/// Multiplicative generator `g = 7` of `F_p^*` for the Goldilocks prime.
pub const GOLDILOCKS_GENERATOR: u64 = 7;

/// Primitive `2^32`-th root of unity in `F_p^*`: `7^((p - 1) / 2^32) mod p`.
pub const GOLDILOCKS_TWO_ADIC_ROOT_32: u64 = 1_753_635_133_440_165_772;

/// Coset shift `g = 7` disjoint from any power-of-two trace subgroup `H` (`|H| <= 2^32`).
pub const GOLDILOCKS_COSET_SHIFT: u64 = 7;

/// Default maximum execution steps supported by the bounded-loop AIR trace generator.
pub const DEFAULT_MAX_TRACE_STEPS: usize = 4096;

/// Default maximum fixed memory cells supported by the AIR compiler.
pub const DEFAULT_MAX_MEM_CELLS: usize = 64;

/// Strict per-buffer fixed u64 cell capacity (`16 * 8 = 128` bytes per disjoint buffer argument).
pub const CELLS_PER_BUFFER: usize = 16;

const PROG_DOMAIN: &[u8] = b"noble-zk-air-prog/v1";
const TRANSCRIPT_DOMAIN: &[u8] = b"noble-zk-air-fs/v2";
const MERKLE_LEAF_DOMAIN: &[u8] = b"noble-zk-air-leaf/v1";
const MERKLE_NODE_DOMAIN: &[u8] = b"noble-zk-air-node/v1";

/// Explicit arithmetic domain disclosure for `.nssa ->` Goldilocks AIR execution proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AirArithmeticDomain {
    /// Exact non-wrapping integer arithmetic strictly within `[0, GOLDILOCKS_P)`.
    /// Every `Add`, `Sub`, and `Mul` step MUST satisfy `0 <= result < GOLDILOCKS_P` over `Z`,
    /// eliminating silent `mod 2^64` vs `mod p` divergence against `eval_store_world_ssa`.
    GoldilocksExactNonWrapping,
}

impl AirArithmeticDomain {
    pub const fn tag(self) -> &'static [u8] {
        match self {
            Self::GoldilocksExactNonWrapping => b"GoldilocksExactNonWrapping",
        }
    }
}

// ============================================================================
// Typed Errors (Distinct Fail-Closed Error Codes)
// ============================================================================

/// Distinct fail-closed error codes for AIR compilation, proving, and verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ZkAirError {
    /// Unsupported `.nssa` AST construct (e.g., external call, bitwise op, unbounded memory).
    UnsupportedNssaConstruct(String),
    /// Fixed-memory buffer offset out of per-buffer bounds, misaligned, or base slot mutated.
    BufferOffsetOutOfBounds {
        base: usize,
        byte_offset: u64,
        cells_per_buffer: usize,
        detail: String,
    },
    /// Arithmetic step overflowed/underflowed `[0, GOLDILOCKS_P)` (`mod 2^64` vs `mod p` divergence).
    ArithmeticDomainOverflow {
        step: usize,
        pc: usize,
        op: String,
        lhs: u64,
        rhs: u64,
    },
    /// Deserialized or supplied `AirProgram` failed structural well-formedness validation.
    InvalidAirProgram(String),
    /// Immediate or input value exceeds the Goldilocks field modulus `p`.
    FieldElementOutOfRange { value: u64 },
    /// Invalid soundness configuration (non-power-of-two blowup, blowup < 4, or zero queries).
    InvalidSoundnessParams(String),
    /// Execution did not halt within the bounded step budget or trapped.
    ExecutionFailed(String),
    /// Direct trace algebraic constraint violation detected before/during proving.
    TraceConstraintViolation { row: usize, detail: String },
    /// Claimed `program_blake3` does not match the verifier's compiled AIR program digest.
    ProgramHashMismatch {
        expected: [u8; 32],
        found: [u8; 32],
    },
    /// Public input/output/memory arity or shape does not match the program.
    PublicShapeMismatch(String),
    /// Proof structure malformed (wrong layer count, query count, duplicate queries, or domain size).
    MalformedProofStructure(String),
    /// Fiat-Shamir transcript challenge binding mismatch.
    TranscriptChallengeMismatch {
        expected: [u8; 32],
        found: [u8; 32],
    },
    /// BLAKE3 Merkle authentication path failed root verification.
    MerklePathMismatch {
        tree: String,
        leaf_index: usize,
    },
    /// Opened trace row does not match the FRI layer-0 batched polynomial value `P_batch(x)`.
    CompositionMismatch {
        query_index: usize,
        lde_index: usize,
        expected: u64,
        found: u64,
    },
    /// FRI split-and-fold consistency check failed between consecutive layers.
    FriFoldingMismatch {
        query_index: usize,
        round: usize,
        expected: u64,
        found: u64,
    },
    /// Final FRI constant polynomial check failed (indicates degree >= 2*N / unbounded trace column / invalid quotient).
    FriFinalPolyMismatch {
        query_index: usize,
        expected: u64,
        found: u64,
    },
}

impl ZkAirError {
    /// Stable machine-readable error code string.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::UnsupportedNssaConstruct(_) => "E_ZKAIR_UNSUPPORTED_NSSA",
            Self::BufferOffsetOutOfBounds { .. } => "E_ZKAIR_BUFFER_OOB",
            Self::ArithmeticDomainOverflow { .. } => "E_ZKAIR_ARITH_DOMAIN_OVERFLOW",
            Self::InvalidAirProgram(_) => "E_ZKAIR_INVALID_PROGRAM",
            Self::FieldElementOutOfRange { .. } => "E_ZKAIR_FIELD_RANGE",
            Self::InvalidSoundnessParams(_) => "E_ZKAIR_INVALID_PARAMS",
            Self::ExecutionFailed(_) => "E_ZKAIR_EXEC_FAILED",
            Self::TraceConstraintViolation { .. } => "E_ZKAIR_TRACE_CONSTRAINT",
            Self::ProgramHashMismatch { .. } => "E_ZKAIR_PROGRAM_HASH_MISMATCH",
            Self::PublicShapeMismatch(_) => "E_ZKAIR_PUBLIC_SHAPE_MISMATCH",
            Self::MalformedProofStructure(_) => "E_ZKAIR_MALFORMED_PROOF",
            Self::TranscriptChallengeMismatch { .. } => "E_ZKAIR_TRANSCRIPT_MISMATCH",
            Self::MerklePathMismatch { .. } => "E_ZKAIR_MERKLE_MISMATCH",
            Self::CompositionMismatch { .. } => "E_ZKAIR_COMPOSITION_MISMATCH",
            Self::FriFoldingMismatch { .. } => "E_ZKAIR_FRI_FOLDING_MISMATCH",
            Self::FriFinalPolyMismatch { .. } => "E_ZKAIR_FRI_FINAL_MISMATCH",
        }
    }
}

impl fmt::Display for ZkAirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

impl std::error::Error for ZkAirError {}

// ============================================================================
// Honest Soundness Parameter Disclosure
// ============================================================================

const fn ceil_log2_usize(m: usize) -> u32 {
    if m <= 1 {
        0
    } else {
        usize::BITS - (m - 1).leading_zeros()
    }
}

/// Explicit, brutally honest cryptographic soundness disclosure for a ZK-AIR proof.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkAirSoundnessParams {
    /// Prime field name (`"Goldilocks"`).
    pub field_name: String,
    /// Prime field modulus (`2^64 - 2^32 + 1`).
    pub field_modulus: u64,
    /// Bit width of the base field (`64`).
    pub field_bits: u32,
    /// Bit width of Fiat-Shamir random challenges (`64` — base field, no extension field).
    pub challenge_field_bits: u32,
    /// Explicit arithmetic domain binding (`GoldilocksExactNonWrapping`).
    pub arithmetic_domain: AirArithmeticDomain,
    /// Reed-Solomon LDE blowup factor `D / N` (power of two, `>= 4`).
    pub blowup_factor: usize,
    /// Number of strictly distinct FRI query openings per proof.
    pub num_queries: usize,
    /// FRI folding factor per round (`2` = radix-2 split-and-fold).
    pub fri_folding_factor: usize,
    /// Cryptographic hash function used for Merkle trees & Fiat-Shamir (`"BLAKE3-256"`).
    pub hash_function: String,
    /// Honest zero-knowledge disclosure: `false` (transparent computational-integrity STARK,
    /// no witness-hiding blinding rows).
    pub zero_knowledge_blinding: bool,
    /// Conjectured FRI query proximity bits (`num_queries * log2(blowup_factor / 2)` for rate 1/4).
    pub query_proximity_bits: u32,
    /// Exact Schwartz-Zippel domain loss bits (`ceil(log2(M))`) subtracted from `challenge_field_bits`.
    pub schwartz_zippel_domain_loss_bits: u32,
    /// Honest overall conjectured soundness bits
    /// (`min(challenge_field_bits - schwartz_zippel_domain_loss_bits, query_proximity_bits)`).
    pub conjectured_soundness_bits: u32,
}

impl ZkAirSoundnessParams {
    /// Construct validated soundness parameters with honest Schwartz-Zippel bit-security accounting.
    ///
    /// Uses conservative domain-size loss `ceil(log2(blowup_factor * DEFAULT_MAX_TRACE_STEPS))`
    /// prior to binding to a specific `(AirProgram, trace_len)`. During proving/verification,
    /// [`Self::for_proof`] computes the exact `M = constraint_count + D + 2 * trace_width` loss.
    pub fn new(blowup_factor: usize, num_queries: usize) -> Result<Self, ZkAirError> {
        let default_domain_m = blowup_factor.saturating_mul(DEFAULT_MAX_TRACE_STEPS);
        Self::with_domain_m(blowup_factor, num_queries, default_domain_m)
    }

    /// Construct exact soundness parameters bound to a concrete `(prog, trace_len)` proof instance.
    pub fn for_proof(
        blowup_factor: usize,
        num_queries: usize,
        prog: &AirProgram,
        trace_len: usize,
    ) -> Result<Self, ZkAirError> {
        let d = trace_len.checked_mul(blowup_factor).ok_or_else(|| {
            ZkAirError::InvalidSoundnessParams("LDE domain size overflow".to_string())
        })?;
        if num_queries > d {
            return Err(ZkAirError::InvalidSoundnessParams(format!(
                "num_queries ({num_queries}) exceeds LDE domain size ({d}); distinct queries impossible"
            )));
        }
        let m_total = prog
            .constraint_count()
            .saturating_add(d)
            .saturating_add(prog.trace_width().saturating_mul(2));
        Self::with_domain_m(blowup_factor, num_queries, m_total)
    }

    fn with_domain_m(
        blowup_factor: usize,
        num_queries: usize,
        domain_m: usize,
    ) -> Result<Self, ZkAirError> {
        if !blowup_factor.is_power_of_two() || !(4..=64).contains(&blowup_factor) {
            return Err(ZkAirError::InvalidSoundnessParams(format!(
                "blowup_factor must be a power of two in 4..=64, got {blowup_factor}"
            )));
        }
        if num_queries == 0 || num_queries > 256 {
            return Err(ZkAirError::InvalidSoundnessParams(format!(
                "num_queries must be in 1..=256, got {num_queries}"
            )));
        }
        let bits_per_query = (blowup_factor / 2).trailing_zeros();
        let query_proximity_bits = (num_queries as u32).saturating_mul(bits_per_query);
        let challenge_field_bits = 64u32;
        let schwartz_zippel_domain_loss_bits = ceil_log2_usize(domain_m.max(2));
        let effective_challenge_bits =
            challenge_field_bits.saturating_sub(schwartz_zippel_domain_loss_bits);
        let conjectured_soundness_bits = query_proximity_bits.min(effective_challenge_bits);
        Ok(Self {
            field_name: "Goldilocks".to_string(),
            field_modulus: GOLDILOCKS_P,
            field_bits: 64,
            challenge_field_bits,
            arithmetic_domain: AirArithmeticDomain::GoldilocksExactNonWrapping,
            blowup_factor,
            num_queries,
            fri_folding_factor: 2,
            hash_function: "BLAKE3-256".to_string(),
            zero_knowledge_blinding: false,
            query_proximity_bits,
            schwartz_zippel_domain_loss_bits,
            conjectured_soundness_bits,
        })
    }

    /// Standard parameters: blowup = 8 (rate 1/4, 2 bits/query), 40 distinct queries (80 proximity bits,
    /// honestly capped below 64 bits by `challenge_field_bits - schwartz_zippel_domain_loss_bits`).
    pub fn standard() -> Self {
        let loss = ceil_log2_usize(8 * DEFAULT_MAX_TRACE_STEPS);
        Self {
            field_name: "Goldilocks".to_string(),
            field_modulus: GOLDILOCKS_P,
            field_bits: 64,
            challenge_field_bits: 64,
            arithmetic_domain: AirArithmeticDomain::GoldilocksExactNonWrapping,
            blowup_factor: 8,
            num_queries: 40,
            fri_folding_factor: 2,
            hash_function: "BLAKE3-256".to_string(),
            zero_knowledge_blinding: false,
            query_proximity_bits: 80,
            schwartz_zippel_domain_loss_bits: loss,
            conjectured_soundness_bits: 64u32.saturating_sub(loss),
        }
    }

    fn validate(&self) -> Result<(), ZkAirError> {
        let Self {
            field_name,
            field_modulus,
            field_bits,
            challenge_field_bits,
            arithmetic_domain,
            blowup_factor,
            num_queries,
            fri_folding_factor,
            hash_function,
            zero_knowledge_blinding,
            query_proximity_bits,
            schwartz_zippel_domain_loss_bits,
            conjectured_soundness_bits,
        } = self;
        let expected = Self::new(*blowup_factor, *num_queries)?;
        if field_name != &expected.field_name
            || *field_modulus != expected.field_modulus
            || *field_bits != expected.field_bits
            || *challenge_field_bits != expected.challenge_field_bits
            || *arithmetic_domain != AirArithmeticDomain::GoldilocksExactNonWrapping
            || *fri_folding_factor != expected.fri_folding_factor
            || hash_function != &expected.hash_function
            || *zero_knowledge_blinding != expected.zero_knowledge_blinding
            || *query_proximity_bits != expected.query_proximity_bits
            || *schwartz_zippel_domain_loss_bits == 0
            || *conjectured_soundness_bits
                != (*query_proximity_bits).min(
                    (*challenge_field_bits).saturating_sub(*schwartz_zippel_domain_loss_bits),
                )
        {
            return Err(ZkAirError::InvalidSoundnessParams(
                "soundness parameter fields are inconsistent with canonical Goldilocks STARK disclosure"
                    .to_string(),
            ));
        }
        Ok(())
    }

    fn validate_for_proof(&self, prog: &AirProgram, trace_len: usize) -> Result<(), ZkAirError> {
        let expected = Self::for_proof(self.blowup_factor, self.num_queries, prog, trace_len)?;
        if self != &expected {
            return Err(ZkAirError::InvalidSoundnessParams(format!(
                "proof soundness_params mismatch: expected loss={} bits conjectured={} bits, got loss={} bits conjectured={} bits",
                expected.schwartz_zippel_domain_loss_bits,
                expected.conjectured_soundness_bits,
                self.schwartz_zippel_domain_loss_bits,
                self.conjectured_soundness_bits
            )));
        }
        Ok(())
    }
}

// ============================================================================
// Goldilocks Field Arithmetic (p = 2^64 - 2^32 + 1)
// ============================================================================

/// Canonical element of the 64-bit Goldilocks prime field `F_p` (`0 <= val < GOLDILOCKS_P`).
/// Deserialization enforces `< GOLDILOCKS_P` fail-closed so `sub`/`neg` can never underflow.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(try_from = "u64")]
pub struct Goldilocks(u64);

impl TryFrom<u64> for Goldilocks {
    type Error = ZkAirError;

    fn try_from(v: u64) -> Result<Self, Self::Error> {
        Self::try_from_canonical(v)
    }
}

impl Goldilocks {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const TWO: Self = Self(2);

    /// Construct from a canonical integer strictly `< GOLDILOCKS_P`.
    pub const fn try_from_canonical(v: u64) -> Result<Self, ZkAirError> {
        if v < GOLDILOCKS_P {
            Ok(Self(v))
        } else {
            Err(ZkAirError::FieldElementOutOfRange { value: v })
        }
    }

    /// Reduce an arbitrary `u64` modulo `GOLDILOCKS_P`.
    pub const fn from_u64_mod(v: u64) -> Self {
        if v >= GOLDILOCKS_P {
            Self(v - GOLDILOCKS_P)
        } else {
            Self(v)
        }
    }

    /// Canonical `u64` representative in `0..GOLDILOCKS_P`.
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub const fn add(self, rhs: Self) -> Self {
        let sum = (self.0 as u128) + (rhs.0 as u128);
        let p = GOLDILOCKS_P as u128;
        Self(if sum >= p { (sum - p) as u64 } else { sum as u64 })
    }

    pub const fn sub(self, rhs: Self) -> Self {
        if self.0 >= rhs.0 {
            Self(self.0 - rhs.0)
        } else {
            Self(GOLDILOCKS_P - (rhs.0 - self.0))
        }
    }

    pub const fn neg(self) -> Self {
        if self.0 == 0 {
            Self::ZERO
        } else {
            Self(GOLDILOCKS_P - self.0)
        }
    }

    pub const fn mul(self, rhs: Self) -> Self {
        let prod = (self.0 as u128) * (rhs.0 as u128);
        Self((prod % (GOLDILOCKS_P as u128)) as u64)
    }

    pub const fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul(base);
            }
            base = base.mul(base);
            exp >>= 1;
        }
        acc
    }

    /// Multiplicative inverse via Fermat's Little Theorem (`a^(p - 2) mod p`).
    pub const fn inv(self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(self.pow(GOLDILOCKS_P - 2))
        }
    }

    /// Returns a primitive `n`-th root of unity in `F_p^*` for power-of-two `n` (`1 <= n <= 2^32`).
    pub fn primitive_root_of_unity(n: usize) -> Result<Self, ZkAirError> {
        if !n.is_power_of_two() {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "NTT size {n} must be a power of two"
            )));
        }
        let log_n = n.trailing_zeros();
        if log_n > 32 {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "NTT size 2^{log_n} exceeds Goldilocks two-adicity 2^32"
            )));
        }
        let shift = 32 - log_n;
        let exp = 1u64 << shift;
        Ok(Self(GOLDILOCKS_TWO_ADIC_ROOT_32).pow(exp))
    }

    pub fn to_le_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }
}

// ============================================================================
// Goldilocks Radix-2 NTT & Coset LDE
// ============================================================================

fn bit_reverse_permute(buf: &mut [Goldilocks]) {
    let n = buf.len();
    let log_n = n.trailing_zeros();
    for i in 0..n {
        let j = (i as u32).reverse_bits().wrapping_shr(32 - log_n) as usize;
        if i < j {
            buf.swap(i, j);
        }
    }
}

/// In-place forward radix-2 Cooley-Tukey NTT over the Goldilocks field.
pub fn ntt_forward(values: &mut [Goldilocks]) -> Result<(), ZkAirError> {
    let n = values.len();
    if n <= 1 {
        return Ok(());
    }
    let root = Goldilocks::primitive_root_of_unity(n)?;
    bit_reverse_permute(values);

    let mut half = 1usize;
    while half < n {
        let step = half * 2;
        let w_step = root.pow((n / step) as u64);
        let mut start = 0usize;
        while start < n {
            let mut w = Goldilocks::ONE;
            for k in 0..half {
                let u = values[start + k];
                let v = values[start + k + half].mul(w);
                values[start + k] = u.add(v);
                values[start + k + half] = u.sub(v);
                w = w.mul(w_step);
            }
            start += step;
        }
        half = step;
    }
    Ok(())
}

/// In-place inverse radix-2 NTT over the Goldilocks field (interpolates evaluations -> coeffs).
pub fn ntt_inverse(values: &mut [Goldilocks]) -> Result<(), ZkAirError> {
    let n = values.len();
    if n <= 1 {
        return Ok(());
    }
    let root = Goldilocks::primitive_root_of_unity(n)?;
    let inv_root = root
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("root of unity not invertible".into()))?;
    bit_reverse_permute(values);

    let mut half = 1usize;
    while half < n {
        let step = half * 2;
        let w_step = inv_root.pow((n / step) as u64);
        let mut start = 0usize;
        while start < n {
            let mut w = Goldilocks::ONE;
            for k in 0..half {
                let u = values[start + k];
                let v = values[start + k + half].mul(w);
                values[start + k] = u.add(v);
                values[start + k + half] = u.sub(v);
                w = w.mul(w_step);
            }
            start += step;
        }
        half = step;
    }

    let inv_n = Goldilocks::from_u64_mod(n as u64)
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("n not invertible".into()))?;
    for slot in values.iter_mut() {
        *slot = slot.mul(inv_n);
    }
    Ok(())
}

/// Coset Low-Degree Extension: interpolates `col` (length `N`) on `{omega_N^i}` and evaluates
/// on the shifted coset `{g * omega_D^j}` of length `D = N * blowup`.
pub fn coset_lde(col: &[Goldilocks], blowup: usize) -> Result<Vec<Goldilocks>, ZkAirError> {
    let n = col.len();
    if !n.is_power_of_two() || !blowup.is_power_of_two() {
        return Err(ZkAirError::MalformedProofStructure(
            "coset_lde requires power-of-two column length and blowup".to_string(),
        ));
    }
    let mut coeffs = col.to_vec();
    ntt_inverse(&mut coeffs)?;

    let d = n.checked_mul(blowup).ok_or_else(|| {
        ZkAirError::MalformedProofStructure("LDE domain size overflow".to_string())
    })?;
    let mut evals = vec![Goldilocks::ZERO; d];
    let shift = Goldilocks(GOLDILOCKS_COSET_SHIFT);
    let mut shift_pow = Goldilocks::ONE;
    for (dst, &c) in evals.iter_mut().zip(coeffs.iter()) {
        *dst = c.mul(shift_pow);
        shift_pow = shift_pow.mul(shift);
    }
    ntt_forward(&mut evals)?;
    Ok(evals)
}

// ============================================================================
// Domain-Separated BLAKE3 Merkle Tree
// ============================================================================

fn hash_merkle_leaf(index: usize, payload: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(MERKLE_LEAF_DOMAIN);
    hasher.update(&(index as u64).to_le_bytes());
    hasher.update(payload);
    *hasher.finalize().as_bytes()
}

fn hash_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(MERKLE_NODE_DOMAIN);
    hasher.update(left);
    hasher.update(right);
    *hasher.finalize().as_bytes()
}

/// Complete binary BLAKE3 Merkle tree over a power-of-two number of leaves.
#[derive(Clone, Debug)]
struct MerkleTree {
    num_leaves: usize,
    /// `nodes[1]` is the root; leaves occupy `nodes[num_leaves .. 2 * num_leaves]`.
    nodes: Vec<[u8; 32]>,
}

impl MerkleTree {
    fn from_leaf_hashes(leaves: Vec<[u8; 32]>) -> Result<Self, ZkAirError> {
        let n = leaves.len();
        if n == 0 || !n.is_power_of_two() {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "MerkleTree leaf count {n} must be a non-zero power of two"
            )));
        }
        let mut nodes = vec![[0u8; 32]; 2 * n];
        nodes[n..2 * n].copy_from_slice(&leaves);
        for i in (1..n).rev() {
            nodes[i] = hash_merkle_node(&nodes[2 * i], &nodes[2 * i + 1]);
        }
        Ok(Self {
            num_leaves: n,
            nodes,
        })
    }

    fn root(&self) -> [u8; 32] {
        self.nodes[1]
    }

    fn open(&self, leaf_index: usize) -> Result<Vec<[u8; 32]>, ZkAirError> {
        if leaf_index >= self.num_leaves {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "Merkle open index {leaf_index} >= {}",
                self.num_leaves
            )));
        }
        let depth = self.num_leaves.trailing_zeros() as usize;
        let mut path = Vec::with_capacity(depth);
        let mut cur = self.num_leaves + leaf_index;
        while cur > 1 {
            path.push(self.nodes[cur ^ 1]);
            cur >>= 1;
        }
        Ok(path)
    }
}

fn verify_merkle_path(
    tree_name: &str,
    root: &[u8; 32],
    num_leaves: usize,
    leaf_index: usize,
    leaf_payload: &[u8],
    siblings: &[[u8; 32]],
) -> Result<(), ZkAirError> {
    if num_leaves == 0 || !num_leaves.is_power_of_two() || leaf_index >= num_leaves {
        return Err(ZkAirError::MerklePathMismatch {
            tree: tree_name.to_string(),
            leaf_index,
        });
    }
    let expected_depth = num_leaves.trailing_zeros() as usize;
    if siblings.len() != expected_depth {
        return Err(ZkAirError::MerklePathMismatch {
            tree: tree_name.to_string(),
            leaf_index,
        });
    }
    let mut cur = hash_merkle_leaf(leaf_index, leaf_payload);
    let mut idx = leaf_index;
    for sib in siblings {
        if (idx & 1) == 0 {
            cur = hash_merkle_node(&cur, sib);
        } else {
            cur = hash_merkle_node(sib, &cur);
        }
        idx >>= 1;
    }
    if &cur != root {
        return Err(ZkAirError::MerklePathMismatch {
            tree: tree_name.to_string(),
            leaf_index,
        });
    }
    Ok(())
}

// ============================================================================
// Deterministic BLAKE3 Fiat-Shamir Transcript
// ============================================================================

struct FiatShamirTranscript {
    state: [u8; 32],
    counter: u64,
}

impl FiatShamirTranscript {
    fn new() -> Self {
        let h = blake3::hash(TRANSCRIPT_DOMAIN);
        Self {
            state: *h.as_bytes(),
            counter: 0,
        }
    }

    fn absorb_bytes(&mut self, tag: &[u8], data: &[u8]) {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"absorb:");
        hasher.update(&self.state);
        hasher.update(&(tag.len() as u64).to_le_bytes());
        hasher.update(tag);
        hasher.update(&(data.len() as u64).to_le_bytes());
        hasher.update(data);
        self.state = *hasher.finalize().as_bytes();
    }

    fn absorb_u64(&mut self, tag: &[u8], v: u64) {
        self.absorb_bytes(tag, &v.to_le_bytes());
    }

    fn absorb_field_slice(&mut self, tag: &[u8], vals: &[Goldilocks]) {
        let mut bytes = Vec::with_capacity(vals.len() * 8);
        for v in vals {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        self.absorb_bytes(tag, &bytes);
    }

    fn squeeze_bytes(&mut self, label: &[u8]) -> [u8; 32] {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"squeeze:");
        hasher.update(&self.state);
        hasher.update(&self.counter.to_le_bytes());
        hasher.update(label);
        self.counter = self.counter.wrapping_add(1);
        let out = *hasher.finalize().as_bytes();
        self.state = out;
        out
    }

    fn squeeze_field(&mut self, label: &[u8]) -> Goldilocks {
        // Rejection-free canonical sampling with retry on >= P (probability 2^-32).
        for attempt in 0u64..16 {
            let mut hasher = blake3::Hasher::new();
            hasher.update(&self.squeeze_bytes(label));
            hasher.update(&attempt.to_le_bytes());
            let bytes = *hasher.finalize().as_bytes();
            let mut raw = [0u8; 8];
            raw.copy_from_slice(&bytes[0..8]);
            let v = u64::from_le_bytes(raw);
            if v < GOLDILOCKS_P {
                return Goldilocks(v);
            }
        }
        Goldilocks::ONE
    }

    fn squeeze_usize_mod(&mut self, label: &[u8], modulus: usize) -> usize {
        let bytes = self.squeeze_bytes(label);
        let mut raw = [0u8; 8];
        raw.copy_from_slice(&bytes[0..8]);
        (u64::from_le_bytes(raw) as usize) % modulus
    }

    fn finalize_digest(&self) -> [u8; 32] {
        self.state
    }
}

// ============================================================================
// AIR Step Machine IR & `.nssa -> AIR` Compiler
// ============================================================================

/// Atomic step-machine instructions lowered from bounded-loop fixed-memory `.nssa` kernels.
/// Matches `NobleZkAirSem.ZkAirInstr` in `verification/gpu-lower/proofs/NobleZkAirSem.lean`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AirInstr {
    SetConst { dst: usize, imm: u64 },
    Copy { dst: usize, src: usize },
    Add { dst: usize, lhs: usize, rhs: usize },
    Sub { dst: usize, lhs: usize, rhs: usize },
    Mul { dst: usize, lhs: usize, rhs: usize },
    Eq { dst: usize, lhs: usize, rhs: usize },
    Ne { dst: usize, lhs: usize, rhs: usize },
    MemLoad { dst: usize, cell: usize },
    MemStore { cell: usize, src: usize },
    JumpIfZero { cond: usize, target_pc: usize },
    Jump { target_pc: usize },
    Halt { ret_slot: usize },
}

/// Compiled deterministic AIR step program bound to the consumer-parsed `.nssa` AST hash.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AirProgram {
    pub fn_name: String,
    pub arity: usize,
    pub num_regs: usize,
    pub mem_cells: usize,
    pub ret_slot: usize,
    pub halt_pc: usize,
    pub instrs: Vec<AirInstr>,
    pub nssa_ssa_blake3: String,
    pub program_blake3: [u8; 32],
}

impl AirProgram {
    /// Total trace matrix width: `[pc, step_idx, aux_inv, branch_nz, regs..., mem..., sels...]`.
    pub fn trace_width(&self) -> usize {
        4 + self.num_regs + self.mem_cells + self.instrs.len()
    }

    /// Exact total number of algebraic AIR constraints combined via `alpha_seed` powers.
    pub fn constraint_count(&self) -> usize {
        let nr = self.num_regs;
        let nm = self.mem_cells;
        let ni = self.instrs.len();
        // Group A: ni boolean selector constraints + sum=1 + pc_weighted=pc
        let group_a = ni.saturating_add(2);
        // Group B: step_idx increment + per-instruction constraints
        let mut group_b = 1usize;
        for ins in &self.instrs {
            let per_ins = match *ins {
                AirInstr::SetConst { .. }
                | AirInstr::Copy { .. }
                | AirInstr::Add { .. }
                | AirInstr::Sub { .. }
                | AirInstr::Mul { .. }
                | AirInstr::MemLoad { .. } => 2usize.saturating_add(nr.saturating_sub(1)).saturating_add(nm),
                AirInstr::Eq { .. } | AirInstr::Ne { .. } => {
                    4usize.saturating_add(nr.saturating_sub(1)).saturating_add(nm)
                }
                AirInstr::MemStore { .. } => 2usize.saturating_add(nr).saturating_add(nm.saturating_sub(1)),
                AirInstr::JumpIfZero { .. } => 4usize.saturating_add(nr).saturating_add(nm),
                AirInstr::Jump { .. } | AirInstr::Halt { .. } => 1usize.saturating_add(nr).saturating_add(nm),
            };
            group_b = group_b.saturating_add(per_ins);
        }
        // Group C: pc + step + nr regs + nm mem
        let group_c = 2usize.saturating_add(nr).saturating_add(nm);
        // Group D: halt_pc + ret_slot + nm final_mem
        let group_d = 2usize.saturating_add(nm);
        group_a
            .saturating_add(group_b)
            .saturating_add(group_c)
            .saturating_add(group_d)
    }

    /// Recompute the canonical domain-separated BLAKE3 digest binding the `.nssa` source hash
    /// and the exact lowered AIR instruction schedule.
    pub fn recompute_program_blake3(&self) -> [u8; 32] {
        let Self {
            fn_name,
            arity,
            num_regs,
            mem_cells,
            ret_slot,
            halt_pc,
            instrs,
            nssa_ssa_blake3,
            program_blake3: _,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(PROG_DOMAIN);
        h.update(&(fn_name.len() as u64).to_le_bytes());
        h.update(fn_name.as_bytes());
        h.update(&(*arity as u64).to_le_bytes());
        h.update(&(*num_regs as u64).to_le_bytes());
        h.update(&(*mem_cells as u64).to_le_bytes());
        h.update(&(*ret_slot as u64).to_le_bytes());
        h.update(&(*halt_pc as u64).to_le_bytes());
        h.update(&(nssa_ssa_blake3.len() as u64).to_le_bytes());
        h.update(nssa_ssa_blake3.as_bytes());
        h.update(&(instrs.len() as u64).to_le_bytes());
        for ins in instrs {
            match *ins {
                AirInstr::SetConst { dst, imm } => {
                    h.update(&[1u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&imm.to_le_bytes());
                }
                AirInstr::Copy { dst, src } => {
                    h.update(&[2u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(src as u64).to_le_bytes());
                }
                AirInstr::Add { dst, lhs, rhs } => {
                    h.update(&[3u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Sub { dst, lhs, rhs } => {
                    h.update(&[4u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Mul { dst, lhs, rhs } => {
                    h.update(&[5u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Eq { dst, lhs, rhs } => {
                    h.update(&[6u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Ne { dst, lhs, rhs } => {
                    h.update(&[7u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::MemLoad { dst, cell } => {
                    h.update(&[8u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(cell as u64).to_le_bytes());
                }
                AirInstr::MemStore { cell, src } => {
                    h.update(&[9u8]);
                    h.update(&(cell as u64).to_le_bytes());
                    h.update(&(src as u64).to_le_bytes());
                }
                AirInstr::JumpIfZero { cond, target_pc } => {
                    h.update(&[10u8]);
                    h.update(&(cond as u64).to_le_bytes());
                    h.update(&(target_pc as u64).to_le_bytes());
                }
                AirInstr::Jump { target_pc } => {
                    h.update(&[11u8]);
                    h.update(&(target_pc as u64).to_le_bytes());
                }
                AirInstr::Halt { ret_slot } => {
                    h.update(&[12u8]);
                    h.update(&(ret_slot as u64).to_le_bytes());
                }
            }
        }
        *h.finalize().as_bytes()
    }
}

/// Fail-closed structural & canonical well-formedness validator for [`AirProgram`].
///
/// Must be called before execution, proving, or verification (including on deserialized programs)
/// so out-of-bounds register/memory/PC indices, non-canonical immediates, or non-halting `halt_pc`
/// can never panic or slip through.
pub fn validate_air_program(prog: &AirProgram) -> Result<(), ZkAirError> {
    let AirProgram {
        fn_name: _,
        arity,
        num_regs,
        mem_cells,
        ret_slot,
        halt_pc,
        instrs,
        nssa_ssa_blake3: _,
        program_blake3: _,
    } = prog;

    let ni = instrs.len();
    if ni == 0 {
        return Err(ZkAirError::InvalidAirProgram(
            "AirProgram instruction schedule must be non-empty".to_string(),
        ));
    }
    if (ni as u64) >= GOLDILOCKS_P {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram length {ni} exceeds Goldilocks modulus"
        )));
    }
    if *num_regs == 0 {
        return Err(ZkAirError::InvalidAirProgram(
            "AirProgram must have at least 1 register slot".to_string(),
        ));
    }
    if *arity > *num_regs {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram arity ({arity}) exceeds num_regs ({num_regs})"
        )));
    }
    if *ret_slot >= *num_regs {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram ret_slot ({ret_slot}) >= num_regs ({num_regs})"
        )));
    }
    if *mem_cells > DEFAULT_MAX_MEM_CELLS {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram mem_cells ({mem_cells}) exceeds DEFAULT_MAX_MEM_CELLS ({DEFAULT_MAX_MEM_CELLS})"
        )));
    }
    if *halt_pc >= ni {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram halt_pc ({halt_pc}) >= instrs.len() ({ni})"
        )));
    }
    if instrs[*halt_pc] != (AirInstr::Halt { ret_slot: *ret_slot }) {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram instrs[halt_pc={halt_pc}] is {:?}, expected Halt {{ ret_slot: {ret_slot} }}",
            instrs[*halt_pc]
        )));
    }

    for (k, ins) in instrs.iter().enumerate() {
        let check_reg = |r: usize, role: &str| -> Result<(), ZkAirError> {
            if r >= *num_regs {
                Err(ZkAirError::InvalidAirProgram(format!(
                    "instr[{k}] {role} register {r} >= num_regs ({num_regs})"
                )))
            } else {
                Ok(())
            }
        };
        let check_mem = |c: usize| -> Result<(), ZkAirError> {
            if c >= *mem_cells {
                Err(ZkAirError::InvalidAirProgram(format!(
                    "instr[{k}] memory cell {c} >= mem_cells ({mem_cells})"
                )))
            } else {
                Ok(())
            }
        };
        let check_fallthrough = || -> Result<(), ZkAirError> {
            if k + 1 >= ni {
                Err(ZkAirError::InvalidAirProgram(format!(
                    "instr[{k}] falls through past end of program (len={ni})"
                )))
            } else {
                Ok(())
            }
        };
        let check_target = |tgt: usize| -> Result<(), ZkAirError> {
            if tgt >= ni {
                Err(ZkAirError::InvalidAirProgram(format!(
                    "instr[{k}] jump target {tgt} >= instrs.len() ({ni})"
                )))
            } else {
                Ok(())
            }
        };

        match *ins {
            AirInstr::SetConst { dst, imm } => {
                check_reg(dst, "dst")?;
                check_fallthrough()?;
                let _ = Goldilocks::try_from_canonical(imm)?;
            }
            AirInstr::Copy { dst, src } => {
                check_reg(dst, "dst")?;
                check_reg(src, "src")?;
                check_fallthrough()?;
            }
            AirInstr::Add { dst, lhs, rhs }
            | AirInstr::Sub { dst, lhs, rhs }
            | AirInstr::Mul { dst, lhs, rhs }
            | AirInstr::Eq { dst, lhs, rhs }
            | AirInstr::Ne { dst, lhs, rhs } => {
                check_reg(dst, "dst")?;
                check_reg(lhs, "lhs")?;
                check_reg(rhs, "rhs")?;
                check_fallthrough()?;
            }
            AirInstr::MemLoad { dst, cell } => {
                check_reg(dst, "dst")?;
                check_mem(cell)?;
                check_fallthrough()?;
            }
            AirInstr::MemStore { cell, src } => {
                check_mem(cell)?;
                check_reg(src, "src")?;
                check_fallthrough()?;
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                check_reg(cond, "cond")?;
                check_target(target_pc)?;
                check_fallthrough()?;
            }
            AirInstr::Jump { target_pc } => {
                check_target(target_pc)?;
            }
            AirInstr::Halt { ret_slot } => {
                check_reg(ret_slot, "ret_slot")?;
            }
        }
    }

    Ok(())
}

/// Recursively collects EVERY register slot written anywhere inside `stmt` so constant
/// propagation and immutable-buffer-base checks never retain stale values across branches/loops.
fn collect_mutated_slots(stmt: &StoreWorldStmt, out: &mut BTreeSet<usize>) {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { .. } => {}
        StoreWorldStmt::SetConst { dst, .. }
        | StoreWorldStmt::Copy { dst, .. }
        | StoreWorldStmt::BinOp { dst, .. }
        | StoreWorldStmt::Load { dst, .. }
        | StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => {
            out.insert(*dst);
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            collect_mutated_slots(then_body, out);
            collect_mutated_slots(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot,
            body,
        } => {
            out.insert(*iter_slot);
            collect_mutated_slots(body, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            collect_mutated_slots(a, out);
            collect_mutated_slots(b, out);
        }
    }
}

struct AirBuilder {
    arity: usize,
    num_regs: usize,
    mem_cells: usize,
    instrs: Vec<AirInstr>,
    const_slots: BTreeMap<usize, u64>,
    ever_mutated_slots: BTreeSet<usize>,
    loop_break_patches: Vec<Vec<usize>>,
}

impl AirBuilder {
    fn alloc_tmp_reg(&mut self) -> usize {
        let idx = self.num_regs;
        self.num_regs += 1;
        idx
    }

    fn resolve_fixed_mem_cell(&mut self, base: usize, idx: usize) -> Result<usize, ZkAirError> {
        // Strict per-buffer isolation:
        // 1. `base` must be an unmodified parameter slot (< arity, never written anywhere).
        // 2. `idx` must be a statically known constant byte offset (invalidated across mutated
        //    slots in branches and loops).
        // 3. `byte_off % 8 == 0` and `byte_off / 8 < CELLS_PER_BUFFER` so `buf_i` NEVER aliases `buf_{i+1}`.
        if base >= self.arity || self.ever_mutated_slots.contains(&base) {
            return Err(ZkAirError::BufferOffsetOutOfBounds {
                base,
                byte_offset: 0,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: format!(
                    "buffer base slot {base} must be an unmodified parameter (< arity {})",
                    self.arity
                ),
            });
        }
        let byte_off = self.const_slots.get(&idx).copied().ok_or_else(|| {
            ZkAirError::UnsupportedNssaConstruct(format!(
                "dynamic memory offset in slot {idx} is not supported in fixed-memory ZK-AIR"
            ))
        })?;
        if (byte_off % 8) != 0 {
            return Err(ZkAirError::BufferOffsetOutOfBounds {
                base,
                byte_offset: byte_off,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: format!(
                    "memory offset {byte_off} must be 8-byte aligned for fixed-memory u64 AIR cells"
                ),
            });
        }
        let cell_in_buf = byte_off / 8;
        if cell_in_buf >= (CELLS_PER_BUFFER as u64) {
            return Err(ZkAirError::BufferOffsetOutOfBounds {
                base,
                byte_offset: byte_off,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: format!(
                    "buffer {base} byte offset {byte_off} (cell {cell_in_buf}) >= CELLS_PER_BUFFER ({CELLS_PER_BUFFER}); rejected to prevent cross-buffer aliasing"
                ),
            });
        }
        let cell = base
            .checked_mul(CELLS_PER_BUFFER)
            .and_then(|b| b.checked_add(cell_in_buf as usize))
            .ok_or_else(|| ZkAirError::BufferOffsetOutOfBounds {
                base,
                byte_offset: byte_off,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: "fixed-memory cell index arithmetic overflow".to_string(),
            })?;
        if cell >= DEFAULT_MAX_MEM_CELLS {
            return Err(ZkAirError::BufferOffsetOutOfBounds {
                base,
                byte_offset: byte_off,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: format!("fixed-memory cell {cell} exceeds limit {DEFAULT_MAX_MEM_CELLS}"),
            });
        }
        if cell + 1 > self.mem_cells {
            self.mem_cells = cell + 1;
        }
        Ok(cell)
    }

    fn lower_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), ZkAirError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                let _ = Goldilocks::try_from_canonical(*imm)?;
                self.ever_mutated_slots.insert(*dst);
                self.const_slots.insert(*dst, *imm);
                self.instrs.push(AirInstr::SetConst {
                    dst: *dst,
                    imm: *imm,
                });
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                self.ever_mutated_slots.insert(*dst);
                if let Some(&v) = self.const_slots.get(src) {
                    self.const_slots.insert(*dst, v);
                } else {
                    self.const_slots.remove(dst);
                }
                self.instrs.push(AirInstr::Copy {
                    dst: *dst,
                    src: *src,
                });
                Ok(())
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                self.ever_mutated_slots.insert(*dst);
                self.const_slots.remove(dst);
                let ins = match op {
                    ScalarBinOp::Add => AirInstr::Add {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Sub => AirInstr::Sub {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Mul => AirInstr::Mul {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Eq => AirInstr::Eq {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Ne => AirInstr::Ne {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    other => {
                        return Err(ZkAirError::UnsupportedNssaConstruct(format!(
                            "non-algebraic ScalarBinOp::{other:?} not supported in Goldilocks AIR"
                        )));
                    }
                };
                self.instrs.push(ins);
                Ok(())
            }
            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                if *rc != MemRegionClass::Ram || *width != LoadWidth::U64 {
                    return Err(ZkAirError::UnsupportedNssaConstruct(format!(
                        "Load({rc:?}, {width:?}) requires RAM U64 in Goldilocks AIR"
                    )));
                }
                let cell = self.resolve_fixed_mem_cell(*base, *idx)?;
                self.ever_mutated_slots.insert(*dst);
                self.const_slots.remove(dst);
                self.instrs.push(AirInstr::MemLoad { dst: *dst, cell });
                Ok(())
            }
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                if *rc != MemRegionClass::Ram || *width != StoreWidth::U64 {
                    return Err(ZkAirError::UnsupportedNssaConstruct(format!(
                        "Store({rc:?}, {width:?}) requires RAM U64 in Goldilocks AIR"
                    )));
                }
                let cell = self.resolve_fixed_mem_cell(*base, *idx)?;
                self.instrs.push(AirInstr::MemStore { cell, src: *val });
                Ok(())
            }
            StoreWorldStmt::LoadBE { .. } | StoreWorldStmt::StoreBE { .. } => {
                Err(ZkAirError::UnsupportedNssaConstruct(
                    "big-endian byte-packed memory ops are not supported in field-word ZK-AIR"
                        .to_string(),
                ))
            }
            StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => {
                Err(ZkAirError::UnsupportedNssaConstruct(
                    "external/compositional calls must be inlined before ZK-AIR lowering"
                        .to_string(),
                ))
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let pre_consts = self.const_slots.clone();
                let mut mutated = BTreeSet::new();
                collect_mutated_slots(then_body, &mut mutated);
                collect_mutated_slots(else_body, &mut mutated);

                let jz_idx = self.instrs.len();
                self.instrs.push(AirInstr::JumpIfZero {
                    cond: *cond,
                    target_pc: 0,
                });
                self.lower_stmt(then_body)?;
                let jmp_end_idx = self.instrs.len();
                self.instrs.push(AirInstr::Jump { target_pc: 0 });
                let else_pc = self.instrs.len();
                self.instrs[jz_idx] = AirInstr::JumpIfZero {
                    cond: *cond,
                    target_pc: else_pc,
                };
                self.const_slots = pre_consts.clone();
                self.lower_stmt(else_body)?;
                let end_pc = self.instrs.len();
                self.instrs[jmp_end_idx] = AirInstr::Jump { target_pc: end_pc };
                // Sound join: keep ONLY pre-branch constants NOT mutated in either branch!
                self.const_slots = pre_consts;
                for slot in mutated {
                    self.const_slots.remove(&slot);
                    self.ever_mutated_slots.insert(slot);
                }
                Ok(())
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let one_reg = self.alloc_tmp_reg();
                let cont_reg = self.alloc_tmp_reg();
                // Sound loop-invariance: invalidate ALL slots mutated inside the loop BEFORE
                // lowering the body (for back-edge loop-carried updates) AND after exiting
                // (because the loop may execute 0 or >= 1 times).
                let mut mutated = BTreeSet::new();
                mutated.insert(*iter_slot);
                collect_mutated_slots(body, &mut mutated);
                for &slot in &mutated {
                    self.const_slots.remove(&slot);
                    self.ever_mutated_slots.insert(slot);
                }
                let loop_invariant_consts = self.const_slots.clone();

                self.instrs.push(AirInstr::SetConst {
                    dst: *iter_slot,
                    imm: 0,
                });
                self.instrs.push(AirInstr::SetConst {
                    dst: one_reg,
                    imm: 1,
                });
                let loop_head_pc = self.instrs.len();
                self.instrs.push(AirInstr::Ne {
                    dst: cont_reg,
                    lhs: *iter_slot,
                    rhs: *count_slot,
                });
                let exit_jz_idx = self.instrs.len();
                self.instrs.push(AirInstr::JumpIfZero {
                    cond: cont_reg,
                    target_pc: 0,
                });
                self.loop_break_patches.push(Vec::new());
                self.lower_stmt(body)?;
                let breaks = self.loop_break_patches.pop().unwrap_or_default();
                self.instrs.push(AirInstr::Add {
                    dst: *iter_slot,
                    lhs: *iter_slot,
                    rhs: one_reg,
                });
                self.instrs.push(AirInstr::Jump {
                    target_pc: loop_head_pc,
                });
                let after_loop_pc = self.instrs.len();
                self.instrs[exit_jz_idx] = AirInstr::JumpIfZero {
                    cond: cont_reg,
                    target_pc: after_loop_pc,
                };
                for bp in breaks {
                    self.instrs[bp] = AirInstr::Jump {
                        target_pc: after_loop_pc,
                    };
                }
                // Post-loop: restore strictly loop-invariant constants (no body-assigned slots).
                self.const_slots = loop_invariant_consts;
                Ok(())
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                if self.loop_break_patches.is_empty() {
                    return Err(ZkAirError::UnsupportedNssaConstruct(
                        "BreakIf outside ForLoop".to_string(),
                    ));
                }
                let skip_jz_idx = self.instrs.len();
                self.instrs.push(AirInstr::JumpIfZero {
                    cond: *cond_slot,
                    target_pc: 0,
                });
                let break_jmp_idx = self.instrs.len();
                self.instrs.push(AirInstr::Jump { target_pc: 0 });
                let continue_pc = self.instrs.len();
                self.instrs[skip_jz_idx] = AirInstr::JumpIfZero {
                    cond: *cond_slot,
                    target_pc: continue_pc,
                };
                if let Some(top) = self.loop_break_patches.last_mut() {
                    top.push(break_jmp_idx);
                }
                Ok(())
            }
            StoreWorldStmt::Pair(a, b) => {
                self.lower_stmt(a)?;
                self.lower_stmt(b)
            }
        }
    }
}

/// Compile a consumer-parsed `StoreWorldSsaProgram` into a deterministic Goldilocks [`AirProgram`].
pub fn compile_nssa_to_air(prog: &StoreWorldSsaProgram) -> Result<AirProgram, ZkAirError> {
    let mut builder = AirBuilder {
        arity: prog.arity(),
        num_regs: prog.num_slots().max(prog.arity()),
        mem_cells: 0,
        instrs: Vec::new(),
        const_slots: BTreeMap::new(),
        ever_mutated_slots: BTreeSet::new(),
        loop_break_patches: Vec::new(),
    };
    builder.lower_stmt(prog.body())?;
    let halt_pc = builder.instrs.len();
    builder.instrs.push(AirInstr::Halt {
        ret_slot: prog.ret_slot(),
    });
    let ssa_hash = prog.ssa_blake3().to_string();
    let mut air = AirProgram {
        fn_name: prog.fn_name().to_string(),
        arity: prog.arity(),
        num_regs: builder.num_regs,
        mem_cells: builder.mem_cells,
        ret_slot: prog.ret_slot(),
        halt_pc,
        instrs: builder.instrs,
        nssa_ssa_blake3: ssa_hash,
        program_blake3: [0u8; 32],
    };
    air.program_blake3 = air.recompute_program_blake3();
    validate_air_program(&air)?;
    Ok(air)
}

// ============================================================================
// Trace Generation & Direct Algebraic Constraint Evaluator
// ============================================================================

/// Complete execution trace matrix (row-major, `trace_len` power-of-two rows).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AirTrace {
    pub rows: Vec<Vec<Goldilocks>>,
    pub public_inputs: Vec<Goldilocks>,
    pub initial_mem: Vec<Goldilocks>,
    pub public_output: Goldilocks,
    pub final_mem: Vec<Goldilocks>,
}

/// Execute an [`AirProgram`] deterministically on `(public_inputs, initial_mem)` up to `max_steps`
/// and emit a power-of-two padded execution [`AirTrace`].
pub fn generate_air_trace(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_mem: &[u64],
    max_steps: usize,
) -> Result<AirTrace, ZkAirError> {
    validate_air_program(prog)?;
    if public_inputs.len() != prog.arity {
        return Err(ZkAirError::PublicShapeMismatch(format!(
            "expected {} public inputs, got {}",
            prog.arity,
            public_inputs.len()
        )));
    }
    if initial_mem.len() != prog.mem_cells {
        return Err(ZkAirError::PublicShapeMismatch(format!(
            "expected {} initial memory cells, got {}",
            prog.mem_cells,
            initial_mem.len()
        )));
    }

    let mut pub_in_gf = Vec::with_capacity(public_inputs.len());
    for &v in public_inputs {
        pub_in_gf.push(Goldilocks::try_from_canonical(v)?);
    }
    let mut mem = Vec::with_capacity(initial_mem.len());
    for &v in initial_mem {
        mem.push(Goldilocks::try_from_canonical(v)?);
    }
    let init_mem_gf = mem.clone();

    let mut regs = vec![Goldilocks::ZERO; prog.num_regs];
    for (i, &v) in pub_in_gf.iter().enumerate() {
        regs[i] = v;
    }

    let width = prog.trace_width();
    let num_instrs = prog.instrs.len();
    let mut pc = 0usize;
    let mut raw_rows: Vec<Vec<Goldilocks>> = Vec::new();
    let mut halted = false;

    for step in 0..max_steps {
        if pc >= num_instrs {
            return Err(ZkAirError::ExecutionFailed(format!(
                "PC {pc} out of bounds ({num_instrs})"
            )));
        }
        let mut aux_inv = Goldilocks::ZERO;
        let mut branch_nz = Goldilocks::ZERO;
        let mut next_pc = pc + 1;
        let mut next_regs = regs.clone();
        let mut next_mem = mem.clone();

        match prog.instrs[pc] {
            AirInstr::SetConst { dst, imm } => {
                next_regs[dst] = Goldilocks::try_from_canonical(imm)?;
            }
            AirInstr::Copy { dst, src } => {
                next_regs[dst] = regs[src];
            }
            AirInstr::Add { dst, lhs, rhs } => {
                let a = regs[lhs].as_u64();
                let b = regs[rhs].as_u64();
                let sum = (a as u128) + (b as u128);
                if sum >= (GOLDILOCKS_P as u128) {
                    return Err(ZkAirError::ArithmeticDomainOverflow {
                        step,
                        pc,
                        op: "add".to_string(),
                        lhs: a,
                        rhs: b,
                    });
                }
                next_regs[dst] = Goldilocks::try_from_canonical(sum as u64)?;
            }
            AirInstr::Sub { dst, lhs, rhs } => {
                let a = regs[lhs].as_u64();
                let b = regs[rhs].as_u64();
                if a < b {
                    return Err(ZkAirError::ArithmeticDomainOverflow {
                        step,
                        pc,
                        op: "sub".to_string(),
                        lhs: a,
                        rhs: b,
                    });
                }
                next_regs[dst] = Goldilocks::try_from_canonical(a - b)?;
            }
            AirInstr::Mul { dst, lhs, rhs } => {
                let a = regs[lhs].as_u64();
                let b = regs[rhs].as_u64();
                let prod = (a as u128) * (b as u128);
                if prod >= (GOLDILOCKS_P as u128) {
                    return Err(ZkAirError::ArithmeticDomainOverflow {
                        step,
                        pc,
                        op: "mul".to_string(),
                        lhs: a,
                        rhs: b,
                    });
                }
                next_regs[dst] = Goldilocks::try_from_canonical(prod as u64)?;
            }
            AirInstr::Eq { dst, lhs, rhs } => {
                let d = regs[lhs].sub(regs[rhs]);
                if d.is_zero() {
                    aux_inv = Goldilocks::ZERO;
                    next_regs[dst] = Goldilocks::ONE;
                } else {
                    aux_inv = d.inv().unwrap_or(Goldilocks::ZERO);
                    next_regs[dst] = Goldilocks::ZERO;
                }
            }
            AirInstr::Ne { dst, lhs, rhs } => {
                let d = regs[lhs].sub(regs[rhs]);
                if d.is_zero() {
                    aux_inv = Goldilocks::ZERO;
                    next_regs[dst] = Goldilocks::ZERO;
                } else {
                    aux_inv = d.inv().unwrap_or(Goldilocks::ZERO);
                    next_regs[dst] = Goldilocks::ONE;
                }
            }
            AirInstr::MemLoad { dst, cell } => {
                next_regs[dst] = mem[cell];
            }
            AirInstr::MemStore { cell, src } => {
                next_mem[cell] = regs[src];
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                let c = regs[cond];
                if c.is_zero() {
                    aux_inv = Goldilocks::ZERO;
                    branch_nz = Goldilocks::ZERO;
                    next_pc = target_pc;
                } else {
                    aux_inv = c.inv().unwrap_or(Goldilocks::ZERO);
                    branch_nz = Goldilocks::ONE;
                    next_pc = pc + 1;
                }
            }
            AirInstr::Jump { target_pc } => {
                next_pc = target_pc;
            }
            AirInstr::Halt { ret_slot: _ } => {
                next_pc = pc;
                halted = true;
            }
        }

        let mut row = vec![Goldilocks::ZERO; width];
        row[0] = Goldilocks::from_u64_mod(pc as u64);
        row[1] = Goldilocks::from_u64_mod(step as u64);
        row[2] = aux_inv;
        row[3] = branch_nz;
        row[4..4 + prog.num_regs].copy_from_slice(&regs);
        row[4 + prog.num_regs..4 + prog.num_regs + prog.mem_cells].copy_from_slice(&mem);
        row[4 + prog.num_regs + prog.mem_cells + pc] = Goldilocks::ONE;
        raw_rows.push(row);

        pc = next_pc;
        regs = next_regs;
        mem = next_mem;
        if halted {
            break;
        }
    }

    if !halted {
        return Err(ZkAirError::ExecutionFailed(format!(
            "program `{}` did not reach Halt within {max_steps} steps",
            prog.fn_name
        )));
    }

    // Pad trace length to next power of two >= 8 using Halt self-loop rows.
    let target_len = raw_rows.len().max(8).next_power_of_two();
    let last_row = raw_rows
        .last()
        .cloned()
        .ok_or_else(|| ZkAirError::ExecutionFailed("empty trace".to_string()))?;
    while raw_rows.len() < target_len {
        let mut pad = last_row.clone();
        pad[1] = Goldilocks::from_u64_mod(raw_rows.len() as u64);
        raw_rows.push(pad);
    }

    let public_output = regs[prog.ret_slot];
    Ok(AirTrace {
        rows: raw_rows,
        public_inputs: pub_in_gf,
        initial_mem: init_mem_gf,
        public_output,
        final_mem: mem,
    })
}

struct CompositionContext<'a> {
    prog: &'a AirProgram,
    trace_len: usize,
    omega_last: Goldilocks,
    public_inputs: &'a [Goldilocks],
    initial_mem: &'a [Goldilocks],
    public_output: Goldilocks,
    final_mem: &'a [Goldilocks],
    alpha_seed: Goldilocks,
}

/// Evaluates the random linear combination of ALL AIR constraints (selector algebra, step
/// transitions, initial boundary, final boundary) at a single coset point `x`, returning `Q(x)`.
fn eval_composition_at_point(
    ctx: &CompositionContext<'_>,
    x: Goldilocks,
    cur: &[Goldilocks],
    nxt: &[Goldilocks],
) -> Result<Goldilocks, ZkAirError> {
    let prog = ctx.prog;
    let trace_len = ctx.trace_len;
    let omega_last = ctx.omega_last;
    let public_inputs = ctx.public_inputs;
    let initial_mem = ctx.initial_mem;
    let public_output = ctx.public_output;
    let final_mem = ctx.final_mem;
    let alpha_seed = ctx.alpha_seed;
    let nr = prog.num_regs;
    let nm = prog.mem_cells;
    let ni = prog.instrs.len();
    let expected_w = prog.trace_width();
    if cur.len() != expected_w || nxt.len() != expected_w {
        return Err(ZkAirError::MalformedProofStructure(
            "trace row width mismatch during composition evaluation".to_string(),
        ));
    }

    let cur_pc = cur[0];
    let cur_step = cur[1];
    let cur_aux_inv = cur[2];
    let cur_branch_nz = cur[3];
    let cur_regs = &cur[4..4 + nr];
    let cur_mem = &cur[4 + nr..4 + nr + nm];
    let cur_sels = &cur[4 + nr + nm..4 + nr + nm + ni];

    let nxt_pc = nxt[0];
    let nxt_step = nxt[1];
    let nxt_regs = &nxt[4..4 + nr];
    let nxt_mem = &nxt[4 + nr..4 + nr + nm];

    // Running power of `alpha_seed` separates every constraint linearly.
    let mut alpha_pow = Goldilocks::ONE;
    let mut next_alpha = || -> Goldilocks {
        let a = alpha_pow;
        alpha_pow = alpha_pow.mul(alpha_seed);
        a
    };

    // Group A: All-row selector algebra (vanishes on all of H, divide by x^N - 1).
    let mut acc_a = Goldilocks::ZERO;
    let mut sel_sum = Goldilocks::ZERO;
    let mut pc_weighted = Goldilocks::ZERO;
    for (k, &s) in cur_sels.iter().enumerate() {
        let c_bool = s.mul(s.sub(Goldilocks::ONE));
        acc_a = acc_a.add(next_alpha().mul(c_bool));
        sel_sum = sel_sum.add(s);
        pc_weighted = pc_weighted.add(Goldilocks::from_u64_mod(k as u64).mul(s));
    }
    acc_a = acc_a.add(next_alpha().mul(sel_sum.sub(Goldilocks::ONE)));
    acc_a = acc_a.add(next_alpha().mul(pc_weighted.sub(cur_pc)));

    // Group B: Transition constraints (vanish on H \ {omega^{N-1}}).
    let mut acc_b = Goldilocks::ZERO;
    let c_step = nxt_step.sub(cur_step).sub(Goldilocks::ONE);
    acc_b = acc_b.add(next_alpha().mul(c_step));

    for (k, ins) in prog.instrs.iter().enumerate() {
        let s = cur_sels[k];
        let k_gf = Goldilocks::from_u64_mod(k as u64);
        let kp1_gf = Goldilocks::from_u64_mod((k + 1) as u64);

        let mut push_b = |expr: Goldilocks| {
            acc_b = acc_b.add(next_alpha().mul(s.mul(expr)));
        };

        match *ins {
            AirInstr::SetConst { dst, imm } => {
                push_b(nxt_regs[dst].sub(Goldilocks::from_u64_mod(imm)));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Copy { dst, src } => {
                push_b(nxt_regs[dst].sub(cur_regs[src]));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Add { dst, lhs, rhs } => {
                push_b(nxt_regs[dst].sub(cur_regs[lhs].add(cur_regs[rhs])));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Sub { dst, lhs, rhs } => {
                push_b(nxt_regs[dst].sub(cur_regs[lhs].sub(cur_regs[rhs])));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Mul { dst, lhs, rhs } => {
                push_b(nxt_regs[dst].sub(cur_regs[lhs].mul(cur_regs[rhs])));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Eq { dst, lhs, rhs } => {
                let d = cur_regs[lhs].sub(cur_regs[rhs]);
                let out = nxt_regs[dst];
                push_b(d.mul(cur_aux_inv).sub(Goldilocks::ONE.sub(out)));
                push_b(d.mul(out));
                push_b(out.mul(out.sub(Goldilocks::ONE)));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Ne { dst, lhs, rhs } => {
                let d = cur_regs[lhs].sub(cur_regs[rhs]);
                let out = nxt_regs[dst];
                push_b(d.mul(cur_aux_inv).sub(out));
                push_b(d.mul(Goldilocks::ONE.sub(out)));
                push_b(out.mul(out.sub(Goldilocks::ONE)));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::MemLoad { dst, cell } => {
                push_b(nxt_regs[dst].sub(cur_mem[cell]));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_regs[r].sub(cur_regs[r]));
                    }
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::MemStore { cell, src } => {
                push_b(nxt_mem[cell].sub(cur_regs[src]));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    push_b(nxt_regs[r].sub(cur_regs[r]));
                }
                for m in 0..nm {
                    if m != cell {
                        push_b(nxt_mem[m].sub(cur_mem[m]));
                    }
                }
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                let c = cur_regs[cond];
                let nz = cur_branch_nz;
                let tgt = Goldilocks::from_u64_mod(target_pc as u64);
                push_b(c.mul(cur_aux_inv).sub(nz));
                push_b(c.mul(Goldilocks::ONE.sub(nz)));
                push_b(nz.mul(nz.sub(Goldilocks::ONE)));
                let target_expr = nz.mul(kp1_gf).add(Goldilocks::ONE.sub(nz).mul(tgt));
                push_b(nxt_pc.sub(target_expr));
                for r in 0..nr {
                    push_b(nxt_regs[r].sub(cur_regs[r]));
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Jump { target_pc } => {
                let tgt = Goldilocks::from_u64_mod(target_pc as u64);
                push_b(nxt_pc.sub(tgt));
                for r in 0..nr {
                    push_b(nxt_regs[r].sub(cur_regs[r]));
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
            AirInstr::Halt { ret_slot: _ } => {
                push_b(nxt_pc.sub(k_gf));
                for r in 0..nr {
                    push_b(nxt_regs[r].sub(cur_regs[r]));
                }
                for m in 0..nm {
                    push_b(nxt_mem[m].sub(cur_mem[m]));
                }
            }
        }
    }

    // Group C: Initial boundary constraints (vanish at x = 1, divide by x - 1).
    let mut acc_c = Goldilocks::ZERO;
    acc_c = acc_c.add(next_alpha().mul(cur_pc));
    acc_c = acc_c.add(next_alpha().mul(cur_step));
    for r in 0..nr {
        let init_val = if r < public_inputs.len() {
            public_inputs[r]
        } else {
            Goldilocks::ZERO
        };
        acc_c = acc_c.add(next_alpha().mul(cur_regs[r].sub(init_val)));
    }
    for m in 0..nm {
        acc_c = acc_c.add(next_alpha().mul(cur_mem[m].sub(initial_mem[m])));
    }

    // Group D: Final boundary constraints (vanish at x = omega^{N-1}, divide by x - omega^{N-1}).
    let mut acc_d = Goldilocks::ZERO;
    acc_d = acc_d.add(next_alpha().mul(cur_pc.sub(Goldilocks::from_u64_mod(prog.halt_pc as u64))));
    acc_d = acc_d.add(next_alpha().mul(cur_regs[prog.ret_slot].sub(public_output)));
    for m in 0..nm {
        acc_d = acc_d.add(next_alpha().mul(cur_mem[m].sub(final_mem[m])));
    }

    // Divide each group by its exact vanishing polynomial on the shifted coset (never zero!).
    let z_h = x.pow(trace_len as u64).sub(Goldilocks::ONE);
    let inv_z_h = z_h.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with trace subgroup".to_string())
    })?;
    let x_minus_one = x.sub(Goldilocks::ONE);
    let inv_x_minus_one = x_minus_one.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with 1".to_string())
    })?;
    let x_minus_last = x.sub(omega_last);
    let inv_x_minus_last = x_minus_last.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with omega^{N-1}".to_string())
    })?;

    let q_a = acc_a.mul(inv_z_h);
    let q_b = acc_b.mul(x_minus_last).mul(inv_z_h);
    let q_c = acc_c.mul(inv_x_minus_one);
    let q_d = acc_d.mul(inv_x_minus_last);
    Ok(q_a.add(q_b).add(q_c).add(q_d))
}

/// Evaluates the batched polynomial `P_batch(x) = Q(x) + sum_c (beta_lo[c] + beta_hi[c] * x^N) * cur[c]`,
/// simultaneously enforcing:
/// 1. `deg(Q) < 2*N` (all AIR selector, transition, and boundary constraints vanish on `H`), AND
/// 2. `deg(T_c) < N` for EVERY committed trace column `c` (including `aux_inv`, `branch_nz`, regs,
///    mem, and selectors) with ZERO wraparound loophole modulo `X^D - g^D` for all `D >= 4*N`!
fn eval_batched_poly_at_point(
    ctx: &CompositionContext<'_>,
    x: Goldilocks,
    cur: &[Goldilocks],
    nxt: &[Goldilocks],
    trace_beta_lo: &[Goldilocks],
    trace_beta_hi: &[Goldilocks],
) -> Result<Goldilocks, ZkAirError> {
    let q_val = eval_composition_at_point(ctx, x, cur, nxt)?;
    if trace_beta_lo.len() != cur.len() || trace_beta_hi.len() != cur.len() {
        return Err(ZkAirError::MalformedProofStructure(
            "trace batching challenge count mismatch".to_string(),
        ));
    }
    let x_pow_n = x.pow(ctx.trace_len as u64);
    let mut batch = Goldilocks::ZERO;
    for (c, &col_val) in cur.iter().enumerate() {
        let coeff = trace_beta_lo[c].add(trace_beta_hi[c].mul(x_pow_n));
        batch = batch.add(coeff.mul(col_val));
    }
    Ok(q_val.add(batch))
}

/// Deterministic uniform sampling of `num_queries` strictly distinct indices in `0..domain_size`
/// via sparse Fisher-Yates without replacement (`O(num_queries log num_queries)`).
fn sample_distinct_query_indices(
    transcript: &mut FiatShamirTranscript,
    domain_size: usize,
    num_queries: usize,
) -> Result<Vec<usize>, ZkAirError> {
    if num_queries > domain_size {
        return Err(ZkAirError::InvalidSoundnessParams(format!(
            "num_queries ({num_queries}) exceeds LDE domain size ({domain_size})"
        )));
    }
    let mut swaps: BTreeMap<usize, usize> = BTreeMap::new();
    let mut out = Vec::with_capacity(num_queries);
    for i in 0..num_queries {
        let rem = domain_size - i;
        let pick = i + transcript.squeeze_usize_mod(b"fri_query_idx", rem);
        let val_pick = swaps.get(&pick).copied().unwrap_or(pick);
        let val_i = swaps.get(&i).copied().unwrap_or(i);
        swaps.insert(pick, val_i);
        out.push(val_pick);
    }
    Ok(out)
}

/// Checks every AIR constraint directly on the trace rows (used as a preflight check and for
/// explicit testing of trace-level forgery rejection).
pub fn verify_trace_directly(prog: &AirProgram, trace: &AirTrace) -> Result<(), ZkAirError> {
    validate_air_program(prog)?;
    let n = trace.rows.len();
    if n < 8 || !n.is_power_of_two() {
        return Err(ZkAirError::TraceConstraintViolation {
            row: 0,
            detail: format!("trace length {n} must be a power of two >= 8"),
        });
    }
    let width = prog.trace_width();
    for (idx, row) in trace.rows.iter().enumerate() {
        if row.len() != width {
            return Err(ZkAirError::TraceConstraintViolation {
                row: idx,
                detail: format!("row width {} != expected {width}", row.len()),
            });
        }
    }
    let nr = prog.num_regs;
    let nm = prog.mem_cells;
    let ni = prog.instrs.len();
    // Initial boundary
    let r0 = &trace.rows[0];
    if r0[0] != Goldilocks::ZERO || r0[1] != Goldilocks::ZERO {
        return Err(ZkAirError::TraceConstraintViolation {
            row: 0,
            detail: "initial pc/step must be 0".to_string(),
        });
    }
    for r in 0..nr {
        let want = if r < trace.public_inputs.len() {
            trace.public_inputs[r]
        } else {
            Goldilocks::ZERO
        };
        if r0[4 + r] != want {
            return Err(ZkAirError::TraceConstraintViolation {
                row: 0,
                detail: format!("initial reg[{r}] mismatch"),
            });
        }
    }
    for m in 0..nm {
        if r0[4 + nr + m] != trace.initial_mem[m] {
            return Err(ZkAirError::TraceConstraintViolation {
                row: 0,
                detail: format!("initial mem[{m}] mismatch"),
            });
        }
    }
    // Selector constraints on every row
    for (row_idx, row) in trace.rows.iter().enumerate() {
        let sels = &row[4 + nr + nm..4 + nr + nm + ni];
        let mut sum = Goldilocks::ZERO;
        let mut pc_w = Goldilocks::ZERO;
        for (k, &s) in sels.iter().enumerate() {
            if !s.mul(s.sub(Goldilocks::ONE)).is_zero() {
                return Err(ZkAirError::TraceConstraintViolation {
                    row: row_idx,
                    detail: format!("selector[{k}] not boolean"),
                });
            }
            sum = sum.add(s);
            pc_w = pc_w.add(Goldilocks::from_u64_mod(k as u64).mul(s));
        }
        if sum != Goldilocks::ONE || pc_w != row[0] {
            return Err(ZkAirError::TraceConstraintViolation {
                row: row_idx,
                detail: "selector partition/PC binding violated".to_string(),
            });
        }
    }
    // Transitions on rows 0..n-1
    for i in 0..n - 1 {
        let cur = &trace.rows[i];
        let nxt = &trace.rows[i + 1];
        if nxt[1] != cur[1].add(Goldilocks::ONE) {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: "step_idx increment violated".to_string(),
            });
        }
        let pc = cur[0].as_u64() as usize;
        if pc >= ni {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: format!("pc {pc} out of bounds"),
            });
        }
        let cur_regs = &cur[4..4 + nr];
        let cur_mem = &cur[4 + nr..4 + nr + nm];
        let nxt_regs = &nxt[4..4 + nr];
        let nxt_mem = &nxt[4 + nr..4 + nr + nm];
        let mut expect_regs = cur_regs.to_vec();
        let mut expect_mem = cur_mem.to_vec();
        let expect_pc;
        match prog.instrs[pc] {
            AirInstr::SetConst { dst, imm } => {
                expect_regs[dst] = Goldilocks::try_from_canonical(imm)?;
                expect_pc = pc + 1;
            }
            AirInstr::Copy { dst, src } => {
                expect_regs[dst] = cur_regs[src];
                expect_pc = pc + 1;
            }
            AirInstr::Add { dst, lhs, rhs } => {
                let a = cur_regs[lhs].as_u64();
                let b = cur_regs[rhs].as_u64();
                if (a as u128) + (b as u128) >= (GOLDILOCKS_P as u128) {
                    return Err(ZkAirError::ArithmeticDomainOverflow {
                        step: i,
                        pc,
                        op: "add".to_string(),
                        lhs: a,
                        rhs: b,
                    });
                }
                expect_regs[dst] = cur_regs[lhs].add(cur_regs[rhs]);
                expect_pc = pc + 1;
            }
            AirInstr::Sub { dst, lhs, rhs } => {
                let a = cur_regs[lhs].as_u64();
                let b = cur_regs[rhs].as_u64();
                if a < b {
                    return Err(ZkAirError::ArithmeticDomainOverflow {
                        step: i,
                        pc,
                        op: "sub".to_string(),
                        lhs: a,
                        rhs: b,
                    });
                }
                expect_regs[dst] = cur_regs[lhs].sub(cur_regs[rhs]);
                expect_pc = pc + 1;
            }
            AirInstr::Mul { dst, lhs, rhs } => {
                let a = cur_regs[lhs].as_u64();
                let b = cur_regs[rhs].as_u64();
                if (a as u128) * (b as u128) >= (GOLDILOCKS_P as u128) {
                    return Err(ZkAirError::ArithmeticDomainOverflow {
                        step: i,
                        pc,
                        op: "mul".to_string(),
                        lhs: a,
                        rhs: b,
                    });
                }
                expect_regs[dst] = cur_regs[lhs].mul(cur_regs[rhs]);
                expect_pc = pc + 1;
            }
            AirInstr::Eq { dst, lhs, rhs } => {
                let d = cur_regs[lhs].sub(cur_regs[rhs]);
                let out = nxt_regs[dst];
                if d.mul(cur[2]) != Goldilocks::ONE.sub(out) || !d.mul(out).is_zero() {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "Eq inverse witness violated".to_string(),
                    });
                }
                expect_regs[dst] = if d.is_zero() {
                    Goldilocks::ONE
                } else {
                    Goldilocks::ZERO
                };
                expect_pc = pc + 1;
            }
            AirInstr::Ne { dst, lhs, rhs } => {
                let d = cur_regs[lhs].sub(cur_regs[rhs]);
                let out = nxt_regs[dst];
                if d.mul(cur[2]) != out || !d.mul(Goldilocks::ONE.sub(out)).is_zero() {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "Ne inverse witness violated".to_string(),
                    });
                }
                expect_regs[dst] = if d.is_zero() {
                    Goldilocks::ZERO
                } else {
                    Goldilocks::ONE
                };
                expect_pc = pc + 1;
            }
            AirInstr::MemLoad { dst, cell } => {
                expect_regs[dst] = cur_mem[cell];
                expect_pc = pc + 1;
            }
            AirInstr::MemStore { cell, src } => {
                expect_mem[cell] = cur_regs[src];
                expect_pc = pc + 1;
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                let c = cur_regs[cond];
                let nz = cur[3];
                if c.mul(cur[2]) != nz || !c.mul(Goldilocks::ONE.sub(nz)).is_zero() {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "JumpIfZero witness violated".to_string(),
                    });
                }
                expect_pc = if c.is_zero() { target_pc } else { pc + 1 };
            }
            AirInstr::Jump { target_pc } => {
                expect_pc = target_pc;
            }
            AirInstr::Halt { ret_slot: _ } => {
                expect_pc = pc;
            }
        }
        if nxt[0] != Goldilocks::from_u64_mod(expect_pc as u64)
            || nxt_regs != expect_regs.as_slice()
            || nxt_mem != expect_mem.as_slice()
        {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: format!("transition mismatch at pc={pc}"),
            });
        }
    }
    // Final boundary
    let last = &trace.rows[n - 1];
    if last[0] != Goldilocks::from_u64_mod(prog.halt_pc as u64)
        || last[4 + prog.ret_slot] != trace.public_output
        || &last[4 + nr..4 + nr + nm] != trace.final_mem.as_slice()
    {
        return Err(ZkAirError::TraceConstraintViolation {
            row: n - 1,
            detail: "final boundary mismatch".to_string(),
        });
    }
    Ok(())
}

// ============================================================================
// STARK Proof Artifacts, FRI Prover (`zk_prove`), and Verifier (`zk_verify`)
// ============================================================================

/// Commitment metadata for one FRI folding layer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FriLayerCommitment {
    pub round: usize,
    pub domain_size: usize,
    pub merkle_root: [u8; 32],
}

/// Pairwise opening for one FRI round (`pos` and its coset negation sibling `pos + half`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FriRoundOpening {
    pub round: usize,
    pub pos: usize,
    pub sibling_pos: usize,
    pub val: u64,
    pub sibling_val: u64,
    pub auth_path: Vec<[u8; 32]>,
    pub sibling_auth_path: Vec<[u8; 32]>,
}

/// Complete query opening verifying trace commitment -> composition `Q(x)` -> FRI folding chain.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkAirQueryProof {
    pub lde_index: usize,
    pub next_lde_index: usize,
    pub trace_row: Vec<u64>,
    pub next_trace_row: Vec<u64>,
    pub trace_auth_path: Vec<[u8; 32]>,
    pub next_trace_auth_path: Vec<[u8; 32]>,
    pub fri_openings: Vec<FriRoundOpening>,
}

/// Self-contained Goldilocks STARK execution proof for a compiled `.nssa` AIR program.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkAirProof {
    pub arithmetic_domain: AirArithmeticDomain,
    pub soundness_params: ZkAirSoundnessParams,
    pub public_inputs: Vec<u64>,
    pub initial_mem: Vec<u64>,
    pub public_outputs: Vec<u64>,
    pub final_mem: Vec<u64>,
    pub program_blake3: [u8; 32],
    pub trace_len: usize,
    pub trace_root: [u8; 32],
    pub fri_layers: Vec<FriLayerCommitment>,
    pub fri_final_constant: u64,
    pub transcript_digest: [u8; 32],
    pub query_proofs: Vec<ZkAirQueryProof>,
}

fn serialize_row_bytes(row: &[Goldilocks]) -> Vec<u8> {
    let mut out = Vec::with_capacity(row.len() * 8);
    for &v in row {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn serialize_u64_row_bytes(row: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(row.len() * 8);
    for &v in row {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Prove execution of an [`AirProgram`] on `(public_inputs, initial_mem)` using Goldilocks NTT,
/// coset LDE, BLAKE3 Merkle commitments, Fiat-Shamir challenges, and batched trace+composition FRI.
pub fn zk_prove(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_mem: &[u64],
    params: &ZkAirSoundnessParams,
    max_steps: usize,
) -> Result<ZkAirProof, ZkAirError> {
    validate_air_program(prog)?;
    params.validate()?;
    let trace = generate_air_trace(prog, public_inputs, initial_mem, max_steps)?;
    verify_trace_directly(prog, &trace)?;
    zk_prove_from_trace(prog, &trace, params)
}

/// Low-level prover operating on an already-constructed [`AirTrace`] (also enables adversarial
/// forged-trace testing against [`zk_verify`]!).
pub fn zk_prove_from_trace(
    prog: &AirProgram,
    trace: &AirTrace,
    params: &ZkAirSoundnessParams,
) -> Result<ZkAirProof, ZkAirError> {
    validate_air_program(prog)?;
    params.validate()?;
    let n = trace.rows.len();
    if n < 8 || !n.is_power_of_two() {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "trace_len {n} must be a power of two >= 8"
        )));
    }
    let width = prog.trace_width();
    let blowup = params.blowup_factor;
    let d = n * blowup;

    // 1. Coset LDE of every trace column.
    let mut lde_cols: Vec<Vec<Goldilocks>> = Vec::with_capacity(width);
    for col_idx in 0..width {
        let mut col = Vec::with_capacity(n);
        for row in &trace.rows {
            col.push(row[col_idx]);
        }
        lde_cols.push(coset_lde(&col, blowup)?);
    }

    // Transpose LDE columns into D row vectors.
    let mut lde_rows: Vec<Vec<Goldilocks>> = Vec::with_capacity(d);
    for j in 0..d {
        let mut r = Vec::with_capacity(width);
        for col in &lde_cols {
            r.push(col[j]);
        }
        lde_rows.push(r);
    }

    zk_prove_from_lde_rows(&LdeRowsProofInput {
        prog,
        trace_len: n,
        lde_rows: &lde_rows,
        public_inputs: &trace.public_inputs,
        initial_mem: &trace.initial_mem,
        public_output: trace.public_output,
        final_mem: &trace.final_mem,
        params,
        cheat_q_only_fri_layer0: false,
    })
}

/// Inputs for [`zk_prove_from_lde_rows`] (also used for adversarial unbounded-column tests).
pub struct LdeRowsProofInput<'a> {
    pub prog: &'a AirProgram,
    pub trace_len: usize,
    pub lde_rows: &'a [Vec<Goldilocks>],
    pub public_inputs: &'a [Goldilocks],
    pub initial_mem: &'a [Goldilocks],
    pub public_output: Goldilocks,
    pub final_mem: &'a [Goldilocks],
    pub params: &'a ZkAirSoundnessParams,
    /// When `false`, runs honest batched Trace + Composition FRI (`P_batch`).
    /// When `true`, simulates an adversarial prover who commits `Q(X)` alone to FRI layer 0.
    pub cheat_q_only_fri_layer0: bool,
}

/// Low-level prover operating directly on coset LDE rows (`D = trace_len * blowup`).
pub fn zk_prove_from_lde_rows(input: &LdeRowsProofInput<'_>) -> Result<ZkAirProof, ZkAirError> {
    let LdeRowsProofInput {
        prog,
        trace_len,
        lde_rows,
        public_inputs,
        initial_mem,
        public_output,
        final_mem,
        params,
        cheat_q_only_fri_layer0,
    } = input;
    let prog = *prog;
    let n = *trace_len;
    let lde_rows = *lde_rows;
    let public_inputs = *public_inputs;
    let initial_mem = *initial_mem;
    let public_output = *public_output;
    let final_mem = *final_mem;
    let params = *params;
    let cheat_q_only_fri_layer0 = *cheat_q_only_fri_layer0;

    validate_air_program(prog)?;
    params.validate()?;
    if n < 8 || !n.is_power_of_two() {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "trace_len {n} must be a power of two >= 8"
        )));
    }
    let width = prog.trace_width();
    let blowup = params.blowup_factor;
    let d = n.checked_mul(blowup).ok_or_else(|| {
        ZkAirError::MalformedProofStructure("LDE domain overflow".to_string())
    })?;
    if lde_rows.len() != d || lde_rows.iter().any(|r| r.len() != width) {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "lde_rows must have shape {d}x{width}"
        )));
    }

    let proof_params = ZkAirSoundnessParams::for_proof(blowup, params.num_queries, prog, n)?;
    let arithmetic_domain = proof_params.arithmetic_domain;

    // 1. Commit all D trace LDE rows into BLAKE3 Merkle tree.
    let mut trace_leaves: Vec<[u8; 32]> = Vec::with_capacity(d);
    for (j, r) in lde_rows.iter().enumerate() {
        let payload = serialize_row_bytes(r);
        trace_leaves.push(hash_merkle_leaf(j, &payload));
    }
    let trace_tree = MerkleTree::from_leaf_hashes(trace_leaves)?;
    let trace_root = trace_tree.root();

    // 2. Seed Fiat-Shamir transcript with program hash, domain, soundness params, public I/O, and trace_root.
    let mut transcript = FiatShamirTranscript::new();
    transcript.absorb_bytes(b"program_blake3", &prog.program_blake3);
    transcript.absorb_bytes(b"arithmetic_domain", arithmetic_domain.tag());
    transcript.absorb_u64(b"trace_len", n as u64);
    transcript.absorb_u64(b"blowup", blowup as u64);
    transcript.absorb_u64(b"num_queries", proof_params.num_queries as u64);
    transcript.absorb_u64(
        b"sz_domain_loss_bits",
        proof_params.schwartz_zippel_domain_loss_bits as u64,
    );
    transcript.absorb_u64(
        b"conjectured_soundness_bits",
        proof_params.conjectured_soundness_bits as u64,
    );
    transcript.absorb_field_slice(b"public_inputs", public_inputs);
    transcript.absorb_field_slice(b"initial_mem", initial_mem);
    transcript.absorb_field_slice(b"public_outputs", &[public_output]);
    transcript.absorb_field_slice(b"final_mem", final_mem);
    transcript.absorb_bytes(b"trace_root", &trace_root);

    let alpha_seed = transcript.squeeze_field(b"air_alpha_seed");
    let mut trace_beta_lo = Vec::with_capacity(width);
    let mut trace_beta_hi = Vec::with_capacity(width);
    for _ in 0..width {
        trace_beta_lo.push(transcript.squeeze_field(b"trace_batch_lo"));
        trace_beta_hi.push(transcript.squeeze_field(b"trace_batch_hi"));
    }

    // 3. Evaluate batched polynomial P_batch(x) = Q(x) + sum_c (beta_lo[c] + beta_hi[c] * x^N) * T_c(x)
    //    over the entire coset LDE domain D so EVERY trace column is degree-bounded < N by FRI!
    let omega_n = Goldilocks::primitive_root_of_unity(n)?;
    let omega_last = omega_n.pow((n - 1) as u64);
    let omega_d = Goldilocks::primitive_root_of_unity(d)?;
    let shift = Goldilocks(GOLDILOCKS_COSET_SHIFT);

    let comp_ctx = CompositionContext {
        prog,
        trace_len: n,
        omega_last,
        public_inputs,
        initial_mem,
        public_output,
        final_mem,
        alpha_seed,
    };

    let mut fri0_evals = Vec::with_capacity(d);
    let mut x = shift;
    for j in 0..d {
        let nxt_j = (j + blowup) % d;
        let val = if cheat_q_only_fri_layer0 {
            eval_composition_at_point(&comp_ctx, x, &lde_rows[j], &lde_rows[nxt_j])?
        } else {
            eval_batched_poly_at_point(
                &comp_ctx,
                x,
                &lde_rows[j],
                &lde_rows[nxt_j],
                &trace_beta_lo,
                &trace_beta_hi,
            )?
        };
        fri0_evals.push(val);
        x = x.mul(omega_d);
    }

    // 4. Multi-round FRI split-and-fold from degree < 2*N down to degree < 1 (constant).
    // Number of folding rounds = log2(2 * N).
    let num_fri_rounds = (2 * n).trailing_zeros() as usize;
    let inv_two = Goldilocks::TWO
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("2 not invertible".to_string()))?;

    let mut fri_layer_evals: Vec<Vec<Goldilocks>> = Vec::with_capacity(num_fri_rounds);
    let mut fri_layer_trees: Vec<MerkleTree> = Vec::with_capacity(num_fri_rounds);
    let mut fri_layers: Vec<FriLayerCommitment> = Vec::with_capacity(num_fri_rounds);

    let mut cur_evals = fri0_evals;
    let mut cur_shift = shift;
    let mut cur_omega = omega_d;

    for round in 0..num_fri_rounds {
        let dom_sz = cur_evals.len();
        let leaves: Vec<[u8; 32]> = cur_evals
            .iter()
            .enumerate()
            .map(|(idx, &val)| hash_merkle_leaf(idx, &val.to_le_bytes()))
            .collect();
        let tree = MerkleTree::from_leaf_hashes(leaves)?;
        let root = tree.root();
        transcript.absorb_bytes(b"fri_root", &root);
        let beta = transcript.squeeze_field(b"fri_beta");

        fri_layers.push(FriLayerCommitment {
            round,
            domain_size: dom_sz,
            merkle_root: root,
        });
        fri_layer_trees.push(tree);
        fri_layer_evals.push(cur_evals.clone());

        // Fold f_r(x) -> f_{r+1}(x^2) on half-sized domain.
        let half = dom_sz / 2;
        let mut next_evals = Vec::with_capacity(half);
        let mut x_even = cur_shift;
        for j in 0..half {
            let y_even = cur_evals[j];
            let y_odd = cur_evals[j + half];
            let f_even = y_even.add(y_odd).mul(inv_two);
            let inv_2x = Goldilocks::TWO.mul(x_even).inv().ok_or_else(|| {
                ZkAirError::MalformedProofStructure("zero coset point in FRI".to_string())
            })?;
            let f_odd = y_even.sub(y_odd).mul(inv_2x);
            next_evals.push(f_even.add(beta.mul(f_odd)));
            x_even = x_even.mul(cur_omega);
        }
        cur_evals = next_evals;
        cur_shift = cur_shift.mul(cur_shift);
        cur_omega = cur_omega.mul(cur_omega);
    }

    // All remaining evaluations on the final constant layer should equal `fri_final_constant`.
    let fri_final_constant = cur_evals.first().copied().unwrap_or(Goldilocks::ZERO);
    transcript.absorb_u64(b"fri_final_constant", fri_final_constant.as_u64());

    // 5. Sample strictly distinct Fiat-Shamir query positions & generate authenticated openings.
    let query_indices =
        sample_distinct_query_indices(&mut transcript, d, proof_params.num_queries)?;
    let mut query_proofs = Vec::with_capacity(proof_params.num_queries);
    for lde_index in query_indices {
        let next_lde_index = (lde_index + blowup) % d;
        let trace_row: Vec<u64> = lde_rows[lde_index].iter().map(|v| v.as_u64()).collect();
        let next_trace_row: Vec<u64> = lde_rows[next_lde_index]
            .iter()
            .map(|v| v.as_u64())
            .collect();
        let trace_auth_path = trace_tree.open(lde_index)?;
        let next_trace_auth_path = trace_tree.open(next_lde_index)?;

        let mut fri_openings = Vec::with_capacity(num_fri_rounds);
        let mut cur_pos = lde_index;
        for round in 0..num_fri_rounds {
            let dom_sz = fri_layer_evals[round].len();
            let half = dom_sz / 2;
            let pos = cur_pos % half;
            let sibling_pos = pos + half;
            fri_openings.push(FriRoundOpening {
                round,
                pos,
                sibling_pos,
                val: fri_layer_evals[round][pos].as_u64(),
                sibling_val: fri_layer_evals[round][sibling_pos].as_u64(),
                auth_path: fri_layer_trees[round].open(pos)?,
                sibling_auth_path: fri_layer_trees[round].open(sibling_pos)?,
            });
            cur_pos = pos;
        }

        query_proofs.push(ZkAirQueryProof {
            lde_index,
            next_lde_index,
            trace_row,
            next_trace_row,
            trace_auth_path,
            next_trace_auth_path,
            fri_openings,
        });
    }

    let transcript_digest = transcript.finalize_digest();

    Ok(ZkAirProof {
        arithmetic_domain,
        soundness_params: proof_params,
        public_inputs: public_inputs.iter().map(|v| v.as_u64()).collect(),
        initial_mem: initial_mem.iter().map(|v| v.as_u64()).collect(),
        public_outputs: vec![public_output.as_u64()],
        final_mem: final_mem.iter().map(|v| v.as_u64()).collect(),
        program_blake3: prog.program_blake3,
        trace_len: n,
        trace_root,
        fri_layers,
        fri_final_constant: fri_final_constant.as_u64(),
        transcript_digest,
        query_proofs,
    })
}

/// Standalone fail-closed Goldilocks STARK verifier for [`ZkAirProof`].
///
/// Independently checks:
/// 1. Full structural well-formedness of `prog` (`validate_air_program`, including `prog[halt_pc] == Halt(ret_slot)`).
/// 2. Soundness parameter integrity (including exact Schwartz-Zippel `log2(M)` loss), arithmetic domain,
///    and program hash binding (`program_blake3`).
/// 3. Canonical Goldilocks range on all public I/O and opened witness elements.
/// 4. Exact Fiat-Shamir transcript replay (`alpha_seed`, per-column `trace_beta_lo/hi`, all FRI `beta_r`,
///    strictly distinct deduplicated query indices, and `transcript_digest`).
/// 5. BLAKE3 Merkle authentication paths for every queried trace row, shifted row, and FRI pair.
/// 6. Exact batched polynomial consistency `P_batch(x_idx) == fri_layer_0[idx]` binding EVERY
///    committed trace column (`deg < N`) AND composition quotient `Q(X)` (`deg < 2*N`) into FRI.
/// 7. Exact FRI radix-2 split-and-fold identity across every round down to `fri_final_constant`.
pub fn zk_verify(prog: &AirProgram, proof: &ZkAirProof) -> Result<(), ZkAirError> {
    // Destructure exhaustively (no `..` wildcards!) so any new proof field is enforced at compile time.
    let ZkAirProof {
        arithmetic_domain,
        soundness_params,
        public_inputs,
        initial_mem,
        public_outputs,
        final_mem,
        program_blake3,
        trace_len,
        trace_root,
        fri_layers,
        fri_final_constant,
        transcript_digest,
        query_proofs,
    } = proof;

    // 1. Validate deserialized / caller-supplied AirProgram before indexing any slot/PC.
    validate_air_program(prog)?;

    if *arithmetic_domain != AirArithmeticDomain::GoldilocksExactNonWrapping
        || *arithmetic_domain != soundness_params.arithmetic_domain
    {
        return Err(ZkAirError::InvalidSoundnessParams(
            "proof arithmetic_domain mismatch with soundness_params".to_string(),
        ));
    }

    // Recompute authoritative program hash from `prog` itself (never trust unverified digest).
    let expected_prog_hash = prog.recompute_program_blake3();
    if *program_blake3 != expected_prog_hash || *program_blake3 != prog.program_blake3 {
        return Err(ZkAirError::ProgramHashMismatch {
            expected: expected_prog_hash,
            found: *program_blake3,
        });
    }

    if public_inputs.len() != prog.arity
        || initial_mem.len() != prog.mem_cells
        || public_outputs.len() != 1
        || final_mem.len() != prog.mem_cells
    {
        return Err(ZkAirError::PublicShapeMismatch(
            "proof public I/O or memory vector length does not match AirProgram".to_string(),
        ));
    }

    let n = *trace_len;
    if n < 8 || !n.is_power_of_two() || n > DEFAULT_MAX_TRACE_STEPS * 4 {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "invalid trace_len {n}"
        )));
    }
    soundness_params.validate_for_proof(prog, n)?;

    let blowup = soundness_params.blowup_factor;
    let d = n.checked_mul(blowup).ok_or_else(|| {
        ZkAirError::MalformedProofStructure("LDE domain overflow".to_string())
    })?;
    let expected_rounds = (2 * n).trailing_zeros() as usize;
    if fri_layers.len() != expected_rounds {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "expected {expected_rounds} FRI layers, found {}",
            fri_layers.len()
        )));
    }
    if query_proofs.len() != soundness_params.num_queries {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "expected {} query proofs, found {}",
            soundness_params.num_queries,
            query_proofs.len()
        )));
    }

    // Parse all public values into canonical Goldilocks elements.
    let pub_in_gf: Vec<Goldilocks> = public_inputs
        .iter()
        .map(|&v| Goldilocks::try_from_canonical(v))
        .collect::<Result<_, _>>()?;
    let init_mem_gf: Vec<Goldilocks> = initial_mem
        .iter()
        .map(|&v| Goldilocks::try_from_canonical(v))
        .collect::<Result<_, _>>()?;
    let pub_out_gf = Goldilocks::try_from_canonical(public_outputs[0])?;
    let final_mem_gf: Vec<Goldilocks> = final_mem
        .iter()
        .map(|&v| Goldilocks::try_from_canonical(v))
        .collect::<Result<_, _>>()?;
    let final_const_gf = Goldilocks::try_from_canonical(*fri_final_constant)?;

    let width = prog.trace_width();

    // Replay Fiat-Shamir transcript identically to prover.
    let mut transcript = FiatShamirTranscript::new();
    transcript.absorb_bytes(b"program_blake3", &expected_prog_hash);
    transcript.absorb_bytes(b"arithmetic_domain", arithmetic_domain.tag());
    transcript.absorb_u64(b"trace_len", n as u64);
    transcript.absorb_u64(b"blowup", blowup as u64);
    transcript.absorb_u64(b"num_queries", soundness_params.num_queries as u64);
    transcript.absorb_u64(
        b"sz_domain_loss_bits",
        soundness_params.schwartz_zippel_domain_loss_bits as u64,
    );
    transcript.absorb_u64(
        b"conjectured_soundness_bits",
        soundness_params.conjectured_soundness_bits as u64,
    );
    transcript.absorb_field_slice(b"public_inputs", &pub_in_gf);
    transcript.absorb_field_slice(b"initial_mem", &init_mem_gf);
    transcript.absorb_field_slice(b"public_outputs", &[pub_out_gf]);
    transcript.absorb_field_slice(b"final_mem", &final_mem_gf);
    transcript.absorb_bytes(b"trace_root", trace_root);

    let alpha_seed = transcript.squeeze_field(b"air_alpha_seed");
    let mut trace_beta_lo = Vec::with_capacity(width);
    let mut trace_beta_hi = Vec::with_capacity(width);
    for _ in 0..width {
        trace_beta_lo.push(transcript.squeeze_field(b"trace_batch_lo"));
        trace_beta_hi.push(transcript.squeeze_field(b"trace_batch_hi"));
    }

    let mut betas = Vec::with_capacity(expected_rounds);
    let mut expected_dom = d;
    for (r, layer) in fri_layers.iter().enumerate() {
        if layer.round != r || layer.domain_size != expected_dom {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "FRI layer {r} metadata mismatch (expected dom={expected_dom}, got round={} dom={})",
                layer.round, layer.domain_size
            )));
        }
        transcript.absorb_bytes(b"fri_root", &layer.merkle_root);
        betas.push(transcript.squeeze_field(b"fri_beta"));
        expected_dom /= 2;
    }

    transcript.absorb_u64(b"fri_final_constant", final_const_gf.as_u64());

    let expected_query_indices =
        sample_distinct_query_indices(&mut transcript, d, soundness_params.num_queries)?;

    let expected_digest = transcript.finalize_digest();
    if *transcript_digest != expected_digest {
        return Err(ZkAirError::TranscriptChallengeMismatch {
            expected: expected_digest,
            found: *transcript_digest,
        });
    }

    // Domain roots & constants for query verification.
    let omega_n = Goldilocks::primitive_root_of_unity(n)?;
    let omega_last = omega_n.pow((n - 1) as u64);
    let omega_d = Goldilocks::primitive_root_of_unity(d)?;
    let shift = Goldilocks(GOLDILOCKS_COSET_SHIFT);
    let inv_two = Goldilocks::TWO
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("2 not invertible".to_string()))?;

    let comp_ctx = CompositionContext {
        prog,
        trace_len: n,
        omega_last,
        public_inputs: &pub_in_gf,
        initial_mem: &init_mem_gf,
        public_output: pub_out_gf,
        final_mem: &final_mem_gf,
        alpha_seed,
    };

    let mut seen_queries: BTreeSet<usize> = BTreeSet::new();
    for (q_idx, qp) in query_proofs.iter().enumerate() {
        let want_lde = expected_query_indices[q_idx];
        let want_next = (want_lde + blowup) % d;
        if qp.lde_index != want_lde || qp.next_lde_index != want_next {
            return Err(ZkAirError::TranscriptChallengeMismatch {
                expected: expected_digest,
                found: *transcript_digest,
            });
        }
        if !seen_queries.insert(qp.lde_index) {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "duplicate FRI query index {} at query {q_idx}",
                qp.lde_index
            )));
        }
        if qp.trace_row.len() != width || qp.next_trace_row.len() != width {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "query {q_idx} trace row width mismatch"
            )));
        }
        if qp.fri_openings.len() != expected_rounds {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "query {q_idx} FRI opening count mismatch"
            )));
        }

        // Verify BLAKE3 Merkle paths for current & shifted trace rows.
        verify_merkle_path(
            "trace_cur",
            trace_root,
            d,
            qp.lde_index,
            &serialize_u64_row_bytes(&qp.trace_row),
            &qp.trace_auth_path,
        )?;
        verify_merkle_path(
            "trace_next",
            trace_root,
            d,
            qp.next_lde_index,
            &serialize_u64_row_bytes(&qp.next_trace_row),
            &qp.next_trace_auth_path,
        )?;

        let cur_gf: Vec<Goldilocks> = qp
            .trace_row
            .iter()
            .map(|&v| Goldilocks::try_from_canonical(v))
            .collect::<Result<_, _>>()?;
        let nxt_gf: Vec<Goldilocks> = qp
            .next_trace_row
            .iter()
            .map(|&v| Goldilocks::try_from_canonical(v))
            .collect::<Result<_, _>>()?;

        // Independently recompute batched polynomial P_batch(x_idx) binding Q(x_idx) AND all trace columns.
        let x_idx = shift.mul(omega_d.pow(qp.lde_index as u64));
        let expected_p_batch = eval_batched_poly_at_point(
            &comp_ctx,
            x_idx,
            &cur_gf,
            &nxt_gf,
            &trace_beta_lo,
            &trace_beta_hi,
        )?;

        // Verify FRI layer 0 opening matches P_batch(x_idx), then verify every folding step.
        let mut cur_pos = qp.lde_index;
        let mut cur_shift = shift;
        let mut cur_omega = omega_d;
        let mut expected_val = expected_p_batch;

        for (r, opening) in qp.fri_openings.iter().enumerate() {
            let layer = &fri_layers[r];
            let dom_sz = layer.domain_size;
            let half = dom_sz / 2;
            let want_pos = cur_pos % half;
            let want_sib = want_pos + half;
            if opening.round != r || opening.pos != want_pos || opening.sibling_pos != want_sib {
                return Err(ZkAirError::MalformedProofStructure(format!(
                    "query {q_idx} round {r} FRI position mismatch"
                )));
            }

            let val_gf = Goldilocks::try_from_canonical(opening.val)?;
            let sib_gf = Goldilocks::try_from_canonical(opening.sibling_val)?;

            verify_merkle_path(
                &format!("fri_r{r}_pos"),
                &layer.merkle_root,
                dom_sz,
                opening.pos,
                &val_gf.to_le_bytes(),
                &opening.auth_path,
            )?;
            verify_merkle_path(
                &format!("fri_r{r}_sib"),
                &layer.merkle_root,
                dom_sz,
                opening.sibling_pos,
                &sib_gf.to_le_bytes(),
                &opening.sibling_auth_path,
            )?;

            // Check that the opened value at `cur_pos` matches `expected_val`.
            let actual_at_cur = if cur_pos < half { val_gf } else { sib_gf };
            if actual_at_cur != expected_val {
                if r == 0 {
                    return Err(ZkAirError::CompositionMismatch {
                        query_index: q_idx,
                        lde_index: qp.lde_index,
                        expected: expected_val.as_u64(),
                        found: actual_at_cur.as_u64(),
                    });
                } else {
                    return Err(ZkAirError::FriFoldingMismatch {
                        query_index: q_idx,
                        round: r,
                        expected: expected_val.as_u64(),
                        found: actual_at_cur.as_u64(),
                    });
                }
            }

            // Compute exact radix-2 FRI fold into round `r + 1`.
            let x_even = cur_shift.mul(cur_omega.pow(want_pos as u64));
            let f_even = val_gf.add(sib_gf).mul(inv_two);
            let inv_2x = Goldilocks::TWO.mul(x_even).inv().ok_or_else(|| {
                ZkAirError::MalformedProofStructure("zero coset point in FRI verify".to_string())
            })?;
            let f_odd = val_gf.sub(sib_gf).mul(inv_2x);
            expected_val = f_even.add(betas[r].mul(f_odd));

            cur_pos = want_pos;
            cur_shift = cur_shift.mul(cur_shift);
            cur_omega = cur_omega.mul(cur_omega);
        }

        if expected_val != final_const_gf {
            return Err(ZkAirError::FriFinalPolyMismatch {
                query_index: q_idx,
                expected: final_const_gf.as_u64(),
                found: expected_val.as_u64(),
            });
        }
    }

    Ok(())
}
