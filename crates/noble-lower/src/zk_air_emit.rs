//! Noble v3.0 `.nssa ->` 128-Bit Post-Quantum Zero-Knowledge STARK Backend
//! (`Fp2 = Fp[u]/(u^2 - 7)` + Blinding + 2-Limb `mod 2^64` + LogUp + Permutation RAM).
//!
//! Lowers bounded-loop, dynamic-memory consumer-parsed `StoreWorldSsaProgram` kernels into a
//! 2-limb 32-bit (`mod 2^64`) Algebraic Intermediate Representation (AIR) step machine over the
//! 64-bit Goldilocks prime field (`p = 2^64 - 2^32 + 1 = 0xFFFF_FFFF_0000_0001`) with quadratic
//! extension field `Fp2 = Fp[u] / (u^2 - 7)` challenges, cryptographically domain-separated
//! zero-knowledge blinding rows, LogUp `U8` + 4-bit bitwise (`XOR`/`AND`/`OR`) lookups,
//! permutation-sorted Read/Write RAM consistency, coset low-degree extensions (LDE) committed via
//! domain-separated BLAKE3 Merkle trees, and dual-term batched Trace + Aux + Split-Quotient FRI
//! over `Fp2`.
//!
//! ## Honest Cryptographic Soundness & Arithmetic Disclosure
//! All parameters are explicitly disclosed and validated via [`ZkAirSoundnessParams`]:
//! - Base field: 64-bit Goldilocks (`p = 2^64 - 2^32 + 1`).
//! - Extension / challenge field: `Fp2 = Fp[u] / (u^2 - 7)` (`7` is a quadratic non-residue mod `p`,
//!   proved in `NobleZkAirSem.lean`), `challenge_field_bits = 128`, with explicit Schwartz-Zippel
//!   domain loss `ceil(log2(M))` subtracted from `128` so
//!   `conjectured_soundness_bits = min(128 - ceil(log2(M)), query_proximity_bits)` (`>= 112` for
//!   standard parameters with `num_queries = 60`, `blowup_factor = 8`).
//! - Zero-knowledge blinding: `zero_knowledge_blinding = true`. Every main trace column and every
//!   `Fp2` auxiliary column appends `blinding_rows = 2 * num_queries + 4` cryptographically
//!   domain-separated random blinding rows on `H`, ensuring any `<= 2 * num_queries` opened coset
//!   evaluations are statistically uniform and leak zero witness information while strictly
//!   preserving `deg(T_c) < N` and `deg(A_c) < N`.
//! - Dual-term batched FRI over `Fp2`: EVERY main trace column `T_c`, EVERY `Fp2` auxiliary column
//!   `A_c` (LogUp inverse helpers, `S_logup`, `Z_ram`), and EVERY split quotient chunk `Q_0, Q_1, Q_2`
//!   is degree-bounded `< N` via `(beta_lo_c + beta_hi_c * X^N) * col_c(X)` inside `P_batch(X)`
//!   (`deg < 2*N`), preventing rational-pole and `X^D` wraparound forgeries.
//! - Arithmetic domain: [`AirArithmeticDomain::TwoLimbMod2Pow64`]. Full 64-bit wrapping arithmetic
//!   (`add`, `sub`, `mul` `mod 2^64`), bitwise ops (`band`, `bor`, `bxor`, `shl`, `shr`), unsigned
//!   and signed comparisons (`eq`, `ne`, `ult`, `ule`, `slt`, `sle`), and dynamic 8-byte aligned
//!   Read/Write RAM (`buf.load.u64`, `buf.store.u64`) achieve 100% bit-exact parity with
//!   `eval_store_world_ssa`.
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

/// Multiplicative generator `g = 7` of `F_p^*` and quadratic non-residue defining `Fp2 = Fp[u]/(u^2 - 7)`.
pub const GOLDILOCKS_GENERATOR: u64 = 7;

/// Quadratic non-residue `w = 7` defining `Fp2 = Fp[u] / (u^2 - 7)`.
pub const FP2_NON_RESIDUE: u64 = 7;

/// Primitive `2^32`-th root of unity in `F_p^*`: `7^((p - 1) / 2^32) mod p`.
pub const GOLDILOCKS_TWO_ADIC_ROOT_32: u64 = 1_753_635_133_440_165_772;

/// Coset shift `g = 7` disjoint from any power-of-two trace subgroup `H` (`|H| <= 2^32`).
pub const GOLDILOCKS_COSET_SHIFT: u64 = 7;

/// Default maximum execution steps supported by the bounded-loop AIR trace generator.
pub const DEFAULT_MAX_TRACE_STEPS: usize = 4096;

/// Default maximum fixed memory cells (preserved constant for compatibility).
pub const DEFAULT_MAX_MEM_CELLS: usize = 64;

/// Strict per-buffer u64 cell constant (preserved constant for compatibility).
pub const CELLS_PER_BUFFER: usize = 16;

/// Fixed public lookup table size (`256` entries for `U8`, `XOR4`, and `AND4`).
pub const LOGUP_TABLE_SIZE: usize = 256;

/// Disjoint LogUp namespace tags.
const TAG_U8: u64 = 1;
const TAG_XOR4: u64 = 2;
const TAG_AND4: u64 = 3;

const TWO_POW_16: u64 = 1u64 << 16;
const TWO_POW_24: u64 = 1u64 << 24;
const TWO_POW_31: u64 = 1u64 << 31;
const TWO_POW_32: u64 = 1u64 << 32;

const PROG_DOMAIN: &[u8] = b"noble-zk-air-prog/v3";
const TRANSCRIPT_DOMAIN: &[u8] = b"noble-zk-air-fs/v3";
const MERKLE_LEAF_DOMAIN: &[u8] = b"noble-zk-air-leaf/v3";
const MERKLE_NODE_DOMAIN: &[u8] = b"noble-zk-air-node/v3";
const BLIND_PRNG_DOMAIN: &[u8] = b"noble-zk-air-blind/v3";
const DEFAULT_BLIND_SEED_DOMAIN: &[u8] = b"noble-zk-air-default-seed/v3";

/// Explicit arithmetic domain disclosure for `.nssa ->` 128-bit ZK-AIR execution proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AirArithmeticDomain {
    /// Full 64-bit unsigned modular arithmetic (`mod 2^64`) via 2-limb 32-bit `(lo, hi)`
    /// decomposition, algebraic carry/borrow checks, LogUp `U8` + 4-bit bitwise lookup tables,
    /// and permutation-sorted Read/Write RAM consistency over `Fp2`.
    TwoLimbMod2Pow64,
}

impl AirArithmeticDomain {
    pub const fn tag(self) -> &'static [u8] {
        match self {
            Self::TwoLimbMod2Pow64 => b"TwoLimbMod2Pow64",
        }
    }
}

// ============================================================================
// Typed Errors (Distinct Fail-Closed Error Codes)
// ============================================================================

/// Distinct fail-closed error codes for AIR compilation, proving, and verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ZkAirError {
    /// Unsupported `.nssa` AST construct (e.g., external call, big-endian byte-packed op, sub-u64 RAM).
    UnsupportedNssaConstruct(String),
    /// Memory access misaligned (`addr % 8 != 0`) or out of 32-bit flat RAM range (`addr >= 2^32`).
    BufferOffsetOutOfBounds {
        base: usize,
        byte_offset: u64,
        cells_per_buffer: usize,
        detail: String,
    },
    /// Deserialized or supplied `AirProgram` failed structural well-formedness validation.
    InvalidAirProgram(String),
    /// Field element exceeds the Goldilocks modulus `p`.
    FieldElementOutOfRange { value: u64 },
    /// Invalid soundness configuration or inconsistent disclosure fields.
    InvalidSoundnessParams(String),
    /// Execution did not halt within the bounded step budget or trapped.
    ExecutionFailed(String),
    /// Direct trace algebraic, LogUp, or RAM consistency violation detected before/during proving.
    TraceConstraintViolation { row: usize, detail: String },
    /// Claimed `program_blake3` does not match the verifier's compiled AIR program digest.
    ProgramHashMismatch {
        expected: [u8; 32],
        found: [u8; 32],
    },
    /// Public input/output/RAM arity, alignment, or uniqueness violation.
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
    /// Opened trace/aux/quotient row failed composition identity or FRI layer-0 `P_batch(x)` binding.
    CompositionMismatch {
        query_index: usize,
        lde_index: usize,
        expected: Fp2,
        found: Fp2,
    },
    /// FRI split-and-fold consistency check failed between consecutive layers.
    FriFoldingMismatch {
        query_index: usize,
        round: usize,
        expected: Fp2,
        found: Fp2,
    },
    /// Final FRI constant polynomial check failed (degree bound violation / forged witness / pole).
    FriFinalPolyMismatch {
        query_index: usize,
        expected: Fp2,
        found: Fp2,
    },
}

impl ZkAirError {
    /// Stable machine-readable error code string.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::UnsupportedNssaConstruct(_) => "E_ZKAIR_UNSUPPORTED_NSSA",
            Self::BufferOffsetOutOfBounds { .. } => "E_ZKAIR_BUFFER_OOB",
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
// Goldilocks Base Field F_p & Quadratic Extension Field Fp2 = F_p[u]/(u^2 - 7)
// ============================================================================

/// Canonical element of the 64-bit Goldilocks prime field `F_p` (`0 <= val < GOLDILOCKS_P`).
/// Deserialization enforces `< GOLDILOCKS_P` fail-closed.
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
    pub const SEVEN: Self = Self(FP2_NON_RESIDUE);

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

    pub const fn to_le_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }
}

/// Canonical element of the quadratic extension field `Fp2 = F_p[u] / (u^2 - 7)` (`|Fp2| = p^2 ≈ 2^128`).
/// Deserialization validates BOTH coordinates `< GOLDILOCKS_P` fail-closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(try_from = "Fp2Raw")]
pub struct Fp2 {
    pub c0: Goldilocks,
    pub c1: Goldilocks,
}

#[derive(Deserialize)]
struct Fp2Raw {
    c0: u64,
    c1: u64,
}

impl TryFrom<Fp2Raw> for Fp2 {
    type Error = ZkAirError;

    fn try_from(raw: Fp2Raw) -> Result<Self, Self::Error> {
        Self::try_from_canonical(raw.c0, raw.c1)
    }
}

impl Fp2 {
    pub const ZERO: Self = Self {
        c0: Goldilocks::ZERO,
        c1: Goldilocks::ZERO,
    };
    pub const ONE: Self = Self {
        c0: Goldilocks::ONE,
        c1: Goldilocks::ZERO,
    };
    pub const TWO: Self = Self {
        c0: Goldilocks::TWO,
        c1: Goldilocks::ZERO,
    };

    pub const fn new(c0: Goldilocks, c1: Goldilocks) -> Self {
        Self { c0, c1 }
    }

    pub const fn from_base(c0: Goldilocks) -> Self {
        Self {
            c0,
            c1: Goldilocks::ZERO,
        }
    }

    pub const fn try_from_canonical(c0: u64, c1: u64) -> Result<Self, ZkAirError> {
        if c0 >= GOLDILOCKS_P {
            return Err(ZkAirError::FieldElementOutOfRange { value: c0 });
        }
        if c1 >= GOLDILOCKS_P {
            return Err(ZkAirError::FieldElementOutOfRange { value: c1 });
        }
        Ok(Self {
            c0: Goldilocks(c0),
            c1: Goldilocks(c1),
        })
    }

    pub const fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }

    pub const fn add(self, rhs: Self) -> Self {
        Self {
            c0: self.c0.add(rhs.c0),
            c1: self.c1.add(rhs.c1),
        }
    }

    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            c0: self.c0.sub(rhs.c0),
            c1: self.c1.sub(rhs.c1),
        }
    }

    pub const fn neg(self) -> Self {
        Self {
            c0: self.c0.neg(),
            c1: self.c1.neg(),
        }
    }

    /// `(a0 + a1 u)(b0 + b1 u) = (a0 b0 + 7 a1 b1) + (a0 b1 + a1 b0) u`.
    pub const fn mul(self, rhs: Self) -> Self {
        let a0b0 = self.c0.mul(rhs.c0);
        let a1b1 = self.c1.mul(rhs.c1);
        let a0b1 = self.c0.mul(rhs.c1);
        let a1b0 = self.c1.mul(rhs.c0);
        Self {
            c0: a0b0.add(Goldilocks::SEVEN.mul(a1b1)),
            c1: a0b1.add(a1b0),
        }
    }

    pub const fn mul_base(self, rhs: Goldilocks) -> Self {
        Self {
            c0: self.c0.mul(rhs),
            c1: self.c1.mul(rhs),
        }
    }

    pub const fn square(self) -> Self {
        self.mul(self)
    }

    /// Field norm `N(a0 + a1 u) = a0^2 - 7 a1^2 ∈ F_p` (nonzero iff `self != 0`).
    pub const fn norm(self) -> Goldilocks {
        let a0_sq = self.c0.mul(self.c0);
        let a1_sq = self.c1.mul(self.c1);
        a0_sq.sub(Goldilocks::SEVEN.mul(a1_sq))
    }

    /// Multiplicative inverse in `Fp2`: `(a0 - a1 u) / (a0^2 - 7 a1^2)`.
    pub const fn inv(self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let inv_norm = match self.norm().inv() {
            Some(v) => v,
            None => return None,
        };
        Some(Self {
            c0: self.c0.mul(inv_norm),
            c1: self.c1.neg().mul(inv_norm),
        })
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

    pub fn to_le_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&self.c0.to_le_bytes());
        out[8..16].copy_from_slice(&self.c1.to_le_bytes());
        out
    }
}

// ============================================================================
// Honest 128-Bit Soundness Parameter Disclosure
// ============================================================================

const fn ceil_log2_usize(m: usize) -> u32 {
    if m <= 1 {
        0
    } else {
        usize::BITS - (m - 1).leading_zeros()
    }
}

/// Canonical number of random blinding rows for zero-knowledge hiding of `num_queries` openings.
/// Each query opens at most 2 coset evaluations (`x`, `omega * x`), so `2 * num_queries + 4`
/// independent blinding rows guarantee strict statistical uniformity across all opened queries.
pub const fn canonical_blinding_rows(num_queries: usize) -> usize {
    num_queries.saturating_mul(2).saturating_add(4)
}

/// Explicit, honest cryptographic soundness disclosure for a 128-bit `Fp2` ZK-AIR proof.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkAirSoundnessParams {
    /// Field name (`"Goldilocks-Fp2"`).
    pub field_name: String,
    /// Prime field modulus (`2^64 - 2^32 + 1`).
    pub field_modulus: u64,
    /// Bit width of the base field (`64`).
    pub field_bits: u32,
    /// Quadratic extension degree (`2` for `Fp2 = Fp[u]/(u^2 - 7)`).
    pub extension_degree: u32,
    /// Bit width of Fiat-Shamir random challenges (`128` over `Fp2`).
    pub challenge_field_bits: u32,
    /// Explicit arithmetic domain binding (`TwoLimbMod2Pow64`).
    pub arithmetic_domain: AirArithmeticDomain,
    /// Reed-Solomon LDE blowup factor `D / N` (power of two, `>= 4`).
    pub blowup_factor: usize,
    /// Number of strictly distinct FRI query openings per proof.
    pub num_queries: usize,
    /// FRI folding factor per round (`2` = radix-2 split-and-fold).
    pub fri_folding_factor: usize,
    /// Cryptographic hash function used for Merkle trees & Fiat-Shamir (`"BLAKE3-256"`).
    pub hash_function: String,
    /// Honest zero-knowledge disclosure: `true` (domain-separated random blinding rows on `H`
    /// masking every trace and auxiliary polynomial on the opened coset).
    pub zero_knowledge_blinding: bool,
    /// Number of random blinding rows appended to every trace and auxiliary column (`2*q + 4`).
    pub blinding_rows: usize,
    /// Conjectured FRI query proximity bits (`num_queries * log2(blowup_factor / 2)` for `deg < 2N`).
    pub query_proximity_bits: u32,
    /// Exact Schwartz-Zippel domain loss bits (`ceil(log2(M))`) subtracted from `challenge_field_bits`.
    pub schwartz_zippel_domain_loss_bits: u32,
    /// Honest overall conjectured soundness bits
    /// (`min(challenge_field_bits - schwartz_zippel_domain_loss_bits, query_proximity_bits)`).
    pub conjectured_soundness_bits: u32,
}

impl ZkAirSoundnessParams {
    /// Construct validated soundness parameters with honest 128-bit `Fp2` Schwartz-Zippel accounting.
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
        let blinding_rows = canonical_blinding_rows(num_queries);
        if trace_len < LOGUP_TABLE_SIZE.saturating_add(blinding_rows) {
            return Err(ZkAirError::InvalidSoundnessParams(format!(
                "trace_len ({trace_len}) too small for LogUp table ({LOGUP_TABLE_SIZE}) + blinding_rows ({blinding_rows})"
            )));
        }
        let active_len = trace_len - blinding_rows;
        let d = trace_len.checked_mul(blowup_factor).ok_or_else(|| {
            ZkAirError::InvalidSoundnessParams("LDE domain size overflow".to_string())
        })?;
        if num_queries > d {
            return Err(ZkAirError::InvalidSoundnessParams(format!(
                "num_queries ({num_queries}) exceeds LDE domain size ({d}); distinct queries impossible"
            )));
        }
        let total_cols = prog
            .trace_width()
            .saturating_add(prog.aux_trace_width())
            .saturating_add(3);
        let m_total = prog
            .constraint_count()
            .saturating_add(d)
            .saturating_add(total_cols.saturating_mul(2))
            .saturating_add(active_len.saturating_mul(2));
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
        let challenge_field_bits = 128u32;
        let schwartz_zippel_domain_loss_bits = ceil_log2_usize(domain_m.max(2));
        let effective_challenge_bits =
            challenge_field_bits.saturating_sub(schwartz_zippel_domain_loss_bits);
        let conjectured_soundness_bits = query_proximity_bits.min(effective_challenge_bits);
        Ok(Self {
            field_name: "Goldilocks-Fp2".to_string(),
            field_modulus: GOLDILOCKS_P,
            field_bits: 64,
            extension_degree: 2,
            challenge_field_bits,
            arithmetic_domain: AirArithmeticDomain::TwoLimbMod2Pow64,
            blowup_factor,
            num_queries,
            fri_folding_factor: 2,
            hash_function: "BLAKE3-256".to_string(),
            zero_knowledge_blinding: true,
            blinding_rows: canonical_blinding_rows(num_queries),
            query_proximity_bits,
            schwartz_zippel_domain_loss_bits,
            conjectured_soundness_bits,
        })
    }

    /// Standard 128-bit ZK-STARK parameters: blowup = 8 (rate 1/4, 2 bits/query),
    /// 60 strictly distinct queries (`>= 40`, 120 proximity bits), `Fp2` 128-bit challenges,
    /// `blinding_rows = 124`, honest `conjectured_soundness_bits = 113 >= 112`.
    pub fn standard() -> Self {
        let loss = ceil_log2_usize(8 * DEFAULT_MAX_TRACE_STEPS);
        let q = 60usize;
        let prox = (q as u32) * 2;
        Self {
            field_name: "Goldilocks-Fp2".to_string(),
            field_modulus: GOLDILOCKS_P,
            field_bits: 64,
            extension_degree: 2,
            challenge_field_bits: 128,
            arithmetic_domain: AirArithmeticDomain::TwoLimbMod2Pow64,
            blowup_factor: 8,
            num_queries: q,
            fri_folding_factor: 2,
            hash_function: "BLAKE3-256".to_string(),
            zero_knowledge_blinding: true,
            blinding_rows: canonical_blinding_rows(q),
            query_proximity_bits: prox,
            schwartz_zippel_domain_loss_bits: loss,
            conjectured_soundness_bits: prox.min(128u32.saturating_sub(loss)),
        }
    }

    fn validate(&self) -> Result<(), ZkAirError> {
        let Self {
            field_name,
            field_modulus,
            field_bits,
            extension_degree,
            challenge_field_bits,
            arithmetic_domain,
            blowup_factor,
            num_queries,
            fri_folding_factor,
            hash_function,
            zero_knowledge_blinding,
            blinding_rows,
            query_proximity_bits,
            schwartz_zippel_domain_loss_bits,
            conjectured_soundness_bits,
        } = self;
        let expected = Self::new(*blowup_factor, *num_queries)?;
        if field_name != &expected.field_name
            || *field_modulus != expected.field_modulus
            || *field_bits != expected.field_bits
            || *extension_degree != expected.extension_degree
            || *challenge_field_bits != expected.challenge_field_bits
            || *arithmetic_domain != AirArithmeticDomain::TwoLimbMod2Pow64
            || *fri_folding_factor != expected.fri_folding_factor
            || hash_function != &expected.hash_function
            || *zero_knowledge_blinding != expected.zero_knowledge_blinding
            || *blinding_rows != expected.blinding_rows
            || *query_proximity_bits != expected.query_proximity_bits
            || *schwartz_zippel_domain_loss_bits == 0
            || *conjectured_soundness_bits
                != (*query_proximity_bits).min(
                    (*challenge_field_bits).saturating_sub(*schwartz_zippel_domain_loss_bits),
                )
        {
            return Err(ZkAirError::InvalidSoundnessParams(
                "soundness parameter fields are inconsistent with canonical 128-bit Fp2 ZK-STARK disclosure"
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
// Goldilocks & Fp2 Radix-2 NTT & Coset LDE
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

/// In-place forward radix-2 Cooley-Tukey NTT over the Goldilocks base field.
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

/// In-place inverse radix-2 NTT over the Goldilocks base field (evaluations -> coeffs).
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

/// Coset Low-Degree Extension over `F_p`: interpolates `col` (length `N`) on `{omega_N^i}`
/// and evaluates on the shifted coset `{g * omega_D^j}` of length `D = N * blowup`.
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

/// Coset Low-Degree Extension over `Fp2` (exploiting linearity of `omega_D ∈ F_p` across `c0, c1`).
pub fn coset_lde_fp2(col: &[Fp2], blowup: usize) -> Result<Vec<Fp2>, ZkAirError> {
    let c0: Vec<Goldilocks> = col.iter().map(|v| v.c0).collect();
    let c1: Vec<Goldilocks> = col.iter().map(|v| v.c1).collect();
    let e0 = coset_lde(&c0, blowup)?;
    let e1 = coset_lde(&c1, blowup)?;
    Ok(e0
        .into_iter()
        .zip(e1)
        .map(|(a, b)| Fp2::new(a, b))
        .collect())
}

/// Inverse coset NTT over `Fp2`: maps evaluations on `{g * omega_D^j}` to polynomial coefficients.
fn coset_interpolate_fp2(coset_evals: &[Fp2]) -> Result<Vec<Fp2>, ZkAirError> {
    let d = coset_evals.len();
    if !d.is_power_of_two() {
        return Err(ZkAirError::MalformedProofStructure(
            "coset_interpolate_fp2 requires power-of-two length".to_string(),
        ));
    }
    let mut c0: Vec<Goldilocks> = coset_evals.iter().map(|v| v.c0).collect();
    let mut c1: Vec<Goldilocks> = coset_evals.iter().map(|v| v.c1).collect();
    ntt_inverse(&mut c0)?;
    ntt_inverse(&mut c1)?;
    let inv_shift = Goldilocks(GOLDILOCKS_COSET_SHIFT)
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("coset shift not invertible".into()))?;
    let mut inv_pow = Goldilocks::ONE;
    let mut coeffs = Vec::with_capacity(d);
    for (a, b) in c0.into_iter().zip(c1) {
        coeffs.push(Fp2::new(a.mul(inv_pow), b.mul(inv_pow)));
        inv_pow = inv_pow.mul(inv_shift);
    }
    Ok(coeffs)
}

/// Forward coset evaluation of an `Fp2` polynomial (coeffs length `<= d`) on `{g * omega_D^j}`.
fn coset_eval_coeffs_fp2(coeffs: &[Fp2], d: usize) -> Result<Vec<Fp2>, ZkAirError> {
    if !d.is_power_of_two() || coeffs.len() > d {
        return Err(ZkAirError::MalformedProofStructure(
            "invalid coset_eval_coeffs_fp2 dimensions".to_string(),
        ));
    }
    let mut c0 = vec![Goldilocks::ZERO; d];
    let mut c1 = vec![Goldilocks::ZERO; d];
    let shift = Goldilocks(GOLDILOCKS_COSET_SHIFT);
    let mut shift_pow = Goldilocks::ONE;
    for (i, &coeff) in coeffs.iter().enumerate() {
        c0[i] = coeff.c0.mul(shift_pow);
        c1[i] = coeff.c1.mul(shift_pow);
        shift_pow = shift_pow.mul(shift);
    }
    ntt_forward(&mut c0)?;
    ntt_forward(&mut c1)?;
    Ok(c0
        .into_iter()
        .zip(c1)
        .map(|(a, b)| Fp2::new(a, b))
        .collect())
}

// ============================================================================
// Domain-Separated BLAKE3 Merkle Tree & Blinding CSPRNG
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

#[derive(Clone, Debug)]
struct MerkleTree {
    num_leaves: usize,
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

/// Cryptographically domain-separated BLAKE3 PRF for zero-knowledge trace/aux blinding rows.
struct BlindingPrf {
    seed: [u8; 32],
    counter: u64,
}

impl BlindingPrf {
    fn new(seed: [u8; 32], domain_tag: &[u8]) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(BLIND_PRNG_DOMAIN);
        h.update(domain_tag);
        h.update(&seed);
        Self {
            seed: *h.finalize().as_bytes(),
            counter: 0,
        }
    }

    fn next_goldilocks(&mut self) -> Goldilocks {
        for attempt in 0u64..16 {
            let mut h = blake3::Hasher::new();
            h.update(&self.seed);
            h.update(&self.counter.to_le_bytes());
            h.update(&attempt.to_le_bytes());
            self.counter = self.counter.wrapping_add(1);
            let digest = *h.finalize().as_bytes();
            let mut raw = [0u8; 8];
            raw.copy_from_slice(&digest[0..8]);
            let v = u64::from_le_bytes(raw);
            if v < GOLDILOCKS_P {
                return Goldilocks(v);
            }
        }
        Goldilocks::ONE
    }

    fn next_fp2(&mut self) -> Fp2 {
        Fp2::new(self.next_goldilocks(), self.next_goldilocks())
    }
}

// ============================================================================
// Deterministic BLAKE3 Fiat-Shamir Transcript (128-Bit Fp2 Challenges)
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

    fn absorb_u64_slice(&mut self, tag: &[u8], vals: &[u64]) {
        let mut bytes = Vec::with_capacity(vals.len() * 8);
        for &v in vals {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        self.absorb_bytes(tag, &bytes);
    }

    fn absorb_ram_entries(&mut self, tag: &[u8], entries: &[RamEntry]) {
        let mut bytes = Vec::with_capacity(entries.len() * 16);
        for e in entries {
            bytes.extend_from_slice(&e.addr.to_le_bytes());
            bytes.extend_from_slice(&e.val.to_le_bytes());
        }
        self.absorb_bytes(tag, &bytes);
    }

    fn absorb_fp2(&mut self, tag: &[u8], v: Fp2) {
        self.absorb_bytes(tag, &v.to_le_bytes());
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

    fn squeeze_base(&mut self, label: &[u8]) -> Goldilocks {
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

    /// Squeeze a canonical 128-bit challenge uniformly from `Fp2`.
    fn squeeze_fp2(&mut self, label: &[u8]) -> Fp2 {
        let c0 = self.squeeze_base(label);
        let c1 = self.squeeze_base(label);
        Fp2::new(c0, c1)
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
// Public LogUp Lookup Tables (`U8`, `XOR4`, `AND4`) & Exact Verifier Evaluator
// ============================================================================

#[inline]
const fn encode_u8_entry(b: u64) -> u64 {
    TAG_U8 * 65536 + b
}

#[inline]
const fn encode_xor4_entry(a: u64, b: u64, c: u64) -> u64 {
    TAG_XOR4 * 65536 + a * 256 + b * 16 + c
}

#[inline]
const fn encode_and4_entry(a: u64, b: u64, c: u64) -> u64 {
    TAG_AND4 * 65536 + a * 256 + b * 16 + c
}

fn build_fixed_table_u8() -> [Goldilocks; LOGUP_TABLE_SIZE] {
    let mut tbl = [Goldilocks::ZERO; LOGUP_TABLE_SIZE];
    for (i, slot) in tbl.iter_mut().enumerate() {
        *slot = Goldilocks(encode_u8_entry(i as u64));
    }
    tbl
}

fn build_fixed_table_xor4() -> [Goldilocks; LOGUP_TABLE_SIZE] {
    let mut tbl = [Goldilocks::ZERO; LOGUP_TABLE_SIZE];
    for (i, slot) in tbl.iter_mut().enumerate() {
        let a = (i >> 4) as u64;
        let b = (i & 15) as u64;
        *slot = Goldilocks(encode_xor4_entry(a, b, a ^ b));
    }
    tbl
}

fn build_fixed_table_and4() -> [Goldilocks; LOGUP_TABLE_SIZE] {
    let mut tbl = [Goldilocks::ZERO; LOGUP_TABLE_SIZE];
    for (i, slot) in tbl.iter_mut().enumerate() {
        let a = (i >> 4) as u64;
        let b = (i & 15) as u64;
        *slot = Goldilocks(encode_and4_entry(a, b, a & b));
    }
    tbl
}

/// Evaluates the exact fixed public table polynomials `(T_u8(x), T_xor4(x), T_and4(x))` at any
/// coset point `x ∉ H` using shared Montgomery batch inversion (`1` single `inv()`, `O(256)` muls).
///
/// Each table polynomial `T(X)` (degree `< N`) takes `table[i]` on `omega_n^i` for `0 <= i < 256`
/// and `table[0]` on `omega_n^i` for `256 <= i < N`, so:
///   `T(x) = table[0] + ((x^N - 1) / N) * sum_{i=0}^{255} (table[i] - table[0]) * omega_n^i / (x - omega_n^i)`.
struct FixedTableEvals {
    u8_val: Goldilocks,
    xor4_val: Goldilocks,
    and4_val: Goldilocks,
}

fn eval_fixed_tables_at_point(
    x: Goldilocks,
    trace_len: usize,
    omega_n: Goldilocks,
    inv_n: Goldilocks,
    tbl_u8: &[Goldilocks; LOGUP_TABLE_SIZE],
    tbl_xor4: &[Goldilocks; LOGUP_TABLE_SIZE],
    tbl_and4: &[Goldilocks; LOGUP_TABLE_SIZE],
) -> Result<FixedTableEvals, ZkAirError> {
    let mut omega_pows = [Goldilocks::ZERO; LOGUP_TABLE_SIZE];
    let mut denoms = [Goldilocks::ZERO; LOGUP_TABLE_SIZE];
    let mut prefix = [Goldilocks::ZERO; LOGUP_TABLE_SIZE];

    let mut w = Goldilocks::ONE;
    let mut acc = Goldilocks::ONE;
    for i in 0..LOGUP_TABLE_SIZE {
        omega_pows[i] = w;
        let d = x.sub(w);
        denoms[i] = d;
        acc = acc.mul(d);
        prefix[i] = acc;
        w = w.mul(omega_n);
    }
    let mut inv_acc = acc.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with trace subgroup".to_string())
    })?;

    let mut sum_u8 = Goldilocks::ZERO;
    let mut sum_xor4 = Goldilocks::ZERO;
    let mut sum_and4 = Goldilocks::ZERO;

    let base_u8 = tbl_u8[0];
    let base_xor4 = tbl_xor4[0];
    let base_and4 = tbl_and4[0];

    for i in (0..LOGUP_TABLE_SIZE).rev() {
        let prev = if i == 0 {
            Goldilocks::ONE
        } else {
            prefix[i - 1]
        };
        let inv_d = inv_acc.mul(prev);
        inv_acc = inv_acc.mul(denoms[i]);
        let lagrange_w = omega_pows[i].mul(inv_d);
        sum_u8 = sum_u8.add(tbl_u8[i].sub(base_u8).mul(lagrange_w));
        sum_xor4 = sum_xor4.add(tbl_xor4[i].sub(base_xor4).mul(lagrange_w));
        sum_and4 = sum_and4.add(tbl_and4[i].sub(base_and4).mul(lagrange_w));
    }

    let z_h = x.pow(trace_len as u64).sub(Goldilocks::ONE);
    let scale = z_h.mul(inv_n);
    Ok(FixedTableEvals {
        u8_val: base_u8.add(scale.mul(sum_u8)),
        xor4_val: base_xor4.add(scale.mul(sum_xor4)),
        and4_val: base_and4.add(scale.mul(sum_and4)),
    })
}

fn build_table_column_lde(
    tbl: &[Goldilocks; LOGUP_TABLE_SIZE],
    trace_len: usize,
    blowup: usize,
) -> Result<Vec<Goldilocks>, ZkAirError> {
    let mut col = vec![tbl[0]; trace_len];
    col[0..LOGUP_TABLE_SIZE].copy_from_slice(tbl);
    coset_lde(&col, blowup)
}

// ============================================================================
// AIR Step Machine IR & `.nssa -> AIR` Compiler (Full 64-Bit + Dynamic RAM)
// ============================================================================

/// Atomic step-machine instructions lowered from arbitrary bounded-loop `.nssa` kernels.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AirInstr {
    SetConst { dst: usize, imm: u64 },
    Copy { dst: usize, src: usize },
    Add { dst: usize, lhs: usize, rhs: usize },
    Sub { dst: usize, lhs: usize, rhs: usize },
    Mul { dst: usize, lhs: usize, rhs: usize },
    Band { dst: usize, lhs: usize, rhs: usize },
    Bor { dst: usize, lhs: usize, rhs: usize },
    Bxor { dst: usize, lhs: usize, rhs: usize },
    Shl { dst: usize, lhs: usize, rhs: usize },
    Shr { dst: usize, lhs: usize, rhs: usize },
    Eq { dst: usize, lhs: usize, rhs: usize },
    Ne { dst: usize, lhs: usize, rhs: usize },
    Ult { dst: usize, lhs: usize, rhs: usize },
    Ule { dst: usize, lhs: usize, rhs: usize },
    Slt { dst: usize, lhs: usize, rhs: usize },
    Sle { dst: usize, lhs: usize, rhs: usize },
    RamLoad { dst: usize, base: usize, idx: usize },
    RamStore { base: usize, idx: usize, src: usize },
    JumpIfZero { cond: usize, target_pc: usize },
    Jump { target_pc: usize },
    Halt { ret_slot: usize },
}

/// Public initial or final RAM entry `(byte_addr, val)` (8-byte aligned, `addr < 2^32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct RamEntry {
    pub addr: u64,
    pub val: u64,
}

/// Deterministic column layout for an [`AirProgram`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirColumnLayout {
    pub num_regs: usize,
    pub num_instrs: usize,
    pub has_mul: bool,
    pub has_shift: bool,
    pub has_bitwise: bool,
    pub has_signed_cmp: bool,
    pub has_ram: bool,
    pub u8_cpu_len: usize,
    pub reg_lo_off: usize,
    pub reg_hi_off: usize,
    pub sel_off: usize,
    pub u8_cpu_off: usize,
    pub shift_off: usize,
    pub bw_a_off: usize,
    pub bw_b_off: usize,
    pub bw_c_off: usize,
    pub signed_msb_off: usize,
    pub ram_off: usize,
    pub mult_u8_col: usize,
    pub mult_xor4_col: usize,
    pub mult_and4_col: usize,
    pub main_width: usize,
    // Auxiliary Fp2 column offsets
    pub num_u8_queries: usize,
    pub num_u8_pairs: usize,
    pub aux_u8_off: usize,
    pub aux_bw_off: usize,
    pub aux_tab_u8_col: usize,
    pub aux_tab_xor4_col: usize,
    pub aux_tab_and4_col: usize,
    pub aux_s_logup_col: usize,
    pub aux_z_ram_col: usize,
    pub aux_width: usize,
}

const COL_PC: usize = 0;
const COL_STEP: usize = 1;
const COL_AUX_INV_LO: usize = 2;
const COL_AUX_INV_HI: usize = 3;
const COL_EQ_LO: usize = 4;
const COL_EQ_HI: usize = 5;
const COL_CARRY_LO: usize = 6;
const COL_CARRY_HI: usize = 7;

// RAM block relative offsets (16 columns)
const RAM_E_ADDR: usize = 0;
const RAM_E_VLO: usize = 1;
const RAM_E_VHI: usize = 2;
const RAM_S_ACTIVE: usize = 3;
const RAM_S_ADDR: usize = 4;
const RAM_S_TS: usize = 5;
const RAM_S_VLO: usize = 6;
const RAM_S_VHI: usize = 7;
const RAM_S_WR: usize = 8;
const RAM_SAME_ADDR: usize = 9;
const RAM_NEW_ADDR: usize = 10;
const RAM_DIFF_B0: usize = 11;
const RAM_DIFF_B1: usize = 12;
const RAM_DIFF_B2: usize = 13;
const RAM_DIFF_B3: usize = 14;
const RAM_WB3_X8: usize = 15;

// Shift block relative offsets (12 columns)
const SH_S0: usize = 0;
const SH_S1: usize = 1;
const SH_S2: usize = 2;
const SH_S3: usize = 3;
const SH_S4: usize = 4;
const SH_S5: usize = 5;
const SH_Q0: usize = 6;
const SH_Q1: usize = 7;
const SH_P2: usize = 8;
const SH_P4: usize = 9;
const SH_P8: usize = 10;
const SH_P16: usize = 11;

impl AirColumnLayout {
    pub fn from_prog(prog: &AirProgram) -> Self {
        let mut has_mul = false;
        let mut has_shift = false;
        let mut has_bitwise = false;
        let mut has_signed_cmp = false;
        let mut has_ram = false;
        for ins in &prog.instrs {
            match *ins {
                AirInstr::Mul { .. } => has_mul = true,
                AirInstr::Shl { .. } | AirInstr::Shr { .. } => has_shift = true,
                AirInstr::Band { .. } | AirInstr::Bor { .. } | AirInstr::Bxor { .. } => {
                    has_bitwise = true
                }
                AirInstr::Slt { .. } | AirInstr::Sle { .. } => has_signed_cmp = true,
                AirInstr::RamLoad { .. } | AirInstr::RamStore { .. } => has_ram = true,
                AirInstr::SetConst { .. }
                | AirInstr::Copy { .. }
                | AirInstr::Add { .. }
                | AirInstr::Sub { .. }
                | AirInstr::Eq { .. }
                | AirInstr::Ne { .. }
                | AirInstr::Ult { .. }
                | AirInstr::Ule { .. }
                | AirInstr::JumpIfZero { .. }
                | AirInstr::Jump { .. }
                | AirInstr::Halt { .. } => {}
            }
        }
        let u8_cpu_len = if has_mul || has_shift || has_signed_cmp {
            30
        } else {
            8
        };
        let mut cur = 8usize;
        let reg_lo_off = cur;
        cur += prog.num_regs;
        let reg_hi_off = cur;
        cur += prog.num_regs;
        let sel_off = cur;
        cur += prog.instrs.len();
        let u8_cpu_off = cur;
        cur += u8_cpu_len;
        let shift_off = cur;
        if has_shift {
            cur += 12;
        }
        let bw_a_off = cur;
        if has_bitwise {
            cur += 16;
        }
        let bw_b_off = cur;
        if has_bitwise {
            cur += 16;
        }
        let bw_c_off = cur;
        if has_bitwise {
            cur += 16;
        }
        let signed_msb_off = cur;
        if has_signed_cmp {
            cur += 2;
        }
        let ram_off = cur;
        if has_ram {
            cur += 16;
        }
        let mult_u8_col = cur;
        cur += 1;
        let mult_xor4_col = cur;
        let mult_and4_col = cur + 1;
        if has_bitwise {
            cur += 2;
        }
        let main_width = cur;

        let num_u8_queries = u8_cpu_len + if has_ram { 5 } else { 0 };
        let num_u8_pairs = num_u8_queries.div_ceil(2);
        let mut ac = 0usize;
        let aux_u8_off = ac;
        ac += num_u8_pairs;
        let aux_bw_off = ac;
        if has_bitwise {
            ac += 8;
        }
        let aux_tab_u8_col = ac;
        ac += 1;
        let aux_tab_xor4_col = ac;
        let aux_tab_and4_col = ac + 1;
        if has_bitwise {
            ac += 2;
        }
        let aux_s_logup_col = ac;
        ac += 1;
        let aux_z_ram_col = ac;
        if has_ram {
            ac += 1;
        }
        let aux_width = ac;

        Self {
            num_regs: prog.num_regs,
            num_instrs: prog.instrs.len(),
            has_mul,
            has_shift,
            has_bitwise,
            has_signed_cmp,
            has_ram,
            u8_cpu_len,
            reg_lo_off,
            reg_hi_off,
            sel_off,
            u8_cpu_off,
            shift_off,
            bw_a_off,
            bw_b_off,
            bw_c_off,
            signed_msb_off,
            ram_off,
            mult_u8_col,
            mult_xor4_col,
            mult_and4_col,
            main_width,
            num_u8_queries,
            num_u8_pairs,
            aux_u8_off,
            aux_bw_off,
            aux_tab_u8_col,
            aux_tab_xor4_col,
            aux_tab_and4_col,
            aux_s_logup_col,
            aux_z_ram_col,
            aux_width,
        }
    }
}

/// Compiled deterministic AIR step program bound to the consumer-parsed `.nssa` AST hash.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AirProgram {
    pub fn_name: String,
    pub arity: usize,
    pub num_regs: usize,
    pub has_ram: bool,
    pub ret_slot: usize,
    pub halt_pc: usize,
    pub instrs: Vec<AirInstr>,
    pub nssa_ssa_blake3: String,
    pub program_blake3: [u8; 32],
}

impl AirProgram {
    pub fn layout(&self) -> AirColumnLayout {
        AirColumnLayout::from_prog(self)
    }

    /// Main base-field trace width.
    pub fn trace_width(&self) -> usize {
        self.layout().main_width
    }

    /// Auxiliary `Fp2` trace width (LogUp helpers + `S_logup` + optional `Z_ram`).
    pub fn aux_trace_width(&self) -> usize {
        self.layout().aux_width
    }

    /// Exact total number of algebraic AIR constraints combined via `alpha_seed ∈ Fp2`.
    pub fn constraint_count(&self) -> usize {
        let lay = self.layout();
        let nr = self.num_regs;
        let ni = self.instrs.len();
        let reg_frame_all = nr.saturating_mul(2);
        let reg_frame_skip1 = nr.saturating_sub(1).saturating_mul(2);

        // Group A: ni selector bools + sum=1 + pc_weighted=pc + LogUp helpers + table invs + RAM bools
        let mut group_a = ni
            .saturating_add(2)
            .saturating_add(lay.num_u8_pairs)
            .saturating_add(if lay.has_bitwise { 8 } else { 0 })
            .saturating_add(if lay.has_bitwise { 3 } else { 1 });
        if lay.has_ram {
            group_a = group_a.saturating_add(4);
        }

        // Group B: step_idx + LogUp running sum + RAM sorted & grand product + per-instruction transitions
        let mut group_b = 2usize; // step_idx + S_logup transition
        if lay.has_ram {
            group_b = group_b.saturating_add(10); // 9 sorted RAM constraints + Z_ram transition
        }
        for ins in &self.instrs {
            let per_ins = match *ins {
                AirInstr::SetConst { .. } | AirInstr::Copy { .. } => {
                    3usize.saturating_add(reg_frame_skip1)
                }
                AirInstr::Add { .. } | AirInstr::Sub { .. } => {
                    7usize.saturating_add(reg_frame_skip1)
                }
                AirInstr::Mul { .. } => 9usize.saturating_add(reg_frame_skip1),
                AirInstr::Band { .. } | AirInstr::Bor { .. } | AirInstr::Bxor { .. } => {
                    7usize.saturating_add(reg_frame_skip1)
                }
                AirInstr::Shl { .. } => 20usize.saturating_add(reg_frame_skip1),
                AirInstr::Shr { .. } => 22usize.saturating_add(reg_frame_skip1),
                AirInstr::Eq { .. } | AirInstr::Ne { .. } => {
                    9usize.saturating_add(reg_frame_skip1)
                }
                AirInstr::Ult { .. } | AirInstr::Ule { .. } => {
                    7usize.saturating_add(reg_frame_skip1)
                }
                AirInstr::Slt { .. } | AirInstr::Sle { .. } => {
                    11usize.saturating_add(reg_frame_skip1)
                }
                AirInstr::RamLoad { .. } => 10usize.saturating_add(reg_frame_skip1),
                AirInstr::RamStore { .. } => 10usize.saturating_add(reg_frame_all),
                AirInstr::JumpIfZero { .. } => 7usize.saturating_add(reg_frame_all),
                AirInstr::Jump { .. } | AirInstr::Halt { .. } => {
                    1usize.saturating_add(reg_frame_all)
                }
            };
            group_b = group_b.saturating_add(per_ins);
        }

        // Group C: pc + step + 2*nr regs + S_logup=0 + (if has_ram: 3)
        let group_c = 3usize
            .saturating_add(reg_frame_all)
            .saturating_add(if lay.has_ram { 3 } else { 0 });

        // Group D: halt_pc + ret_lo + ret_hi + S_logup final + (if has_ram: 1)
        let group_d = 4usize.saturating_add(if lay.has_ram { 1 } else { 0 });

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
            has_ram,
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
        h.update(&[u8::from(*has_ram)]);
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
                AirInstr::Band { dst, lhs, rhs } => {
                    h.update(&[6u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Bor { dst, lhs, rhs } => {
                    h.update(&[7u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Bxor { dst, lhs, rhs } => {
                    h.update(&[8u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Shl { dst, lhs, rhs } => {
                    h.update(&[9u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Shr { dst, lhs, rhs } => {
                    h.update(&[10u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Eq { dst, lhs, rhs } => {
                    h.update(&[11u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Ne { dst, lhs, rhs } => {
                    h.update(&[12u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Ult { dst, lhs, rhs } => {
                    h.update(&[13u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Ule { dst, lhs, rhs } => {
                    h.update(&[14u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Slt { dst, lhs, rhs } => {
                    h.update(&[15u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::Sle { dst, lhs, rhs } => {
                    h.update(&[16u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(lhs as u64).to_le_bytes());
                    h.update(&(rhs as u64).to_le_bytes());
                }
                AirInstr::RamLoad { dst, base, idx } => {
                    h.update(&[17u8]);
                    h.update(&(dst as u64).to_le_bytes());
                    h.update(&(base as u64).to_le_bytes());
                    h.update(&(idx as u64).to_le_bytes());
                }
                AirInstr::RamStore { base, idx, src } => {
                    h.update(&[18u8]);
                    h.update(&(base as u64).to_le_bytes());
                    h.update(&(idx as u64).to_le_bytes());
                    h.update(&(src as u64).to_le_bytes());
                }
                AirInstr::JumpIfZero { cond, target_pc } => {
                    h.update(&[19u8]);
                    h.update(&(cond as u64).to_le_bytes());
                    h.update(&(target_pc as u64).to_le_bytes());
                }
                AirInstr::Jump { target_pc } => {
                    h.update(&[20u8]);
                    h.update(&(target_pc as u64).to_le_bytes());
                }
                AirInstr::Halt { ret_slot } => {
                    h.update(&[21u8]);
                    h.update(&(ret_slot as u64).to_le_bytes());
                }
            }
        }
        *h.finalize().as_bytes()
    }
}

/// Fail-closed structural well-formedness validator for [`AirProgram`].
pub fn validate_air_program(prog: &AirProgram) -> Result<(), ZkAirError> {
    let AirProgram {
        fn_name: _,
        arity,
        num_regs,
        has_ram,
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

    let mut actual_has_ram = false;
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
            AirInstr::SetConst { dst, imm: _ } => {
                check_reg(dst, "dst")?;
                check_fallthrough()?;
            }
            AirInstr::Copy { dst, src } => {
                check_reg(dst, "dst")?;
                check_reg(src, "src")?;
                check_fallthrough()?;
            }
            AirInstr::Add { dst, lhs, rhs }
            | AirInstr::Sub { dst, lhs, rhs }
            | AirInstr::Mul { dst, lhs, rhs }
            | AirInstr::Band { dst, lhs, rhs }
            | AirInstr::Bor { dst, lhs, rhs }
            | AirInstr::Bxor { dst, lhs, rhs }
            | AirInstr::Shl { dst, lhs, rhs }
            | AirInstr::Shr { dst, lhs, rhs }
            | AirInstr::Eq { dst, lhs, rhs }
            | AirInstr::Ne { dst, lhs, rhs }
            | AirInstr::Ult { dst, lhs, rhs }
            | AirInstr::Ule { dst, lhs, rhs }
            | AirInstr::Slt { dst, lhs, rhs }
            | AirInstr::Sle { dst, lhs, rhs } => {
                check_reg(dst, "dst")?;
                check_reg(lhs, "lhs")?;
                check_reg(rhs, "rhs")?;
                check_fallthrough()?;
            }
            AirInstr::RamLoad { dst, base, idx } => {
                actual_has_ram = true;
                check_reg(dst, "dst")?;
                check_reg(base, "base")?;
                check_reg(idx, "idx")?;
                check_fallthrough()?;
            }
            AirInstr::RamStore { base, idx, src } => {
                actual_has_ram = true;
                check_reg(base, "base")?;
                check_reg(idx, "idx")?;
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

    if *has_ram != actual_has_ram {
        return Err(ZkAirError::InvalidAirProgram(format!(
            "AirProgram has_ram={has_ram} disagrees with instruction schedule ({actual_has_ram})"
        )));
    }

    Ok(())
}

struct AirBuilder {
    num_regs: usize,
    has_ram: bool,
    instrs: Vec<AirInstr>,
    loop_break_patches: Vec<Vec<usize>>,
}

impl AirBuilder {
    fn alloc_tmp_reg(&mut self) -> usize {
        let idx = self.num_regs;
        self.num_regs += 1;
        idx
    }

    fn lower_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), ZkAirError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                self.instrs.push(AirInstr::SetConst {
                    dst: *dst,
                    imm: *imm,
                });
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                self.instrs.push(AirInstr::Copy {
                    dst: *dst,
                    src: *src,
                });
                Ok(())
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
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
                    ScalarBinOp::Band => AirInstr::Band {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Bor => AirInstr::Bor {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Bxor => AirInstr::Bxor {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Shl => AirInstr::Shl {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Shr => AirInstr::Shr {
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
                    ScalarBinOp::Ult => AirInstr::Ult {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Ule => AirInstr::Ule {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Slt => AirInstr::Slt {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
                    ScalarBinOp::Sle => AirInstr::Sle {
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    },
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
                        "Load({rc:?}, {width:?}) requires RAM U64 in 64-bit word ZK-AIR"
                    )));
                }
                self.has_ram = true;
                self.instrs.push(AirInstr::RamLoad {
                    dst: *dst,
                    base: *base,
                    idx: *idx,
                });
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
                        "Store({rc:?}, {width:?}) requires RAM U64 in 64-bit word ZK-AIR"
                    )));
                }
                self.has_ram = true;
                self.instrs.push(AirInstr::RamStore {
                    base: *base,
                    idx: *idx,
                    src: *val,
                });
                Ok(())
            }
            StoreWorldStmt::LoadBE { .. } | StoreWorldStmt::StoreBE { .. } => {
                Err(ZkAirError::UnsupportedNssaConstruct(
                    "big-endian byte-packed memory ops are not supported in 64-bit word ZK-AIR"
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
                self.lower_stmt(else_body)?;
                let end_pc = self.instrs.len();
                self.instrs[jmp_end_idx] = AirInstr::Jump { target_pc: end_pc };
                Ok(())
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let one_reg = self.alloc_tmp_reg();
                let cont_reg = self.alloc_tmp_reg();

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

/// Compile a consumer-parsed `StoreWorldSsaProgram` into a deterministic 64-bit 2-limb [`AirProgram`].
pub fn compile_nssa_to_air(prog: &StoreWorldSsaProgram) -> Result<AirProgram, ZkAirError> {
    let mut builder = AirBuilder {
        num_regs: prog.num_slots().max(prog.arity()),
        has_ram: false,
        instrs: Vec::new(),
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
        has_ram: builder.has_ram,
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
// Trace Generation (2-Limb `mod 2^64` + LogUp + Permutation RAM + ZK Blinding)
// ============================================================================

/// Complete execution trace matrix (row-major, power-of-two `rows.len()`, with
/// `active_len = rows.len() - blinding_rows` execution rows + `blinding_rows` random rows).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AirTrace {
    pub rows: Vec<Vec<Goldilocks>>,
    pub active_len: usize,
    pub blinding_rows: usize,
    pub public_inputs: Vec<u64>,
    pub initial_ram: Vec<RamEntry>,
    pub public_output: u64,
    pub final_ram: Vec<RamEntry>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RawRamEvent {
    addr: u64,
    ts: u64,
    val: u64,
    is_write: bool,
}

#[inline]
fn split_u64(v: u64) -> (u64, u64) {
    (v & 0xFFFF_FFFF, v >> 32)
}

#[inline]
fn write_u32_bytes(dst: &mut [Goldilocks], v: u64) {
    dst[0] = Goldilocks(v & 0xFF);
    dst[1] = Goldilocks((v >> 8) & 0xFF);
    dst[2] = Goldilocks((v >> 16) & 0xFF);
    dst[3] = Goldilocks((v >> 24) & 0xFF);
}

#[inline]
fn write_u24_bytes(dst: &mut [Goldilocks], v: u64) {
    dst[0] = Goldilocks(v & 0xFF);
    dst[1] = Goldilocks((v >> 8) & 0xFF);
    dst[2] = Goldilocks((v >> 16) & 0xFF);
}

#[inline]
fn write_u64_nibbles(dst: &mut [Goldilocks], v: u64) {
    for (k, slot) in dst.iter_mut().take(16).enumerate() {
        *slot = Goldilocks((v >> (k * 4)) & 0xF);
    }
}

#[inline]
fn pack_u32_gf(b: &[Goldilocks]) -> Goldilocks {
    b[0].add(b[1].mul(Goldilocks(256)))
        .add(b[2].mul(Goldilocks(65536)))
        .add(b[3].mul(Goldilocks(16_777_216)))
}

#[inline]
fn pack_u24_gf(b: &[Goldilocks]) -> Goldilocks {
    b[0].add(b[1].mul(Goldilocks(256)))
        .add(b[2].mul(Goldilocks(65536)))
}

#[inline]
fn pack_8nib_gf(nibs: &[Goldilocks]) -> Goldilocks {
    let mut acc = Goldilocks::ZERO;
    let mut pow = Goldilocks::ONE;
    for &nib in nibs.iter().take(8) {
        acc = acc.add(nib.mul(pow));
        pow = pow.mul(Goldilocks(16));
    }
    acc
}

fn validate_ram_entries(entries: &[RamEntry], role: &str) -> Result<(), ZkAirError> {
    let mut seen = BTreeSet::new();
    for e in entries {
        if e.addr >= TWO_POW_32 || (e.addr % 8) != 0 {
            return Err(ZkAirError::BufferOffsetOutOfBounds {
                base: 0,
                byte_offset: e.addr,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: format!(
                    "{role} RAM address 0x{:x} must be 8-byte aligned and < 2^32",
                    e.addr
                ),
            });
        }
        if !seen.insert(e.addr) {
            return Err(ZkAirError::PublicShapeMismatch(format!(
                "duplicate {role} RAM address 0x{:x}",
                e.addr
            )));
        }
    }
    Ok(())
}

fn initial_mem_slice_to_ram_entries(initial_mem: &[u64]) -> Vec<RamEntry> {
    initial_mem
        .iter()
        .enumerate()
        .map(|(i, &val)| RamEntry {
            addr: (i as u64) * 8,
            val,
        })
        .collect()
}

fn derive_default_blinding_seed(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_ram: &[RamEntry],
    params: &ZkAirSoundnessParams,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DEFAULT_BLIND_SEED_DOMAIN);
    h.update(&prog.program_blake3);
    for &v in public_inputs {
        h.update(&v.to_le_bytes());
    }
    for e in initial_ram {
        h.update(&e.addr.to_le_bytes());
        h.update(&e.val.to_le_bytes());
    }
    h.update(&(params.blowup_factor as u64).to_le_bytes());
    h.update(&(params.num_queries as u64).to_le_bytes());
    *h.finalize().as_bytes()
}

/// Execute an [`AirProgram`] deterministically on `(public_inputs, initial_mem)` (where
/// `initial_mem[k]` initializes byte address `k * 8`) and emit a ZK-blinded [`AirTrace`]
/// using standard blinding row count (`canonical_blinding_rows(60)`).
pub fn generate_air_trace(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_mem: &[u64],
    max_steps: usize,
) -> Result<AirTrace, ZkAirError> {
    let params = ZkAirSoundnessParams::standard();
    let init_ram = initial_mem_slice_to_ram_entries(initial_mem);
    let final_addrs: Vec<u64> = init_ram.iter().map(|e| e.addr).collect();
    let seed = derive_default_blinding_seed(prog, public_inputs, &init_ram, &params);
    generate_air_trace_ram(
        prog,
        public_inputs,
        &init_ram,
        &final_addrs,
        max_steps,
        params.blinding_rows,
        seed,
    )
}

/// Execute an [`AirProgram`] with arbitrary sparse 8-byte aligned initial/final RAM entries
/// and explicit `(blinding_rows, blinding_seed)`.
pub fn generate_air_trace_ram(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_ram: &[RamEntry],
    final_ram_addrs: &[u64],
    max_steps: usize,
    blinding_rows: usize,
    blinding_seed: [u8; 32],
) -> Result<AirTrace, ZkAirError> {
    validate_air_program(prog)?;
    if public_inputs.len() != prog.arity {
        return Err(ZkAirError::PublicShapeMismatch(format!(
            "expected {} public inputs, got {}",
            prog.arity,
            public_inputs.len()
        )));
    }
    validate_ram_entries(initial_ram, "initial")?;
    if !prog.has_ram && (!initial_ram.is_empty() || !final_ram_addrs.is_empty()) {
        return Err(ZkAirError::PublicShapeMismatch(
            "program has no RAM instructions but non-empty initial/final RAM was provided"
                .to_string(),
        ));
    }
    let mut final_addr_set = BTreeSet::new();
    for &addr in final_ram_addrs {
        if addr >= TWO_POW_32 || (addr % 8) != 0 {
            return Err(ZkAirError::BufferOffsetOutOfBounds {
                base: 0,
                byte_offset: addr,
                cells_per_buffer: CELLS_PER_BUFFER,
                detail: format!(
                    "final RAM address 0x{addr:x} must be 8-byte aligned and < 2^32"
                ),
            });
        }
        if !final_addr_set.insert(addr) {
            return Err(ZkAirError::PublicShapeMismatch(format!(
                "duplicate final RAM address 0x{addr:x}"
            )));
        }
    }

    let lay = prog.layout();
    let mut regs = vec![0u64; prog.num_regs];
    for (i, &v) in public_inputs.iter().enumerate() {
        regs[i] = v;
    }
    let mut ram_map: BTreeMap<u64, u64> = BTreeMap::new();
    for e in initial_ram {
        ram_map.insert(e.addr, e.val);
    }

    let num_instrs = prog.instrs.len();
    let mut pc = 0usize;
    let mut raw_rows: Vec<Vec<Goldilocks>> = Vec::new();
    let mut exec_ram_events: Vec<RawRamEvent> = Vec::new();
    let mut halted = false;

    for step in 0..max_steps {
        if pc >= num_instrs {
            return Err(ZkAirError::ExecutionFailed(format!(
                "PC {pc} out of bounds ({num_instrs})"
            )));
        }
        let mut row = vec![Goldilocks::ZERO; lay.main_width];
        row[COL_PC] = Goldilocks(pc as u64);
        row[COL_STEP] = Goldilocks(step as u64);
        for (r, &val) in regs.iter().enumerate() {
            let (lo, hi) = split_u64(val);
            row[lay.reg_lo_off + r] = Goldilocks(lo);
            row[lay.reg_hi_off + r] = Goldilocks(hi);
        }
        row[lay.sel_off + pc] = Goldilocks::ONE;

        let mut next_pc = pc + 1;
        let mut next_regs = regs.clone();

        match prog.instrs[pc] {
            AirInstr::SetConst { dst, imm } => {
                next_regs[dst] = imm;
            }
            AirInstr::Copy { dst, src } => {
                next_regs[dst] = regs[src];
            }
            AirInstr::Add { dst, lhs, rhs } => {
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let sum_lo = a_lo + b_lo;
                let c_lo = sum_lo >> 32;
                let d_lo = sum_lo & 0xFFFF_FFFF;
                let sum_hi = a_hi + b_hi + c_lo;
                let c_hi = sum_hi >> 32;
                let d_hi = sum_hi & 0xFFFF_FFFF;
                row[COL_CARRY_LO] = Goldilocks(c_lo);
                row[COL_CARRY_HI] = Goldilocks(c_hi);
                write_u32_bytes(&mut row[lay.u8_cpu_off..lay.u8_cpu_off + 4], d_lo);
                write_u32_bytes(&mut row[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8], d_hi);
                next_regs[dst] = d_lo | (d_hi << 32);
            }
            AirInstr::Sub { dst, lhs, rhs } => {
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let bor_lo = u64::from(a_lo < b_lo);
                let d_lo = (a_lo + (bor_lo << 32)) - b_lo;
                let bor_hi = u64::from(a_hi < b_hi + bor_lo);
                let d_hi = (a_hi + (bor_hi << 32)) - b_hi - bor_lo;
                row[COL_CARRY_LO] = Goldilocks(bor_lo);
                row[COL_CARRY_HI] = Goldilocks(bor_hi);
                write_u32_bytes(&mut row[lay.u8_cpu_off..lay.u8_cpu_off + 4], d_lo);
                write_u32_bytes(&mut row[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8], d_hi);
                next_regs[dst] = d_lo | (d_hi << 32);
            }
            AirInstr::Mul { dst, lhs, rhs } => {
                let a = regs[lhs];
                let b = regs[rhs];
                let a0 = a & 0xFFFF;
                let a1 = (a >> 16) & 0xFFFF;
                let a2 = (a >> 32) & 0xFFFF;
                let a3 = (a >> 48) & 0xFFFF;
                let b0 = b & 0xFFFF;
                let b1 = (b >> 16) & 0xFFFF;
                let b2 = (b >> 32) & 0xFFFF;
                let b3 = (b >> 48) & 0xFFFF;
                let low_sum = a0 * b0 + ((a0 * b1 + a1 * b0) << 16);
                let d_lo = low_sum & 0xFFFF_FFFF;
                let c0 = low_sum >> 32;
                let hi_sum = (a0 * b2 + a1 * b1 + a2 * b0 + c0)
                    + ((a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) << 16);
                let d_hi = hi_sum & 0xFFFF_FFFF;
                let q_hi = hi_sum >> 32;
                let u = lay.u8_cpu_off;
                write_u32_bytes(&mut row[u..u + 4], a & 0xFFFF_FFFF);
                write_u32_bytes(&mut row[u + 4..u + 8], a >> 32);
                write_u32_bytes(&mut row[u + 8..u + 12], b & 0xFFFF_FFFF);
                write_u32_bytes(&mut row[u + 12..u + 16], b >> 32);
                write_u32_bytes(&mut row[u + 16..u + 20], d_lo);
                write_u32_bytes(&mut row[u + 20..u + 24], d_hi);
                write_u24_bytes(&mut row[u + 24..u + 27], c0);
                write_u24_bytes(&mut row[u + 27..u + 30], q_hi);
                next_regs[dst] = d_lo | (d_hi << 32);
            }
            AirInstr::Band { dst, lhs, rhs } => {
                let a = regs[lhs];
                let b = regs[rhs];
                let c = a & b;
                write_u64_nibbles(&mut row[lay.bw_a_off..lay.bw_a_off + 16], a);
                write_u64_nibbles(&mut row[lay.bw_b_off..lay.bw_b_off + 16], b);
                write_u64_nibbles(&mut row[lay.bw_c_off..lay.bw_c_off + 16], c);
                next_regs[dst] = c;
            }
            AirInstr::Bor { dst, lhs, rhs } => {
                let a = regs[lhs];
                let b = regs[rhs];
                let c_and = a & b;
                write_u64_nibbles(&mut row[lay.bw_a_off..lay.bw_a_off + 16], a);
                write_u64_nibbles(&mut row[lay.bw_b_off..lay.bw_b_off + 16], b);
                write_u64_nibbles(&mut row[lay.bw_c_off..lay.bw_c_off + 16], c_and);
                next_regs[dst] = a | b;
            }
            AirInstr::Bxor { dst, lhs, rhs } => {
                let a = regs[lhs];
                let b = regs[rhs];
                let c = a ^ b;
                write_u64_nibbles(&mut row[lay.bw_a_off..lay.bw_a_off + 16], a);
                write_u64_nibbles(&mut row[lay.bw_b_off..lay.bw_b_off + 16], b);
                write_u64_nibbles(&mut row[lay.bw_c_off..lay.bw_c_off + 16], c);
                next_regs[dst] = c;
            }
            AirInstr::Shl { dst, lhs, rhs } => {
                let a = regs[lhs];
                let (a_lo, a_hi) = split_u64(a);
                let (rhs_lo, _) = split_u64(regs[rhs]);
                let s = rhs_lo & 63;
                let rhs_q = rhs_lo >> 6;
                let s_rem = s & 31;
                let s5 = (s >> 5) & 1;
                let p1 = 1u64 << (s & 1);
                let p2 = p1 << (((s >> 1) & 1) * 2);
                let p4 = p2 << (((s >> 2) & 1) * 4);
                let p8 = p4 << (((s >> 3) & 1) * 8);
                let p16 = p8 << (((s >> 4) & 1) * 16);
                let lo_prod = a_lo * p16;
                let lo_shift = lo_prod & 0xFFFF_FFFF;
                let carry = lo_prod >> 32;
                let hi_prod = a_hi * p16 + carry;
                let hi_shift = hi_prod & 0xFFFF_FFFF;
                let overflow = hi_prod >> 32;

                let sh = lay.shift_off;
                for bit in 0..6 {
                    row[sh + bit] = Goldilocks((s >> bit) & 1);
                }
                row[sh + SH_Q0] = Goldilocks((rhs_q >> 24) & 1);
                row[sh + SH_Q1] = Goldilocks((rhs_q >> 25) & 1);
                row[sh + SH_P2] = Goldilocks(p2);
                row[sh + SH_P4] = Goldilocks(p4);
                row[sh + SH_P8] = Goldilocks(p8);
                row[sh + SH_P16] = Goldilocks(p16);

                let u = lay.u8_cpu_off;
                write_u24_bytes(&mut row[u..u + 3], rhs_q & 0xFF_FFFF);
                write_u32_bytes(&mut row[u + 3..u + 7], lo_shift);
                write_u32_bytes(&mut row[u + 7..u + 11], carry);
                write_u32_bytes(&mut row[u + 11..u + 15], hi_shift);
                write_u32_bytes(&mut row[u + 15..u + 19], overflow);
                row[u + 19] = Goldilocks(2 * ((carry >> 24) & 0xFF));
                row[u + 20] = Goldilocks(2 * ((overflow >> 24) & 0xFF));

                let (d_lo, d_hi) = if s5 == 0 {
                    (lo_shift, hi_shift)
                } else {
                    (0, lo_shift)
                };
                debug_assert_eq!(d_lo | (d_hi << 32), a.wrapping_shl(s as u32));
                debug_assert_eq!(p16, 1u64 << s_rem);
                next_regs[dst] = d_lo | (d_hi << 32);
            }
            AirInstr::Shr { dst, lhs, rhs } => {
                let a = regs[lhs];
                let (a_lo, a_hi) = split_u64(a);
                let (rhs_lo, _) = split_u64(regs[rhs]);
                let s = rhs_lo & 63;
                let rhs_q = rhs_lo >> 6;
                let s_rem = s & 31;
                let s5 = (s >> 5) & 1;
                let p1 = 1u64 << (s & 1);
                let p2 = p1 << (((s >> 1) & 1) * 2);
                let p4 = p2 << (((s >> 2) & 1) * 4);
                let p8 = p4 << (((s >> 3) & 1) * 8);
                let p16 = p8 << (((s >> 4) & 1) * 16);
                let hi_shift = a_hi >> s_rem;
                let rem_hi = a_hi & (p16 - 1);
                let diff_hi = p16 - 1 - rem_hi;
                let comb = a_lo + (rem_hi << 32);
                let lo_shift = comb >> s_rem;
                let rem_lo = comb & (p16 - 1);
                let diff_lo = p16 - 1 - rem_lo;

                let sh = lay.shift_off;
                for bit in 0..6 {
                    row[sh + bit] = Goldilocks((s >> bit) & 1);
                }
                row[sh + SH_Q0] = Goldilocks((rhs_q >> 24) & 1);
                row[sh + SH_Q1] = Goldilocks((rhs_q >> 25) & 1);
                row[sh + SH_P2] = Goldilocks(p2);
                row[sh + SH_P4] = Goldilocks(p4);
                row[sh + SH_P8] = Goldilocks(p8);
                row[sh + SH_P16] = Goldilocks(p16);

                let u = lay.u8_cpu_off;
                write_u24_bytes(&mut row[u..u + 3], rhs_q & 0xFF_FFFF);
                write_u32_bytes(&mut row[u + 3..u + 7], hi_shift);
                write_u32_bytes(&mut row[u + 7..u + 11], rem_hi);
                write_u32_bytes(&mut row[u + 11..u + 15], diff_hi);
                write_u32_bytes(&mut row[u + 15..u + 19], lo_shift);
                write_u32_bytes(&mut row[u + 19..u + 23], rem_lo);
                write_u32_bytes(&mut row[u + 23..u + 27], diff_lo);
                row[u + 27] = Goldilocks(2 * ((rem_hi >> 24) & 0xFF));
                row[u + 28] = Goldilocks(2 * ((rem_lo >> 24) & 0xFF));

                let (d_lo, d_hi) = if s5 == 0 {
                    (lo_shift, hi_shift)
                } else {
                    (hi_shift, 0)
                };
                debug_assert_eq!(d_lo | (d_hi << 32), a.wrapping_shr(s as u32));
                next_regs[dst] = d_lo | (d_hi << 32);
            }
            AirInstr::Eq { dst, lhs, rhs } | AirInstr::Ne { dst, lhs, rhs } => {
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let d_lo = Goldilocks(a_lo).sub(Goldilocks(b_lo));
                let d_hi = Goldilocks(a_hi).sub(Goldilocks(b_hi));
                let eq_lo = d_lo.is_zero();
                let eq_hi = d_hi.is_zero();
                row[COL_AUX_INV_LO] = d_lo.inv().unwrap_or(Goldilocks::ZERO);
                row[COL_AUX_INV_HI] = d_hi.inv().unwrap_or(Goldilocks::ZERO);
                row[COL_EQ_LO] = Goldilocks(u64::from(eq_lo));
                row[COL_EQ_HI] = Goldilocks(u64::from(eq_hi));
                let is_eq = eq_lo && eq_hi;
                let res = match prog.instrs[pc] {
                    AirInstr::Eq { .. } => u64::from(is_eq),
                    _ => u64::from(!is_eq),
                };
                next_regs[dst] = res;
            }
            AirInstr::Ult { dst, lhs, rhs } => {
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let bor_lo = u64::from(a_lo < b_lo);
                let d_lo = (a_lo + (bor_lo << 32)) - b_lo;
                let bor_hi = u64::from(a_hi < b_hi + bor_lo);
                let d_hi = (a_hi + (bor_hi << 32)) - b_hi - bor_lo;
                row[COL_CARRY_LO] = Goldilocks(bor_lo);
                row[COL_CARRY_HI] = Goldilocks(bor_hi);
                write_u32_bytes(&mut row[lay.u8_cpu_off..lay.u8_cpu_off + 4], d_lo);
                write_u32_bytes(&mut row[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8], d_hi);
                next_regs[dst] = bor_hi;
            }
            AirInstr::Ule { dst, lhs, rhs } => {
                // a <= b iff !(b < a)
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let bor_lo = u64::from(b_lo < a_lo);
                let d_lo = (b_lo + (bor_lo << 32)) - a_lo;
                let bor_hi = u64::from(b_hi < a_hi + bor_lo);
                let d_hi = (b_hi + (bor_hi << 32)) - a_hi - bor_lo;
                row[COL_CARRY_LO] = Goldilocks(bor_lo);
                row[COL_CARRY_HI] = Goldilocks(bor_hi);
                write_u32_bytes(&mut row[lay.u8_cpu_off..lay.u8_cpu_off + 4], d_lo);
                write_u32_bytes(&mut row[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8], d_hi);
                next_regs[dst] = 1 - bor_hi;
            }
            AirInstr::Slt { dst, lhs, rhs } => {
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let msb_a = a_hi >> 31;
                let msb_b = b_hi >> 31;
                let a_hi_s = a_hi ^ TWO_POW_31;
                let b_hi_s = b_hi ^ TWO_POW_31;
                let bor_lo = u64::from(a_lo < b_lo);
                let d_lo = (a_lo + (bor_lo << 32)) - b_lo;
                let bor_hi = u64::from(a_hi_s < b_hi_s + bor_lo);
                let d_hi = (a_hi_s + (bor_hi << 32)) - b_hi_s - bor_lo;
                row[COL_CARRY_LO] = Goldilocks(bor_lo);
                row[COL_CARRY_HI] = Goldilocks(bor_hi);
                row[lay.signed_msb_off] = Goldilocks(msb_a);
                row[lay.signed_msb_off + 1] = Goldilocks(msb_b);
                let u = lay.u8_cpu_off;
                write_u32_bytes(&mut row[u..u + 4], d_lo);
                write_u32_bytes(&mut row[u + 4..u + 8], d_hi);
                write_u32_bytes(&mut row[u + 8..u + 12], a_hi_s);
                write_u32_bytes(&mut row[u + 12..u + 16], b_hi_s);
                next_regs[dst] = bor_hi;
            }
            AirInstr::Sle { dst, lhs, rhs } => {
                // (a as i64) <= (b as i64) iff !((b as i64) < (a as i64))
                let (a_lo, a_hi) = split_u64(regs[lhs]);
                let (b_lo, b_hi) = split_u64(regs[rhs]);
                let msb_a = a_hi >> 31;
                let msb_b = b_hi >> 31;
                let a_hi_s = a_hi ^ TWO_POW_31;
                let b_hi_s = b_hi ^ TWO_POW_31;
                let bor_lo = u64::from(b_lo < a_lo);
                let d_lo = (b_lo + (bor_lo << 32)) - a_lo;
                let bor_hi = u64::from(b_hi_s < a_hi_s + bor_lo);
                let d_hi = (b_hi_s + (bor_hi << 32)) - a_hi_s - bor_lo;
                row[COL_CARRY_LO] = Goldilocks(bor_lo);
                row[COL_CARRY_HI] = Goldilocks(bor_hi);
                row[lay.signed_msb_off] = Goldilocks(msb_a);
                row[lay.signed_msb_off + 1] = Goldilocks(msb_b);
                let u = lay.u8_cpu_off;
                write_u32_bytes(&mut row[u..u + 4], d_lo);
                write_u32_bytes(&mut row[u + 4..u + 8], d_hi);
                write_u32_bytes(&mut row[u + 8..u + 12], a_hi_s);
                write_u32_bytes(&mut row[u + 12..u + 16], b_hi_s);
                next_regs[dst] = 1 - bor_hi;
            }
            AirInstr::RamLoad { dst, base, idx } => {
                let (base_lo, base_hi) = split_u64(regs[base]);
                let (idx_lo, idx_hi) = split_u64(regs[idx]);
                let sum_lo = base_lo + idx_lo;
                let c_lo = sum_lo >> 32;
                let addr_lo = sum_lo & 0xFFFF_FFFF;
                let sum_hi = base_hi + idx_hi + c_lo;
                let c_hi = sum_hi >> 32;
                let addr_hi = sum_hi & 0xFFFF_FFFF;
                if addr_hi != 0 || (addr_lo % 8) != 0 {
                    return Err(ZkAirError::BufferOffsetOutOfBounds {
                        base,
                        byte_offset: addr_lo | (addr_hi << 32),
                        cells_per_buffer: CELLS_PER_BUFFER,
                        detail: format!(
                            "RamLoad effective address 0x{:x} must be 8-byte aligned and < 2^32",
                            addr_lo | (addr_hi << 32)
                        ),
                    });
                }
                let word_addr = addr_lo >> 3;
                let val = ram_map.get(&addr_lo).copied().unwrap_or(0);
                let (vlo, vhi) = split_u64(val);
                row[COL_CARRY_LO] = Goldilocks(c_lo);
                row[COL_CARRY_HI] = Goldilocks(c_hi);
                write_u32_bytes(&mut row[lay.u8_cpu_off..lay.u8_cpu_off + 4], addr_lo);
                write_u32_bytes(&mut row[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8], word_addr);
                row[lay.ram_off + RAM_WB3_X8] = Goldilocks(8 * ((word_addr >> 24) & 0xFF));
                row[lay.ram_off + RAM_E_ADDR] = Goldilocks(addr_lo);
                row[lay.ram_off + RAM_E_VLO] = Goldilocks(vlo);
                row[lay.ram_off + RAM_E_VHI] = Goldilocks(vhi);
                exec_ram_events.push(RawRamEvent {
                    addr: addr_lo,
                    ts: (step as u64) + 1,
                    val,
                    is_write: false,
                });
                next_regs[dst] = val;
            }
            AirInstr::RamStore { base, idx, src } => {
                let (base_lo, base_hi) = split_u64(regs[base]);
                let (idx_lo, idx_hi) = split_u64(regs[idx]);
                let sum_lo = base_lo + idx_lo;
                let c_lo = sum_lo >> 32;
                let addr_lo = sum_lo & 0xFFFF_FFFF;
                let sum_hi = base_hi + idx_hi + c_lo;
                let c_hi = sum_hi >> 32;
                let addr_hi = sum_hi & 0xFFFF_FFFF;
                if addr_hi != 0 || (addr_lo % 8) != 0 {
                    return Err(ZkAirError::BufferOffsetOutOfBounds {
                        base,
                        byte_offset: addr_lo | (addr_hi << 32),
                        cells_per_buffer: CELLS_PER_BUFFER,
                        detail: format!(
                            "RamStore effective address 0x{:x} must be 8-byte aligned and < 2^32",
                            addr_lo | (addr_hi << 32)
                        ),
                    });
                }
                let word_addr = addr_lo >> 3;
                let val = regs[src];
                let (vlo, vhi) = split_u64(val);
                row[COL_CARRY_LO] = Goldilocks(c_lo);
                row[COL_CARRY_HI] = Goldilocks(c_hi);
                write_u32_bytes(&mut row[lay.u8_cpu_off..lay.u8_cpu_off + 4], addr_lo);
                write_u32_bytes(&mut row[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8], word_addr);
                row[lay.ram_off + RAM_WB3_X8] = Goldilocks(8 * ((word_addr >> 24) & 0xFF));
                row[lay.ram_off + RAM_E_ADDR] = Goldilocks(addr_lo);
                row[lay.ram_off + RAM_E_VLO] = Goldilocks(vlo);
                row[lay.ram_off + RAM_E_VHI] = Goldilocks(vhi);
                ram_map.insert(addr_lo, val);
                exec_ram_events.push(RawRamEvent {
                    addr: addr_lo,
                    ts: (step as u64) + 1,
                    val,
                    is_write: true,
                });
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                let (c_lo, c_hi) = split_u64(regs[cond]);
                let g_lo = Goldilocks(c_lo);
                let g_hi = Goldilocks(c_hi);
                let eq_lo = g_lo.is_zero();
                let eq_hi = g_hi.is_zero();
                row[COL_AUX_INV_LO] = g_lo.inv().unwrap_or(Goldilocks::ZERO);
                row[COL_AUX_INV_HI] = g_hi.inv().unwrap_or(Goldilocks::ZERO);
                row[COL_EQ_LO] = Goldilocks(u64::from(eq_lo));
                row[COL_EQ_HI] = Goldilocks(u64::from(eq_hi));
                next_pc = if eq_lo && eq_hi { target_pc } else { pc + 1 };
            }
            AirInstr::Jump { target_pc } => {
                next_pc = target_pc;
            }
            AirInstr::Halt { ret_slot: _ } => {
                next_pc = pc;
                halted = true;
            }
        }

        raw_rows.push(row);
        pc = next_pc;
        regs = next_regs;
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

    let final_ram: Vec<RamEntry> = final_ram_addrs
        .iter()
        .map(|&addr| RamEntry {
            addr,
            val: ram_map.get(&addr).copied().unwrap_or(0),
        })
        .collect();

    let total_ram_events = exec_ram_events.len() + initial_ram.len() + final_ram.len();
    let min_active = raw_rows
        .len()
        .max(LOGUP_TABLE_SIZE)
        .max(total_ram_events);
    let target_len = (min_active + blinding_rows).max(512).next_power_of_two();
    let active_len = target_len - blinding_rows;

    // Pad active trace with Halt self-loop rows up to `active_len`.
    let last_row = raw_rows
        .last()
        .cloned()
        .ok_or_else(|| ZkAirError::ExecutionFailed("empty trace".to_string()))?;
    while raw_rows.len() < active_len {
        let mut pad = last_row.clone();
        pad[COL_STEP] = Goldilocks(raw_rows.len() as u64);
        raw_rows.push(pad);
    }

    // Populate sorted-order Read/Write RAM columns across active rows `0..active_len`.
    if lay.has_ram {
        let mut sorted_events: Vec<RawRamEvent> = Vec::with_capacity(total_ram_events);
        for e in initial_ram {
            sorted_events.push(RawRamEvent {
                addr: e.addr,
                ts: 0,
                val: e.val,
                is_write: true,
            });
        }
        sorted_events.extend_from_slice(&exec_ram_events);
        let final_ts = (active_len as u64) + 1;
        for e in &final_ram {
            sorted_events.push(RawRamEvent {
                addr: e.addr,
                ts: final_ts,
                val: e.val,
                is_write: false,
            });
        }
        sorted_events.sort_by_key(|ev| (ev.addr, ev.ts));

        for (i, ev) in sorted_events.iter().enumerate() {
            let (vlo, vhi) = split_u64(ev.val);
            let r = lay.ram_off;
            raw_rows[i][r + RAM_S_ACTIVE] = Goldilocks::ONE;
            raw_rows[i][r + RAM_S_ADDR] = Goldilocks(ev.addr);
            raw_rows[i][r + RAM_S_TS] = Goldilocks(ev.ts);
            raw_rows[i][r + RAM_S_VLO] = Goldilocks(vlo);
            raw_rows[i][r + RAM_S_VHI] = Goldilocks(vhi);
            raw_rows[i][r + RAM_S_WR] = Goldilocks(u64::from(ev.is_write));
        }
        for i in 0..sorted_events.len().saturating_sub(1) {
            let cur_ev = sorted_events[i];
            let nxt_ev = sorted_events[i + 1];
            let r = lay.ram_off;
            if nxt_ev.addr == cur_ev.addr {
                raw_rows[i][r + RAM_SAME_ADDR] = Goldilocks::ONE;
                raw_rows[i][r + RAM_NEW_ADDR] = Goldilocks::ZERO;
                let diff = nxt_ev.ts - cur_ev.ts - 1;
                write_u32_bytes(&mut raw_rows[i][r + RAM_DIFF_B0..r + RAM_DIFF_B3 + 1], diff);
            } else {
                raw_rows[i][r + RAM_SAME_ADDR] = Goldilocks::ZERO;
                raw_rows[i][r + RAM_NEW_ADDR] = Goldilocks::ONE;
                let diff = nxt_ev.addr - cur_ev.addr - 1;
                write_u32_bytes(&mut raw_rows[i][r + RAM_DIFF_B0..r + RAM_DIFF_B3 + 1], diff);
            }
        }
    }

    // Populate LogUp multiplicities across active rows `0..active_len`.
    populate_logup_multiplicities(prog, &mut raw_rows[0..active_len])?;

    // Append `blinding_rows` cryptographically domain-separated random blinding rows on `H`.
    let mut prf = BlindingPrf::new(blinding_seed, b"main-trace");
    for _ in 0..blinding_rows {
        let mut brow = Vec::with_capacity(lay.main_width);
        for _ in 0..lay.main_width {
            brow.push(prf.next_goldilocks());
        }
        raw_rows.push(brow);
    }

    let public_output = regs[prog.ret_slot];
    Ok(AirTrace {
        rows: raw_rows,
        active_len,
        blinding_rows,
        public_inputs: public_inputs.to_vec(),
        initial_ram: initial_ram.to_vec(),
        public_output,
        final_ram,
    })
}

fn row_is_xor_selector(prog: &AirProgram, lay: &AirColumnLayout, row: &[Goldilocks]) -> Goldilocks {
    let mut sum = Goldilocks::ZERO;
    for (k, ins) in prog.instrs.iter().enumerate() {
        if matches!(ins, AirInstr::Bxor { .. }) {
            sum = sum.add(row[lay.sel_off + k]);
        }
    }
    sum
}

fn row_ram_flags(prog: &AirProgram, lay: &AirColumnLayout, row: &[Goldilocks]) -> (Goldilocks, Goldilocks) {
    let mut is_load = Goldilocks::ZERO;
    let mut is_store = Goldilocks::ZERO;
    for (k, ins) in prog.instrs.iter().enumerate() {
        match ins {
            AirInstr::RamLoad { .. } => is_load = is_load.add(row[lay.sel_off + k]),
            AirInstr::RamStore { .. } => is_store = is_store.add(row[lay.sel_off + k]),
            _ => {}
        }
    }
    (is_load.add(is_store), is_store)
}

fn collect_row_u8_entries(lay: &AirColumnLayout, row: &[Goldilocks]) -> Vec<Goldilocks> {
    let mut out = Vec::with_capacity(lay.num_u8_queries);
    let base_tag = Goldilocks(TAG_U8 * 65536);
    for i in 0..lay.u8_cpu_len {
        out.push(base_tag.add(row[lay.u8_cpu_off + i]));
    }
    if lay.has_ram {
        let r = lay.ram_off;
        out.push(base_tag.add(row[r + RAM_DIFF_B0]));
        out.push(base_tag.add(row[r + RAM_DIFF_B1]));
        out.push(base_tag.add(row[r + RAM_DIFF_B2]));
        out.push(base_tag.add(row[r + RAM_DIFF_B3]));
        out.push(base_tag.add(row[r + RAM_WB3_X8]));
    }
    out
}

fn collect_row_bw_entries(
    prog: &AirProgram,
    lay: &AirColumnLayout,
    row: &[Goldilocks],
) -> Vec<Goldilocks> {
    if !lay.has_bitwise {
        return Vec::new();
    }
    let is_xor = row_is_xor_selector(prog, lay, row);
    // tag_bw = TAG_XOR4 * is_xor + TAG_AND4 * (1 - is_xor) (degree 1!)
    let tag_bw = Goldilocks(TAG_XOR4 * 65536)
        .mul(is_xor)
        .add(Goldilocks(TAG_AND4 * 65536).mul(Goldilocks::ONE.sub(is_xor)));
    let mut out = Vec::with_capacity(16);
    for k in 0..16 {
        let a = row[lay.bw_a_off + k];
        let b = row[lay.bw_b_off + k];
        let c = row[lay.bw_c_off + k];
        out.push(
            tag_bw
                .add(a.mul(Goldilocks(256)))
                .add(b.mul(Goldilocks(16)))
                .add(c),
        );
    }
    out
}

fn populate_logup_multiplicities(
    prog: &AirProgram,
    active_rows: &mut [Vec<Goldilocks>],
) -> Result<(), ZkAirError> {
    let lay = prog.layout();
    let mut counts_u8 = [0u64; LOGUP_TABLE_SIZE];
    let mut counts_xor4 = [0u64; LOGUP_TABLE_SIZE];
    let mut counts_and4 = [0u64; LOGUP_TABLE_SIZE];

    for row in active_rows.iter() {
        for i in 0..lay.u8_cpu_len {
            let v = row[lay.u8_cpu_off + i].as_u64();
            if v < 256 {
                counts_u8[v as usize] += 1;
            }
        }
        if lay.has_ram {
            let r = lay.ram_off;
            for &off in &[RAM_DIFF_B0, RAM_DIFF_B1, RAM_DIFF_B2, RAM_DIFF_B3, RAM_WB3_X8] {
                let v = row[r + off].as_u64();
                if v < 256 {
                    counts_u8[v as usize] += 1;
                }
            }
        }
        if lay.has_bitwise {
            let is_xor = !row_is_xor_selector(prog, &lay, row).is_zero();
            for k in 0..16 {
                let a = row[lay.bw_a_off + k].as_u64();
                let b = row[lay.bw_b_off + k].as_u64();
                let c = row[lay.bw_c_off + k].as_u64();
                if a < 16 && b < 16 {
                    let idx = ((a << 4) | b) as usize;
                    if is_xor && c == (a ^ b) {
                        counts_xor4[idx] += 1;
                    } else if !is_xor && c == (a & b) {
                        counts_and4[idx] += 1;
                    }
                }
            }
        }
    }

    for (i, row) in active_rows.iter_mut().enumerate() {
        row[lay.mult_u8_col] = if i < LOGUP_TABLE_SIZE {
            Goldilocks(counts_u8[i])
        } else {
            Goldilocks::ZERO
        };
        if lay.has_bitwise {
            row[lay.mult_xor4_col] = if i < LOGUP_TABLE_SIZE {
                Goldilocks(counts_xor4[i])
            } else {
                Goldilocks::ZERO
            };
            row[lay.mult_and4_col] = if i < LOGUP_TABLE_SIZE {
                Goldilocks(counts_and4[i])
            } else {
                Goldilocks::ZERO
            };
        }
    }
    Ok(())
}

// ============================================================================
// RAM Grand-Product & LogUp Auxiliary Trace Builder (Fp2)
// ============================================================================

#[inline]
fn ram_encode_tuple(
    ram_alpha: Fp2,
    addr: Goldilocks,
    ts: Goldilocks,
    vlo: Goldilocks,
    vhi: Goldilocks,
    wr: Goldilocks,
) -> Fp2 {
    let a2 = ram_alpha.square();
    let a3 = a2.mul(ram_alpha);
    let a4 = a3.mul(ram_alpha);
    Fp2::from_base(addr)
        .add(ram_alpha.mul_base(ts))
        .add(a2.mul_base(vlo))
        .add(a3.mul_base(vhi))
        .add(a4.mul_base(wr))
}

fn compute_ram_init_final_prod(
    initial_ram: &[RamEntry],
    final_ram: &[RamEntry],
    active_len: usize,
    ram_alpha: Fp2,
    ram_gamma: Fp2,
) -> Fp2 {
    let mut prod = Fp2::ONE;
    for e in initial_ram {
        let (vlo, vhi) = split_u64(e.val);
        let enc = ram_encode_tuple(
            ram_alpha,
            Goldilocks(e.addr),
            Goldilocks::ZERO,
            Goldilocks(vlo),
            Goldilocks(vhi),
            Goldilocks::ONE,
        );
        prod = prod.mul(ram_gamma.sub(enc));
    }
    let final_ts = Goldilocks((active_len as u64) + 1);
    for e in final_ram {
        let (vlo, vhi) = split_u64(e.val);
        let enc = ram_encode_tuple(
            ram_alpha,
            Goldilocks(e.addr),
            final_ts,
            Goldilocks(vlo),
            Goldilocks(vhi),
            Goldilocks::ZERO,
        );
        prod = prod.mul(ram_gamma.sub(enc));
    }
    prod
}

fn compute_row_ram_factors(
    prog: &AirProgram,
    lay: &AirColumnLayout,
    row: &[Goldilocks],
    ram_alpha: Fp2,
    ram_gamma: Fp2,
) -> (Fp2, Fp2) {
    let (e_active, e_wr) = row_ram_flags(prog, lay, row);
    let r = lay.ram_off;
    let e_enc = ram_encode_tuple(
        ram_alpha,
        row[r + RAM_E_ADDR],
        row[COL_STEP].add(Goldilocks::ONE),
        row[r + RAM_E_VLO],
        row[r + RAM_E_VHI],
        e_wr,
    );
    let f_e = Fp2::ONE.add(ram_gamma.sub(e_enc).sub(Fp2::ONE).mul_base(e_active));

    let s_active = row[r + RAM_S_ACTIVE];
    let s_enc = ram_encode_tuple(
        ram_alpha,
        row[r + RAM_S_ADDR],
        row[r + RAM_S_TS],
        row[r + RAM_S_VLO],
        row[r + RAM_S_VHI],
        row[r + RAM_S_WR],
    );
    let f_s = Fp2::ONE.add(ram_gamma.sub(s_enc).sub(Fp2::ONE).mul_base(s_active));
    (f_e, f_s)
}

fn build_aux_trace_rows(
    prog: &AirProgram,
    main_rows: &[Vec<Goldilocks>],
    active_len: usize,
    initial_ram: &[RamEntry],
    final_ram: &[RamEntry],
    logup_gamma: Fp2,
    ram_alpha: Fp2,
    ram_gamma: Fp2,
    blinding_seed: [u8; 32],
) -> Result<Vec<Vec<Fp2>>, ZkAirError> {
    let lay = prog.layout();
    let n = main_rows.len();
    let tbl_u8 = build_fixed_table_u8();
    let tbl_xor4 = build_fixed_table_xor4();
    let tbl_and4 = build_fixed_table_and4();

    let mut aux_rows = vec![vec![Fp2::ZERO; lay.aux_width]; n];
    let mut s_logup = Fp2::ZERO;
    let mut z_ram = if lay.has_ram {
        compute_ram_init_final_prod(initial_ram, final_ram, active_len, ram_alpha, ram_gamma)
    } else {
        Fp2::ONE
    };

    for i in 0..active_len {
        let row = &main_rows[i];
        let u8_entries = collect_row_u8_entries(&lay, row);
        let mut row_query_sum = Fp2::ZERO;

        for p in 0..lay.num_u8_pairs {
            let ea = u8_entries[2 * p];
            let da = logup_gamma.sub(Fp2::from_base(ea));
            let h_val = if 2 * p + 1 < u8_entries.len() {
                let eb = u8_entries[2 * p + 1];
                let db = logup_gamma.sub(Fp2::from_base(eb));
                let prod = da.mul(db);
                let inv_prod = prod.inv().ok_or_else(|| {
                    ZkAirError::MalformedProofStructure("LogUp U8 denominator zero".to_string())
                })?;
                da.add(db).mul(inv_prod)
            } else {
                da.inv().ok_or_else(|| {
                    ZkAirError::MalformedProofStructure("LogUp U8 denominator zero".to_string())
                })?
            };
            aux_rows[i][lay.aux_u8_off + p] = h_val;
            row_query_sum = row_query_sum.add(h_val);
        }

        if lay.has_bitwise {
            let bw_entries = collect_row_bw_entries(prog, &lay, row);
            for p in 0..8 {
                let da = logup_gamma.sub(Fp2::from_base(bw_entries[2 * p]));
                let db = logup_gamma.sub(Fp2::from_base(bw_entries[2 * p + 1]));
                let inv_prod = da.mul(db).inv().ok_or_else(|| {
                    ZkAirError::MalformedProofStructure("LogUp bitwise denominator zero".to_string())
                })?;
                let h_val = da.add(db).mul(inv_prod);
                aux_rows[i][lay.aux_bw_off + p] = h_val;
                row_query_sum = row_query_sum.add(h_val);
            }
        }

        let t_u8_i = if i < LOGUP_TABLE_SIZE {
            tbl_u8[i]
        } else {
            tbl_u8[0]
        };
        let inv_t_u8 = logup_gamma
            .sub(Fp2::from_base(t_u8_i))
            .inv()
            .ok_or_else(|| {
                ZkAirError::MalformedProofStructure("LogUp U8 table denominator zero".to_string())
            })?;
        let h_tab_u8 = inv_t_u8.mul_base(row[lay.mult_u8_col]);
        aux_rows[i][lay.aux_tab_u8_col] = h_tab_u8;
        let mut row_tab_sum = h_tab_u8;

        if lay.has_bitwise {
            let t_x_i = if i < LOGUP_TABLE_SIZE {
                tbl_xor4[i]
            } else {
                tbl_xor4[0]
            };
            let t_a_i = if i < LOGUP_TABLE_SIZE {
                tbl_and4[i]
            } else {
                tbl_and4[0]
            };
            let h_tx = logup_gamma
                .sub(Fp2::from_base(t_x_i))
                .inv()
                .ok_or_else(|| {
                    ZkAirError::MalformedProofStructure(
                        "LogUp XOR4 table denominator zero".to_string(),
                    )
                })?
                .mul_base(row[lay.mult_xor4_col]);
            let h_ta = logup_gamma
                .sub(Fp2::from_base(t_a_i))
                .inv()
                .ok_or_else(|| {
                    ZkAirError::MalformedProofStructure(
                        "LogUp AND4 table denominator zero".to_string(),
                    )
                })?
                .mul_base(row[lay.mult_and4_col]);
            aux_rows[i][lay.aux_tab_xor4_col] = h_tx;
            aux_rows[i][lay.aux_tab_and4_col] = h_ta;
            row_tab_sum = row_tab_sum.add(h_tx).add(h_ta);
        }

        aux_rows[i][lay.aux_s_logup_col] = s_logup;
        s_logup = s_logup.add(row_query_sum).sub(row_tab_sum);

        if lay.has_ram {
            aux_rows[i][lay.aux_z_ram_col] = z_ram;
            let (f_e, f_s) = compute_row_ram_factors(prog, &lay, row, ram_alpha, ram_gamma);
            let inv_f_s = f_s.inv().ok_or_else(|| {
                ZkAirError::MalformedProofStructure("RAM sorted factor zero".to_string())
            })?;
            z_ram = z_ram.mul(f_e).mul(inv_f_s);
        }
    }

    // Fill blinding rows `active_len..n` with independent domain-separated random Fp2 values.
    let mut prf = BlindingPrf::new(blinding_seed, b"aux-trace-fp2");
    for aux_row in aux_rows.iter_mut().take(n).skip(active_len) {
        for slot in aux_row.iter_mut() {
            *slot = prf.next_fp2();
        }
    }

    Ok(aux_rows)
}

// ============================================================================
// Direct Algebraic, LogUp & RAM Trace Preflight Verifier
// ============================================================================

/// Independently verifies EVERY algebraic 2-limb constraint, LogUp multiset identity,
/// and sorted Read/Write RAM consistency directly on the active rows of `trace`.
pub fn verify_trace_directly(prog: &AirProgram, trace: &AirTrace) -> Result<(), ZkAirError> {
    validate_air_program(prog)?;
    validate_ram_entries(&trace.initial_ram, "initial")?;
    validate_ram_entries(&trace.final_ram, "final")?;
    let n = trace.rows.len();
    if n < 512 || !n.is_power_of_two() {
        return Err(ZkAirError::TraceConstraintViolation {
            row: 0,
            detail: format!("trace length {n} must be a power of two >= 512"),
        });
    }
    if trace.active_len < LOGUP_TABLE_SIZE || trace.active_len + trace.blinding_rows != n {
        return Err(ZkAirError::TraceConstraintViolation {
            row: 0,
            detail: "invalid active_len / blinding_rows partition".to_string(),
        });
    }
    let lay = prog.layout();
    for (idx, row) in trace.rows.iter().enumerate() {
        if row.len() != lay.main_width {
            return Err(ZkAirError::TraceConstraintViolation {
                row: idx,
                detail: format!("row width {} != expected {}", row.len(), lay.main_width),
            });
        }
    }

    let act = trace.active_len;
    let nr = prog.num_regs;
    let ni = prog.instrs.len();

    // Initial boundary (row 0)
    let r0 = &trace.rows[0];
    if r0[COL_PC] != Goldilocks::ZERO || r0[COL_STEP] != Goldilocks::ZERO {
        return Err(ZkAirError::TraceConstraintViolation {
            row: 0,
            detail: "initial pc/step must be 0".to_string(),
        });
    }
    for r in 0..nr {
        let want = if r < trace.public_inputs.len() {
            trace.public_inputs[r]
        } else {
            0
        };
        let (w_lo, w_hi) = split_u64(want);
        if r0[lay.reg_lo_off + r] != Goldilocks(w_lo) || r0[lay.reg_hi_off + r] != Goldilocks(w_hi)
        {
            return Err(ZkAirError::TraceConstraintViolation {
                row: 0,
                detail: format!("initial reg[{r}] mismatch"),
            });
        }
    }

    // Selector & U8/bitwise table checks on every active row
    let mut u8_query_counts = [0u64; LOGUP_TABLE_SIZE];
    let mut xor_query_counts = [0u64; LOGUP_TABLE_SIZE];
    let mut and_query_counts = [0u64; LOGUP_TABLE_SIZE];

    for (row_idx, row) in trace.rows.iter().take(act).enumerate() {
        let sels = &row[lay.sel_off..lay.sel_off + ni];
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
            pc_w = pc_w.add(Goldilocks(k as u64).mul(s));
        }
        if sum != Goldilocks::ONE || pc_w != row[COL_PC] {
            return Err(ZkAirError::TraceConstraintViolation {
                row: row_idx,
                detail: "selector partition/PC binding violated".to_string(),
            });
        }
        for i in 0..lay.u8_cpu_len {
            let v = row[lay.u8_cpu_off + i].as_u64();
            if v >= 256 {
                return Err(ZkAirError::TraceConstraintViolation {
                    row: row_idx,
                    detail: format!("u8_cpu[{i}] = {v} out of range 0..256"),
                });
            }
            u8_query_counts[v as usize] += 1;
        }
        if lay.has_ram {
            let r = lay.ram_off;
            for &off in &[RAM_DIFF_B0, RAM_DIFF_B1, RAM_DIFF_B2, RAM_DIFF_B3, RAM_WB3_X8] {
                let v = row[r + off].as_u64();
                if v >= 256 {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: row_idx,
                        detail: format!("RAM U8 slot {off} = {v} out of range 0..256"),
                    });
                }
                u8_query_counts[v as usize] += 1;
            }
        }
        if lay.has_bitwise {
            let is_xor = !row_is_xor_selector(prog, &lay, row).is_zero();
            for k in 0..16 {
                let a = row[lay.bw_a_off + k].as_u64();
                let b = row[lay.bw_b_off + k].as_u64();
                let c = row[lay.bw_c_off + k].as_u64();
                if a >= 16 || b >= 16 || c >= 16 {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: row_idx,
                        detail: format!("nibble[{k}] out of range 0..16"),
                    });
                }
                let want_c = if is_xor { a ^ b } else { a & b };
                if c != want_c {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: row_idx,
                        detail: format!(
                            "forged bitwise nibble[{k}]: ({a}, {b}) -> {c} != {want_c}"
                        ),
                    });
                }
                let idx = ((a << 4) | b) as usize;
                if is_xor {
                    xor_query_counts[idx] += 1;
                } else {
                    and_query_counts[idx] += 1;
                }
            }
        }
    }

    // Verify LogUp multiplicity columns match exact query counts
    for i in 0..act {
        let want_u8 = if i < LOGUP_TABLE_SIZE {
            u8_query_counts[i]
        } else {
            0
        };
        if trace.rows[i][lay.mult_u8_col] != Goldilocks(want_u8) {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: "LogUp U8 multiplicity mismatch".to_string(),
            });
        }
        if lay.has_bitwise {
            let want_x = if i < LOGUP_TABLE_SIZE {
                xor_query_counts[i]
            } else {
                0
            };
            let want_a = if i < LOGUP_TABLE_SIZE {
                and_query_counts[i]
            } else {
                0
            };
            if trace.rows[i][lay.mult_xor4_col] != Goldilocks(want_x)
                || trace.rows[i][lay.mult_and4_col] != Goldilocks(want_a)
            {
                return Err(ZkAirError::TraceConstraintViolation {
                    row: i,
                    detail: "LogUp bitwise multiplicity mismatch".to_string(),
                });
            }
        }
    }

    // Verify CPU step transitions on rows 0..act-1
    let mut exec_ram_multiset: BTreeMap<(u64, u64, u64, u64, u64), usize> = BTreeMap::new();
    for e in &trace.initial_ram {
        let (vlo, vhi) = split_u64(e.val);
        *exec_ram_multiset.entry((e.addr, 0, vlo, vhi, 1)).or_insert(0) += 1;
    }
    for e in &trace.final_ram {
        let (vlo, vhi) = split_u64(e.val);
        *exec_ram_multiset
            .entry((e.addr, (act as u64) + 1, vlo, vhi, 0))
            .or_insert(0) += 1;
    }

    for i in 0..act - 1 {
        let cur = &trace.rows[i];
        let nxt = &trace.rows[i + 1];
        if nxt[COL_STEP] != cur[COL_STEP].add(Goldilocks::ONE) {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: "step_idx increment violated".to_string(),
            });
        }
        let pc = cur[COL_PC].as_u64() as usize;
        if pc >= ni {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: format!("pc {pc} out of bounds"),
            });
        }
        let mut expect_lo = cur[lay.reg_lo_off..lay.reg_lo_off + nr].to_vec();
        let mut expect_hi = cur[lay.reg_hi_off..lay.reg_hi_off + nr].to_vec();
        let cur_u64 = |r: usize| -> u64 {
            cur[lay.reg_lo_off + r].as_u64() | (cur[lay.reg_hi_off + r].as_u64() << 32)
        };
        let expect_pc;

        match prog.instrs[pc] {
            AirInstr::SetConst { dst, imm } => {
                let (lo, hi) = split_u64(imm);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Copy { dst, src } => {
                expect_lo[dst] = cur[lay.reg_lo_off + src];
                expect_hi[dst] = cur[lay.reg_hi_off + src];
                expect_pc = pc + 1;
            }
            AirInstr::Add { dst, lhs, rhs } => {
                let c_lo = cur[COL_CARRY_LO];
                let c_hi = cur[COL_CARRY_HI];
                if !c_lo.mul(c_lo.sub(Goldilocks::ONE)).is_zero()
                    || !c_hi.mul(c_hi.sub(Goldilocks::ONE)).is_zero()
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "Add carry bit not boolean".to_string(),
                    });
                }
                let d_lo = pack_u32_gf(&cur[lay.u8_cpu_off..lay.u8_cpu_off + 4]);
                let d_hi = pack_u32_gf(&cur[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8]);
                if cur[lay.reg_lo_off + lhs].add(cur[lay.reg_lo_off + rhs])
                    != d_lo.add(Goldilocks(TWO_POW_32).mul(c_lo))
                    || cur[lay.reg_hi_off + lhs]
                        .add(cur[lay.reg_hi_off + rhs])
                        .add(c_lo)
                        != d_hi.add(Goldilocks(TWO_POW_32).mul(c_hi))
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "2-limb Add carry equation violated".to_string(),
                    });
                }
                expect_lo[dst] = d_lo;
                expect_hi[dst] = d_hi;
                expect_pc = pc + 1;
            }
            AirInstr::Sub { dst, lhs, rhs } => {
                let b_lo = cur[COL_CARRY_LO];
                let b_hi = cur[COL_CARRY_HI];
                if !b_lo.mul(b_lo.sub(Goldilocks::ONE)).is_zero()
                    || !b_hi.mul(b_hi.sub(Goldilocks::ONE)).is_zero()
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "Sub borrow bit not boolean".to_string(),
                    });
                }
                let d_lo = pack_u32_gf(&cur[lay.u8_cpu_off..lay.u8_cpu_off + 4]);
                let d_hi = pack_u32_gf(&cur[lay.u8_cpu_off + 4..lay.u8_cpu_off + 8]);
                if cur[lay.reg_lo_off + lhs].add(Goldilocks(TWO_POW_32).mul(b_lo))
                    != cur[lay.reg_lo_off + rhs].add(d_lo)
                    || cur[lay.reg_hi_off + lhs].add(Goldilocks(TWO_POW_32).mul(b_hi))
                        != cur[lay.reg_hi_off + rhs].add(d_hi).add(b_lo)
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "2-limb Sub borrow equation violated".to_string(),
                    });
                }
                expect_lo[dst] = d_lo;
                expect_hi[dst] = d_hi;
                expect_pc = pc + 1;
            }
            AirInstr::Mul { dst, lhs, rhs } => {
                let res = cur_u64(lhs).wrapping_mul(cur_u64(rhs));
                let (lo, hi) = split_u64(res);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Band { dst, lhs, rhs } => {
                let res = cur_u64(lhs) & cur_u64(rhs);
                let (lo, hi) = split_u64(res);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Bor { dst, lhs, rhs } => {
                let res = cur_u64(lhs) | cur_u64(rhs);
                let (lo, hi) = split_u64(res);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Bxor { dst, lhs, rhs } => {
                let res = cur_u64(lhs) ^ cur_u64(rhs);
                let (lo, hi) = split_u64(res);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Shl { dst, lhs, rhs } => {
                let res = cur_u64(lhs).wrapping_shl((cur_u64(rhs) & 63) as u32);
                let (lo, hi) = split_u64(res);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Shr { dst, lhs, rhs } => {
                let res = cur_u64(lhs).wrapping_shr((cur_u64(rhs) & 63) as u32);
                let (lo, hi) = split_u64(res);
                expect_lo[dst] = Goldilocks(lo);
                expect_hi[dst] = Goldilocks(hi);
                expect_pc = pc + 1;
            }
            AirInstr::Eq { dst, lhs, rhs } => {
                let res = u64::from(cur_u64(lhs) == cur_u64(rhs));
                expect_lo[dst] = Goldilocks(res);
                expect_hi[dst] = Goldilocks::ZERO;
                expect_pc = pc + 1;
            }
            AirInstr::Ne { dst, lhs, rhs } => {
                let res = u64::from(cur_u64(lhs) != cur_u64(rhs));
                expect_lo[dst] = Goldilocks(res);
                expect_hi[dst] = Goldilocks::ZERO;
                expect_pc = pc + 1;
            }
            AirInstr::Ult { dst, lhs, rhs } => {
                let res = u64::from(cur_u64(lhs) < cur_u64(rhs));
                expect_lo[dst] = Goldilocks(res);
                expect_hi[dst] = Goldilocks::ZERO;
                expect_pc = pc + 1;
            }
            AirInstr::Ule { dst, lhs, rhs } => {
                let res = u64::from(cur_u64(lhs) <= cur_u64(rhs));
                expect_lo[dst] = Goldilocks(res);
                expect_hi[dst] = Goldilocks::ZERO;
                expect_pc = pc + 1;
            }
            AirInstr::Slt { dst, lhs, rhs } => {
                let res = u64::from((cur_u64(lhs) as i64) < (cur_u64(rhs) as i64));
                expect_lo[dst] = Goldilocks(res);
                expect_hi[dst] = Goldilocks::ZERO;
                expect_pc = pc + 1;
            }
            AirInstr::Sle { dst, lhs, rhs } => {
                let res = u64::from((cur_u64(lhs) as i64) <= (cur_u64(rhs) as i64));
                expect_lo[dst] = Goldilocks(res);
                expect_hi[dst] = Goldilocks::ZERO;
                expect_pc = pc + 1;
            }
            AirInstr::RamLoad { dst, base, idx } => {
                let addr = cur_u64(base).wrapping_add(cur_u64(idx));
                let r = lay.ram_off;
                if addr >= TWO_POW_32
                    || (addr % 8) != 0
                    || cur[r + RAM_E_ADDR] != Goldilocks(addr)
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "RamLoad address binding violated".to_string(),
                    });
                }
                expect_lo[dst] = cur[r + RAM_E_VLO];
                expect_hi[dst] = cur[r + RAM_E_VHI];
                *exec_ram_multiset
                    .entry((
                        addr,
                        (i as u64) + 1,
                        cur[r + RAM_E_VLO].as_u64(),
                        cur[r + RAM_E_VHI].as_u64(),
                        0,
                    ))
                    .or_insert(0) += 1;
                expect_pc = pc + 1;
            }
            AirInstr::RamStore { base, idx, src } => {
                let addr = cur_u64(base).wrapping_add(cur_u64(idx));
                let r = lay.ram_off;
                if addr >= TWO_POW_32
                    || (addr % 8) != 0
                    || cur[r + RAM_E_ADDR] != Goldilocks(addr)
                    || cur[r + RAM_E_VLO] != cur[lay.reg_lo_off + src]
                    || cur[r + RAM_E_VHI] != cur[lay.reg_hi_off + src]
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "RamStore binding violated".to_string(),
                    });
                }
                *exec_ram_multiset
                    .entry((
                        addr,
                        (i as u64) + 1,
                        cur[r + RAM_E_VLO].as_u64(),
                        cur[r + RAM_E_VHI].as_u64(),
                        1,
                    ))
                    .or_insert(0) += 1;
                expect_pc = pc + 1;
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                expect_pc = if cur_u64(cond) == 0 {
                    target_pc
                } else {
                    pc + 1
                };
            }
            AirInstr::Jump { target_pc } => {
                expect_pc = target_pc;
            }
            AirInstr::Halt { ret_slot: _ } => {
                expect_pc = pc;
            }
        }

        if nxt[COL_PC] != Goldilocks(expect_pc as u64)
            || &nxt[lay.reg_lo_off..lay.reg_lo_off + nr] != expect_lo.as_slice()
            || &nxt[lay.reg_hi_off..lay.reg_hi_off + nr] != expect_hi.as_slice()
        {
            return Err(ZkAirError::TraceConstraintViolation {
                row: i,
                detail: format!("transition mismatch at pc={pc}"),
            });
        }
    }

    // Verify sorted RAM consistency & permutation multiset equality
    if lay.has_ram {
        let r = lay.ram_off;
        let mut sorted_ram_multiset: BTreeMap<(u64, u64, u64, u64, u64), usize> = BTreeMap::new();
        for i in 0..act {
            let row = &trace.rows[i];
            let s_act = row[r + RAM_S_ACTIVE].as_u64();
            let s_wr = row[r + RAM_S_WR].as_u64();
            if s_act > 1 || s_wr > 1 {
                return Err(ZkAirError::TraceConstraintViolation {
                    row: i,
                    detail: "RAM sorted flags not boolean".to_string(),
                });
            }
            if s_act == 1 {
                *sorted_ram_multiset
                    .entry((
                        row[r + RAM_S_ADDR].as_u64(),
                        row[r + RAM_S_TS].as_u64(),
                        row[r + RAM_S_VLO].as_u64(),
                        row[r + RAM_S_VHI].as_u64(),
                        s_wr,
                    ))
                    .or_insert(0) += 1;
            }
        }
        if sorted_ram_multiset != exec_ram_multiset {
            return Err(ZkAirError::TraceConstraintViolation {
                row: 0,
                detail: "RAM permutation multiset mismatch between execution and sorted traces"
                    .to_string(),
            });
        }
        // Row 0 uninitialized read check
        if trace.rows[0][r + RAM_S_ACTIVE] == Goldilocks::ONE
            && trace.rows[0][r + RAM_S_WR] == Goldilocks::ZERO
            && (trace.rows[0][r + RAM_S_VLO] != Goldilocks::ZERO
                || trace.rows[0][r + RAM_S_VHI] != Goldilocks::ZERO)
        {
            return Err(ZkAirError::TraceConstraintViolation {
                row: 0,
                detail: "first RAM access is a read returning nonzero value".to_string(),
            });
        }
        for i in 0..act - 1 {
            let cur = &trace.rows[i];
            let nxt = &trace.rows[i + 1];
            let cur_act = cur[r + RAM_S_ACTIVE].as_u64();
            let nxt_act = nxt[r + RAM_S_ACTIVE].as_u64();
            if cur_act == 0 && nxt_act == 1 {
                return Err(ZkAirError::TraceConstraintViolation {
                    row: i,
                    detail: "RAM s_active not monotonically non-increasing".to_string(),
                });
            }
            let same = cur[r + RAM_SAME_ADDR].as_u64();
            let newa = cur[r + RAM_NEW_ADDR].as_u64();
            if same > 1 || newa > 1 || same + newa != nxt_act {
                return Err(ZkAirError::TraceConstraintViolation {
                    row: i,
                    detail: "RAM same_addr + new_addr != nxt s_active".to_string(),
                });
            }
            let diff = pack_u32_gf(&cur[r + RAM_DIFF_B0..r + RAM_DIFF_B3 + 1]).as_u64();
            if same == 1 {
                if nxt[r + RAM_S_ADDR] != cur[r + RAM_S_ADDR]
                    || nxt[r + RAM_S_TS].as_u64() != cur[r + RAM_S_TS].as_u64() + 1 + diff
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "RAM same_addr timestamp ordering violated".to_string(),
                    });
                }
                if nxt[r + RAM_S_WR] == Goldilocks::ZERO
                    && (nxt[r + RAM_S_VLO] != cur[r + RAM_S_VLO]
                        || nxt[r + RAM_S_VHI] != cur[r + RAM_S_VHI])
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "RAM stale/forged read value mismatch".to_string(),
                    });
                }
            } else if newa == 1 {
                if nxt[r + RAM_S_ADDR].as_u64() != cur[r + RAM_S_ADDR].as_u64() + 1 + diff {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "RAM new_addr strict ordering violated".to_string(),
                    });
                }
                if nxt[r + RAM_S_WR] == Goldilocks::ZERO
                    && (nxt[r + RAM_S_VLO] != Goldilocks::ZERO
                        || nxt[r + RAM_S_VHI] != Goldilocks::ZERO)
                {
                    return Err(ZkAirError::TraceConstraintViolation {
                        row: i,
                        detail: "RAM first access to new address read nonzero value".to_string(),
                    });
                }
            }
        }
    }

    // Final boundary (row act - 1)
    let last = &trace.rows[act - 1];
    let (out_lo, out_hi) = split_u64(trace.public_output);
    if last[COL_PC] != Goldilocks(prog.halt_pc as u64)
        || last[lay.reg_lo_off + prog.ret_slot] != Goldilocks(out_lo)
        || last[lay.reg_hi_off + prog.ret_slot] != Goldilocks(out_hi)
    {
        return Err(ZkAirError::TraceConstraintViolation {
            row: act - 1,
            detail: "final boundary mismatch".to_string(),
        });
    }

    Ok(())
}

// ============================================================================
// Composition Quotient Evaluator Q(x) ∈ Fp2 (Degree < 3*N) & P_batch(x) (Deg < 2*N)
// ============================================================================

struct CompositionContext<'a> {
    prog: &'a AirProgram,
    lay: AirColumnLayout,
    trace_len: usize,
    omega_n: Goldilocks,
    omega_active_last: Goldilocks,
    omega_blind_start: Goldilocks,
    blinding_rows: usize,
    public_inputs: &'a [u64],
    public_output: u64,
    ram_init_final_prod: Fp2,
    logup_gamma: Fp2,
    ram_alpha: Fp2,
    ram_gamma: Fp2,
    alpha_seed: Fp2,
}

fn eval_z_blind(x: Goldilocks, omega_blind_start: Goldilocks, omega_n: Goldilocks, blinding_rows: usize) -> Goldilocks {
    let mut prod = Goldilocks::ONE;
    let mut w = omega_blind_start;
    for _ in 0..blinding_rows {
        prod = prod.mul(x.sub(w));
        w = w.mul(omega_n);
    }
    prod
}

/// Evaluates the random `Fp2` linear combination of ALL AIR, LogUp, and Permutation-RAM
/// constraints at a single coset point `x`, returning `Q(x) ∈ Fp2` (`deg < 3*N`).
fn eval_composition_at_point(
    ctx: &CompositionContext<'_>,
    x: Goldilocks,
    cur: &[Goldilocks],
    nxt: &[Goldilocks],
    aux_cur: &[Fp2],
    aux_nxt: &[Fp2],
    tables: &FixedTableEvals,
) -> Result<Fp2, ZkAirError> {
    let prog = ctx.prog;
    let lay = ctx.lay;
    if cur.len() != lay.main_width
        || nxt.len() != lay.main_width
        || aux_cur.len() != lay.aux_width
        || aux_nxt.len() != lay.aux_width
    {
        return Err(ZkAirError::MalformedProofStructure(
            "trace/aux row width mismatch during composition evaluation".to_string(),
        ));
    }

    let nr = prog.num_regs;
    let ni = prog.instrs.len();
    let cur_pc = cur[COL_PC];
    let cur_step = cur[COL_STEP];
    let cur_inv_lo = cur[COL_AUX_INV_LO];
    let cur_inv_hi = cur[COL_AUX_INV_HI];
    let cur_eq_lo = cur[COL_EQ_LO];
    let cur_eq_hi = cur[COL_EQ_HI];
    let cur_carry_lo = cur[COL_CARRY_LO];
    let cur_carry_hi = cur[COL_CARRY_HI];
    let cur_lo = &cur[lay.reg_lo_off..lay.reg_lo_off + nr];
    let cur_hi = &cur[lay.reg_hi_off..lay.reg_hi_off + nr];
    let cur_sels = &cur[lay.sel_off..lay.sel_off + ni];

    let nxt_pc = nxt[COL_PC];
    let nxt_step = nxt[COL_STEP];
    let nxt_lo = &nxt[lay.reg_lo_off..lay.reg_lo_off + nr];
    let nxt_hi = &nxt[lay.reg_hi_off..lay.reg_hi_off + nr];

    let mut alpha_pow = Fp2::ONE;
    let mut next_alpha = || -> Fp2 {
        let a = alpha_pow;
        alpha_pow = alpha_pow.mul(ctx.alpha_seed);
        a
    };

    // ------------------------------------------------------------------------
    // Group A: All active rows `0..active_len` (vanish on H_act, divide by Z_H / Z_blind)
    // ------------------------------------------------------------------------
    let mut acc_a = Fp2::ZERO;
    let mut sel_sum = Goldilocks::ZERO;
    let mut pc_weighted = Goldilocks::ZERO;
    for (k, &s) in cur_sels.iter().enumerate() {
        let c_bool = s.mul(s.sub(Goldilocks::ONE));
        acc_a = acc_a.add(next_alpha().mul_base(c_bool));
        sel_sum = sel_sum.add(s);
        pc_weighted = pc_weighted.add(Goldilocks(k as u64).mul(s));
    }
    acc_a = acc_a.add(next_alpha().mul_base(sel_sum.sub(Goldilocks::ONE)));
    acc_a = acc_a.add(next_alpha().mul_base(pc_weighted.sub(cur_pc)));

    // LogUp paired U8 lookup helper constraints (degree <= 3)
    let u8_entries = collect_row_u8_entries(&lay, cur);
    let mut sum_h_queries_cur = Fp2::ZERO;
    for p in 0..lay.num_u8_pairs {
        let h_val = aux_cur[lay.aux_u8_off + p];
        sum_h_queries_cur = sum_h_queries_cur.add(h_val);
        let da = ctx.logup_gamma.sub(Fp2::from_base(u8_entries[2 * p]));
        let c = if 2 * p + 1 < u8_entries.len() {
            let db = ctx.logup_gamma.sub(Fp2::from_base(u8_entries[2 * p + 1]));
            h_val.mul(da).mul(db).sub(da.add(db))
        } else {
            h_val.mul(da).sub(Fp2::ONE)
        };
        acc_a = acc_a.add(next_alpha().mul(c));
    }

    // LogUp paired bitwise lookup helper constraints (degree 3)
    if lay.has_bitwise {
        let bw_entries = collect_row_bw_entries(prog, &lay, cur);
        for p in 0..8 {
            let h_val = aux_cur[lay.aux_bw_off + p];
            sum_h_queries_cur = sum_h_queries_cur.add(h_val);
            let da = ctx.logup_gamma.sub(Fp2::from_base(bw_entries[2 * p]));
            let db = ctx.logup_gamma.sub(Fp2::from_base(bw_entries[2 * p + 1]));
            let c = h_val.mul(da).mul(db).sub(da.add(db));
            acc_a = acc_a.add(next_alpha().mul(c));
        }
    }

    // LogUp table inverse constraints (degree 2): h_tab * (gamma - T(x)) - m = 0
    let h_tab_u8 = aux_cur[lay.aux_tab_u8_col];
    let mut sum_h_tabs_cur = h_tab_u8;
    let c_tu8 = h_tab_u8
        .mul(ctx.logup_gamma.sub(Fp2::from_base(tables.u8_val)))
        .sub(Fp2::from_base(cur[lay.mult_u8_col]));
    acc_a = acc_a.add(next_alpha().mul(c_tu8));

    if lay.has_bitwise {
        let h_tx = aux_cur[lay.aux_tab_xor4_col];
        let h_ta = aux_cur[lay.aux_tab_and4_col];
        sum_h_tabs_cur = sum_h_tabs_cur.add(h_tx).add(h_ta);
        let c_tx = h_tx
            .mul(ctx.logup_gamma.sub(Fp2::from_base(tables.xor4_val)))
            .sub(Fp2::from_base(cur[lay.mult_xor4_col]));
        let c_ta = h_ta
            .mul(ctx.logup_gamma.sub(Fp2::from_base(tables.and4_val)))
            .sub(Fp2::from_base(cur[lay.mult_and4_col]));
        acc_a = acc_a.add(next_alpha().mul(c_tx));
        acc_a = acc_a.add(next_alpha().mul(c_ta));
    }

    // RAM sorted boolean flags on all active rows (degree 2)
    if lay.has_ram {
        let r = lay.ram_off;
        for &off in &[RAM_S_ACTIVE, RAM_S_WR, RAM_SAME_ADDR, RAM_NEW_ADDR] {
            let b = cur[r + off];
            acc_a = acc_a.add(next_alpha().mul_base(b.mul(b.sub(Goldilocks::ONE))));
        }
    }

    // ------------------------------------------------------------------------
    // Group B: Active transitions `0..active_len-1` (divide by Z_H / (Z_blind * (x - omega_last)))
    // ------------------------------------------------------------------------
    let mut acc_b = Fp2::ZERO;
    let c_step = nxt_step.sub(cur_step).sub(Goldilocks::ONE);
    acc_b = acc_b.add(next_alpha().mul_base(c_step));

    // LogUp running sum transition (degree 1): S[i+1] - S[i] - (sum_h_queries - sum_h_tabs) = 0
    let c_logup_tr = aux_nxt[lay.aux_s_logup_col]
        .sub(aux_cur[lay.aux_s_logup_col])
        .sub(sum_h_queries_cur.sub(sum_h_tabs_cur));
    acc_b = acc_b.add(next_alpha().mul(c_logup_tr));

    // RAM sorted consistency + grand-product transitions (degree <= 3)
    let mut ram_factors_cur = (Fp2::ONE, Fp2::ONE);
    if lay.has_ram {
        let r = lay.ram_off;
        let cur_act = cur[r + RAM_S_ACTIVE];
        let nxt_act = nxt[r + RAM_S_ACTIVE];
        let same = cur[r + RAM_SAME_ADDR];
        let newa = cur[r + RAM_NEW_ADDR];
        let diff = pack_u32_gf(&cur[r + RAM_DIFF_B0..r + RAM_DIFF_B3 + 1]);

        acc_b = acc_b.add(next_alpha().mul_base(Goldilocks::ONE.sub(cur_act).mul(nxt_act)));
        acc_b = acc_b.add(next_alpha().mul_base(same.add(newa).sub(nxt_act)));
        acc_b = acc_b.add(
            next_alpha().mul_base(same.mul(nxt[r + RAM_S_ADDR].sub(cur[r + RAM_S_ADDR]))),
        );
        acc_b = acc_b.add(
            next_alpha().mul_base(
                same.mul(
                    nxt[r + RAM_S_TS]
                        .sub(cur[r + RAM_S_TS])
                        .sub(Goldilocks::ONE)
                        .sub(diff),
                ),
            ),
        );
        let nxt_is_read = Goldilocks::ONE.sub(nxt[r + RAM_S_WR]);
        acc_b = acc_b.add(
            next_alpha()
                .mul_base(same.mul(nxt_is_read).mul(nxt[r + RAM_S_VLO].sub(cur[r + RAM_S_VLO]))),
        );
        acc_b = acc_b.add(
            next_alpha()
                .mul_base(same.mul(nxt_is_read).mul(nxt[r + RAM_S_VHI].sub(cur[r + RAM_S_VHI]))),
        );
        acc_b = acc_b.add(
            next_alpha().mul_base(
                newa.mul(
                    nxt[r + RAM_S_ADDR]
                        .sub(cur[r + RAM_S_ADDR])
                        .sub(Goldilocks::ONE)
                        .sub(diff),
                ),
            ),
        );
        acc_b = acc_b.add(next_alpha().mul_base(newa.mul(nxt_is_read).mul(nxt[r + RAM_S_VLO])));
        acc_b = acc_b.add(next_alpha().mul_base(newa.mul(nxt_is_read).mul(nxt[r + RAM_S_VHI])));

        let (f_e, f_s) = compute_row_ram_factors(prog, &lay, cur, ctx.ram_alpha, ctx.ram_gamma);
        ram_factors_cur = (f_e, f_s);
        let c_z_ram = aux_nxt[lay.aux_z_ram_col]
            .mul(f_s)
            .sub(aux_cur[lay.aux_z_ram_col].mul(f_e));
        acc_b = acc_b.add(next_alpha().mul(c_z_ram));
    }

    // Per-instruction transition constraints gated by `cur_sels[k]` (all strictly degree <= 3!)
    let u = lay.u8_cpu_off;
    let two16 = Goldilocks(TWO_POW_16);
    let two31 = Goldilocks(TWO_POW_31);
    let two32 = Goldilocks(TWO_POW_32);

    for (k, ins) in prog.instrs.iter().enumerate() {
        let s = cur_sels[k];
        let k_gf = Goldilocks(k as u64);
        let kp1_gf = Goldilocks((k + 1) as u64);

        let mut push_b = |expr: Goldilocks| {
            acc_b = acc_b.add(next_alpha().mul_base(s.mul(expr)));
        };

        match *ins {
            AirInstr::SetConst { dst, imm } => {
                let (lo, hi) = split_u64(imm);
                push_b(nxt_lo[dst].sub(Goldilocks(lo)));
                push_b(nxt_hi[dst].sub(Goldilocks(hi)));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Copy { dst, src } => {
                push_b(nxt_lo[dst].sub(cur_lo[src]));
                push_b(nxt_hi[dst].sub(cur_hi[src]));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Add { dst, lhs, rhs } => {
                let d_lo = pack_u32_gf(&cur[u..u + 4]);
                let d_hi = pack_u32_gf(&cur[u + 4..u + 8]);
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(cur_lo[lhs].add(cur_lo[rhs]).sub(d_lo).sub(two32.mul(cur_carry_lo)));
                push_b(
                    cur_hi[lhs]
                        .add(cur_hi[rhs])
                        .add(cur_carry_lo)
                        .sub(d_hi)
                        .sub(two32.mul(cur_carry_hi)),
                );
                push_b(nxt_lo[dst].sub(d_lo));
                push_b(nxt_hi[dst].sub(d_hi));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Sub { dst, lhs, rhs } => {
                let d_lo = pack_u32_gf(&cur[u..u + 4]);
                let d_hi = pack_u32_gf(&cur[u + 4..u + 8]);
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[lhs]
                        .add(two32.mul(cur_carry_lo))
                        .sub(cur_lo[rhs])
                        .sub(d_lo),
                );
                push_b(
                    cur_hi[lhs]
                        .add(two32.mul(cur_carry_hi))
                        .sub(cur_hi[rhs])
                        .sub(d_hi)
                        .sub(cur_carry_lo),
                );
                push_b(nxt_lo[dst].sub(d_lo));
                push_b(nxt_hi[dst].sub(d_hi));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Mul { dst, lhs, rhs } => {
                let a0 = cur[u].add(cur[u + 1].mul(Goldilocks(256)));
                let a1 = cur[u + 2].add(cur[u + 3].mul(Goldilocks(256)));
                let a2 = cur[u + 4].add(cur[u + 5].mul(Goldilocks(256)));
                let a3 = cur[u + 6].add(cur[u + 7].mul(Goldilocks(256)));
                let b0 = cur[u + 8].add(cur[u + 9].mul(Goldilocks(256)));
                let b1 = cur[u + 10].add(cur[u + 11].mul(Goldilocks(256)));
                let b2 = cur[u + 12].add(cur[u + 13].mul(Goldilocks(256)));
                let b3 = cur[u + 14].add(cur[u + 15].mul(Goldilocks(256)));
                let d_lo = pack_u32_gf(&cur[u + 16..u + 20]);
                let d_hi = pack_u32_gf(&cur[u + 20..u + 24]);
                let c0 = pack_u24_gf(&cur[u + 24..u + 27]);
                let q_hi = pack_u24_gf(&cur[u + 27..u + 30]);

                push_b(cur_lo[lhs].sub(a0.add(two16.mul(a1))));
                push_b(cur_hi[lhs].sub(a2.add(two16.mul(a3))));
                push_b(cur_lo[rhs].sub(b0.add(two16.mul(b1))));
                push_b(cur_hi[rhs].sub(b2.add(two16.mul(b3))));
                let lhs_lo = a0.mul(b0).add(two16.mul(a0.mul(b1).add(a1.mul(b0))));
                push_b(lhs_lo.sub(d_lo).sub(two32.mul(c0)));
                let t_hi0 = a0.mul(b2).add(a1.mul(b1)).add(a2.mul(b0)).add(c0);
                let t_hi1 = a0.mul(b3).add(a1.mul(b2)).add(a2.mul(b1)).add(a3.mul(b0));
                let lhs_hi = t_hi0.add(two16.mul(t_hi1));
                push_b(lhs_hi.sub(d_hi).sub(two32.mul(q_hi)));
                push_b(nxt_lo[dst].sub(d_lo));
                push_b(nxt_hi[dst].sub(d_hi));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Band { dst, lhs, rhs } | AirInstr::Bxor { dst, lhs, rhs } => {
                push_b(cur_lo[lhs].sub(pack_8nib_gf(&cur[lay.bw_a_off..lay.bw_a_off + 8])));
                push_b(cur_hi[lhs].sub(pack_8nib_gf(&cur[lay.bw_a_off + 8..lay.bw_a_off + 16])));
                push_b(cur_lo[rhs].sub(pack_8nib_gf(&cur[lay.bw_b_off..lay.bw_b_off + 8])));
                push_b(cur_hi[rhs].sub(pack_8nib_gf(&cur[lay.bw_b_off + 8..lay.bw_b_off + 16])));
                push_b(nxt_lo[dst].sub(pack_8nib_gf(&cur[lay.bw_c_off..lay.bw_c_off + 8])));
                push_b(nxt_hi[dst].sub(pack_8nib_gf(&cur[lay.bw_c_off + 8..lay.bw_c_off + 16])));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Bor { dst, lhs, rhs } => {
                let a_lo_p = pack_8nib_gf(&cur[lay.bw_a_off..lay.bw_a_off + 8]);
                let a_hi_p = pack_8nib_gf(&cur[lay.bw_a_off + 8..lay.bw_a_off + 16]);
                let b_lo_p = pack_8nib_gf(&cur[lay.bw_b_off..lay.bw_b_off + 8]);
                let b_hi_p = pack_8nib_gf(&cur[lay.bw_b_off + 8..lay.bw_b_off + 16]);
                let c_lo_p = pack_8nib_gf(&cur[lay.bw_c_off..lay.bw_c_off + 8]);
                let c_hi_p = pack_8nib_gf(&cur[lay.bw_c_off + 8..lay.bw_c_off + 16]);
                push_b(cur_lo[lhs].sub(a_lo_p));
                push_b(cur_hi[lhs].sub(a_hi_p));
                push_b(cur_lo[rhs].sub(b_lo_p));
                push_b(cur_hi[rhs].sub(b_hi_p));
                // a | b = a + b - (a & b) nibble-by-nibble == linear sum of packed limbs!
                push_b(nxt_lo[dst].sub(a_lo_p.add(b_lo_p).sub(c_lo_p)));
                push_b(nxt_hi[dst].sub(a_hi_p.add(b_hi_p).sub(c_hi_p)));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Shl { dst, lhs, rhs } => {
                let sh = lay.shift_off;
                let s0 = cur[sh + SH_S0];
                let s1 = cur[sh + SH_S1];
                let s2 = cur[sh + SH_S2];
                let s3 = cur[sh + SH_S3];
                let s4 = cur[sh + SH_S4];
                let s5 = cur[sh + SH_S5];
                let q0 = cur[sh + SH_Q0];
                let q1 = cur[sh + SH_Q1];
                let p2 = cur[sh + SH_P2];
                let p4 = cur[sh + SH_P4];
                let p8 = cur[sh + SH_P8];
                let p16 = cur[sh + SH_P16];
                for &bit in &[s0, s1, s2, s3, s4, s5, q0, q1] {
                    push_b(bit.mul(bit.sub(Goldilocks::ONE)));
                }
                let s_val = s0
                    .add(s1.mul(Goldilocks(2)))
                    .add(s2.mul(Goldilocks(4)))
                    .add(s3.mul(Goldilocks(8)))
                    .add(s4.mul(Goldilocks(16)))
                    .add(s5.mul(Goldilocks(32)));
                let rhs_q = pack_u24_gf(&cur[u..u + 3])
                    .add(Goldilocks(TWO_POW_24).mul(q0.add(Goldilocks::TWO.mul(q1))));
                push_b(cur_lo[rhs].sub(s_val.add(Goldilocks(64).mul(rhs_q))));
                push_b(
                    p2.sub(
                        Goldilocks::ONE
                            .add(Goldilocks(3).mul(s1))
                            .mul(Goldilocks::ONE.add(s0)),
                    ),
                );
                push_b(p4.sub(Goldilocks::ONE.add(Goldilocks(15).mul(s2)).mul(p2)));
                push_b(p8.sub(Goldilocks::ONE.add(Goldilocks(255).mul(s3)).mul(p4)));
                push_b(p16.sub(Goldilocks::ONE.add(Goldilocks(65535).mul(s4)).mul(p8)));
                let lo_shift = pack_u32_gf(&cur[u + 3..u + 7]);
                let carry = pack_u32_gf(&cur[u + 7..u + 11]);
                let hi_shift = pack_u32_gf(&cur[u + 11..u + 15]);
                let overflow = pack_u32_gf(&cur[u + 15..u + 19]);
                push_b(cur[u + 19].sub(Goldilocks::TWO.mul(cur[u + 10])));
                push_b(cur[u + 20].sub(Goldilocks::TWO.mul(cur[u + 18])));
                push_b(cur_lo[lhs].mul(p16).sub(lo_shift).sub(two32.mul(carry)));
                push_b(
                    cur_hi[lhs]
                        .mul(p16)
                        .add(carry)
                        .sub(hi_shift)
                        .sub(two32.mul(overflow)),
                );
                let one_m_s5 = Goldilocks::ONE.sub(s5);
                push_b(nxt_lo[dst].sub(one_m_s5.mul(lo_shift)));
                push_b(nxt_hi[dst].sub(one_m_s5.mul(hi_shift).add(s5.mul(lo_shift))));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Shr { dst, lhs, rhs } => {
                let sh = lay.shift_off;
                let s0 = cur[sh + SH_S0];
                let s1 = cur[sh + SH_S1];
                let s2 = cur[sh + SH_S2];
                let s3 = cur[sh + SH_S3];
                let s4 = cur[sh + SH_S4];
                let s5 = cur[sh + SH_S5];
                let q0 = cur[sh + SH_Q0];
                let q1 = cur[sh + SH_Q1];
                let p2 = cur[sh + SH_P2];
                let p4 = cur[sh + SH_P4];
                let p8 = cur[sh + SH_P8];
                let p16 = cur[sh + SH_P16];
                for &bit in &[s0, s1, s2, s3, s4, s5, q0, q1] {
                    push_b(bit.mul(bit.sub(Goldilocks::ONE)));
                }
                let s_val = s0
                    .add(s1.mul(Goldilocks(2)))
                    .add(s2.mul(Goldilocks(4)))
                    .add(s3.mul(Goldilocks(8)))
                    .add(s4.mul(Goldilocks(16)))
                    .add(s5.mul(Goldilocks(32)));
                let rhs_q = pack_u24_gf(&cur[u..u + 3])
                    .add(Goldilocks(TWO_POW_24).mul(q0.add(Goldilocks::TWO.mul(q1))));
                push_b(cur_lo[rhs].sub(s_val.add(Goldilocks(64).mul(rhs_q))));
                push_b(
                    p2.sub(
                        Goldilocks::ONE
                            .add(Goldilocks(3).mul(s1))
                            .mul(Goldilocks::ONE.add(s0)),
                    ),
                );
                push_b(p4.sub(Goldilocks::ONE.add(Goldilocks(15).mul(s2)).mul(p2)));
                push_b(p8.sub(Goldilocks::ONE.add(Goldilocks(255).mul(s3)).mul(p4)));
                push_b(p16.sub(Goldilocks::ONE.add(Goldilocks(65535).mul(s4)).mul(p8)));
                let hi_shift = pack_u32_gf(&cur[u + 3..u + 7]);
                let rem_hi = pack_u32_gf(&cur[u + 7..u + 11]);
                let diff_hi = pack_u32_gf(&cur[u + 11..u + 15]);
                let lo_shift = pack_u32_gf(&cur[u + 15..u + 19]);
                let rem_lo = pack_u32_gf(&cur[u + 19..u + 23]);
                let diff_lo = pack_u32_gf(&cur[u + 23..u + 27]);
                push_b(cur[u + 27].sub(Goldilocks::TWO.mul(cur[u + 10])));
                push_b(cur[u + 28].sub(Goldilocks::TWO.mul(cur[u + 22])));
                push_b(cur_hi[lhs].sub(hi_shift.mul(p16).add(rem_hi)));
                push_b(rem_hi.add(Goldilocks::ONE).add(diff_hi).sub(p16));
                push_b(
                    cur_lo[lhs]
                        .add(two32.mul(rem_hi))
                        .sub(lo_shift.mul(p16).add(rem_lo)),
                );
                push_b(rem_lo.add(Goldilocks::ONE).add(diff_lo).sub(p16));
                let one_m_s5 = Goldilocks::ONE.sub(s5);
                push_b(nxt_lo[dst].sub(one_m_s5.mul(lo_shift).add(s5.mul(hi_shift))));
                push_b(nxt_hi[dst].sub(one_m_s5.mul(hi_shift)));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Eq { dst, lhs, rhs } => {
                let d_lo = cur_lo[lhs].sub(cur_lo[rhs]);
                let d_hi = cur_hi[lhs].sub(cur_hi[rhs]);
                push_b(d_lo.mul(cur_inv_lo).sub(Goldilocks::ONE.sub(cur_eq_lo)));
                push_b(d_lo.mul(cur_eq_lo));
                push_b(cur_eq_lo.mul(cur_eq_lo.sub(Goldilocks::ONE)));
                push_b(d_hi.mul(cur_inv_hi).sub(Goldilocks::ONE.sub(cur_eq_hi)));
                push_b(d_hi.mul(cur_eq_hi));
                push_b(cur_eq_hi.mul(cur_eq_hi.sub(Goldilocks::ONE)));
                push_b(nxt_lo[dst].sub(cur_eq_lo.mul(cur_eq_hi)));
                push_b(nxt_hi[dst]);
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Ne { dst, lhs, rhs } => {
                let d_lo = cur_lo[lhs].sub(cur_lo[rhs]);
                let d_hi = cur_hi[lhs].sub(cur_hi[rhs]);
                push_b(d_lo.mul(cur_inv_lo).sub(Goldilocks::ONE.sub(cur_eq_lo)));
                push_b(d_lo.mul(cur_eq_lo));
                push_b(cur_eq_lo.mul(cur_eq_lo.sub(Goldilocks::ONE)));
                push_b(d_hi.mul(cur_inv_hi).sub(Goldilocks::ONE.sub(cur_eq_hi)));
                push_b(d_hi.mul(cur_eq_hi));
                push_b(cur_eq_hi.mul(cur_eq_hi.sub(Goldilocks::ONE)));
                push_b(nxt_lo[dst].sub(Goldilocks::ONE.sub(cur_eq_lo.mul(cur_eq_hi))));
                push_b(nxt_hi[dst]);
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Ult { dst, lhs, rhs } => {
                let d_lo = pack_u32_gf(&cur[u..u + 4]);
                let d_hi = pack_u32_gf(&cur[u + 4..u + 8]);
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[lhs]
                        .add(two32.mul(cur_carry_lo))
                        .sub(cur_lo[rhs])
                        .sub(d_lo),
                );
                push_b(
                    cur_hi[lhs]
                        .add(two32.mul(cur_carry_hi))
                        .sub(cur_hi[rhs])
                        .sub(d_hi)
                        .sub(cur_carry_lo),
                );
                push_b(nxt_lo[dst].sub(cur_carry_hi));
                push_b(nxt_hi[dst]);
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Ule { dst, lhs, rhs } => {
                let d_lo = pack_u32_gf(&cur[u..u + 4]);
                let d_hi = pack_u32_gf(&cur[u + 4..u + 8]);
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[rhs]
                        .add(two32.mul(cur_carry_lo))
                        .sub(cur_lo[lhs])
                        .sub(d_lo),
                );
                push_b(
                    cur_hi[rhs]
                        .add(two32.mul(cur_carry_hi))
                        .sub(cur_hi[lhs])
                        .sub(d_hi)
                        .sub(cur_carry_lo),
                );
                push_b(nxt_lo[dst].sub(Goldilocks::ONE.sub(cur_carry_hi)));
                push_b(nxt_hi[dst]);
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Slt { dst, lhs, rhs } => {
                let msb_a = cur[lay.signed_msb_off];
                let msb_b = cur[lay.signed_msb_off + 1];
                let d_lo = pack_u32_gf(&cur[u..u + 4]);
                let d_hi = pack_u32_gf(&cur[u + 4..u + 8]);
                let a_hi_s = pack_u32_gf(&cur[u + 8..u + 12]);
                let b_hi_s = pack_u32_gf(&cur[u + 12..u + 16]);
                push_b(msb_a.mul(msb_a.sub(Goldilocks::ONE)));
                push_b(msb_b.mul(msb_b.sub(Goldilocks::ONE)));
                push_b(cur_hi[lhs].add(two31).sub(a_hi_s).sub(two32.mul(msb_a)));
                push_b(cur_hi[rhs].add(two31).sub(b_hi_s).sub(two32.mul(msb_b)));
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[lhs]
                        .add(two32.mul(cur_carry_lo))
                        .sub(cur_lo[rhs])
                        .sub(d_lo),
                );
                push_b(
                    a_hi_s
                        .add(two32.mul(cur_carry_hi))
                        .sub(b_hi_s)
                        .sub(d_hi)
                        .sub(cur_carry_lo),
                );
                push_b(nxt_lo[dst].sub(cur_carry_hi));
                push_b(nxt_hi[dst]);
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::Sle { dst, lhs, rhs } => {
                let msb_a = cur[lay.signed_msb_off];
                let msb_b = cur[lay.signed_msb_off + 1];
                let d_lo = pack_u32_gf(&cur[u..u + 4]);
                let d_hi = pack_u32_gf(&cur[u + 4..u + 8]);
                let a_hi_s = pack_u32_gf(&cur[u + 8..u + 12]);
                let b_hi_s = pack_u32_gf(&cur[u + 12..u + 16]);
                push_b(msb_a.mul(msb_a.sub(Goldilocks::ONE)));
                push_b(msb_b.mul(msb_b.sub(Goldilocks::ONE)));
                push_b(cur_hi[lhs].add(two31).sub(a_hi_s).sub(two32.mul(msb_a)));
                push_b(cur_hi[rhs].add(two31).sub(b_hi_s).sub(two32.mul(msb_b)));
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[rhs]
                        .add(two32.mul(cur_carry_lo))
                        .sub(cur_lo[lhs])
                        .sub(d_lo),
                );
                push_b(
                    b_hi_s
                        .add(two32.mul(cur_carry_hi))
                        .sub(a_hi_s)
                        .sub(d_hi)
                        .sub(cur_carry_lo),
                );
                push_b(nxt_lo[dst].sub(Goldilocks::ONE.sub(cur_carry_hi)));
                push_b(nxt_hi[dst]);
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::RamLoad { dst, base, idx } => {
                let r_off = lay.ram_off;
                let addr_lo = pack_u32_gf(&cur[u..u + 4]);
                let word_addr = pack_u32_gf(&cur[u + 4..u + 8]);
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[base]
                        .add(cur_lo[idx])
                        .sub(addr_lo)
                        .sub(two32.mul(cur_carry_lo)),
                );
                push_b(
                    cur_hi[base]
                        .add(cur_hi[idx])
                        .add(cur_carry_lo)
                        .sub(two32.mul(cur_carry_hi)),
                );
                push_b(cur[r_off + RAM_WB3_X8].sub(Goldilocks(8).mul(cur[u + 7])));
                push_b(addr_lo.sub(Goldilocks(8).mul(word_addr)));
                push_b(cur[r_off + RAM_E_ADDR].sub(addr_lo));
                push_b(nxt_lo[dst].sub(cur[r_off + RAM_E_VLO]));
                push_b(nxt_hi[dst].sub(cur[r_off + RAM_E_VHI]));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    if r != dst {
                        push_b(nxt_lo[r].sub(cur_lo[r]));
                        push_b(nxt_hi[r].sub(cur_hi[r]));
                    }
                }
            }
            AirInstr::RamStore { base, idx, src } => {
                let r_off = lay.ram_off;
                let addr_lo = pack_u32_gf(&cur[u..u + 4]);
                let word_addr = pack_u32_gf(&cur[u + 4..u + 8]);
                push_b(cur_carry_lo.mul(cur_carry_lo.sub(Goldilocks::ONE)));
                push_b(cur_carry_hi.mul(cur_carry_hi.sub(Goldilocks::ONE)));
                push_b(
                    cur_lo[base]
                        .add(cur_lo[idx])
                        .sub(addr_lo)
                        .sub(two32.mul(cur_carry_lo)),
                );
                push_b(
                    cur_hi[base]
                        .add(cur_hi[idx])
                        .add(cur_carry_lo)
                        .sub(two32.mul(cur_carry_hi)),
                );
                push_b(cur[r_off + RAM_WB3_X8].sub(Goldilocks(8).mul(cur[u + 7])));
                push_b(addr_lo.sub(Goldilocks(8).mul(word_addr)));
                push_b(cur[r_off + RAM_E_ADDR].sub(addr_lo));
                push_b(cur[r_off + RAM_E_VLO].sub(cur_lo[src]));
                push_b(cur[r_off + RAM_E_VHI].sub(cur_hi[src]));
                push_b(nxt_pc.sub(kp1_gf));
                for r in 0..nr {
                    push_b(nxt_lo[r].sub(cur_lo[r]));
                    push_b(nxt_hi[r].sub(cur_hi[r]));
                }
            }
            AirInstr::JumpIfZero { cond, target_pc } => {
                let c_lo = cur_lo[cond];
                let c_hi = cur_hi[cond];
                let tgt = Goldilocks(target_pc as u64);
                push_b(c_lo.mul(cur_inv_lo).sub(Goldilocks::ONE.sub(cur_eq_lo)));
                push_b(c_lo.mul(cur_eq_lo));
                push_b(cur_eq_lo.mul(cur_eq_lo.sub(Goldilocks::ONE)));
                push_b(c_hi.mul(cur_inv_hi).sub(Goldilocks::ONE.sub(cur_eq_hi)));
                push_b(c_hi.mul(cur_eq_hi));
                push_b(cur_eq_hi.mul(cur_eq_hi.sub(Goldilocks::ONE)));
                let is_zero = cur_eq_lo.mul(cur_eq_hi);
                let delta = tgt.sub(kp1_gf);
                push_b(nxt_pc.sub(kp1_gf.add(is_zero.mul(delta))));
                for r in 0..nr {
                    push_b(nxt_lo[r].sub(cur_lo[r]));
                    push_b(nxt_hi[r].sub(cur_hi[r]));
                }
            }
            AirInstr::Jump { target_pc } => {
                push_b(nxt_pc.sub(Goldilocks(target_pc as u64)));
                for r in 0..nr {
                    push_b(nxt_lo[r].sub(cur_lo[r]));
                    push_b(nxt_hi[r].sub(cur_hi[r]));
                }
            }
            AirInstr::Halt { ret_slot: _ } => {
                push_b(nxt_pc.sub(k_gf));
                for r in 0..nr {
                    push_b(nxt_lo[r].sub(cur_lo[r]));
                    push_b(nxt_hi[r].sub(cur_hi[r]));
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // Group C: Initial boundary at `x = 1` (divide by `x - 1`)
    // ------------------------------------------------------------------------
    let mut acc_c = Fp2::ZERO;
    acc_c = acc_c.add(next_alpha().mul_base(cur_pc));
    acc_c = acc_c.add(next_alpha().mul_base(cur_step));
    for r in 0..nr {
        let init_val = if r < ctx.public_inputs.len() {
            ctx.public_inputs[r]
        } else {
            0
        };
        let (ilo, ihi) = split_u64(init_val);
        acc_c = acc_c.add(next_alpha().mul_base(cur_lo[r].sub(Goldilocks(ilo))));
        acc_c = acc_c.add(next_alpha().mul_base(cur_hi[r].sub(Goldilocks(ihi))));
    }
    acc_c = acc_c.add(next_alpha().mul(aux_cur[lay.aux_s_logup_col]));
    if lay.has_ram {
        let r = lay.ram_off;
        let first_read = cur[r + RAM_S_ACTIVE].mul(Goldilocks::ONE.sub(cur[r + RAM_S_WR]));
        acc_c = acc_c.add(next_alpha().mul_base(first_read.mul(cur[r + RAM_S_VLO])));
        acc_c = acc_c.add(next_alpha().mul_base(first_read.mul(cur[r + RAM_S_VHI])));
        acc_c = acc_c.add(
            next_alpha().mul(aux_cur[lay.aux_z_ram_col].sub(ctx.ram_init_final_prod)),
        );
    }

    // ------------------------------------------------------------------------
    // Group D: Final boundary at `x = omega^{active_len - 1}`
    // ------------------------------------------------------------------------
    let mut acc_d = Fp2::ZERO;
    let (out_lo, out_hi) = split_u64(ctx.public_output);
    acc_d = acc_d.add(next_alpha().mul_base(cur_pc.sub(Goldilocks(prog.halt_pc as u64))));
    acc_d = acc_d.add(next_alpha().mul_base(cur_lo[prog.ret_slot].sub(Goldilocks(out_lo))));
    acc_d = acc_d.add(next_alpha().mul_base(cur_hi[prog.ret_slot].sub(Goldilocks(out_hi))));
    let c_logup_end = aux_cur[lay.aux_s_logup_col]
        .add(sum_h_queries_cur)
        .sub(sum_h_tabs_cur);
    acc_d = acc_d.add(next_alpha().mul(c_logup_end));
    if lay.has_ram {
        let (f_e, f_s) = ram_factors_cur;
        let c_ram_end = f_s.sub(aux_cur[lay.aux_z_ram_col].mul(f_e));
        acc_d = acc_d.add(next_alpha().mul(c_ram_end));
    }

    // Divide each group by its exact vanishing polynomial on the shifted coset.
    let z_h = x.pow(ctx.trace_len as u64).sub(Goldilocks::ONE);
    let inv_z_h = z_h.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with trace subgroup".to_string())
    })?;
    let x_minus_one = x.sub(Goldilocks::ONE);
    let inv_x_minus_one = x_minus_one.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with 1".to_string())
    })?;
    let x_minus_last = x.sub(ctx.omega_active_last);
    let inv_x_minus_last = x_minus_last.inv().ok_or_else(|| {
        ZkAirError::MalformedProofStructure("coset point collided with omega_last".to_string())
    })?;
    let z_blind = eval_z_blind(x, ctx.omega_blind_start, ctx.omega_n, ctx.blinding_rows);

    let q_a = acc_a.mul_base(z_blind.mul(inv_z_h));
    let q_b = acc_b.mul_base(z_blind.mul(x_minus_last).mul(inv_z_h));
    let q_c = acc_c.mul_base(inv_x_minus_one);
    let q_d = acc_d.mul_base(inv_x_minus_last);
    Ok(q_a.add(q_b).add(q_c).add(q_d))
}

/// Evaluates the dual-term batched FRI polynomial `P_batch(x) ∈ Fp2` (`deg < 2*N`):
///   `P_batch(x) = sum_c (beta_lo[c] + beta_hi[c] * x^N) * col_c(x)`
/// over ALL main trace columns, ALL `Fp2` auxiliary columns, AND ALL 3 split quotient chunks
/// `(Q_0, Q_1, Q_2)`, strictly bounding every single column's degree `< N` with zero rational-pole
/// or `X^D` wraparound loophole!
fn eval_batched_poly_at_point(
    trace_len: usize,
    x: Goldilocks,
    cur_main: &[Goldilocks],
    cur_aux: &[Fp2],
    cur_quot: &[Fp2; 3],
    beta_lo: &[Fp2],
    beta_hi: &[Fp2],
) -> Result<Fp2, ZkAirError> {
    let total_cols = cur_main.len() + cur_aux.len() + 3;
    if beta_lo.len() != total_cols || beta_hi.len() != total_cols {
        return Err(ZkAirError::MalformedProofStructure(
            "batching challenge count mismatch".to_string(),
        ));
    }
    let x_pow_n = x.pow(trace_len as u64);
    let mut acc = Fp2::ZERO;
    let mut idx = 0usize;
    for &col_val in cur_main {
        let coeff = beta_lo[idx].add(beta_hi[idx].mul_base(x_pow_n));
        acc = acc.add(coeff.mul_base(col_val));
        idx += 1;
    }
    for &col_val in cur_aux {
        let coeff = beta_lo[idx].add(beta_hi[idx].mul_base(x_pow_n));
        acc = acc.add(coeff.mul(col_val));
        idx += 1;
    }
    for &col_val in cur_quot {
        let coeff = beta_lo[idx].add(beta_hi[idx].mul_base(x_pow_n));
        acc = acc.add(coeff.mul(col_val));
        idx += 1;
    }
    Ok(acc)
}

/// Deterministic uniform sampling of `num_queries` strictly distinct indices in `0..domain_size`
/// via sparse Fisher-Yates without replacement.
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

// ============================================================================
// STARK Proof Artifacts, 128-Bit Fp2 FRI Prover (`zk_prove`), and Verifier (`zk_verify`)
// ============================================================================

/// Commitment metadata for one FRI folding layer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FriLayerCommitment {
    pub round: usize,
    pub domain_size: usize,
    pub merkle_root: [u8; 32],
}

/// Pairwise opening for one FRI round (`pos` and its coset negation sibling `pos + half`) in `Fp2`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FriRoundOpening {
    pub round: usize,
    pub pos: usize,
    pub sibling_pos: usize,
    pub val: Fp2,
    pub sibling_val: Fp2,
    pub auth_path: Vec<[u8; 32]>,
    pub sibling_auth_path: Vec<[u8; 32]>,
}

/// Complete query opening verifying main trace -> aux `Fp2` trace -> split quotient `Q_0, Q_1, Q_2`
/// -> dual-term batched FRI folding chain over `Fp2`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkAirQueryProof {
    pub lde_index: usize,
    pub next_lde_index: usize,
    pub trace_row: Vec<u64>,
    pub next_trace_row: Vec<u64>,
    pub trace_auth_path: Vec<[u8; 32]>,
    pub next_trace_auth_path: Vec<[u8; 32]>,
    pub aux_row: Vec<Fp2>,
    pub next_aux_row: Vec<Fp2>,
    pub aux_auth_path: Vec<[u8; 32]>,
    pub next_aux_auth_path: Vec<[u8; 32]>,
    pub quotient_chunks: [Fp2; 3],
    pub quotient_auth_path: Vec<[u8; 32]>,
    pub fri_openings: Vec<FriRoundOpening>,
}

/// Self-contained 128-bit post-quantum zero-knowledge STARK proof over `Fp2 = Fp[u]/(u^2 - 7)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkAirProof {
    pub arithmetic_domain: AirArithmeticDomain,
    pub soundness_params: ZkAirSoundnessParams,
    pub public_inputs: Vec<u64>,
    pub initial_ram: Vec<RamEntry>,
    pub public_outputs: Vec<u64>,
    pub final_ram: Vec<RamEntry>,
    pub program_blake3: [u8; 32],
    pub trace_len: usize,
    pub active_len: usize,
    pub trace_root: [u8; 32],
    pub aux_root: [u8; 32],
    pub quotient_root: [u8; 32],
    pub fri_layers: Vec<FriLayerCommitment>,
    pub fri_final_constant: Fp2,
    pub transcript_digest: [u8; 32],
    pub query_proofs: Vec<ZkAirQueryProof>,
}

impl ZkAirProof {
    /// Convenience helper returning final RAM values in `final_ram` order.
    pub fn final_mem_values(&self) -> Vec<u64> {
        self.final_ram.iter().map(|e| e.val).collect()
    }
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

fn serialize_fp2_row_bytes(row: &[Fp2]) -> Vec<u8> {
    let mut out = Vec::with_capacity(row.len() * 16);
    for &v in row {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

/// Prove execution of an [`AirProgram`] on `(public_inputs, initial_mem)` (where `initial_mem[k]`
/// initializes byte address `k * 8`) with deterministic domain-separated ZK blinding.
pub fn zk_prove(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_mem: &[u64],
    params: &ZkAirSoundnessParams,
    max_steps: usize,
) -> Result<ZkAirProof, ZkAirError> {
    validate_air_program(prog)?;
    params.validate()?;
    let init_ram = initial_mem_slice_to_ram_entries(initial_mem);
    let final_addrs: Vec<u64> = init_ram.iter().map(|e| e.addr).collect();
    let seed = derive_default_blinding_seed(prog, public_inputs, &init_ram, params);
    zk_prove_ram_with_seed(
        prog,
        public_inputs,
        &init_ram,
        &final_addrs,
        params,
        max_steps,
        seed,
    )
}

/// Prove execution with explicit sparse initial/final RAM addresses and explicit `blinding_seed`.
pub fn zk_prove_ram_with_seed(
    prog: &AirProgram,
    public_inputs: &[u64],
    initial_ram: &[RamEntry],
    final_ram_addrs: &[u64],
    params: &ZkAirSoundnessParams,
    max_steps: usize,
    blinding_seed: [u8; 32],
) -> Result<ZkAirProof, ZkAirError> {
    validate_air_program(prog)?;
    params.validate()?;
    let trace = generate_air_trace_ram(
        prog,
        public_inputs,
        initial_ram,
        final_ram_addrs,
        max_steps,
        params.blinding_rows,
        blinding_seed,
    )?;
    verify_trace_directly(prog, &trace)?;
    zk_prove_from_trace_with_seed(prog, &trace, params, blinding_seed)
}

/// Low-level prover operating on an already-constructed [`AirTrace`] (also enables adversarial
/// forged-trace testing against [`zk_verify`]).
pub fn zk_prove_from_trace(
    prog: &AirProgram,
    trace: &AirTrace,
    params: &ZkAirSoundnessParams,
) -> Result<ZkAirProof, ZkAirError> {
    let seed = derive_default_blinding_seed(prog, &trace.public_inputs, &trace.initial_ram, params);
    zk_prove_from_trace_with_seed(prog, trace, params, seed)
}

/// Low-level prover on an [`AirTrace`] with explicit `blinding_seed` for auxiliary `Fp2` blinding.
pub fn zk_prove_from_trace_with_seed(
    prog: &AirProgram,
    trace: &AirTrace,
    params: &ZkAirSoundnessParams,
    blinding_seed: [u8; 32],
) -> Result<ZkAirProof, ZkAirError> {
    validate_air_program(prog)?;
    params.validate()?;
    let n = trace.rows.len();
    if n < 512 || !n.is_power_of_two() {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "trace_len {n} must be a power of two >= 512"
        )));
    }
    let lay = prog.layout();
    let blowup = params.blowup_factor;
    let d = n * blowup;

    // 1. Coset LDE of every main trace column.
    let mut lde_cols: Vec<Vec<Goldilocks>> = Vec::with_capacity(lay.main_width);
    for col_idx in 0..lay.main_width {
        let mut col = Vec::with_capacity(n);
        for row in &trace.rows {
            col.push(row[col_idx]);
        }
        lde_cols.push(coset_lde(&col, blowup)?);
    }
    let mut lde_rows: Vec<Vec<Goldilocks>> = Vec::with_capacity(d);
    for j in 0..d {
        let mut r = Vec::with_capacity(lay.main_width);
        for col in &lde_cols {
            r.push(col[j]);
        }
        lde_rows.push(r);
    }

    zk_prove_from_lde_rows(&LdeRowsProofInput {
        prog,
        trace_len: n,
        active_len: trace.active_len,
        main_rows_h: Some(&trace.rows),
        lde_rows: &lde_rows,
        override_aux_lde_rows: None,
        public_inputs: &trace.public_inputs,
        initial_ram: &trace.initial_ram,
        public_output: trace.public_output,
        final_ram: &trace.final_ram,
        params,
        blinding_seed,
        cheat_q_only_fri_layer0: false,
    })
}

/// Inputs for [`zk_prove_from_lde_rows`] (also supports adversarial rational-pole & wraparound tests).
pub struct LdeRowsProofInput<'a> {
    pub prog: &'a AirProgram,
    pub trace_len: usize,
    pub active_len: usize,
    /// Optional time-domain main trace rows on `H` used to compute honest `aux_rows` after
    /// `trace_root` is absorbed. If `None`, `override_aux_lde_rows` must be provided.
    pub main_rows_h: Option<&'a [Vec<Goldilocks>]>,
    pub lde_rows: &'a [Vec<Goldilocks>],
    /// Optional adversarial override for auxiliary `Fp2` LDE rows (e.g. injecting a pole into
    /// `S_logup` or `Z_ram` after `logup_gamma`/`ram_gamma` are squeezed!).
    pub override_aux_lde_rows: Option<&'a [Vec<Fp2>]>,
    pub public_inputs: &'a [u64],
    pub initial_ram: &'a [RamEntry],
    pub public_output: u64,
    pub final_ram: &'a [RamEntry],
    pub params: &'a ZkAirSoundnessParams,
    pub blinding_seed: [u8; 32],
    /// When `false`, runs honest dual-term batched Trace + Aux + Quotient FRI (`P_batch`).
    /// When `true`, simulates an adversary committing `Q(X)` alone to FRI layer 0.
    pub cheat_q_only_fri_layer0: bool,
}

/// Low-level prover operating directly on coset LDE rows (`D = trace_len * blowup`).
pub fn zk_prove_from_lde_rows(input: &LdeRowsProofInput<'_>) -> Result<ZkAirProof, ZkAirError> {
    let LdeRowsProofInput {
        prog,
        trace_len,
        active_len,
        main_rows_h,
        lde_rows,
        override_aux_lde_rows,
        public_inputs,
        initial_ram,
        public_output,
        final_ram,
        params,
        blinding_seed,
        cheat_q_only_fri_layer0,
    } = input;
    let prog = *prog;
    let n = *trace_len;
    let active_len = *active_len;
    let lde_rows = *lde_rows;
    let public_inputs = *public_inputs;
    let initial_ram = *initial_ram;
    let public_output = *public_output;
    let final_ram = *final_ram;
    let params = *params;
    let blinding_seed = *blinding_seed;
    let cheat_q_only_fri_layer0 = *cheat_q_only_fri_layer0;

    validate_air_program(prog)?;
    params.validate()?;
    validate_ram_entries(initial_ram, "initial")?;
    validate_ram_entries(final_ram, "final")?;
    if n < 512 || !n.is_power_of_two() {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "trace_len {n} must be a power of two >= 512"
        )));
    }
    let proof_params = ZkAirSoundnessParams::for_proof(params.blowup_factor, params.num_queries, prog, n)?;
    if active_len + proof_params.blinding_rows != n || active_len < LOGUP_TABLE_SIZE {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "invalid active_len={active_len} for trace_len={n}, blinding_rows={}",
            proof_params.blinding_rows
        )));
    }
    let lay = prog.layout();
    let blowup = proof_params.blowup_factor;
    let d = n.checked_mul(blowup).ok_or_else(|| {
        ZkAirError::MalformedProofStructure("LDE domain overflow".to_string())
    })?;
    if lde_rows.len() != d || lde_rows.iter().any(|r| r.len() != lay.main_width) {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "lde_rows must have shape {d}x{}",
            lay.main_width
        )));
    }

    let arithmetic_domain = proof_params.arithmetic_domain;

    // 1. Commit all D main trace LDE rows into BLAKE3 Merkle tree.
    let mut trace_leaves: Vec<[u8; 32]> = Vec::with_capacity(d);
    for (j, r) in lde_rows.iter().enumerate() {
        trace_leaves.push(hash_merkle_leaf(j, &serialize_row_bytes(r)));
    }
    let trace_tree = MerkleTree::from_leaf_hashes(trace_leaves)?;
    let trace_root = trace_tree.root();

    // 2. Seed Fiat-Shamir transcript (128-bit Fp2 challenges) & absorb Stage 1 commitment.
    let mut transcript = FiatShamirTranscript::new();
    transcript.absorb_bytes(b"program_blake3", &prog.program_blake3);
    transcript.absorb_bytes(b"arithmetic_domain", arithmetic_domain.tag());
    transcript.absorb_u64(b"trace_len", n as u64);
    transcript.absorb_u64(b"active_len", active_len as u64);
    transcript.absorb_u64(b"blinding_rows", proof_params.blinding_rows as u64);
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
    transcript.absorb_u64_slice(b"public_inputs", public_inputs);
    transcript.absorb_ram_entries(b"initial_ram", initial_ram);
    transcript.absorb_u64_slice(b"public_outputs", &[public_output]);
    transcript.absorb_ram_entries(b"final_ram", final_ram);
    transcript.absorb_bytes(b"trace_root", &trace_root);

    // Stage 2 challenges in Fp2 (128-bit)
    let logup_gamma = transcript.squeeze_fp2(b"logup_gamma");
    let (ram_alpha, ram_gamma) = if lay.has_ram {
        (
            transcript.squeeze_fp2(b"ram_alpha"),
            transcript.squeeze_fp2(b"ram_gamma"),
        )
    } else {
        (Fp2::ONE, Fp2::ONE)
    };

    // Build & commit Stage 2 auxiliary Fp2 LDE rows.
    let aux_lde_rows: Vec<Vec<Fp2>> = if let Some(over) = override_aux_lde_rows {
        if over.len() != d || over.iter().any(|r| r.len() != lay.aux_width) {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "override_aux_lde_rows must have shape {d}x{}",
                lay.aux_width
            )));
        }
        over.to_vec()
    } else {
        let rows_h = main_rows_h.ok_or_else(|| {
            ZkAirError::MalformedProofStructure(
                "either main_rows_h or override_aux_lde_rows must be provided".to_string(),
            )
        })?;
        let aux_rows_h = build_aux_trace_rows(
            prog,
            rows_h,
            active_len,
            initial_ram,
            final_ram,
            logup_gamma,
            ram_alpha,
            ram_gamma,
            blinding_seed,
        )?;
        let mut aux_lde_cols: Vec<Vec<Fp2>> = Vec::with_capacity(lay.aux_width);
        for c in 0..lay.aux_width {
            let col: Vec<Fp2> = aux_rows_h.iter().map(|r| r[c]).collect();
            aux_lde_cols.push(coset_lde_fp2(&col, blowup)?);
        }
        let mut rows_d = Vec::with_capacity(d);
        for j in 0..d {
            let mut r = Vec::with_capacity(lay.aux_width);
            for col in &aux_lde_cols {
                r.push(col[j]);
            }
            rows_d.push(r);
        }
        rows_d
    };

    let mut aux_leaves: Vec<[u8; 32]> = Vec::with_capacity(d);
    for (j, r) in aux_lde_rows.iter().enumerate() {
        aux_leaves.push(hash_merkle_leaf(j, &serialize_fp2_row_bytes(r)));
    }
    let aux_tree = MerkleTree::from_leaf_hashes(aux_leaves)?;
    let aux_root = aux_tree.root();
    transcript.absorb_bytes(b"aux_root", &aux_root);

    // Stage 3: Composition challenge alpha_seed ∈ Fp2
    let alpha_seed = transcript.squeeze_fp2(b"air_alpha_seed");

    let omega_n = Goldilocks::primitive_root_of_unity(n)?;
    let omega_active_last = omega_n.pow((active_len - 1) as u64);
    let omega_blind_start = omega_n.pow(active_len as u64);
    let omega_d = Goldilocks::primitive_root_of_unity(d)?;
    let shift = Goldilocks(GOLDILOCKS_COSET_SHIFT);

    // Precompute exact coset LDEs of the 3 fixed public LogUp tables (O(D log D) once).
    let tbl_u8 = build_fixed_table_u8();
    let tbl_xor4 = build_fixed_table_xor4();
    let tbl_and4 = build_fixed_table_and4();
    let tbl_u8_lde = build_table_column_lde(&tbl_u8, n, blowup)?;
    let tbl_xor4_lde = if lay.has_bitwise {
        build_table_column_lde(&tbl_xor4, n, blowup)?
    } else {
        vec![Goldilocks::ZERO; d]
    };
    let tbl_and4_lde = if lay.has_bitwise {
        build_table_column_lde(&tbl_and4, n, blowup)?
    } else {
        vec![Goldilocks::ZERO; d]
    };

    let ram_init_final_prod = if lay.has_ram {
        compute_ram_init_final_prod(initial_ram, final_ram, active_len, ram_alpha, ram_gamma)
    } else {
        Fp2::ONE
    };

    let comp_ctx = CompositionContext {
        prog,
        lay,
        trace_len: n,
        omega_n,
        omega_active_last,
        omega_blind_start,
        blinding_rows: proof_params.blinding_rows,
        public_inputs,
        public_output,
        ram_init_final_prod,
        logup_gamma,
        ram_alpha,
        ram_gamma,
        alpha_seed,
    };

    // Evaluate Q(x) ∈ Fp2 across all D coset points.
    let mut q_evals = Vec::with_capacity(d);
    let mut x = shift;
    for j in 0..d {
        let nxt_j = (j + blowup) % d;
        let tables = FixedTableEvals {
            u8_val: tbl_u8_lde[j],
            xor4_val: tbl_xor4_lde[j],
            and4_val: tbl_and4_lde[j],
        };
        let qv = eval_composition_at_point(
            &comp_ctx,
            x,
            &lde_rows[j],
            &lde_rows[nxt_j],
            &aux_lde_rows[j],
            &aux_lde_rows[nxt_j],
            &tables,
        )?;
        q_evals.push(qv);
        x = x.mul(omega_d);
    }

    // Split Q(X) = Q_0(X) + X^N * Q_1(X) + X^{2N} * Q_2(X) (each deg < N on honest traces).
    // Any degree >= 3*N residual (present ONLY on forged traces/poles) is absorbed into Q_0
    // so pointwise Q(x) == Q_0(x) + x^N Q_1(x) + x^{2N} Q_2(x) holds while FRI rejects deg(Q_0) >= N!
    let q_coeffs = coset_interpolate_fp2(&q_evals)?;
    let q1_evals = coset_eval_coeffs_fp2(&q_coeffs[n..2 * n], d)?;
    let q2_evals = coset_eval_coeffs_fp2(&q_coeffs[2 * n..3 * n], d)?;
    let mut quotient_lde: Vec<[Fp2; 3]> = Vec::with_capacity(d);
    let mut xq = shift;
    for j in 0..d {
        let xn = xq.pow(n as u64);
        let x2n = xn.mul(xn);
        let q1 = q1_evals[j];
        let q2 = q2_evals[j];
        let q0 = q_evals[j].sub(q1.mul_base(xn)).sub(q2.mul_base(x2n));
        quotient_lde.push([q0, q1, q2]);
        xq = xq.mul(omega_d);
    }

    let mut quot_leaves: Vec<[u8; 32]> = Vec::with_capacity(d);
    for (j, chunks) in quotient_lde.iter().enumerate() {
        quot_leaves.push(hash_merkle_leaf(j, &serialize_fp2_row_bytes(chunks)));
    }
    let quot_tree = MerkleTree::from_leaf_hashes(quot_leaves)?;
    let quotient_root = quot_tree.root();
    transcript.absorb_bytes(b"quotient_root", &quotient_root);

    // Dual-term batching challenges (beta_lo, beta_hi) in Fp2 for EVERY committed column!
    let total_cols = lay.main_width + lay.aux_width + 3;
    let mut beta_lo = Vec::with_capacity(total_cols);
    let mut beta_hi = Vec::with_capacity(total_cols);
    for _ in 0..total_cols {
        beta_lo.push(transcript.squeeze_fp2(b"batch_lo"));
        beta_hi.push(transcript.squeeze_fp2(b"batch_hi"));
    }

    let mut fri0_evals = Vec::with_capacity(d);
    let mut xb = shift;
    for j in 0..d {
        let val = if cheat_q_only_fri_layer0 {
            q_evals[j]
        } else {
            eval_batched_poly_at_point(
                n,
                xb,
                &lde_rows[j],
                &aux_lde_rows[j],
                &quotient_lde[j],
                &beta_lo,
                &beta_hi,
            )?
        };
        fri0_evals.push(val);
        xb = xb.mul(omega_d);
    }

    // 4. Multi-round radix-2 FRI over Fp2 from deg < 2*N down to constant.
    let num_fri_rounds = (2 * n).trailing_zeros() as usize;
    let inv_two = Goldilocks::TWO
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("2 not invertible".to_string()))?;

    let mut fri_layer_evals: Vec<Vec<Fp2>> = Vec::with_capacity(num_fri_rounds);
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
        let beta = transcript.squeeze_fp2(b"fri_beta");

        fri_layers.push(FriLayerCommitment {
            round,
            domain_size: dom_sz,
            merkle_root: root,
        });
        fri_layer_trees.push(tree);
        fri_layer_evals.push(cur_evals.clone());

        let half = dom_sz / 2;
        let mut next_evals = Vec::with_capacity(half);
        let mut x_even = cur_shift;
        for j in 0..half {
            let y_even = cur_evals[j];
            let y_odd = cur_evals[j + half];
            let f_even = y_even.add(y_odd).mul_base(inv_two);
            let inv_2x = Goldilocks::TWO.mul(x_even).inv().ok_or_else(|| {
                ZkAirError::MalformedProofStructure("zero coset point in FRI".to_string())
            })?;
            let f_odd = y_even.sub(y_odd).mul_base(inv_2x);
            next_evals.push(f_even.add(beta.mul(f_odd)));
            x_even = x_even.mul(cur_omega);
        }
        cur_evals = next_evals;
        cur_shift = cur_shift.mul(cur_shift);
        cur_omega = cur_omega.mul(cur_omega);
    }

    let fri_final_constant = cur_evals.first().copied().unwrap_or(Fp2::ZERO);
    transcript.absorb_fp2(b"fri_final_constant", fri_final_constant);

    // 5. Sample strictly distinct Fiat-Shamir queries & emit authenticated openings.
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

        let aux_row = aux_lde_rows[lde_index].clone();
        let next_aux_row = aux_lde_rows[next_lde_index].clone();
        let aux_auth_path = aux_tree.open(lde_index)?;
        let next_aux_auth_path = aux_tree.open(next_lde_index)?;

        let quotient_chunks = quotient_lde[lde_index];
        let quotient_auth_path = quot_tree.open(lde_index)?;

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
                val: fri_layer_evals[round][pos],
                sibling_val: fri_layer_evals[round][sibling_pos],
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
            aux_row,
            next_aux_row,
            aux_auth_path,
            next_aux_auth_path,
            quotient_chunks,
            quotient_auth_path,
            fri_openings,
        });
    }

    let transcript_digest = transcript.finalize_digest();

    Ok(ZkAirProof {
        arithmetic_domain,
        soundness_params: proof_params,
        public_inputs: public_inputs.to_vec(),
        initial_ram: initial_ram.to_vec(),
        public_outputs: vec![public_output],
        final_ram: final_ram.to_vec(),
        program_blake3: prog.program_blake3,
        trace_len: n,
        active_len,
        trace_root,
        aux_root,
        quotient_root,
        fri_layers,
        fri_final_constant,
        transcript_digest,
        query_proofs,
    })
}

/// Standalone fail-closed 128-bit `Fp2` ZK-STARK verifier for [`ZkAirProof`].
pub fn zk_verify(prog: &AirProgram, proof: &ZkAirProof) -> Result<(), ZkAirError> {
    // Exhaustive destructuring (ZERO `..` wildcards!) so every proof field is enforced at compile time.
    let ZkAirProof {
        arithmetic_domain,
        soundness_params,
        public_inputs,
        initial_ram,
        public_outputs,
        final_ram,
        program_blake3,
        trace_len,
        active_len,
        trace_root,
        aux_root,
        quotient_root,
        fri_layers,
        fri_final_constant,
        transcript_digest,
        query_proofs,
    } = proof;

    // 1. Validate AirProgram & arithmetic/soundness/RAM metadata.
    validate_air_program(prog)?;
    validate_ram_entries(initial_ram, "initial")?;
    validate_ram_entries(final_ram, "final")?;
    if !prog.has_ram && (!initial_ram.is_empty() || !final_ram.is_empty()) {
        return Err(ZkAirError::PublicShapeMismatch(
            "non-RAM program cannot carry non-empty initial_ram/final_ram".to_string(),
        ));
    }

    if *arithmetic_domain != AirArithmeticDomain::TwoLimbMod2Pow64
        || *arithmetic_domain != soundness_params.arithmetic_domain
    {
        return Err(ZkAirError::InvalidSoundnessParams(
            "proof arithmetic_domain mismatch with soundness_params".to_string(),
        ));
    }

    let expected_prog_hash = prog.recompute_program_blake3();
    if *program_blake3 != expected_prog_hash || *program_blake3 != prog.program_blake3 {
        return Err(ZkAirError::ProgramHashMismatch {
            expected: expected_prog_hash,
            found: *program_blake3,
        });
    }

    if public_inputs.len() != prog.arity || public_outputs.len() != 1 {
        return Err(ZkAirError::PublicShapeMismatch(
            "proof public input/output length does not match AirProgram".to_string(),
        ));
    }

    let n = *trace_len;
    if n < 512 || !n.is_power_of_two() || n > DEFAULT_MAX_TRACE_STEPS * 4 {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "invalid trace_len {n}"
        )));
    }
    soundness_params.validate_for_proof(prog, n)?;
    let act = *active_len;
    if act < LOGUP_TABLE_SIZE || act + soundness_params.blinding_rows != n {
        return Err(ZkAirError::MalformedProofStructure(format!(
            "invalid active_len {act} for trace_len {n}, blinding_rows {}",
            soundness_params.blinding_rows
        )));
    }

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

    let lay = prog.layout();
    let total_cols = lay.main_width + lay.aux_width + 3;

    // 2. Replay 128-bit Fp2 Fiat-Shamir transcript identically to prover.
    let mut transcript = FiatShamirTranscript::new();
    transcript.absorb_bytes(b"program_blake3", &expected_prog_hash);
    transcript.absorb_bytes(b"arithmetic_domain", arithmetic_domain.tag());
    transcript.absorb_u64(b"trace_len", n as u64);
    transcript.absorb_u64(b"active_len", act as u64);
    transcript.absorb_u64(b"blinding_rows", soundness_params.blinding_rows as u64);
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
    transcript.absorb_u64_slice(b"public_inputs", public_inputs);
    transcript.absorb_ram_entries(b"initial_ram", initial_ram);
    transcript.absorb_u64_slice(b"public_outputs", public_outputs);
    transcript.absorb_ram_entries(b"final_ram", final_ram);
    transcript.absorb_bytes(b"trace_root", trace_root);

    let logup_gamma = transcript.squeeze_fp2(b"logup_gamma");
    let (ram_alpha, ram_gamma) = if lay.has_ram {
        (
            transcript.squeeze_fp2(b"ram_alpha"),
            transcript.squeeze_fp2(b"ram_gamma"),
        )
    } else {
        (Fp2::ONE, Fp2::ONE)
    };

    transcript.absorb_bytes(b"aux_root", aux_root);
    let alpha_seed = transcript.squeeze_fp2(b"air_alpha_seed");

    transcript.absorb_bytes(b"quotient_root", quotient_root);
    let mut beta_lo = Vec::with_capacity(total_cols);
    let mut beta_hi = Vec::with_capacity(total_cols);
    for _ in 0..total_cols {
        beta_lo.push(transcript.squeeze_fp2(b"batch_lo"));
        beta_hi.push(transcript.squeeze_fp2(b"batch_hi"));
    }

    let mut fri_betas = Vec::with_capacity(expected_rounds);
    let mut expected_dom = d;
    for (r, layer) in fri_layers.iter().enumerate() {
        if layer.round != r || layer.domain_size != expected_dom {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "FRI layer {r} metadata mismatch (expected dom={expected_dom}, got round={} dom={})",
                layer.round, layer.domain_size
            )));
        }
        transcript.absorb_bytes(b"fri_root", &layer.merkle_root);
        fri_betas.push(transcript.squeeze_fp2(b"fri_beta"));
        expected_dom /= 2;
    }

    transcript.absorb_fp2(b"fri_final_constant", *fri_final_constant);
    let expected_query_indices =
        sample_distinct_query_indices(&mut transcript, d, soundness_params.num_queries)?;
    let expected_digest = transcript.finalize_digest();
    if *transcript_digest != expected_digest {
        return Err(ZkAirError::TranscriptChallengeMismatch {
            expected: expected_digest,
            found: *transcript_digest,
        });
    }

    // 3. Domain constants & fixed public lookup tables for independent query verification.
    let omega_n = Goldilocks::primitive_root_of_unity(n)?;
    let omega_active_last = omega_n.pow((act - 1) as u64);
    let omega_blind_start = omega_n.pow(act as u64);
    let omega_d = Goldilocks::primitive_root_of_unity(d)?;
    let shift = Goldilocks(GOLDILOCKS_COSET_SHIFT);
    let inv_two = Goldilocks::TWO
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("2 not invertible".to_string()))?;
    let inv_n = Goldilocks(n as u64)
        .inv()
        .ok_or_else(|| ZkAirError::MalformedProofStructure("n not invertible".to_string()))?;

    let tbl_u8 = build_fixed_table_u8();
    let tbl_xor4 = build_fixed_table_xor4();
    let tbl_and4 = build_fixed_table_and4();

    let ram_init_final_prod = if lay.has_ram {
        compute_ram_init_final_prod(initial_ram, final_ram, act, ram_alpha, ram_gamma)
    } else {
        Fp2::ONE
    };

    let comp_ctx = CompositionContext {
        prog,
        lay,
        trace_len: n,
        omega_n,
        omega_active_last,
        omega_blind_start,
        blinding_rows: soundness_params.blinding_rows,
        public_inputs,
        public_output: public_outputs[0],
        ram_init_final_prod,
        logup_gamma,
        ram_alpha,
        ram_gamma,
        alpha_seed,
    };

    // 4. Verify every distinct query opening end-to-end.
    let mut seen_queries: BTreeSet<usize> = BTreeSet::new();
    for (q_idx, qp) in query_proofs.iter().enumerate() {
        let ZkAirQueryProof {
            lde_index,
            next_lde_index,
            trace_row,
            next_trace_row,
            trace_auth_path,
            next_trace_auth_path,
            aux_row,
            next_aux_row,
            aux_auth_path,
            next_aux_auth_path,
            quotient_chunks,
            quotient_auth_path,
            fri_openings,
        } = qp;

        let want_lde = expected_query_indices[q_idx];
        let want_next = (want_lde + blowup) % d;
        if *lde_index != want_lde || *next_lde_index != want_next {
            return Err(ZkAirError::TranscriptChallengeMismatch {
                expected: expected_digest,
                found: *transcript_digest,
            });
        }
        if !seen_queries.insert(*lde_index) {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "duplicate FRI query index {lde_index} at query {q_idx}"
            )));
        }
        if trace_row.len() != lay.main_width
            || next_trace_row.len() != lay.main_width
            || aux_row.len() != lay.aux_width
            || next_aux_row.len() != lay.aux_width
        {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "query {q_idx} trace/aux row width mismatch"
            )));
        }
        if fri_openings.len() != expected_rounds {
            return Err(ZkAirError::MalformedProofStructure(format!(
                "query {q_idx} FRI opening count mismatch"
            )));
        }

        // Authenticate trace, aux, and quotient Merkle openings.
        verify_merkle_path(
            "trace_cur",
            trace_root,
            d,
            *lde_index,
            &serialize_u64_row_bytes(trace_row),
            trace_auth_path,
        )?;
        verify_merkle_path(
            "trace_next",
            trace_root,
            d,
            *next_lde_index,
            &serialize_u64_row_bytes(next_trace_row),
            next_trace_auth_path,
        )?;
        verify_merkle_path(
            "aux_cur",
            aux_root,
            d,
            *lde_index,
            &serialize_fp2_row_bytes(aux_row),
            aux_auth_path,
        )?;
        verify_merkle_path(
            "aux_next",
            aux_root,
            d,
            *next_lde_index,
            &serialize_fp2_row_bytes(next_aux_row),
            next_aux_auth_path,
        )?;
        verify_merkle_path(
            "quotient",
            quotient_root,
            d,
            *lde_index,
            &serialize_fp2_row_bytes(quotient_chunks),
            quotient_auth_path,
        )?;

        let cur_gf: Vec<Goldilocks> = trace_row
            .iter()
            .map(|&v| Goldilocks::try_from_canonical(v))
            .collect::<Result<_, _>>()?;
        let nxt_gf: Vec<Goldilocks> = next_trace_row
            .iter()
            .map(|&v| Goldilocks::try_from_canonical(v))
            .collect::<Result<_, _>>()?;

        let x_idx = shift.mul(omega_d.pow(*lde_index as u64));
        let tables = eval_fixed_tables_at_point(
            x_idx, n, omega_n, inv_n, &tbl_u8, &tbl_xor4, &tbl_and4,
        )?;

        // Independently recompute Q(x_idx) and check Q(x_idx) == Q_0 + x^N Q_1 + x^{2N} Q_2!
        let expected_q = eval_composition_at_point(
            &comp_ctx, x_idx, &cur_gf, &nxt_gf, aux_row, next_aux_row, &tables,
        )?;
        let xn = x_idx.pow(n as u64);
        let x2n = xn.mul(xn);
        let claimed_q = quotient_chunks[0]
            .add(quotient_chunks[1].mul_base(xn))
            .add(quotient_chunks[2].mul_base(x2n));
        if claimed_q != expected_q {
            return Err(ZkAirError::CompositionMismatch {
                query_index: q_idx,
                lde_index: *lde_index,
                expected: expected_q,
                found: claimed_q,
            });
        }

        // Independently compute P_batch(x_idx) binding ALL trace, aux, and quotient columns!
        let expected_p_batch = eval_batched_poly_at_point(
            n,
            x_idx,
            &cur_gf,
            aux_row,
            quotient_chunks,
            &beta_lo,
            &beta_hi,
        )?;

        // Verify FRI layer 0 == P_batch(x_idx) and every radix-2 Fp2 folding step down to constant.
        let mut cur_pos = *lde_index;
        let mut cur_shift = shift;
        let mut cur_omega = omega_d;
        let mut expected_val = expected_p_batch;

        for (r, opening) in fri_openings.iter().enumerate() {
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

            verify_merkle_path(
                &format!("fri_r{r}_pos"),
                &layer.merkle_root,
                dom_sz,
                opening.pos,
                &opening.val.to_le_bytes(),
                &opening.auth_path,
            )?;
            verify_merkle_path(
                &format!("fri_r{r}_sib"),
                &layer.merkle_root,
                dom_sz,
                opening.sibling_pos,
                &opening.sibling_val.to_le_bytes(),
                &opening.sibling_auth_path,
            )?;

            let actual_at_cur = if cur_pos < half {
                opening.val
            } else {
                opening.sibling_val
            };
            if actual_at_cur != expected_val {
                if r == 0 {
                    return Err(ZkAirError::CompositionMismatch {
                        query_index: q_idx,
                        lde_index: *lde_index,
                        expected: expected_val,
                        found: actual_at_cur,
                    });
                } else {
                    return Err(ZkAirError::FriFoldingMismatch {
                        query_index: q_idx,
                        round: r,
                        expected: expected_val,
                        found: actual_at_cur,
                    });
                }
            }

            let x_even = cur_shift.mul(cur_omega.pow(want_pos as u64));
            let f_even = opening.val.add(opening.sibling_val).mul_base(inv_two);
            let inv_2x = Goldilocks::TWO.mul(x_even).inv().ok_or_else(|| {
                ZkAirError::MalformedProofStructure("zero coset point in FRI verify".to_string())
            })?;
            let f_odd = opening.val.sub(opening.sibling_val).mul_base(inv_2x);
            expected_val = f_even.add(fri_betas[r].mul(f_odd));

            cur_pos = want_pos;
            cur_shift = cur_shift.mul(cur_shift);
            cur_omega = cur_omega.mul(cur_omega);
        }

        if expected_val != *fri_final_constant {
            return Err(ZkAirError::FriFinalPolyMismatch {
                query_index: q_idx,
                expected: *fri_final_constant,
                found: expected_val,
            });
        }
    }

    Ok(())
}
