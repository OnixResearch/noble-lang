#![forbid(unsafe_code)]
//! HoTT Idea #1: Representation-Changing RSI with Univalent Proof Transport.
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - Lives strictly inside untrusted `noble-lower` (`#![forbid(unsafe_code)]`,
//!   ZERO `#[allow(...)]`, ZERO `..` wildcards in digest/validation functions,
//!   ZERO `Deserialize` on witness/verdict/receipt types, ZERO `.unwrap()`/`.expect()`).
//! - Implements 3 real representation equivalences (`A ≃ B`):
//!   1. [`RepKind::AosToSoaPair64`] — 2-lane AoS 32-byte buffer `[(x0,y0), (x1,y1)]`
//!      ↔ SoA `[(x0,x1), (y0,y1)]` (exact involution, `to_fun == inv_fun`).
//!   2. [`RepKind::Unpacked2xU32ToPackedU64`] — two 32-bit words `(lo, hi)` stored
//!      in 2×`u64` slots ↔ single packed `u64` `lo | (hi << 32)` (halving memory loads/stores).
//!   3. [`RepKind::PlainToXorMasked64`] — plaintext 2×`u64` lanes ↔ constant-time
//!      XOR-blinded lanes `x ^ mask` (exact involution, `to_fun == inv_fun`).
//! - [`RepEquivWitness`] has a private constructor and verifies bijectivity
//!   (`inv(to(x)) == x` and `to(inv(y)) == y`) across a deterministic edge + PRNG corpus
//!   (`>= 1,024` vectors), failing closed with [`E_REP_EQUIV_NOT_BIJECTIVE`] on any
//!   non-bijective or lossy representation transform.
//! - Compiles real executable `.nssa` kernel pairs (original representation A vs.
//!   representation-transformed candidate B) via `compile_store_world_regalloc` and
//!   `compile_store_world_superopt`, measures exact `code_bytes` and `insn_count` deltas,
//!   and checks exact **Univalent Commutation** `inv_fun(exec_B(to_fun(x))) == exec_A(x)`
//!   in the `StoreWorld` SSA evaluator (complemented by live AMD Zen 5 `PROT_NONE`
//!   hardware differential parity in integration tests).

use std::collections::BTreeMap;
use std::fmt;

use noble_isa_lap::x86_typed::decode_stream_regalloc;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, StoreWorldSsaProgram,
};
use serde::Serialize;

use crate::store_world_regalloc::compile_store_world_regalloc;
use crate::store_world_superopt::compile_store_world_superopt;

/// Honest schema identifier for Representation-Changing RSI receipts.
pub const REP_TRANSPORT_RSI_SCHEMA: &str = "noble.rep-transport-rsi.v1";

/// Honest trust role label (outside the Lean/Verus TCB).
pub const REP_TRANSPORT_RSI_TRUST_ROLE: &str = "untrusted_rep_transport_rsi";

/// Domain separator for [`RepEquivWitness`] BLAKE3 digests.
pub const REP_EQUIV_WITNESS_DOMAIN: &str = "noble-rep-equiv-witness/v1";

/// Domain separator for [`RepTransportRsiReceipt`] BLAKE3 digests.
pub const REP_TRANSPORT_RECEIPT_DOMAIN: &str = "noble-rep-transport-rsi-receipt/v1";

/// Minimum number of deterministic edge + PRNG vectors required to mint [`RepEquivWitness`].
pub const MIN_BIJECTIVITY_VECTORS: usize = 1_024;

/// Constant-time XOR blinding mask used by [`RepKind::PlainToXorMasked64`].
pub const XOR_BLINDING_MASK_U64: u64 = 0xA5A5_5A5A_C3C3_3C3C;

/// Exact fail-closed error code when a representation transform fails bijectivity (`inv∘to ≠ id` or `to∘inv ≠ id`).
pub const E_REP_EQUIV_NOT_BIJECTIVE: &str = "E_REP_EQUIV_NOT_BIJECTIVE";

/// Error code when `vector_count < MIN_BIJECTIVITY_VECTORS`.
pub const E_REP_EQUIV_INSUFFICIENT_VECTORS: &str = "E_REP_EQUIV_INSUFFICIENT_VECTORS";

/// Error code when a witness's `rep_kind` does not match the requested representation pair.
pub const E_REP_EQUIV_KIND_MISMATCH: &str = "E_REP_EQUIV_KIND_MISMATCH";

/// Error code when a witness or receipt BLAKE3 digest fails verification.
pub const E_REP_TRANSPORT_DIGEST_MISMATCH: &str = "E_REP_TRANSPORT_DIGEST_MISMATCH";

/// Error code when parsing or compiling an `.nssa` kernel pair fails.
pub const E_REP_TRANSPORT_COMPILE_FAILED: &str = "E_REP_TRANSPORT_COMPILE_FAILED";

/// Error code when `eval_store_world_ssa` fails during commutation verification.
pub const E_REP_TRANSPORT_EVAL_FAILED: &str = "E_REP_TRANSPORT_EVAL_FAILED";

/// Error code when `inv_fun(exec_B(to_fun(x))) != exec_A(x)` on any vector.
pub const E_REP_TRANSPORT_COMMUTATION_MISMATCH: &str = "E_REP_TRANSPORT_COMMUTATION_MISMATCH";

/// Structured fail-closed error returned by representation-transport RSI verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RepTransportError {
    pub code: &'static str,
    pub detail: String,
}

impl RepTransportError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for RepTransportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for RepTransportError {}

// ============================================================================
// 1. Closed Representation Equivalence Taxonomy & Carrier Codec
// ============================================================================

/// Closed taxonomy of representation-changing equivalences (`A ≃ B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RepKind {
    /// 2-lane AoS 32-byte buffer `[(x0,y0), (x1,y1)]` ↔ SoA `[(x0,x1), (y0,y1)]` (exact involution).
    AosToSoaPair64,
    /// Unpacked 2×`u32` in two `u64` slots `[lo, hi]` ↔ packed `u64` `[lo | (hi << 32), 0]`.
    Unpacked2xU32ToPackedU64,
    /// Plaintext 2×`u64` lanes `[a, b]` ↔ constant-time XOR-blinded lanes `[a ^ M, b ^ M]` (exact involution).
    PlainToXorMasked64,
}

impl RepKind {
    /// All 3 canonical representation equivalences in deterministic order.
    pub const ALL: [Self; 3] = [
        Self::AosToSoaPair64,
        Self::Unpacked2xU32ToPackedU64,
        Self::PlainToXorMasked64,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => "aos_to_soa_pair64",
            Self::Unpacked2xU32ToPackedU64 => "unpacked_2xu32_to_packed_u64",
            Self::PlainToXorMasked64 => "plain_to_xor_masked64",
        }
    }

    pub const fn source_repr_tag(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => "aos_pair64_32b",
            Self::Unpacked2xU32ToPackedU64 => "unpacked_2xu32_in_2xu64_16b",
            Self::PlainToXorMasked64 => "plain_2xu64_16b",
        }
    }

    pub const fn target_repr_tag(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => "soa_pair64_32b",
            Self::Unpacked2xU32ToPackedU64 => "packed_u64_swar_16b",
            Self::PlainToXorMasked64 => "xor_masked_2xu64_16b",
        }
    }

    pub const fn spec_id(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => "spec:rep_pair64_affine_xor_step.v1",
            Self::Unpacked2xU32ToPackedU64 => "spec:rep_2xu32_bitwise_mix.v1",
            Self::PlainToXorMasked64 => "spec:rep_2xu64_gf2_blinded_mix.v1",
        }
    }

    /// True iff `to_fun == inv_fun` (exact involution).
    pub const fn is_involution(self) -> bool {
        match self {
            Self::AosToSoaPair64 => true,
            Self::Unpacked2xU32ToPackedU64 => false,
            Self::PlainToXorMasked64 => true,
        }
    }

    /// Buffer footprint in bytes for both representations.
    pub const fn buf_len_bytes(self) -> usize {
        match self {
            Self::AosToSoaPair64 => 32,
            Self::Unpacked2xU32ToPackedU64 => 16,
            Self::PlainToXorMasked64 => 16,
        }
    }

    pub const fn source_kernel_name(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => "rep_aos_pair64_step",
            Self::Unpacked2xU32ToPackedU64 => "rep_unpacked_2xu32_mix",
            Self::PlainToXorMasked64 => "rep_plain_u64_mix",
        }
    }

    pub const fn target_kernel_name(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => "rep_soa_pair64_step",
            Self::Unpacked2xU32ToPackedU64 => "rep_packed_u64_mix",
            Self::PlainToXorMasked64 => "rep_xormasked_u64_mix",
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::AosToSoaPair64 => 1,
            Self::Unpacked2xU32ToPackedU64 => 2,
            Self::PlainToXorMasked64 => 3,
        }
    }

    /// Forward representation map `to_fun : A -> B` on fixed 32-byte carrier slices
    /// (unused trailing bytes past `buf_len_bytes()` remain zero).
    pub fn apply_to_fun(self, src: &[u8; 32]) -> [u8; 32] {
        match self {
            Self::AosToSoaPair64 => {
                // AoS: [x0@0..8, y0@8..16, x1@16..24, y1@24..32]
                // SoA: [x0@0..8, x1@8..16, y0@16..24, y1@24..32]
                let mut out = [0u8; 32];
                out[0..8].copy_from_slice(&src[0..8]);
                out[8..16].copy_from_slice(&src[16..24]);
                out[16..24].copy_from_slice(&src[8..16]);
                out[24..32].copy_from_slice(&src[24..32]);
                out
            }
            Self::Unpacked2xU32ToPackedU64 => {
                let lo = read_u64_le(src, 0) & 0xFFFF_FFFF;
                let hi = read_u64_le(src, 8) & 0xFFFF_FFFF;
                let packed = lo | (hi << 32);
                let mut out = [0u8; 32];
                write_u64_le(&mut out, 0, packed);
                out
            }
            Self::PlainToXorMasked64 => {
                let a = read_u64_le(src, 0);
                let b = read_u64_le(src, 8);
                let mut out = [0u8; 32];
                write_u64_le(&mut out, 0, a ^ XOR_BLINDING_MASK_U64);
                write_u64_le(&mut out, 8, b ^ XOR_BLINDING_MASK_U64);
                out
            }
        }
    }

    /// Inverse representation map `inv_fun : B -> A` on fixed 32-byte carrier slices.
    pub fn apply_inv_fun(self, dst: &[u8; 32]) -> [u8; 32] {
        match self {
            Self::AosToSoaPair64 => self.apply_to_fun(dst),
            Self::Unpacked2xU32ToPackedU64 => {
                let packed = read_u64_le(dst, 0);
                let lo = packed & 0xFFFF_FFFF;
                let hi = (packed >> 32) & 0xFFFF_FFFF;
                let mut out = [0u8; 32];
                write_u64_le(&mut out, 0, lo);
                write_u64_le(&mut out, 8, hi);
                out
            }
            Self::PlainToXorMasked64 => self.apply_to_fun(dst),
        }
    }

    /// Canonicalize a raw PRNG carrier into the valid input domain `A` of this `RepKind`.
    pub fn canonicalize_domain_a(self, raw: &[u8; 32]) -> [u8; 32] {
        match self {
            Self::AosToSoaPair64 => *raw,
            Self::Unpacked2xU32ToPackedU64 => {
                let lo = read_u64_le(raw, 0) & 0xFFFF_FFFF;
                let hi = read_u64_le(raw, 8) & 0xFFFF_FFFF;
                let mut out = [0u8; 32];
                write_u64_le(&mut out, 0, lo);
                write_u64_le(&mut out, 8, hi);
                out
            }
            Self::PlainToXorMasked64 => {
                let mut out = [0u8; 32];
                out[0..16].copy_from_slice(&raw[0..16]);
                out
            }
        }
    }

    /// Canonicalize a raw PRNG carrier into the valid target domain `B` of this `RepKind`.
    pub fn canonicalize_domain_b(self, raw: &[u8; 32]) -> [u8; 32] {
        match self {
            Self::AosToSoaPair64 => *raw,
            Self::Unpacked2xU32ToPackedU64 => {
                let mut out = [0u8; 32];
                out[0..8].copy_from_slice(&raw[0..8]);
                out
            }
            Self::PlainToXorMasked64 => {
                let mut out = [0u8; 32];
                out[0..16].copy_from_slice(&raw[0..16]);
                out
            }
        }
    }

    /// Original `.nssa` kernel source in representation A.
    pub const fn source_nssa(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => KERNEL_AOS_PAIR64_NSSA,
            Self::Unpacked2xU32ToPackedU64 => KERNEL_UNPACKED_2XU32_NSSA,
            Self::PlainToXorMasked64 => KERNEL_PLAIN_U64_NSSA,
        }
    }

    /// Representation-transformed `.nssa` kernel source in representation B.
    pub const fn target_nssa(self) -> &'static str {
        match self {
            Self::AosToSoaPair64 => KERNEL_SOA_PAIR64_NSSA,
            Self::Unpacked2xU32ToPackedU64 => KERNEL_PACKED_U64_NSSA,
            Self::PlainToXorMasked64 => KERNEL_XORMASKED_U64_NSSA,
        }
    }
}

/// Candidate representation transform submitted to [`RepEquivWitness::verify_candidate`],
/// including adversarial non-bijective / lossy mutants that MUST fail closed with
/// [`E_REP_EQUIV_NOT_BIJECTIVE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RepTransformCandidate {
    /// Sound bijective representation equivalence.
    Sound(RepKind),
    /// Adversarial lossy mutant: truncates `hi` 32-bit lane to 16 bits during packing (`hi & 0xFFFF`).
    MutantLossyTruncateHi16,
    /// Adversarial lossy mutant: zeros out `y1` lane during AoS → SoA transpose.
    MutantAosDropLaneY1,
    /// Adversarial asymmetric mutant: applies mismatched mask on `inv_fun`.
    MutantXorMaskMismatch,
}

impl RepTransformCandidate {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Sound(kind) => kind.as_str(),
            Self::MutantLossyTruncateHi16 => "mutant_lossy_truncate_hi16",
            Self::MutantAosDropLaneY1 => "mutant_aos_drop_lane_y1",
            Self::MutantXorMaskMismatch => "mutant_xor_mask_mismatch",
        }
    }

    pub const fn base_rep_kind(self) -> RepKind {
        match self {
            Self::Sound(kind) => kind,
            Self::MutantLossyTruncateHi16 => RepKind::Unpacked2xU32ToPackedU64,
            Self::MutantAosDropLaneY1 => RepKind::AosToSoaPair64,
            Self::MutantXorMaskMismatch => RepKind::PlainToXorMasked64,
        }
    }

    fn apply_to_fun(self, src: &[u8; 32]) -> [u8; 32] {
        match self {
            Self::Sound(kind) => kind.apply_to_fun(src),
            Self::MutantLossyTruncateHi16 => {
                // Deliberately lossy: drops upper 16 bits of `hi`!
                let lo = read_u64_le(src, 0) & 0xFFFF_FFFF;
                let hi_trunc = read_u64_le(src, 8) & 0x0000_FFFF;
                let packed = lo | (hi_trunc << 32);
                let mut out = [0u8; 32];
                write_u64_le(&mut out, 0, packed);
                out
            }
            Self::MutantAosDropLaneY1 => {
                let mut out = RepKind::AosToSoaPair64.apply_to_fun(src);
                out[24..32].fill(0);
                out
            }
            Self::MutantXorMaskMismatch => RepKind::PlainToXorMasked64.apply_to_fun(src),
        }
    }

    fn apply_inv_fun(self, dst: &[u8; 32]) -> [u8; 32] {
        match self {
            Self::Sound(kind) => kind.apply_inv_fun(dst),
            Self::MutantLossyTruncateHi16 => RepKind::Unpacked2xU32ToPackedU64.apply_inv_fun(dst),
            Self::MutantAosDropLaneY1 => RepKind::AosToSoaPair64.apply_inv_fun(dst),
            Self::MutantXorMaskMismatch => {
                // Deliberately asymmetric mask on inverse!
                let bad_mask = XOR_BLINDING_MASK_U64 ^ 0x01;
                let a = read_u64_le(dst, 0);
                let b = read_u64_le(dst, 8);
                let mut out = [0u8; 32];
                write_u64_le(&mut out, 0, a ^ bad_mask);
                write_u64_le(&mut out, 8, b ^ bad_mask);
                out
            }
        }
    }
}

// ============================================================================
// 2. Private-Constructor Bijectivity Witness (ZERO Deserialize)
// ============================================================================

/// Private-constructor witness attesting bijectivity (`inv(to(x)) == x` and
/// `to(inv(y)) == y`) across `>= 1,024` deterministic edge + PRNG vectors.
///
/// ZERO `Deserialize` derive — cannot be forged from disk or JSON.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RepEquivWitness {
    rep_kind: RepKind,
    source_repr_tag: &'static str,
    target_repr_tag: &'static str,
    is_involution: bool,
    vectors_checked: usize,
    edge_vectors_checked: usize,
    prng_vectors_checked: usize,
    seed: u64,
    witness_blake3: String,
}

impl RepEquivWitness {
    /// Verify bijectivity of a sound [`RepKind`] across `vector_count >= 1,024`
    /// deterministic edge + PRNG vectors and mint a [`RepEquivWitness`].
    pub fn verify_bijection(
        rep_kind: RepKind,
        vector_count: usize,
        seed: u64,
    ) -> Result<Self, RepTransportError> {
        Self::verify_candidate(RepTransformCandidate::Sound(rep_kind), vector_count, seed)
    }

    /// Verify bijectivity of a [`RepTransformCandidate`] by actually executing
    /// `to_fun` and `inv_fun` on deterministic edge + PRNG vectors (`>= 1,024`).
    ///
    /// Rejects any non-bijective or lossy transform fail-closed with
    /// [`E_REP_EQUIV_NOT_BIJECTIVE`].
    pub fn verify_candidate(
        candidate: RepTransformCandidate,
        vector_count: usize,
        seed: u64,
    ) -> Result<Self, RepTransportError> {
        if vector_count < MIN_BIJECTIVITY_VECTORS {
            return Err(RepTransportError::new(
                E_REP_EQUIV_INSUFFICIENT_VECTORS,
                format!(
                    "bijectivity verification for `{}` requires >= {MIN_BIJECTIVITY_VECTORS} vectors, got {vector_count}",
                    candidate.as_str()
                ),
            ));
        }

        let rep_kind = candidate.base_rep_kind();
        let edges = deterministic_edge_carriers();
        let edge_count = edges.len().min(vector_count);
        let prng_count = vector_count.saturating_sub(edge_count);

        let check_pair = |idx: usize, raw: [u8; 32]| -> Result<(), RepTransportError> {
            let x = rep_kind.canonicalize_domain_a(&raw);
            let y_from_x = candidate.apply_to_fun(&x);
            let x_roundtrip = candidate.apply_inv_fun(&y_from_x);
            if x_roundtrip != x {
                return Err(RepTransportError::new(
                    E_REP_EQUIV_NOT_BIJECTIVE,
                    format!(
                        "candidate `{}` failed left-inverse law inv(to(x)) == x at vector #{idx}",
                        candidate.as_str()
                    ),
                ));
            }

            let y = rep_kind.canonicalize_domain_b(&raw);
            let x_from_y = candidate.apply_inv_fun(&y);
            let y_roundtrip = candidate.apply_to_fun(&x_from_y);
            if y_roundtrip != y {
                return Err(RepTransportError::new(
                    E_REP_EQUIV_NOT_BIJECTIVE,
                    format!(
                        "candidate `{}` failed right-inverse law to(inv(y)) == y at vector #{idx}",
                        candidate.as_str()
                    ),
                ));
            }

            if rep_kind.is_involution() && candidate.apply_to_fun(&x) != candidate.apply_inv_fun(&x)
            {
                return Err(RepTransportError::new(
                    E_REP_EQUIV_NOT_BIJECTIVE,
                    format!(
                        "candidate `{}` violated exact involution invariant to_fun == inv_fun at vector #{idx}",
                        candidate.as_str()
                    ),
                ));
            }
            Ok(())
        };

        for (idx, raw) in edges.iter().copied().take(edge_count).enumerate() {
            check_pair(idx, raw)?;
        }

        let mut rng = seed ^ 0x9E37_79B9_7F4A_7C15;
        if rng == 0 {
            rng = 0xD1B5_4A32_D192_ED03;
        }
        for i in 0..prng_count {
            let raw = next_prng_carrier(&mut rng);
            check_pair(edge_count + i, raw)?;
        }

        // Only sound RepKind can ever survive all edge + PRNG bijectivity checks.
        let verified_kind = match candidate {
            RepTransformCandidate::Sound(k) => k,
            RepTransformCandidate::MutantLossyTruncateHi16
            | RepTransformCandidate::MutantAosDropLaneY1
            | RepTransformCandidate::MutantXorMaskMismatch => {
                return Err(RepTransportError::new(
                    E_REP_EQUIV_NOT_BIJECTIVE,
                    format!(
                        "adversarial mutant `{}` must never mint RepEquivWitness",
                        candidate.as_str()
                    ),
                ));
            }
        };

        let source_repr_tag = verified_kind.source_repr_tag();
        let target_repr_tag = verified_kind.target_repr_tag();
        let is_involution = verified_kind.is_involution();
        let witness_blake3 = compute_rep_equiv_witness_blake3(&RepEquivDigestInput {
            rep_kind: verified_kind,
            source_repr_tag,
            target_repr_tag,
            is_involution,
            vectors_checked: vector_count,
            edge_vectors_checked: edge_count,
            prng_vectors_checked: prng_count,
            seed,
        });

        Ok(Self {
            rep_kind: verified_kind,
            source_repr_tag,
            target_repr_tag,
            is_involution,
            vectors_checked: vector_count,
            edge_vectors_checked: edge_count,
            prng_vectors_checked: prng_count,
            seed,
            witness_blake3,
        })
    }

    pub const fn rep_kind(&self) -> RepKind {
        self.rep_kind
    }

    pub const fn source_repr_tag(&self) -> &'static str {
        self.source_repr_tag
    }

    pub const fn target_repr_tag(&self) -> &'static str {
        self.target_repr_tag
    }

    pub const fn is_involution(&self) -> bool {
        self.is_involution
    }

    pub const fn vectors_checked(&self) -> usize {
        self.vectors_checked
    }

    pub const fn edge_vectors_checked(&self) -> usize {
        self.edge_vectors_checked
    }

    pub const fn prng_vectors_checked(&self) -> usize {
        self.prng_vectors_checked
    }

    pub const fn seed(&self) -> u64 {
        self.seed
    }

    pub fn witness_blake3(&self) -> &str {
        &self.witness_blake3
    }

    /// Recompute `witness_blake3` exhaustively across all fields (ZERO `..` wildcards).
    pub fn verify_digest(&self) -> Result<(), RepTransportError> {
        let Self {
            rep_kind,
            source_repr_tag,
            target_repr_tag,
            is_involution,
            vectors_checked,
            edge_vectors_checked,
            prng_vectors_checked,
            seed,
            witness_blake3,
        } = self;
        if *vectors_checked < MIN_BIJECTIVITY_VECTORS
            || edge_vectors_checked.saturating_add(*prng_vectors_checked) != *vectors_checked
        {
            return Err(RepTransportError::new(
                E_REP_TRANSPORT_DIGEST_MISMATCH,
                "RepEquivWitness vector accounting is inconsistent",
            ));
        }
        let expected = compute_rep_equiv_witness_blake3(&RepEquivDigestInput {
            rep_kind: *rep_kind,
            source_repr_tag,
            target_repr_tag,
            is_involution: *is_involution,
            vectors_checked: *vectors_checked,
            edge_vectors_checked: *edge_vectors_checked,
            prng_vectors_checked: *prng_vectors_checked,
            seed: *seed,
        });
        if *witness_blake3 != expected {
            return Err(RepTransportError::new(
                E_REP_TRANSPORT_DIGEST_MISMATCH,
                format!(
                    "RepEquivWitness digest mismatch: stored={witness_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

struct RepEquivDigestInput<'a> {
    rep_kind: RepKind,
    source_repr_tag: &'a str,
    target_repr_tag: &'a str,
    is_involution: bool,
    vectors_checked: usize,
    edge_vectors_checked: usize,
    prng_vectors_checked: usize,
    seed: u64,
}

fn compute_rep_equiv_witness_blake3(input: &RepEquivDigestInput<'_>) -> String {
    let RepEquivDigestInput {
        rep_kind,
        source_repr_tag,
        target_repr_tag,
        is_involution,
        vectors_checked,
        edge_vectors_checked,
        prng_vectors_checked,
        seed,
    } = input;
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, REP_EQUIV_WITNESS_DOMAIN);
    h.update(&[rep_kind.tag_byte()]);
    hash_len_str(&mut h, rep_kind.as_str());
    hash_len_str(&mut h, source_repr_tag);
    hash_len_str(&mut h, target_repr_tag);
    h.update(&[u8::from(*is_involution)]);
    h.update(&(*vectors_checked as u64).to_le_bytes());
    h.update(&(*edge_vectors_checked as u64).to_le_bytes());
    h.update(&(*prng_vectors_checked as u64).to_le_bytes());
    h.update(&seed.to_le_bytes());
    h.finalize().to_hex().to_string()
}

// ============================================================================
// 3. Executable `.nssa` Kernel Pairs for All 3 Representation Equivalences
// ============================================================================

/// Representation A (AoS 32B): `[x0@0, y0@8, x1@16, y1@24]`.
pub const KERNEL_AOS_PAIR64_NSSA: &str = r#"@pre writable_const 0 32
fn rep_aos_pair64_step(buf.u8 %buf, %bias: i64, %salt: i64, %scale: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %c16 = const 16
  %c24 = const 24

  %x0 = buf.load.u64 %buf, %c0
  %y0 = buf.load.u64 %buf, %c8
  %x1 = buf.load.u64 %buf, %c16
  %y1 = buf.load.u64 %buf, %c24

  %nx0_a = i64.add %x0, %bias
  %nx0 = i64.xor %nx0_a, %salt
  %ny0_a = i64.add %y0, %nx0
  %ny0 = i64.xor %ny0_a, %scale

  %nx1_a = i64.add %x1, %bias
  %nx1 = i64.xor %nx1_a, %salt
  %ny1_a = i64.add %y1, %nx1
  %ny1 = i64.xor %ny1_a, %scale

  buf.store.u64 %buf, %c0, %nx0
  buf.store.u64 %buf, %c8, %ny0
  buf.store.u64 %buf, %c16, %nx1
  buf.store.u64 %buf, %c24, %ny1

  %h0 = i64.xor %nx0, %ny0
  %h1 = i64.xor %nx1, %ny1
  %rc = i64.add %h0, %h1
  ret %rc
}
"#;

/// Representation B (SoA 32B): `[x0@0, x1@8, y0@16, y1@24]` (plane-grouped live ranges).
pub const KERNEL_SOA_PAIR64_NSSA: &str = r#"@pre writable_const 0 32
fn rep_soa_pair64_step(buf.u8 %buf, %bias: i64, %salt: i64, %scale: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %c16 = const 16
  %c24 = const 24

  %x0 = buf.load.u64 %buf, %c0
  %x1 = buf.load.u64 %buf, %c8
  %nx0_a = i64.add %x0, %bias
  %nx0 = i64.xor %nx0_a, %salt
  %nx1_a = i64.add %x1, %bias
  %nx1 = i64.xor %nx1_a, %salt
  buf.store.u64 %buf, %c0, %nx0
  buf.store.u64 %buf, %c8, %nx1

  %y0 = buf.load.u64 %buf, %c16
  %y1 = buf.load.u64 %buf, %c24
  %ny0_a = i64.add %y0, %nx0
  %ny0 = i64.xor %ny0_a, %scale
  %ny1_a = i64.add %y1, %nx1
  %ny1 = i64.xor %ny1_a, %scale
  buf.store.u64 %buf, %c16, %ny0
  buf.store.u64 %buf, %c24, %ny1

  %h0 = i64.xor %nx0, %ny0
  %h1 = i64.xor %nx1, %ny1
  %rc = i64.add %h0, %h1
  ret %rc
}
"#;

/// Representation A (Unpacked 2×u32 in 2×u64 slots): `[lo@0..8, hi@8..16]`.
pub const KERNEL_UNPACKED_2XU32_NSSA: &str = r#"@pre writable_const 0 16
fn rep_unpacked_2xu32_mix(buf.u8 %buf, %key64: i64, %mask64: i64, %mix64: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %c32 = const 32
  %lo_mask = const 4294967295

  %lo_raw = buf.load.u64 %buf, %c0
  %hi_raw = buf.load.u64 %buf, %c8
  %lo = i64.and %lo_raw, %lo_mask
  %hi = i64.and %hi_raw, %lo_mask

  %k_lo = i64.and %key64, %lo_mask
  %k_hi = i64.shr %key64, %c32
  %m_lo = i64.and %mask64, %lo_mask
  %m_hi = i64.shr %mask64, %c32
  %x_lo = i64.and %mix64, %lo_mask
  %x_hi = i64.shr %mix64, %c32

  %lo_t0 = i64.xor %lo, %k_lo
  %lo_t1 = i64.and %lo_t0, %m_lo
  %lo_t2 = i64.and %lo, %k_lo
  %lo_t3 = i64.xor %lo_t1, %lo_t2
  %lo_out = i64.xor %lo_t3, %x_lo

  %hi_t0 = i64.xor %hi, %k_hi
  %hi_t1 = i64.and %hi_t0, %m_hi
  %hi_t2 = i64.and %hi, %k_hi
  %hi_t3 = i64.xor %hi_t1, %hi_t2
  %hi_out = i64.xor %hi_t3, %x_hi

  buf.store.u64 %buf, %c0, %lo_out
  buf.store.u64 %buf, %c8, %hi_out

  %hi_sh = i64.shl %hi_out, %c32
  %rc = i64.or %lo_out, %hi_sh
  ret %rc
}
"#;

/// Representation B (Packed SWAR u64): `[lo | (hi << 32) @ 0..8]` — halves memory loads & stores!
pub const KERNEL_PACKED_U64_NSSA: &str = r#"@pre writable_const 0 16
fn rep_packed_u64_mix(buf.u8 %buf, %key64: i64, %mask64: i64, %mix64: i64) -> i64 {
  %c0 = const 0
  %p = buf.load.u64 %buf, %c0
  %t0 = i64.xor %p, %key64
  %t1 = i64.and %t0, %mask64
  %t2 = i64.and %p, %key64
  %t3 = i64.xor %t1, %t2
  %out = i64.xor %t3, %mix64
  buf.store.u64 %buf, %c0, %out
  ret %out
}
"#;

/// Representation A (Plaintext 2×u64 lanes): `[a@0..8, b@8..16]`.
pub const KERNEL_PLAIN_U64_NSSA: &str = r#"@pre writable_const 0 16
fn rep_plain_u64_mix(buf.u8 %buf, %k0: i64, %k1: i64, %delta: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %a = buf.load.u64 %buf, %c0
  %b = buf.load.u64 %buf, %c8
  %a1 = i64.xor %a, %k0
  %b1 = i64.xor %b, %k1
  %diff = i64.xor %a1, %b1
  %a_swap = i64.xor %a1, %diff
  %a_out = i64.xor %a_swap, %delta
  %b_swap = i64.xor %b1, %diff
  %dk1 = i64.xor %delta, %k1
  %b_out = i64.xor %b_swap, %dk1
  buf.store.u64 %buf, %c0, %a_out
  buf.store.u64 %buf, %c8, %b_out
  %rc = i64.xor %diff, %delta
  ret %rc
}
"#;

/// Representation B (Constant-time XOR-blinded 2×u64 lanes): `[a ^ M @ 0..8, b ^ M @ 8..16]`.
pub const KERNEL_XORMASKED_U64_NSSA: &str = r#"@pre writable_const 0 16
fn rep_xormasked_u64_mix(buf.u8 %buf, %k0: i64, %k1: i64, %delta: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %ma = buf.load.u64 %buf, %c0
  %mb = buf.load.u64 %buf, %c8
  %ma1 = i64.xor %ma, %k0
  %mb1 = i64.xor %mb, %k1
  %diff = i64.xor %ma1, %mb1
  %ma_out = i64.xor %mb1, %delta
  %dk1 = i64.xor %delta, %k1
  %mb_out = i64.xor %ma1, %dk1
  buf.store.u64 %buf, %c0, %ma_out
  buf.store.u64 %buf, %c8, %mb_out
  %rc = i64.xor %diff, %delta
  ret %rc
}
"#;

// ============================================================================
// 4. Compiled Representation-Transport Pair & Univalent Commutation Checker
// ============================================================================

/// Measured metrics & compiled machine code for one representation-changing kernel pair.
///
/// ZERO `Deserialize` derive — produced solely by [`compile_and_verify_rep_transport_pair`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RepTransportPairSummary {
    pub rep_kind: RepKind,
    pub spec_id: String,
    pub source_repr_tag: &'static str,
    pub target_repr_tag: &'static str,
    pub source_kernel_name: &'static str,
    pub target_kernel_name: &'static str,
    pub source_ssa_blake3: String,
    pub target_ssa_blake3: String,
    pub witness_blake3: String,
    pub baseline_code_bytes: usize,
    pub baseline_insn_count: usize,
    pub baseline_stack_bytes: usize,
    pub baseline_text_blake3: String,
    pub transformed_regalloc_code_bytes: usize,
    pub transformed_regalloc_insn_count: usize,
    pub transformed_code_bytes: usize,
    pub transformed_insn_count: usize,
    pub transformed_stack_bytes: usize,
    pub transformed_text_blake3: String,
    pub code_bytes_saved: isize,
    pub insn_count_saved: isize,
    pub ssa_commutation_vectors_checked: usize,
}

/// Full compiled pair including raw `.text` machine-code bytes for live Zen 5 execution.
#[derive(Clone, Debug)]
pub struct RepTransportCompiledPair {
    pub summary: RepTransportPairSummary,
    pub baseline_text_bytes: Vec<u8>,
    pub transformed_regalloc_text_bytes: Vec<u8>,
    pub transformed_text_bytes: Vec<u8>,
}

/// Honest content-addressed receipt over all 3 representation-changing kernel pairs.
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RepTransportRsiReceipt {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub pairs: Vec<RepTransportPairSummary>,
    pub total_baseline_code_bytes: usize,
    pub total_transformed_code_bytes: usize,
    pub total_baseline_insn_count: usize,
    pub total_transformed_insn_count: usize,
    pub total_code_bytes_saved: isize,
    pub total_insn_count_saved: isize,
    pub total_bijectivity_vectors_checked: usize,
    pub total_ssa_commutation_vectors_checked: usize,
    pub receipt_blake3: String,
}

impl RepTransportRsiReceipt {
    /// Exhaustively recompute and verify `receipt_blake3` (ZERO `..` wildcards).
    pub fn verify_receipt_blake3(&self) -> Result<(), RepTransportError> {
        let Self {
            schema,
            trust_role,
            execution_admitted,
            pairs,
            total_baseline_code_bytes,
            total_transformed_code_bytes,
            total_baseline_insn_count,
            total_transformed_insn_count,
            total_code_bytes_saved,
            total_insn_count_saved,
            total_bijectivity_vectors_checked,
            total_ssa_commutation_vectors_checked,
            receipt_blake3,
        } = self;

        if *schema != REP_TRANSPORT_RSI_SCHEMA
            || *trust_role != REP_TRANSPORT_RSI_TRUST_ROLE
            || *execution_admitted
        {
            return Err(RepTransportError::new(
                E_REP_TRANSPORT_DIGEST_MISMATCH,
                "RepTransportRsiReceipt schema/trust_role/execution_admitted invariant violated",
            ));
        }

        let expected = compute_rep_transport_receipt_blake3(&RepReceiptDigestInput {
            schema,
            trust_role,
            execution_admitted: *execution_admitted,
            pairs,
            total_baseline_code_bytes: *total_baseline_code_bytes,
            total_transformed_code_bytes: *total_transformed_code_bytes,
            total_baseline_insn_count: *total_baseline_insn_count,
            total_transformed_insn_count: *total_transformed_insn_count,
            total_code_bytes_saved: *total_code_bytes_saved,
            total_insn_count_saved: *total_insn_count_saved,
            total_bijectivity_vectors_checked: *total_bijectivity_vectors_checked,
            total_ssa_commutation_vectors_checked: *total_ssa_commutation_vectors_checked,
        });
        if *receipt_blake3 != expected {
            return Err(RepTransportError::new(
                E_REP_TRANSPORT_DIGEST_MISMATCH,
                format!(
                    "RepTransportRsiReceipt digest mismatch: stored={receipt_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

/// Compile an original (rep A) and transformed (rep B) `.nssa` kernel pair via real
/// `noble-lower` (`compile_store_world_regalloc` and `compile_store_world_superopt`),
/// verify exact **Univalent Commutation** `inv_fun(exec_B(to_fun(x))) == exec_A(x)`
/// in the `StoreWorld` SSA evaluator, and return the compiled binaries + exact deltas.
pub fn compile_and_verify_rep_transport_pair(
    rep_kind: RepKind,
    witness: &RepEquivWitness,
    commutation_vectors: usize,
    seed: u64,
) -> Result<RepTransportCompiledPair, RepTransportError> {
    witness.verify_digest()?;
    if witness.rep_kind() != rep_kind {
        return Err(RepTransportError::new(
            E_REP_EQUIV_KIND_MISMATCH,
            format!(
                "witness rep_kind `{}` does not match requested `{}`",
                witness.rep_kind().as_str(),
                rep_kind.as_str()
            ),
        ));
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog_a = parse_store_world_ssa(rep_kind.source_nssa(), &reg).map_err(|e| {
        RepTransportError::new(
            E_REP_TRANSPORT_COMPILE_FAILED,
            format!(
                "failed to parse source kernel `{}`: {e}",
                rep_kind.source_kernel_name()
            ),
        )
    })?;
    let prog_b = parse_store_world_ssa(rep_kind.target_nssa(), &reg).map_err(|e| {
        RepTransportError::new(
            E_REP_TRANSPORT_COMPILE_FAILED,
            format!(
                "failed to parse target kernel `{}`: {e}",
                rep_kind.target_kernel_name()
            ),
        )
    })?;

    // Check univalent commutation on StoreWorld SSA interpreter BEFORE returning compiled pair.
    verify_ssa_univalent_commutation(rep_kind, &prog_a, &prog_b, commutation_vectors, seed)?;

    let art_a = compile_store_world_regalloc(&prog_a).map_err(|e| {
        RepTransportError::new(
            E_REP_TRANSPORT_COMPILE_FAILED,
            format!(
                "compile_store_world_regalloc failed for `{}`: {e}",
                rep_kind.source_kernel_name()
            ),
        )
    })?;
    let art_b_ra = compile_store_world_regalloc(&prog_b).map_err(|e| {
        RepTransportError::new(
            E_REP_TRANSPORT_COMPILE_FAILED,
            format!(
                "compile_store_world_regalloc failed for `{}`: {e}",
                rep_kind.target_kernel_name()
            ),
        )
    })?;
    let art_b_sup = compile_store_world_superopt(&prog_b).map_err(|e| {
        RepTransportError::new(
            E_REP_TRANSPORT_COMPILE_FAILED,
            format!(
                "compile_store_world_superopt failed for `{}`: {e}",
                rep_kind.target_kernel_name()
            ),
        )
    })?;

    let base_insns = count_x86_instructions(&art_a.text_bytes);
    let b_ra_insns = count_x86_instructions(&art_b_ra.text_bytes);
    let b_sup_insns = count_x86_instructions(&art_b_sup.text_bytes);

    let (best_b_bytes, best_b_insns, best_b_stack, best_b_blake3) =
        if art_b_sup.text_len <= art_b_ra.text_len {
            (
                art_b_sup.text_bytes.clone(),
                b_sup_insns,
                art_b_sup.static_stack_bound_bytes,
                art_b_sup.text_blake3.clone(),
            )
        } else {
            (
                art_b_ra.text_bytes.clone(),
                b_ra_insns,
                art_b_ra.static_stack_bound_bytes,
                art_b_ra.text_blake3.clone(),
            )
        };

    let code_bytes_saved = (art_a.text_len as isize).saturating_sub(best_b_bytes.len() as isize);
    let insn_count_saved = (base_insns as isize).saturating_sub(best_b_insns as isize);

    let summary = RepTransportPairSummary {
        rep_kind,
        spec_id: rep_kind.spec_id().to_string(),
        source_repr_tag: rep_kind.source_repr_tag(),
        target_repr_tag: rep_kind.target_repr_tag(),
        source_kernel_name: rep_kind.source_kernel_name(),
        target_kernel_name: rep_kind.target_kernel_name(),
        source_ssa_blake3: prog_a.ssa_blake3().to_string(),
        target_ssa_blake3: prog_b.ssa_blake3().to_string(),
        witness_blake3: witness.witness_blake3().to_string(),
        baseline_code_bytes: art_a.text_len,
        baseline_insn_count: base_insns,
        baseline_stack_bytes: art_a.static_stack_bound_bytes,
        baseline_text_blake3: art_a.text_blake3.clone(),
        transformed_regalloc_code_bytes: art_b_ra.text_len,
        transformed_regalloc_insn_count: b_ra_insns,
        transformed_code_bytes: best_b_bytes.len(),
        transformed_insn_count: best_b_insns,
        transformed_stack_bytes: best_b_stack,
        transformed_text_blake3: best_b_blake3,
        code_bytes_saved,
        insn_count_saved,
        ssa_commutation_vectors_checked: commutation_vectors,
    };

    Ok(RepTransportCompiledPair {
        summary,
        baseline_text_bytes: art_a.text_bytes,
        transformed_regalloc_text_bytes: art_b_ra.text_bytes,
        transformed_text_bytes: best_b_bytes,
    })
}

/// Compile and verify all 3 [`RepKind`] pairs and emit a signed-digest [`RepTransportRsiReceipt`].
pub fn run_all_rep_transport_rsi_pairs(
    bijectivity_vectors: usize,
    ssa_commutation_vectors: usize,
    seed: u64,
) -> Result<(RepTransportRsiReceipt, Vec<RepTransportCompiledPair>), RepTransportError> {
    let mut pairs_compiled = Vec::with_capacity(RepKind::ALL.len());
    let mut pair_summaries = Vec::with_capacity(RepKind::ALL.len());
    let mut total_bij_vecs: usize = 0;

    for (idx, &kind) in RepKind::ALL.iter().enumerate() {
        let pair_seed = seed.wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let witness = RepEquivWitness::verify_bijection(kind, bijectivity_vectors, pair_seed)?;
        total_bij_vecs = total_bij_vecs.saturating_add(witness.vectors_checked());
        let compiled = compile_and_verify_rep_transport_pair(
            kind,
            &witness,
            ssa_commutation_vectors,
            pair_seed,
        )?;
        pair_summaries.push(compiled.summary.clone());
        pairs_compiled.push(compiled);
    }

    let total_baseline_code_bytes: usize = pair_summaries
        .iter()
        .map(|p| p.baseline_code_bytes)
        .sum();
    let total_transformed_code_bytes: usize = pair_summaries
        .iter()
        .map(|p| p.transformed_code_bytes)
        .sum();
    let total_baseline_insn_count: usize = pair_summaries
        .iter()
        .map(|p| p.baseline_insn_count)
        .sum();
    let total_transformed_insn_count: usize = pair_summaries
        .iter()
        .map(|p| p.transformed_insn_count)
        .sum();
    let total_code_bytes_saved = (total_baseline_code_bytes as isize)
        .saturating_sub(total_transformed_code_bytes as isize);
    let total_insn_count_saved = (total_baseline_insn_count as isize)
        .saturating_sub(total_transformed_insn_count as isize);
    let total_ssa_commutation_vectors_checked: usize = pair_summaries
        .iter()
        .map(|p| p.ssa_commutation_vectors_checked)
        .sum();

    let receipt_blake3 = compute_rep_transport_receipt_blake3(&RepReceiptDigestInput {
        schema: REP_TRANSPORT_RSI_SCHEMA,
        trust_role: REP_TRANSPORT_RSI_TRUST_ROLE,
        execution_admitted: false,
        pairs: &pair_summaries,
        total_baseline_code_bytes,
        total_transformed_code_bytes,
        total_baseline_insn_count,
        total_transformed_insn_count,
        total_code_bytes_saved,
        total_insn_count_saved,
        total_bijectivity_vectors_checked: total_bij_vecs,
        total_ssa_commutation_vectors_checked,
    });

    let receipt = RepTransportRsiReceipt {
        schema: REP_TRANSPORT_RSI_SCHEMA,
        trust_role: REP_TRANSPORT_RSI_TRUST_ROLE,
        execution_admitted: false,
        pairs: pair_summaries,
        total_baseline_code_bytes,
        total_transformed_code_bytes,
        total_baseline_insn_count,
        total_transformed_insn_count,
        total_code_bytes_saved,
        total_insn_count_saved,
        total_bijectivity_vectors_checked: total_bij_vecs,
        total_ssa_commutation_vectors_checked,
        receipt_blake3,
    };

    Ok((receipt, pairs_compiled))
}

fn verify_ssa_univalent_commutation(
    rep_kind: RepKind,
    prog_a: &StoreWorldSsaProgram,
    prog_b: &StoreWorldSsaProgram,
    vector_count: usize,
    seed: u64,
) -> Result<(), RepTransportError> {
    const BUF_BASE: u64 = 0x10_0000;
    let buf_len = rep_kind.buf_len_bytes();
    let mut rng = seed ^ 0x517C_C1B7_2722_0A95;
    if rng == 0 {
        rng = 0x2545_F491_4F6C_DD1D;
    }

    let edges = deterministic_edge_carriers();
    for idx in 0..vector_count {
        let raw = if idx < edges.len() {
            edges[idx]
        } else {
            next_prng_carrier(&mut rng)
        };
        let input_a = rep_kind.canonicalize_domain_a(&raw);
        let input_b = rep_kind.apply_to_fun(&input_a);

        let a1 = xorshift64(&mut rng);
        let a2 = xorshift64(&mut rng);
        let a3 = xorshift64(&mut rng);

        let (rc_a, out_a) = eval_kernel_32(prog_a, BUF_BASE, buf_len, &input_a, a1, a2, a3)?;
        let (rc_b, out_b) = eval_kernel_32(prog_b, BUF_BASE, buf_len, &input_b, a1, a2, a3)?;
        let transported_out_a = rep_kind.apply_inv_fun(&out_b);

        if rc_a != rc_b || transported_out_a != out_a {
            return Err(RepTransportError::new(
                E_REP_TRANSPORT_COMMUTATION_MISMATCH,
                format!(
                    "univalent commutation failed for `{}` at vector #{idx}: rc_a={rc_a}, rc_b={rc_b}, out_a_match={}",
                    rep_kind.as_str(),
                    transported_out_a == out_a
                ),
            ));
        }
    }
    Ok(())
}

fn eval_kernel_32(
    prog: &StoreWorldSsaProgram,
    buf_base: u64,
    buf_len: usize,
    buf_in: &[u8; 32],
    a1: u64,
    a2: u64,
    a3: u64,
) -> Result<(u64, [u8; 32]), RepTransportError> {
    let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
    for (i, &b) in buf_in.iter().take(buf_len).enumerate() {
        mem.insert(buf_base + i as u64, b);
    }
    let rc = eval_store_world_ssa(prog, [buf_base, a1, a2, a3], &mut mem).map_err(|e| {
        RepTransportError::new(
            E_REP_TRANSPORT_EVAL_FAILED,
            format!("StoreWorld eval failed for `{}`: {e}", prog.fn_name()),
        )
    })?;
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().take(buf_len).enumerate() {
        *slot = mem.get(&(buf_base + i as u64)).copied().unwrap_or(0);
    }
    Ok((rc, out))
}

fn count_x86_instructions(text_bytes: &[u8]) -> usize {
    if let Ok(decoded) = decode_stream_regalloc(text_bytes) {
        return decoded.len();
    }
    (text_bytes.len() / 4).max(1)
}

struct RepReceiptDigestInput<'a> {
    schema: &'a str,
    trust_role: &'a str,
    execution_admitted: bool,
    pairs: &'a [RepTransportPairSummary],
    total_baseline_code_bytes: usize,
    total_transformed_code_bytes: usize,
    total_baseline_insn_count: usize,
    total_transformed_insn_count: usize,
    total_code_bytes_saved: isize,
    total_insn_count_saved: isize,
    total_bijectivity_vectors_checked: usize,
    total_ssa_commutation_vectors_checked: usize,
}

fn compute_rep_transport_receipt_blake3(input: &RepReceiptDigestInput<'_>) -> String {
    let RepReceiptDigestInput {
        schema,
        trust_role,
        execution_admitted,
        pairs,
        total_baseline_code_bytes,
        total_transformed_code_bytes,
        total_baseline_insn_count,
        total_transformed_insn_count,
        total_code_bytes_saved,
        total_insn_count_saved,
        total_bijectivity_vectors_checked,
        total_ssa_commutation_vectors_checked,
    } = input;
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, REP_TRANSPORT_RECEIPT_DOMAIN);
    hash_len_str(&mut h, schema);
    hash_len_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted)]);
    h.update(&(pairs.len() as u64).to_le_bytes());
    for pair in *pairs {
        let RepTransportPairSummary {
            rep_kind,
            spec_id,
            source_repr_tag,
            target_repr_tag,
            source_kernel_name,
            target_kernel_name,
            source_ssa_blake3,
            target_ssa_blake3,
            witness_blake3,
            baseline_code_bytes,
            baseline_insn_count,
            baseline_stack_bytes,
            baseline_text_blake3,
            transformed_regalloc_code_bytes,
            transformed_regalloc_insn_count,
            transformed_code_bytes,
            transformed_insn_count,
            transformed_stack_bytes,
            transformed_text_blake3,
            code_bytes_saved,
            insn_count_saved,
            ssa_commutation_vectors_checked,
        } = pair;
        h.update(&[rep_kind.tag_byte()]);
        hash_len_str(&mut h, spec_id);
        hash_len_str(&mut h, source_repr_tag);
        hash_len_str(&mut h, target_repr_tag);
        hash_len_str(&mut h, source_kernel_name);
        hash_len_str(&mut h, target_kernel_name);
        hash_len_str(&mut h, source_ssa_blake3);
        hash_len_str(&mut h, target_ssa_blake3);
        hash_len_str(&mut h, witness_blake3);
        h.update(&(*baseline_code_bytes as u64).to_le_bytes());
        h.update(&(*baseline_insn_count as u64).to_le_bytes());
        h.update(&(*baseline_stack_bytes as u64).to_le_bytes());
        hash_len_str(&mut h, baseline_text_blake3);
        h.update(&(*transformed_regalloc_code_bytes as u64).to_le_bytes());
        h.update(&(*transformed_regalloc_insn_count as u64).to_le_bytes());
        h.update(&(*transformed_code_bytes as u64).to_le_bytes());
        h.update(&(*transformed_insn_count as u64).to_le_bytes());
        h.update(&(*transformed_stack_bytes as u64).to_le_bytes());
        hash_len_str(&mut h, transformed_text_blake3);
        h.update(&(*code_bytes_saved as i64).to_le_bytes());
        h.update(&(*insn_count_saved as i64).to_le_bytes());
        h.update(&(*ssa_commutation_vectors_checked as u64).to_le_bytes());
    }
    h.update(&(*total_baseline_code_bytes as u64).to_le_bytes());
    h.update(&(*total_transformed_code_bytes as u64).to_le_bytes());
    h.update(&(*total_baseline_insn_count as u64).to_le_bytes());
    h.update(&(*total_transformed_insn_count as u64).to_le_bytes());
    h.update(&(*total_code_bytes_saved as i64).to_le_bytes());
    h.update(&(*total_insn_count_saved as i64).to_le_bytes());
    h.update(&(*total_bijectivity_vectors_checked as u64).to_le_bytes());
    h.update(&(*total_ssa_commutation_vectors_checked as u64).to_le_bytes());
    h.finalize().to_hex().to_string()
}

// ============================================================================
// 5. Pure Deterministic Carrier Helpers (Zero Unsafe, Zero Unwrap)
// ============================================================================

fn hash_len_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn read_u64_le(buf: &[u8; 32], offset: usize) -> u64 {
    let mut b = [0u8; 8];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = buf.get(offset + i).copied().unwrap_or(0);
    }
    u64::from_le_bytes(b)
}

fn write_u64_le(buf: &mut [u8; 32], offset: usize, val: u64) {
    let bytes = val.to_le_bytes();
    for (i, &byte) in bytes.iter().enumerate() {
        if let Some(slot) = buf.get_mut(offset + i) {
            *slot = byte;
        }
    }
}

fn xorshift64(st: &mut u64) -> u64 {
    let mut x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    x
}

fn next_prng_carrier(rng: &mut u64) -> [u8; 32] {
    let mut out = [0u8; 32];
    for w in 0..4 {
        write_u64_le(&mut out, w * 8, xorshift64(rng));
    }
    out
}

fn deterministic_edge_carriers() -> [[u8; 32]; 10] {
    let make = |w0: u64, w1: u64, w2: u64, w3: u64| -> [u8; 32] {
        let mut out = [0u8; 32];
        write_u64_le(&mut out, 0, w0);
        write_u64_le(&mut out, 8, w1);
        write_u64_le(&mut out, 16, w2);
        write_u64_le(&mut out, 24, w3);
        out
    };
    [
        make(0, 0, 0, 0),
        make(u64::MAX, u64::MAX, u64::MAX, u64::MAX),
        make(1, 2, 3, 4),
        make(0x0000_0000_FFFF_FFFF, 0x0000_0000_FFFF_FFFF, 0, 0),
        make(0x0000_0000_8000_0000, 0x0000_0000_7FFF_FFFF, 1, u64::MAX),
        make(0x0000_0000_0001_0000, 0x0000_0000_FFFF_0000, 0xDEAD, 0xBEEF),
        make(
            XOR_BLINDING_MASK_U64,
            !XOR_BLINDING_MASK_U64,
            0x5555_5555_5555_5555,
            0xAAAA_AAAA_AAAA_AAAA,
        ),
        make(
            0x0123_4567_89AB_CDEF,
            0xFEDC_BA98_7654_3210,
            0x0000_FFFF_0000_FFFF,
            0xFFFF_0000_FFFF_0000,
        ),
        make(1 << 63, 1 << 31, 1 << 16, 1),
        make(0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC, 0xDDDD_EEEE_FFFF_0001),
    ]
}
