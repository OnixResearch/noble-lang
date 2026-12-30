#![forbid(unsafe_code)]
//! Zero-cost static capability & effect lattice derived strictly from `NFD1` (`ucm_effects`).
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards, ZERO POSIX/std I/O.
//!
//! Structural guarantees:
//! - Effect profiles are derived strictly by walking hash-verified `NFD1` [`FlatDagArena`] nodes
//!   and reconstructed `StoreWorld` entry preconditions — never from untrusted user claims.
//! - [`EffectMask`], [`DerivedEffectProfile`], [`TransitiveEffectProfile`], and
//!   [`TermEffectSummary`] keep private fields so invalid bits or forged capabilities are
//!   unrepresentable outside this module.
//! - Transitive capability verification performs cycle-safe bounded BFS across `callee_roots`,
//!   verifying every callee `NFD1` blob against its declared `dag_root` in CAS, unioning
//!   capabilities, and taking `min(static_ct_level)` across the call closure.
//! - Honest boundary: `execution_admitted` is structurally pinned to `false`, and
//!   [`StaticCtLevel`] is a static `NFD1` syntactic classification only (NOT a hardware
//!   microarchitectural timing proof).

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use noble_verify_ext::flat_ssa_dag::{
    DagDigest, FlatDagArena, FlatDagNode, ReconstructedStoreWorldProg, MAX_FLAT_DAG_NODES,
};
use noble_verify_ext::noble_ssa_ast::ast::{
    BuiltinCalleeKind, MemRegionClass, StoreWorldEntryPre,
};

use crate::core::Blake3Hex32;
use crate::flat_dag_store::get_flat_dag;
use crate::storage_port::{SlotStoragePort, StoreError};
use crate::ucm_namespace::{
    NamespaceSnapshot, TermBinding, UcmPath, E_UCM_CAPACITY_EXCEEDED, E_UCM_TERM_NOT_FOUND,
    MAX_UCM_PATH_BYTES, MAX_UCM_TERMS, MAX_UCM_TRAVERSAL_STEPS,
};

/// Domain separator for single-arena [`DerivedEffectProfile`] digests.
pub const UCM_EFFECTS_DOMAIN_V1: &[u8] = b"noble-ucm-effects/v1\0";

/// Domain separator for transitive [`TransitiveEffectProfile`] digests.
pub const UCM_TRANSITIVE_EFFECTS_DOMAIN_V1: &[u8] = b"noble-ucm-transitive-effects/v1\0";

/// Honest disclosure note emitted alongside static constant-time classifications.
pub const UCM_CT_CLASSIFICATION_NOTE: &str =
    "static NFD1 syntactic classification only; not a hardware microarchitectural timing proof";

/// Pure effect bitmask (zero memory, world, call, control-flow, or OS-scheme effects).
pub const EFFECT_PURE: u32 = 0;
/// Memory read effect (`readable_const`, `readable_slices`, `SwLoad`, `SwLoadBE`).
pub const EFFECT_MEM_READ: u32 = 1 << 0;
/// Memory write effect (`writable_const`, `writable_tables`, `SwStore`, `SwStoreBE`).
pub const EFFECT_MEM_WRITE: u32 = 1 << 1;
/// Linear `World` token / volatile MMIO effect (`has_world_token == true` or `MmioVolatile`).
pub const EFFECT_WORLD_TOKEN: u32 = 1 << 2;
/// External or linked callee invocation (`SwCall`, `SwCallSW`, `callees`, `sw_callees`, `sw_imports`).
pub const EFFECT_CALL_SW: u32 = 1 << 3;
/// Bounded `for` loop control-flow effect (`SwForLoop`).
pub const EFFECT_BOUNDED_LOOP: u32 = 1 << 4;
/// Conditional branch control-flow effect (`SwIfNz`, `SwBreakIf`).
pub const EFFECT_BRANCH: u32 = 1 << 5;
/// OS/scheme KV capability role (`kv` / `os_kv_*`).
pub const EFFECT_CAP_KV: u32 = 1 << 6;
/// OS/scheme network capability role (`net` / `os_net_*` / `os_http1_*` / `os_quic_*` / `os_mesh_*`).
pub const EFFECT_CAP_NET: u32 = 1 << 7;
/// OS/scheme block/storage capability role (`blk` / `nvme` / `cafs` / `os_virtio_blk_*` / `os_nvme_*` / `os_cafs_*`).
pub const EFFECT_CAP_BLK: u32 = 1 << 8;
/// OS/scheme crypto capability role (`crypto` / `blake3` / `aead` / `chacha` / `curve25519` / `os_blake3_*` / `os_aead_*` / `os_curve25519_*`).
pub const EFFECT_CAP_CRYPTO: u32 = 1 << 9;
/// OS/scheme SIP/capability/scheduler/IPC role (`sip` / `cap` / `sched` / `ipc` / `os_cap_*` / `os_sip_*` / `os_smp_*` / `os_xous_*`).
pub const EFFECT_CAP_SIP: u32 = 1 << 10;

/// Bitmask covering all valid defined capability/effect bits (`0..11`).
pub const ALL_KNOWN_EFFECT_BITS: u32 = (1 << 11) - 1;

/// Maximum valid static constant-time classification level (`0..=2`).
pub const MAX_STATIC_CT_LEVEL: u8 = 2;

/// Hard cap on comma-separated tokens accepted by [`EffectMask::parse_csv`].
pub const MAX_EFFECT_CSV_TOKENS: usize = 32;

/// Fail-closed error code: unknown bit or invalid CSV token in an [`EffectMask`].
pub const E_UCM_INVALID_EFFECT_MASK: &str = "E_UCM_INVALID_EFFECT_MASK";
/// Fail-closed error code: invalid effect query parameter (`min_ct_level > 2` or bad path prefix).
pub const E_UCM_INVALID_EFFECT_QUERY: &str = "E_UCM_INVALID_EFFECT_QUERY";
/// Fail-closed error code: `NFD1` arena root is not a `StoreWorldProgRoot`.
pub const E_UCM_EFFECT_UNSUPPORTED_ROOT: &str = "E_UCM_EFFECT_UNSUPPORTED_ROOT";
/// Fail-closed error code: derived transitive capabilities exceed the caller's allowed budget.
pub const E_UCM_CAPABILITY_EXCEEDED: &str = "E_UCM_CAPABILITY_EXCEEDED";
/// Fail-closed error code: derived static constant-time level is below the required minimum.
pub const E_UCM_CT_LEVEL_BELOW_MIN: &str = "E_UCM_CT_LEVEL_BELOW_MIN";
/// Fail-closed error code: referenced `callee_root` is missing from the namespace snapshot.
pub const E_UCM_CALLEE_NOT_FOUND: &str = "E_UCM_CALLEE_NOT_FOUND";
/// Fail-closed error code: an `NFD1` `sw_callee` or `sw_import` is not backed by `callee_roots`.
pub const E_UCM_UNLINKED_SW_CALLEE: &str = "E_UCM_UNLINKED_SW_CALLEE";

const ADVISORY_ROLE_LABELS: [(u32, &str); 5] = [
    (EFFECT_CAP_KV, "cap-kv"),
    (EFFECT_CAP_NET, "cap-net"),
    (EFFECT_CAP_BLK, "cap-blk"),
    (EFFECT_CAP_CRYPTO, "cap-crypto"),
    (EFFECT_CAP_SIP, "cap-sip"),
];

const EFFECT_BIT_LABELS: [(u32, &str); 11] = [
    (EFFECT_MEM_READ, "mem-read"),
    (EFFECT_MEM_WRITE, "mem-write"),
    (EFFECT_WORLD_TOKEN, "world"),
    (EFFECT_CALL_SW, "call-sw"),
    (EFFECT_BOUNDED_LOOP, "loop"),
    (EFFECT_BRANCH, "branch"),
    (EFFECT_CAP_KV, "cap-kv"),
    (EFFECT_CAP_NET, "cap-net"),
    (EFFECT_CAP_BLK, "cap-blk"),
    (EFFECT_CAP_CRYPTO, "cap-crypto"),
    (EFFECT_CAP_SIP, "cap-sip"),
];

fn effects_err(code: &'static str, detail: impl fmt::Display) -> StoreError {
    StoreError::Storage(format!("{code}: {detail}"))
}

/// Closed, non-forgeable static capability & effect bitflags newtype.
///
/// Private field ensures unknown bits above [`ALL_KNOWN_EFFECT_BITS`] are unrepresentable.
///
/// ```compile_fail,E0451
/// use noble_store_core::ucm_effects::EffectMask;
/// let _forged = EffectMask { 0: 0xffff_ffff };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectMask(u32);

impl EffectMask {
    /// Construct the empty (`EFFECT_PURE`) capability mask.
    #[must_use]
    pub const fn pure() -> Self {
        Self(EFFECT_PURE)
    }

    /// Construct the full mask containing every defined capability/effect bit.
    #[must_use]
    pub const fn all() -> Self {
        Self(ALL_KNOWN_EFFECT_BITS)
    }

    /// Validate raw bitflags fail-closed, rejecting any undefined bits outside
    /// [`ALL_KNOWN_EFFECT_BITS`].
    pub fn from_raw_checked(bits: u32) -> Result<Self, StoreError> {
        let unknown = bits & !ALL_KNOWN_EFFECT_BITS;
        if unknown != 0 {
            return Err(effects_err(
                E_UCM_INVALID_EFFECT_MASK,
                format!("unknown effect bits 0x{unknown:08x} outside 0x{ALL_KNOWN_EFFECT_BITS:08x}"),
            ));
        }
        Ok(Self(bits))
    }

    /// Return the underlying validated bitflags word.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Lattice join (`self | other`).
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self((self.0 | other.0) & ALL_KNOWN_EFFECT_BITS)
    }

    /// Lattice meet (`self & other`).
    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Relative complement (`self & !allowed`): bits present in `self` that exceed `allowed`.
    #[must_use]
    pub const fn difference(self, allowed: Self) -> Self {
        Self(self.0 & !allowed.0)
    }

    /// Returns `true` iff every effect bit in `self` is permitted by `budget`.
    #[must_use]
    pub const fn is_subset_of(self, budget: Self) -> bool {
        (self.0 & !budget.0) == 0
    }

    /// Returns `true` iff every bit in `required` is present in `self`.
    #[must_use]
    pub const fn contains(self, required: Self) -> bool {
        (self.0 & required.0) == required.0
    }

    /// Returns `true` iff `self` has zero effects (`EFFECT_PURE`).
    #[must_use]
    pub const fn is_pure(self) -> bool {
        self.0 == EFFECT_PURE
    }

    /// Parse a comma-separated list of canonical effect labels fail-closed.
    ///
    /// Supported tokens: `"pure"`, `"mem-read"`, `"mem-write"`, `"world"`, `"call-sw"`,
    /// `"loop"`, `"branch"`, `"cap-kv"`, `"cap-net"`, `"cap-blk"`, `"cap-crypto"`,
    /// `"cap-sip"`, `"all"`.
    pub fn parse_csv(raw: &str) -> Result<Self, StoreError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(effects_err(
                E_UCM_INVALID_EFFECT_MASK,
                "empty effect mask specification",
            ));
        }

        let mut bits: u32 = 0;
        let mut saw_pure = false;
        let mut saw_non_pure = false;
        let mut token_count: usize = 0;

        for part in trimmed.split(',') {
            token_count = token_count.saturating_add(1);
            if token_count > MAX_EFFECT_CSV_TOKENS {
                return Err(effects_err(
                    E_UCM_INVALID_EFFECT_MASK,
                    format!("effect mask exceeds maximum {MAX_EFFECT_CSV_TOKENS} tokens"),
                ));
            }
            let tok = part.trim();
            if tok.is_empty() {
                return Err(effects_err(
                    E_UCM_INVALID_EFFECT_MASK,
                    format!("empty token in effect mask `{raw}`"),
                ));
            }
            match parse_effect_token(tok)? {
                None => saw_pure = true,
                Some(mask_bits) => {
                    saw_non_pure = true;
                    bits |= mask_bits;
                }
            }
        }

        if saw_pure && saw_non_pure {
            return Err(effects_err(
                E_UCM_INVALID_EFFECT_MASK,
                format!("cannot combine `pure` with non-pure effects in `{raw}`"),
            ));
        }
        Self::from_raw_checked(bits)
    }

    /// Return the canonical ordered list of human-readable labels for this mask.
    #[must_use]
    pub fn to_labels(&self) -> Vec<&'static str> {
        if self.0 == EFFECT_PURE {
            return vec!["pure"];
        }
        let mut labels: Vec<&'static str> = Vec::new();
        for (bit, label) in EFFECT_BIT_LABELS {
            if (self.0 & bit) != 0 {
                labels.push(label);
            }
        }
        labels
    }
}

impl fmt::Display for EffectMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let labels = self.to_labels();
        for (idx, label) in labels.iter().enumerate() {
            if idx > 0 {
                f.write_str(",")?;
            }
            f.write_str(label)?;
        }
        Ok(())
    }
}

fn parse_effect_token(tok: &str) -> Result<Option<u32>, StoreError> {
    match tok {
        "pure" => Ok(None),
        "all" => Ok(Some(ALL_KNOWN_EFFECT_BITS)),
        "mem-read" => Ok(Some(EFFECT_MEM_READ)),
        "mem-write" => Ok(Some(EFFECT_MEM_WRITE)),
        "world" => Ok(Some(EFFECT_WORLD_TOKEN)),
        "call-sw" => Ok(Some(EFFECT_CALL_SW)),
        "loop" => Ok(Some(EFFECT_BOUNDED_LOOP)),
        "branch" => Ok(Some(EFFECT_BRANCH)),
        "cap-kv" => Ok(Some(EFFECT_CAP_KV)),
        "cap-net" => Ok(Some(EFFECT_CAP_NET)),
        "cap-blk" => Ok(Some(EFFECT_CAP_BLK)),
        "cap-crypto" => Ok(Some(EFFECT_CAP_CRYPTO)),
        "cap-sip" => Ok(Some(EFFECT_CAP_SIP)),
        other => Err(effects_err(
            E_UCM_INVALID_EFFECT_MASK,
            format!("unknown effect token `{other}`"),
        )),
    }
}

/// Conservative static constant-time classification derived strictly from `NFD1` syntax.
///
/// Honest boundary: static syntactic classification ONLY — NOT a hardware microarchitectural
/// timing proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StaticCtLevel {
    /// Invokes opaque/external callees or falls outside straight-line/bounded syntactic envelope.
    Ct0Unclassified,
    /// Contains bounded `for` loops or structured `if`/`else` branches with no opaque dispatch.
    Ct1BoundedStructured,
    /// Straight-line: zero branches, zero loops, and zero external `call_sw`/builtin calls.
    Ct2BranchAndLoopFree,
}

impl StaticCtLevel {
    /// Return the numeric static CT level (`0`, `1`, or `2`).
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::Ct0Unclassified => 0,
            Self::Ct1BoundedStructured => 1,
            Self::Ct2BranchAndLoopFree => 2,
        }
    }

    /// Parse a numeric level (`0..=2`) fail-closed.
    pub fn from_u8(raw: u8) -> Result<Self, StoreError> {
        match raw {
            0 => Ok(Self::Ct0Unclassified),
            1 => Ok(Self::Ct1BoundedStructured),
            2 => Ok(Self::Ct2BranchAndLoopFree),
            other => Err(effects_err(
                E_UCM_INVALID_EFFECT_QUERY,
                format!("static ct_level {other} outside 0..={MAX_STATIC_CT_LEVEL}"),
            )),
        }
    }

    /// Return the canonical machine-readable label for this classification.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ct0Unclassified => "ct0-unclassified",
            Self::Ct1BoundedStructured => "ct1-bounded-structured",
            Self::Ct2BranchAndLoopFree => "ct2-branch-and-loop-free",
        }
    }

    /// Meet (`min`) of two static CT levels across a call chain.
    #[must_use]
    pub const fn min_level(self, other: Self) -> Self {
        if self.as_u8() <= other.as_u8() {
            self
        } else {
            other
        }
    }
}

impl fmt::Display for StaticCtLevel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Non-forgeable static capability & effect profile derived strictly from one `NFD1`
/// [`FlatDagArena`].
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_effects::{DerivedEffectProfile, EffectMask, StaticCtLevel};
/// fn forge(d: Blake3Hex32) -> DerivedEffectProfile {
///     DerivedEffectProfile {
///         dag_root: d.clone(),
///         direct_effects: EffectMask::pure(),
///         static_ct_level: StaticCtLevel::Ct2BranchAndLoopFree,
///         node_count: 1,
///         arity: 1,
///         profile_digest: d,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedEffectProfile {
    dag_root: Blake3Hex32,
    direct_effects: EffectMask,
    static_ct_level: StaticCtLevel,
    node_count: usize,
    arity: usize,
    profile_digest: Blake3Hex32,
    execution_admitted: bool,
}

impl DerivedEffectProfile {
    /// Borrow the verified `NFD1` root digest from which this profile was derived.
    #[must_use]
    pub const fn dag_root(&self) -> &Blake3Hex32 {
        &self.dag_root
    }

    /// Direct effects derived strictly from the `NFD1` arena's nodes and entry preconditions.
    #[must_use]
    pub const fn direct_effects(&self) -> EffectMask {
        self.direct_effects
    }

    /// Numeric conservative static constant-time level (`0..=2`).
    #[must_use]
    pub const fn static_ct_level(&self) -> u8 {
        self.static_ct_level.as_u8()
    }

    /// Typed conservative static constant-time classification.
    #[must_use]
    pub const fn static_ct_class(&self) -> StaticCtLevel {
        self.static_ct_level
    }

    /// Total hash-consed node count in the inspected [`FlatDagArena`].
    #[must_use]
    pub const fn node_count(&self) -> usize {
        self.node_count
    }

    /// Function parameter arity recorded on `StoreWorldProgRoot`.
    #[must_use]
    pub const fn arity(&self) -> usize {
        self.arity
    }

    /// Domain-separated BLAKE3 commitment over `(dag_root, direct_effects, static_ct_level)`.
    #[must_use]
    pub const fn profile_digest(&self) -> &Blake3Hex32 {
        &self.profile_digest
    }

    /// Always returns `false`: effect derivation never admits executable memory.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

/// Non-forgeable transitive capability & effect profile computed over a namespace term and its
/// verified CAS `callee_roots` closure.
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_effects::{EffectMask, StaticCtLevel, TransitiveEffectProfile};
/// fn forge(d: Blake3Hex32) -> TransitiveEffectProfile {
///     TransitiveEffectProfile {
///         term_path: "math.add".to_string(),
///         dag_blob: d.clone(),
///         dag_root: d.clone(),
///         direct_effects: EffectMask::pure(),
///         transitive_effects: EffectMask::pure(),
///         direct_ct_level: StaticCtLevel::Ct2BranchAndLoopFree,
///         static_ct_level: StaticCtLevel::Ct2BranchAndLoopFree,
///         callee_chain_count: 0,
///         callee_paths: Vec::new(),
///         advisory_role_hints: Vec::new(),
///         node_count: 1,
///         arity: 2,
///         profile_digest: d,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitiveEffectProfile {
    term_path: String,
    dag_blob: Blake3Hex32,
    dag_root: Blake3Hex32,
    direct_effects: EffectMask,
    transitive_effects: EffectMask,
    direct_ct_level: StaticCtLevel,
    static_ct_level: StaticCtLevel,
    callee_chain_count: usize,
    callee_paths: Vec<String>,
    advisory_role_hints: Vec<&'static str>,
    node_count: usize,
    arity: usize,
    profile_digest: Blake3Hex32,
    execution_admitted: bool,
}

impl TransitiveEffectProfile {
    /// Canonical dotted namespace path of the inspected term.
    #[must_use]
    pub fn term_path(&self) -> &str {
        self.term_path.as_str()
    }

    /// Content-addressed `NFD1` wire blob digest of the root term.
    #[must_use]
    pub const fn dag_blob(&self) -> &Blake3Hex32 {
        &self.dag_blob
    }

    /// Verified `NFD1` root digest of the root term.
    #[must_use]
    pub const fn dag_root(&self) -> &Blake3Hex32 {
        &self.dag_root
    }

    /// Direct effects of the root term derived strictly from its content-addressed `NFD1` DAG.
    #[must_use]
    pub const fn direct_effects(&self) -> EffectMask {
        self.direct_effects
    }

    /// Transitive join of direct effects across the root term and all reachable callees.
    #[must_use]
    pub const fn transitive_effects(&self) -> EffectMask {
        self.transitive_effects
    }

    /// Direct numeric static CT level (`0..=2`) of the root term alone.
    #[must_use]
    pub const fn direct_ct_level(&self) -> u8 {
        self.direct_ct_level.as_u8()
    }

    /// Transitive conservative static CT level (`min` across root term and all reachable callees).
    #[must_use]
    pub const fn static_ct_level(&self) -> u8 {
        self.static_ct_level.as_u8()
    }

    /// Typed transitive static CT classification.
    #[must_use]
    pub const fn static_ct_class(&self) -> StaticCtLevel {
        self.static_ct_level
    }

    /// Count of distinct transitive callee DAG roots verified and inspected (excluding self).
    #[must_use]
    pub const fn callee_chain_count(&self) -> usize {
        self.callee_chain_count
    }

    /// Sorted canonical list of resolved callee namespace paths in the transitive closure.
    #[must_use]
    pub fn callee_paths(&self) -> &[String] {
        self.callee_paths.as_slice()
    }

    /// Advisory OS/scheme role hints derived from mutable paths and `doc_summary` strings.
    ///
    /// Strictly non-authoritative metadata: NEVER affects `direct_effects`, `transitive_effects`,
    /// `is_pure()`, or `verify_capability_budget`.
    #[must_use]
    pub fn advisory_role_hints(&self) -> &[&'static str] {
        self.advisory_role_hints.as_slice()
    }

    /// Hash-consed `NFD1` node count of the root term.
    #[must_use]
    pub const fn node_count(&self) -> usize {
        self.node_count
    }

    /// Function parameter arity of the root term.
    #[must_use]
    pub const fn arity(&self) -> usize {
        self.arity
    }

    /// Domain-separated BLAKE3 commitment over the transitive profile.
    #[must_use]
    pub const fn profile_digest(&self) -> &Blake3Hex32 {
        &self.profile_digest
    }

    /// Always returns `false`: effect analysis never admits executable memory.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

/// Closed effect-filter mode for [`EffectQuery`] (zero raw `bool` parameters).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EffectFilterMode {
    /// Match terms regardless of capability/effect mask.
    Any,
    /// Match strictly pure terms (`transitive_effects == EFFECT_PURE`).
    PureOnly,
    /// Match terms whose `transitive_effects` are a subset of the supplied budget.
    WithinBudget(EffectMask),
}

/// Query specification for deterministic capability-filtered namespace search via
/// [`find_terms_by_effects`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectQuery {
    pub filter_mode: EffectFilterMode,
    pub min_ct_level: Option<u8>,
    pub path_prefix: Option<String>,
}

impl EffectQuery {
    /// Construct an unfiltered query returning every term with its derived effect profile.
    #[must_use]
    pub const fn all() -> Self {
        Self {
            filter_mode: EffectFilterMode::Any,
            min_ct_level: None,
            path_prefix: None,
        }
    }

    /// Construct a query matching only transitively pure terms (`EFFECT_PURE`).
    #[must_use]
    pub const fn pure_only() -> Self {
        Self {
            filter_mode: EffectFilterMode::PureOnly,
            min_ct_level: None,
            path_prefix: None,
        }
    }

    /// Construct a query matching terms whose transitive effects lie within `budget`.
    #[must_use]
    pub const fn within_budget(budget: EffectMask) -> Self {
        Self {
            filter_mode: EffectFilterMode::WithinBudget(budget),
            min_ct_level: None,
            path_prefix: None,
        }
    }
}

/// Single deterministic entry returned by [`find_terms_by_effects`].
///
/// Private field ensures summaries can only originate from verified `NFD1` derivation.
///
/// ```compile_fail,E0451
/// use noble_store_core::ucm_effects::{TermEffectSummary, TransitiveEffectProfile};
/// fn forge(profile: TransitiveEffectProfile) -> TermEffectSummary {
///     TermEffectSummary { profile }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermEffectSummary {
    profile: TransitiveEffectProfile,
}

impl TermEffectSummary {
    /// Borrow the full verified [`TransitiveEffectProfile`] for this matching term.
    #[must_use]
    pub const fn profile(&self) -> &TransitiveEffectProfile {
        &self.profile
    }

    /// Canonical dotted path of this term.
    #[must_use]
    pub fn path(&self) -> &str {
        self.profile.term_path()
    }

    /// Verified `NFD1` root digest of this term.
    #[must_use]
    pub const fn dag_root(&self) -> &Blake3Hex32 {
        self.profile.dag_root()
    }

    /// Content-addressed `NFD1` blob digest of this term.
    #[must_use]
    pub const fn dag_blob(&self) -> &Blake3Hex32 {
        self.profile.dag_blob()
    }

    /// Direct effects derived for this term.
    #[must_use]
    pub const fn direct_effects(&self) -> EffectMask {
        self.profile.direct_effects()
    }

    /// Transitive capability/effect closure for this term.
    #[must_use]
    pub const fn transitive_effects(&self) -> EffectMask {
        self.profile.transitive_effects()
    }

    /// Transitive conservative static constant-time level (`0..=2`).
    #[must_use]
    pub const fn static_ct_level(&self) -> u8 {
        self.profile.static_ct_level()
    }

    /// Typed transitive static constant-time classification.
    #[must_use]
    pub const fn static_ct_class(&self) -> StaticCtLevel {
        self.profile.static_ct_class()
    }

    /// Distinct transitive callee roots inspected for this term.
    #[must_use]
    pub const fn callee_chain_count(&self) -> usize {
        self.profile.callee_chain_count()
    }

    /// Advisory OS/scheme role hints (non-authoritative metadata; never affects budget checks).
    #[must_use]
    pub fn advisory_role_hints(&self) -> &[&'static str] {
        self.profile.advisory_role_hints()
    }

    /// Always returns `false`.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.profile.execution_admitted()
    }
}

/// Derive advisory OS/scheme capability role bits from a dotted namespace path or kernel
/// identifier token (e.g., `os.kv.engine`, `os_nvme_queue_exec`, `crypto.blake3`).
///
/// Advisory heuristic ONLY: mutable paths and `doc_summary` strings NEVER populate authoritative
/// `NFD1`-derived `EffectMask` security gates. Uses strict segment/prefix matching (never loose
/// substring checks) so unrelated identifiers like `"capacity"` or `"network"` do not spuriously
/// emit role hints.
#[must_use]
pub fn classify_os_role_effects(ident_or_path: &str) -> EffectMask {
    let mut bits: u32 = 0;
    for seg in ident_or_path.split('.') {
        bits |= classify_role_segment(seg);
    }
    EffectMask(bits & ALL_KNOWN_EFFECT_BITS)
}

/// Derive canonical advisory OS/scheme role hint labels from a namespace path or identifier.
///
/// Advisory metadata ONLY: never affects `EffectMask` security gates, `is_pure()`, or
/// `verify_capability_budget`.
#[must_use]
pub fn classify_advisory_role_hints(ident_or_path: &str) -> Vec<&'static str> {
    advisory_role_bits_to_labels(classify_os_role_effects(ident_or_path).raw())
}

fn advisory_role_bits_to_labels(bits: u32) -> Vec<&'static str> {
    let mut labels: Vec<&'static str> = Vec::new();
    for (bit, label) in ADVISORY_ROLE_LABELS {
        if (bits & bit) != 0 {
            labels.push(label);
        }
    }
    labels
}

fn binding_advisory_role_bits(path: &str, doc_summary: &str) -> u32 {
    classify_os_role_effects(path).raw() | classify_doc_summary_role_effects(doc_summary).raw()
}

fn matches_role_token(seg: &str, roots: &[&str]) -> bool {
    for &root in roots {
        if seg == root {
            return true;
        }
        if let Some(rest) = seg.strip_prefix(root) {
            if rest.starts_with('_') {
                return true;
            }
        }
    }
    false
}

fn classify_role_segment(seg: &str) -> u32 {
    const KV_ROOTS: &[&str] = &["kv", "os_kv"];
    const NET_ROOTS: &[&str] = &[
        "net", "http1", "quic", "mesh", "os_net", "os_http1", "os_quic", "os_mesh",
    ];
    const BLK_ROOTS: &[&str] = &[
        "blk",
        "nvme",
        "cafs",
        "virtio_blk",
        "os_virtio_blk",
        "os_nvme",
        "os_cafs",
    ];
    const CRYPTO_ROOTS: &[&str] = &[
        "crypto",
        "blake3",
        "aead",
        "chacha",
        "chacha20",
        "curve25519",
        "os_crypto",
        "os_blake3",
        "os_aead",
        "os_curve25519",
    ];
    const SIP_ROOTS: &[&str] = &[
        "sip", "cap", "sched", "ipc", "os_cap", "os_sip", "os_smp", "os_xous",
    ];

    let mut bits: u32 = 0;
    if matches_role_token(seg, KV_ROOTS) {
        bits |= EFFECT_CAP_KV;
    }
    if matches_role_token(seg, NET_ROOTS) {
        bits |= EFFECT_CAP_NET;
    }
    if matches_role_token(seg, BLK_ROOTS) {
        bits |= EFFECT_CAP_BLK;
    }
    if matches_role_token(seg, CRYPTO_ROOTS) {
        bits |= EFFECT_CAP_CRYPTO;
    }
    if matches_role_token(seg, SIP_ROOTS) {
        bits |= EFFECT_CAP_SIP;
    }
    bits
}

fn classify_doc_summary_role_effects(doc_summary: &str) -> EffectMask {
    let trimmed = doc_summary.trim();
    if let Some(rest) = trimmed.strip_prefix("fn ") {
        let fn_tok = rest
            .split(|c: char| c.is_ascii_whitespace() || c == '(')
            .next();
        if let Some(ident) = fn_tok {
            return classify_os_role_effects(ident);
        }
    }
    EffectMask::pure()
}

fn extract_prog_root_arity(arena: &FlatDagArena) -> Result<usize, StoreError> {
    let Some(root_node) = arena.node(arena.root()) else {
        return Err(effects_err(
            E_UCM_EFFECT_UNSUPPORTED_ROOT,
            "NFD1 arena root node index out of bounds",
        ));
    };
    match root_node {
        FlatDagNode::StoreWorldProgRoot {
            arity, num_slots: _, frame_bytes: _, ret_slot: _,
            body: _, entry_pre: _, callees: _, sw_callees: _, sw_imports: _,
        } => Ok(*arity as usize),
        FlatDagNode::ExprDeBruijn(_)
        | FlatDagNode::ExprImm(_)
        | FlatDagNode::ExprVar(_)
        | FlatDagNode::ExprFieldRef { base: _, field: _ }
        | FlatDagNode::ExprBinOp { op: _, lhs: _, rhs: _ }
        | FlatDagNode::ExprBitNot(_)
        | FlatDagNode::PredBool(_)
        | FlatDagNode::PredCmp { op: _, lhs: _, rhs: _ }
        | FlatDagNode::PredNot(_)
        | FlatDagNode::PredAnd(_)
        | FlatDagNode::PredOr(_)
        | FlatDagNode::RefinedTypeRoot { base_prim: _, pred: _ }
        | FlatDagNode::SwNop
        | FlatDagNode::SwSetConst { dst: _, imm: _ }
        | FlatDagNode::SwCopy { dst: _, src: _ }
        | FlatDagNode::SwBinOp { op: _, dst: _, lhs: _, rhs: _ }
        | FlatDagNode::SwLoad { rc: _, width: _, dst: _, base: _, idx: _ }
        | FlatDagNode::SwLoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
        | FlatDagNode::SwStore { rc: _, width: _, base: _, idx: _, val: _ }
        | FlatDagNode::SwStoreBE { rc: _, width: _, base: _, idx: _, val: _ }
        | FlatDagNode::SwIfNz { cond: _, then_body: _, else_body: _ }
        | FlatDagNode::SwForLoop { count_slot: _, iter_slot: _, body: _ }
        | FlatDagNode::SwBreakIf { cond_slot: _ }
        | FlatDagNode::SwPair { first: _, second: _ }
        | FlatDagNode::SwCall { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | FlatDagNode::SwCallSW { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | FlatDagNode::SwEntryPre {
            readable_const: _, writable_const: _, readable_slices: _,
            writable_tables: _, arg_bounds: _, has_world_token: _,
        }
        | FlatDagNode::SwBuiltinCallee {
            callee_idx: _, arity: _, static_stack_bytes: _,
            builtin_kind: _, ssa_blake3: _, raw_text_blake3: _,
        }
        | FlatDagNode::SwCallee {
            callee_idx: _, depth: _, arity: _, static_stack_bytes: _,
            ssa_blake3: _, raw_text_blake3: _, entry_pre: _,
        }
        | FlatDagNode::SwImport {
            callee_idx: _, depth: _, arity: _, static_stack_bytes: _,
            import_id: _, entry_pre: _,
        } => Err(effects_err(
            E_UCM_EFFECT_UNSUPPORTED_ROOT,
            format!(
                "expected StoreWorldProgRoot for effect derivation, found {}",
                root_node.variant_name()
            ),
        )),
    }
}

fn verify_sw_call_declared(
    callee_idx: u32,
    callee_hash: &[u8; 32],
    prog: &ReconstructedStoreWorldProg,
) -> Result<(), StoreError> {
    let idx = callee_idx as usize;
    let matched = prog.callees.iter().any(|c| {
        c.callee_idx == idx
            && c.raw_text_blake3
                .to_bytes_32()
                .is_ok_and(|bytes| bytes == *callee_hash)
    });
    if !matched {
        return Err(effects_err(
            E_UCM_UNLINKED_SW_CALLEE,
            format!(
                "NFD1 SwCall body node (callee_idx={callee_idx}, callee_hash={}) is not declared \
                 in prog.callees",
                Blake3Hex32::from_bytes(*callee_hash).to_hex()
            ),
        ));
    }
    Ok(())
}

fn verify_sw_call_sw_declared(
    callee_idx: u32,
    callee_hash: &[u8; 32],
    prog: &ReconstructedStoreWorldProg,
) -> Result<(), StoreError> {
    let idx = callee_idx as usize;
    let matched_sw = prog.sw_callees.iter().any(|c| {
        c.callee_idx == idx
            && c.raw_text_blake3
                .to_bytes_32()
                .is_ok_and(|bytes| bytes == *callee_hash)
    });
    let matched_imp = prog.sw_imports.iter().any(|imp| {
        imp.callee_idx == idx
            && imp
                .import_id_hex
                .to_bytes_32()
                .is_ok_and(|bytes| bytes == *callee_hash)
    });
    if !(matched_sw || matched_imp) {
        return Err(effects_err(
            E_UCM_UNLINKED_SW_CALLEE,
            format!(
                "NFD1 SwCallSW body node (callee_idx={callee_idx}, callee_hash={}) is not \
                 declared in prog.sw_callees or prog.sw_imports",
                Blake3Hex32::from_bytes(*callee_hash).to_hex()
            ),
        ));
    }
    Ok(())
}

fn validate_arena_call_nodes(
    arena: &FlatDagArena,
    prog: &ReconstructedStoreWorldProg,
) -> Result<(), StoreError> {
    for node in arena.nodes() {
        match node {
            FlatDagNode::SwCall { dst: _, callee_idx, callee_hash, args: _ } => {
                verify_sw_call_declared(*callee_idx, callee_hash, prog)?;
            }
            FlatDagNode::SwCallSW { dst: _, callee_idx, callee_hash, args: _ } => {
                verify_sw_call_sw_declared(*callee_idx, callee_hash, prog)?;
            }
            FlatDagNode::SwNop
            | FlatDagNode::SwSetConst { dst: _, imm: _ }
            | FlatDagNode::SwCopy { dst: _, src: _ }
            | FlatDagNode::SwBinOp { op: _, dst: _, lhs: _, rhs: _ }
            | FlatDagNode::SwLoad { rc: _, width: _, dst: _, base: _, idx: _ }
            | FlatDagNode::SwLoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
            | FlatDagNode::SwStore { rc: _, width: _, base: _, idx: _, val: _ }
            | FlatDagNode::SwStoreBE { rc: _, width: _, base: _, idx: _, val: _ }
            | FlatDagNode::SwIfNz { cond: _, then_body: _, else_body: _ }
            | FlatDagNode::SwForLoop { count_slot: _, iter_slot: _, body: _ }
            | FlatDagNode::SwBreakIf { cond_slot: _ }
            | FlatDagNode::SwPair { first: _, second: _ }
            | FlatDagNode::SwEntryPre {
                readable_const: _, writable_const: _, readable_slices: _,
                writable_tables: _, arg_bounds: _, has_world_token: _,
            }
            | FlatDagNode::SwBuiltinCallee {
                callee_idx: _, arity: _, static_stack_bytes: _, builtin_kind: _,
                ssa_blake3: _, raw_text_blake3: _,
            }
            | FlatDagNode::SwCallee {
                callee_idx: _, depth: _, arity: _, static_stack_bytes: _,
                ssa_blake3: _, raw_text_blake3: _, entry_pre: _,
            }
            | FlatDagNode::SwImport {
                callee_idx: _, depth: _, arity: _, static_stack_bytes: _,
                import_id: _, entry_pre: _,
            }
            | FlatDagNode::StoreWorldProgRoot {
                arity: _, num_slots: _, frame_bytes: _, ret_slot: _, body: _,
                entry_pre: _, callees: _, sw_callees: _, sw_imports: _,
            }
            | FlatDagNode::ExprDeBruijn(_)
            | FlatDagNode::ExprImm(_)
            | FlatDagNode::ExprVar(_)
            | FlatDagNode::ExprFieldRef { base: _, field: _ }
            | FlatDagNode::ExprBinOp { op: _, lhs: _, rhs: _ }
            | FlatDagNode::ExprBitNot(_)
            | FlatDagNode::PredBool(_)
            | FlatDagNode::PredCmp { op: _, lhs: _, rhs: _ }
            | FlatDagNode::PredNot(_)
            | FlatDagNode::PredAnd(_)
            | FlatDagNode::PredOr(_)
            | FlatDagNode::RefinedTypeRoot { base_prim: _, pred: _ } => {}
        }
    }
    Ok(())
}

fn derive_nfd1_effect_profile_with_prog(
    arena: &FlatDagArena,
) -> Result<(DerivedEffectProfile, ReconstructedStoreWorldProg), StoreError> {
    if arena.node_count() > MAX_FLAT_DAG_NODES {
        return Err(effects_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!(
                "NFD1 arena node count {} exceeds maximum {MAX_FLAT_DAG_NODES}",
                arena.node_count()
            ),
        ));
    }

    let root_arity = extract_prog_root_arity(arena)?;
    let prog = arena.to_store_world_prog().map_err(|err| {
        effects_err(
            E_UCM_EFFECT_UNSUPPORTED_ROOT,
            format!("failed reconstructing StoreWorld program from NFD1: {err}"),
        )
    })?;
    validate_arena_call_nodes(arena, &prog)?;

    let mut bits: u32 = 0;
    for node in arena.nodes() {
        bits |= node_direct_effect_bits(node);
    }
    bits |= entry_pre_effect_bits(&prog.entry_pre);
    for builtin in &prog.callees {
        bits |= builtin_callee_effect_bits(builtin.builtin_kind);
    }
    if !prog.callees.is_empty() || !prog.sw_callees.is_empty() || !prog.sw_imports.is_empty() {
        bits |= EFFECT_CALL_SW;
    }

    let direct_effects = EffectMask::from_raw_checked(bits)?;
    let static_ct_level = classify_static_ct_level(direct_effects);
    let dag_root = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());
    let profile_digest = compute_direct_profile_digest(&dag_root, direct_effects, static_ct_level);

    let profile = DerivedEffectProfile {
        dag_root,
        direct_effects,
        static_ct_level,
        node_count: arena.node_count(),
        arity: root_arity,
        profile_digest,
        execution_admitted: false,
    };
    Ok((profile, prog))
}

/// Deterministically derive a [`DerivedEffectProfile`] strictly from a verified `NFD1`
/// [`FlatDagArena`].
///
/// Inspects EVERY node in `arena.nodes()` (bounded by [`MAX_FLAT_DAG_NODES`]) and validates
/// reconstruction via [`FlatDagArena::to_store_world_prog`], failing closed on non-program roots.
pub fn derive_nfd1_effect_profile(
    arena: &FlatDagArena,
) -> Result<DerivedEffectProfile, StoreError> {
    let (profile, _prog) = derive_nfd1_effect_profile_with_prog(arena)?;
    Ok(profile)
}

const fn builtin_callee_effect_bits(kind: BuiltinCalleeKind) -> u32 {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8
        | BuiltinCalleeKind::BytesEqAvx512
        | BuiltinCalleeKind::Rfc1071CksumU8 => EFFECT_CALL_SW | EFFECT_MEM_READ,
        BuiltinCalleeKind::RespIndexLfAvx512
        | BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask
        | BuiltinCalleeKind::K1Avx2Lut => EFFECT_CALL_SW | EFFECT_MEM_READ | EFFECT_MEM_WRITE,
    }
}

fn entry_pre_effect_bits(entry_pre: &StoreWorldEntryPre) -> u32 {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds: _,
        has_world_token,
    } = entry_pre;
    let mut bits: u32 = 0;
    if !readable_const.is_empty() || !readable_slices.is_empty() {
        bits |= EFFECT_MEM_READ;
    }
    if !writable_const.is_empty() || !writable_tables.is_empty() {
        bits |= EFFECT_MEM_WRITE;
    }
    if *has_world_token {
        bits |= EFFECT_WORLD_TOKEN;
    }
    bits
}

fn mem_region_world_bit(rc: MemRegionClass) -> u32 {
    match rc {
        MemRegionClass::Ram => 0,
        MemRegionClass::MmioVolatile => EFFECT_WORLD_TOKEN,
    }
}

fn flat_entry_pre_bits(
    has_readable: bool,
    has_writable: bool,
    has_world_token: bool,
) -> u32 {
    let mut bits: u32 = 0;
    if has_readable {
        bits |= EFFECT_MEM_READ;
    }
    if has_writable {
        bits |= EFFECT_MEM_WRITE;
    }
    if has_world_token {
        bits |= EFFECT_WORLD_TOKEN;
    }
    bits
}

fn node_direct_effect_bits(node: &FlatDagNode) -> u32 {
    match node {
        FlatDagNode::SwLoad { rc, width: _, dst: _, base: _, idx: _ }
        | FlatDagNode::SwLoadBE { rc, width: _, dst: _, base: _, idx: _ } => {
            EFFECT_MEM_READ | mem_region_world_bit(*rc)
        }
        FlatDagNode::SwStore { rc, width: _, base: _, idx: _, val: _ }
        | FlatDagNode::SwStoreBE { rc, width: _, base: _, idx: _, val: _ } => {
            EFFECT_MEM_WRITE | mem_region_world_bit(*rc)
        }
        FlatDagNode::SwCall { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | FlatDagNode::SwCallSW { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | FlatDagNode::SwCallee {
            callee_idx: _, depth: _, arity: _, static_stack_bytes: _,
            ssa_blake3: _, raw_text_blake3: _, entry_pre: _,
        }
        | FlatDagNode::SwImport {
            callee_idx: _, depth: _, arity: _, static_stack_bytes: _, import_id: _, entry_pre: _,
        } => EFFECT_CALL_SW,
        FlatDagNode::SwBuiltinCallee {
            callee_idx: _, arity: _, static_stack_bytes: _, builtin_kind,
            ssa_blake3: _, raw_text_blake3: _,
        } => builtin_callee_effect_bits(*builtin_kind),
        FlatDagNode::SwForLoop { count_slot: _, iter_slot: _, body: _ } => EFFECT_BOUNDED_LOOP,
        FlatDagNode::SwIfNz { cond: _, then_body: _, else_body: _ }
        | FlatDagNode::SwBreakIf { cond_slot: _ } => EFFECT_BRANCH,
        FlatDagNode::SwEntryPre {
            readable_const, writable_const, readable_slices, writable_tables,
            arg_bounds: _, has_world_token,
        } => flat_entry_pre_bits(
            !readable_const.is_empty() || !readable_slices.is_empty(),
            !writable_const.is_empty() || !writable_tables.is_empty(),
            *has_world_token,
        ),
        FlatDagNode::StoreWorldProgRoot {
            arity: _, num_slots: _, frame_bytes: _, ret_slot: _, body: _, entry_pre: _,
            callees, sw_callees, sw_imports,
        } => {
            if !callees.is_empty() || !sw_callees.is_empty() || !sw_imports.is_empty() {
                EFFECT_CALL_SW
            } else {
                EFFECT_PURE
            }
        }
        FlatDagNode::SwNop
        | FlatDagNode::SwSetConst { dst: _, imm: _ }
        | FlatDagNode::SwCopy { dst: _, src: _ }
        | FlatDagNode::SwBinOp { op: _, dst: _, lhs: _, rhs: _ }
        | FlatDagNode::SwPair { first: _, second: _ }
        | FlatDagNode::ExprDeBruijn(_)
        | FlatDagNode::ExprImm(_)
        | FlatDagNode::ExprVar(_)
        | FlatDagNode::ExprFieldRef { base: _, field: _ }
        | FlatDagNode::ExprBinOp { op: _, lhs: _, rhs: _ }
        | FlatDagNode::ExprBitNot(_)
        | FlatDagNode::PredBool(_)
        | FlatDagNode::PredCmp { op: _, lhs: _, rhs: _ }
        | FlatDagNode::PredNot(_)
        | FlatDagNode::PredAnd(_)
        | FlatDagNode::PredOr(_)
        | FlatDagNode::RefinedTypeRoot { base_prim: _, pred: _ } => EFFECT_PURE,
    }
}

const fn classify_static_ct_level(direct_effects: EffectMask) -> StaticCtLevel {
    let raw = direct_effects.raw();
    if (raw & EFFECT_CALL_SW) != 0 {
        StaticCtLevel::Ct0Unclassified
    } else if (raw & (EFFECT_BRANCH | EFFECT_BOUNDED_LOOP)) != 0 {
        StaticCtLevel::Ct1BoundedStructured
    } else {
        StaticCtLevel::Ct2BranchAndLoopFree
    }
}

fn compute_direct_profile_digest(
    dag_root: &Blake3Hex32,
    direct_effects: EffectMask,
    static_ct_level: StaticCtLevel,
) -> Blake3Hex32 {
    let mut hasher = blake3::Hasher::new();
    hasher.update(UCM_EFFECTS_DOMAIN_V1);
    hasher.update(dag_root.as_bytes());
    hasher.update(&direct_effects.raw().to_le_bytes());
    hasher.update(&[static_ct_level.as_u8()]);
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

struct TransitiveDigestInput<'a> {
    term_path: &'a str,
    dag_blob: &'a Blake3Hex32,
    dag_root: &'a Blake3Hex32,
    direct_effects: EffectMask,
    transitive_effects: EffectMask,
    direct_ct_level: StaticCtLevel,
    static_ct_level: StaticCtLevel,
    callee_chain_count: usize,
    callee_paths: &'a [String],
    callee_dag_roots: &'a [Blake3Hex32],
}

fn compute_transitive_profile_digest(input: &TransitiveDigestInput<'_>) -> Blake3Hex32 {
    let TransitiveDigestInput {
        term_path,
        dag_blob,
        dag_root,
        direct_effects,
        transitive_effects,
        direct_ct_level,
        static_ct_level,
        callee_chain_count,
        callee_paths,
        callee_dag_roots,
    } = input;
    let mut hasher = blake3::Hasher::new();
    hasher.update(UCM_TRANSITIVE_EFFECTS_DOMAIN_V1);
    hasher.update(&(term_path.len() as u64).to_le_bytes());
    hasher.update(term_path.as_bytes());
    hasher.update(dag_blob.as_bytes());
    hasher.update(dag_root.as_bytes());
    hasher.update(&direct_effects.raw().to_le_bytes());
    hasher.update(&transitive_effects.raw().to_le_bytes());
    hasher.update(&[direct_ct_level.as_u8()]);
    hasher.update(&[static_ct_level.as_u8()]);
    hasher.update(&(*callee_chain_count as u64).to_le_bytes());
    hasher.update(&(callee_paths.len() as u64).to_le_bytes());
    for path in *callee_paths {
        hasher.update(&(path.len() as u64).to_le_bytes());
        hasher.update(path.as_bytes());
    }
    hasher.update(&(callee_dag_roots.len() as u64).to_le_bytes());
    for root in *callee_dag_roots {
        hasher.update(root.as_bytes());
    }
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

#[derive(Clone, Debug)]
struct CachedTermAnalysis {
    derived: DerivedEffectProfile,
    canonical_ssa_blake3: Blake3Hex32,
    required_sw_callee_hashes: Vec<Blake3Hex32>,
    required_sw_import_ids: Vec<Blake3Hex32>,
}

fn parse_blake3_hex32(raw: &str) -> Result<Blake3Hex32, StoreError> {
    Blake3Hex32::parse_hex(raw).map_err(|err| StoreError::Storage(err.to_string()))
}

fn load_and_derive_cached<S: SlotStoragePort>(
    store: &S,
    binding: &TermBinding,
    cache: &mut BTreeMap<(Blake3Hex32, Blake3Hex32), CachedTermAnalysis>,
) -> Result<CachedTermAnalysis, StoreError> {
    let key = (binding.dag_blob.clone(), binding.dag_root.clone());
    if let Some(existing) = cache.get(&key) {
        return Ok(existing.clone());
    }
    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex())
        .map_err(|err| StoreError::Storage(err.to_string()))?;
    let arena = get_flat_dag(store, &binding.dag_blob, expected_root)?;
    let (derived, prog) = derive_nfd1_effect_profile_with_prog(&arena)?;
    let canonical_ssa_hex = prog.canonical_ssa_blake3().map_err(|err| {
        effects_err(
            E_UCM_EFFECT_UNSUPPORTED_ROOT,
            format!("failed computing canonical_ssa_blake3 from NFD1: {err}"),
        )
    })?;
    let canonical_ssa_blake3 = parse_blake3_hex32(canonical_ssa_hex.as_str())?;

    let mut required_sw_callee_hashes: Vec<Blake3Hex32> = Vec::new();
    for sw_callee in &prog.sw_callees {
        if required_sw_callee_hashes.len() >= MAX_FLAT_DAG_NODES {
            return Err(effects_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("NFD1 sw_callees count exceeds {MAX_FLAT_DAG_NODES}"),
            ));
        }
        required_sw_callee_hashes.push(parse_blake3_hex32(sw_callee.ssa_blake3.as_str())?);
    }

    let mut required_sw_import_ids: Vec<Blake3Hex32> = Vec::new();
    for sw_import in &prog.sw_imports {
        if required_sw_import_ids.len() >= MAX_FLAT_DAG_NODES {
            return Err(effects_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("NFD1 sw_imports count exceeds {MAX_FLAT_DAG_NODES}"),
            ));
        }
        required_sw_import_ids.push(parse_blake3_hex32(sw_import.import_id_hex.as_str())?);
    }

    let analysis = CachedTermAnalysis {
        derived,
        canonical_ssa_blake3,
        required_sw_callee_hashes,
        required_sw_import_ids,
    };
    cache.insert(key, analysis.clone());
    Ok(analysis)
}

fn build_terms_by_root_index(
    snap: &NamespaceSnapshot,
) -> BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>> {
    let mut by_root: BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>> = BTreeMap::new();
    for (path, binding) in &snap.terms {
        by_root
            .entry(&binding.dag_root)
            .or_default()
            .push((path.as_str(), binding));
    }
    by_root
}

fn verify_binding_sw_links<S: SlotStoragePort>(
    store: &S,
    by_root: &BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>>,
    caller_path: &str,
    caller_binding: &TermBinding,
    caller_analysis: &CachedTermAnalysis,
    cache: &mut BTreeMap<(Blake3Hex32, Blake3Hex32), CachedTermAnalysis>,
) -> Result<(), StoreError> {
    if caller_analysis.required_sw_callee_hashes.is_empty()
        && caller_analysis.required_sw_import_ids.is_empty()
    {
        return Ok(());
    }

    let mut resolved_ssa_hashes: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut resolved_import_ids: BTreeSet<Blake3Hex32> = BTreeSet::new();

    for callee_root in &caller_binding.callee_roots {
        let matching_bindings = match by_root.get(callee_root) {
            Some(list) if !list.is_empty() => list,
            Some(_) | None => {
                return Err(effects_err(
                    E_UCM_CALLEE_NOT_FOUND,
                    format!(
                        "callee root `{}` referenced by `{caller_path}` is not bound in namespace snapshot",
                        callee_root.to_hex()
                    ),
                ));
            }
        };
        for &(_callee_path, callee_binding) in matching_bindings {
            let callee_analysis = load_and_derive_cached(store, callee_binding, cache)?;
            resolved_ssa_hashes.insert(callee_analysis.canonical_ssa_blake3.clone());
            resolved_import_ids.insert(callee_binding.dag_root.clone());
            resolved_import_ids.insert(callee_binding.dag_blob.clone());
            resolved_import_ids.insert(callee_analysis.canonical_ssa_blake3);
        }
    }

    for req_ssa in &caller_analysis.required_sw_callee_hashes {
        if !resolved_ssa_hashes.contains(req_ssa) {
            return Err(effects_err(
                E_UCM_UNLINKED_SW_CALLEE,
                format!(
                    "term `{caller_path}` invokes NFD1 sw_callee `{}` not backed by binding.callee_roots",
                    req_ssa.to_hex()
                ),
            ));
        }
    }

    for req_imp in &caller_analysis.required_sw_import_ids {
        if !resolved_import_ids.contains(req_imp) {
            return Err(effects_err(
                E_UCM_UNLINKED_SW_CALLEE,
                format!(
                    "term `{caller_path}` invokes NFD1 sw_import `{}` not backed by binding.callee_roots",
                    req_imp.to_hex()
                ),
            ));
        }
    }

    Ok(())
}

fn enqueue_callee_roots<'a>(
    by_root: &BTreeMap<&Blake3Hex32, Vec<(&'a str, &'a TermBinding)>>,
    caller_path: &str,
    callee_roots: &[Blake3Hex32],
    enqueued_paths: &mut BTreeSet<String>,
    queue: &mut VecDeque<(&'a str, &'a TermBinding)>,
) -> Result<(), StoreError> {
    for callee_root in callee_roots {
        let matching_bindings = match by_root.get(callee_root) {
            Some(list) if !list.is_empty() => list,
            Some(_) | None => {
                return Err(effects_err(
                    E_UCM_CALLEE_NOT_FOUND,
                    format!(
                        "callee root `{}` referenced by `{caller_path}` is not bound in namespace snapshot",
                        callee_root.to_hex()
                    ),
                ));
            }
        };
        for &(callee_path, callee_binding) in matching_bindings {
            if enqueued_paths.insert(callee_path.to_string()) {
                if queue.len() >= MAX_UCM_TERMS {
                    return Err(effects_err(
                        E_UCM_CAPACITY_EXCEEDED,
                        format!("transitive effect BFS queue exceeded {MAX_UCM_TERMS} terms"),
                    ));
                }
                queue.push_back((callee_path, callee_binding));
            }
        }
    }
    Ok(())
}

struct CalleeClosureAcc {
    transitive_effects: EffectMask,
    min_ct: StaticCtLevel,
    callee_chain_count: usize,
    callee_paths: Vec<String>,
    callee_dag_roots: Vec<Blake3Hex32>,
    advisory_role_bits: u32,
}

struct ClosureRootSeed<'a> {
    root_path: &'a str,
    root_binding: &'a TermBinding,
    direct_effects: EffectMask,
    direct_ct: StaticCtLevel,
    root_advisory_bits: u32,
}

fn traverse_callee_closure<S: SlotStoragePort>(
    store: &S,
    by_root: &BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>>,
    seed: &ClosureRootSeed<'_>,
    cache: &mut BTreeMap<(Blake3Hex32, Blake3Hex32), CachedTermAnalysis>,
) -> Result<CalleeClosureAcc, StoreError> {
    let ClosureRootSeed {
        root_path,
        root_binding,
        direct_effects,
        direct_ct,
        root_advisory_bits,
    } = *seed;
    let mut transitive_effects = direct_effects;
    let mut min_ct = direct_ct;
    let mut advisory_role_bits = root_advisory_bits;

    let mut enqueued_paths: BTreeSet<String> = BTreeSet::new();
    enqueued_paths.insert(root_path.to_string());
    let mut queue: VecDeque<(&str, &TermBinding)> = VecDeque::new();
    enqueue_callee_roots(by_root, root_path, &root_binding.callee_roots, &mut enqueued_paths, &mut queue)?;

    let mut callee_paths_set: BTreeSet<String> = BTreeSet::new();
    let mut callee_dag_roots_set: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut steps: usize = 0;

    while let Some((callee_path, callee_binding)) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_UCM_TRAVERSAL_STEPS {
            return Err(effects_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("transitive effect BFS exceeded {MAX_UCM_TRAVERSAL_STEPS} steps"),
            ));
        }
        let callee_analysis = load_and_derive_cached(store, callee_binding, cache)?;
        verify_binding_sw_links(store, by_root, callee_path, callee_binding, &callee_analysis, cache)?;
        transitive_effects = transitive_effects.union(callee_analysis.derived.direct_effects());
        min_ct = min_ct.min_level(callee_analysis.derived.static_ct_class());
        advisory_role_bits |= binding_advisory_role_bits(callee_path, &callee_binding.doc_summary);
        callee_paths_set.insert(callee_path.to_string());
        callee_dag_roots_set.insert(callee_binding.dag_root.clone());
        enqueue_callee_roots(by_root, callee_path, &callee_binding.callee_roots, &mut enqueued_paths, &mut queue)?;
    }

    let callee_dag_roots: Vec<Blake3Hex32> = callee_dag_roots_set.into_iter().collect();
    let callee_chain_count = callee_dag_roots.len();
    Ok(CalleeClosureAcc {
        transitive_effects,
        min_ct,
        callee_chain_count,
        callee_paths: callee_paths_set.into_iter().collect(),
        callee_dag_roots,
        advisory_role_bits,
    })
}

fn assemble_transitive_profile(
    term_path: &str,
    root_binding: &TermBinding,
    root_derived: &DerivedEffectProfile,
    closure: CalleeClosureAcc,
) -> TransitiveEffectProfile {
    let direct_effects = root_derived.direct_effects();
    let direct_ct = root_derived.static_ct_class();
    let profile_digest = compute_transitive_profile_digest(&TransitiveDigestInput {
        term_path,
        dag_blob: &root_binding.dag_blob,
        dag_root: root_derived.dag_root(),
        direct_effects,
        transitive_effects: closure.transitive_effects,
        direct_ct_level: direct_ct,
        static_ct_level: closure.min_ct,
        callee_chain_count: closure.callee_chain_count,
        callee_paths: closure.callee_paths.as_slice(),
        callee_dag_roots: closure.callee_dag_roots.as_slice(),
    });
    TransitiveEffectProfile {
        term_path: term_path.to_string(),
        dag_blob: root_binding.dag_blob.clone(),
        dag_root: root_derived.dag_root().clone(),
        direct_effects,
        transitive_effects: closure.transitive_effects,
        direct_ct_level: direct_ct,
        static_ct_level: closure.min_ct,
        callee_chain_count: closure.callee_chain_count,
        callee_paths: closure.callee_paths,
        advisory_role_hints: advisory_role_bits_to_labels(closure.advisory_role_bits),
        node_count: root_derived.node_count(),
        arity: root_derived.arity(),
        profile_digest,
        execution_admitted: false,
    }
}

fn compute_transitive_term_effects_with_cache<S: SlotStoragePort>(
    store: &S,
    snap: &NamespaceSnapshot,
    by_root: &BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>>,
    parsed_path: &UcmPath,
    cache: &mut BTreeMap<(Blake3Hex32, Blake3Hex32), CachedTermAnalysis>,
) -> Result<TransitiveEffectProfile, StoreError> {
    let root_binding = match snap.terms.get(parsed_path.as_str()) {
        Some(b) => b,
        None => {
            return Err(effects_err(
                E_UCM_TERM_NOT_FOUND,
                format!("term `{}` not found in namespace snapshot", parsed_path.as_str()),
            ));
        }
    };

    let root_analysis = load_and_derive_cached(store, root_binding, cache)?;
    verify_binding_sw_links(
        store,
        by_root,
        parsed_path.as_str(),
        root_binding,
        &root_analysis,
        cache,
    )?;
    let seed = ClosureRootSeed {
        root_path: parsed_path.as_str(),
        root_binding,
        direct_effects: root_analysis.derived.direct_effects(),
        direct_ct: root_analysis.derived.static_ct_class(),
        root_advisory_bits: binding_advisory_role_bits(
            parsed_path.as_str(),
            &root_binding.doc_summary,
        ),
    };
    let closure = traverse_callee_closure(store, by_root, &seed, cache)?;
    Ok(assemble_transitive_profile(
        parsed_path.as_str(),
        root_binding,
        &root_analysis.derived,
        closure,
    ))
}

/// Compute the cycle-safe transitive capability & static constant-time profile for `term_path`
/// inside `snap`, fetching and verifying every reachable `NFD1` blob in `store`.
pub fn compute_transitive_term_effects<S: SlotStoragePort>(
    store: &S,
    snap: &NamespaceSnapshot,
    term_path: &str,
) -> Result<TransitiveEffectProfile, StoreError> {
    snap.validate()?;
    let parsed_path = UcmPath::parse(term_path)?;
    let by_root = build_terms_by_root_index(snap);
    let mut cache: BTreeMap<(Blake3Hex32, Blake3Hex32), CachedTermAnalysis> = BTreeMap::new();
    compute_transitive_term_effects_with_cache(store, snap, &by_root, &parsed_path, &mut cache)
}

fn check_effects_and_ct(
    subject: &str,
    observed_effects: EffectMask,
    observed_ct: u8,
    allowed_budget: EffectMask,
    min_ct_level: u8,
) -> Result<(), StoreError> {
    let _ = StaticCtLevel::from_u8(min_ct_level)?;
    if !observed_effects.is_subset_of(allowed_budget) {
        let forbidden = observed_effects.difference(allowed_budget);
        return Err(effects_err(
            E_UCM_CAPABILITY_EXCEEDED,
            format!(
                "{subject} requires forbidden capabilities [{}] exceeding allowed budget [{}]",
                forbidden.to_labels().join(", "),
                allowed_budget.to_labels().join(", ")
            ),
        ));
    }
    if observed_ct < min_ct_level {
        return Err(effects_err(
            E_UCM_CT_LEVEL_BELOW_MIN,
            format!(
                "{subject} has static ct_level {observed_ct}, below required minimum {min_ct_level}"
            ),
        ));
    }
    Ok(())
}

/// Verify fail-closed that a transitive term profile stays within `allowed_budget` and meets
/// `min_ct_level` (`0..=2`).
pub fn verify_capability_budget(
    profile: &TransitiveEffectProfile,
    allowed_budget: EffectMask,
    min_ct_level: u8,
) -> Result<(), StoreError> {
    check_effects_and_ct(
        profile.term_path(),
        profile.transitive_effects(),
        profile.static_ct_level(),
        allowed_budget,
        min_ct_level,
    )
}

/// Verify fail-closed that a single-arena [`DerivedEffectProfile`] stays within `allowed_budget`
/// and meets `min_ct_level` (`0..=2`).
pub fn verify_direct_capability_budget(
    profile: &DerivedEffectProfile,
    allowed_budget: EffectMask,
    min_ct_level: u8,
) -> Result<(), StoreError> {
    check_effects_and_ct(
        &profile.dag_root().to_hex(),
        profile.direct_effects(),
        profile.static_ct_level(),
        allowed_budget,
        min_ct_level,
    )
}

fn validate_effect_query(query: &EffectQuery) -> Result<(), StoreError> {
    let EffectQuery {
        filter_mode: _,
        min_ct_level,
        path_prefix,
    } = query;
    if let Some(level) = min_ct_level {
        let _ = StaticCtLevel::from_u8(*level)?;
    }
    if let Some(ref prefix) = path_prefix {
        if prefix.is_empty()
            || prefix.len() > MAX_UCM_PATH_BYTES
            || !prefix
                .bytes()
                .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.'))
        {
            return Err(effects_err(
                E_UCM_INVALID_EFFECT_QUERY,
                format!("invalid effect query path prefix `{prefix}`"),
            ));
        }
    }
    Ok(())
}

/// Deterministically query all terms in `snap` matching `query` by derived transitive capabilities,
/// minimum static constant-time level, and optional path prefix.
///
/// Results are returned in canonical lexicographical path order.
pub fn find_terms_by_effects<S: SlotStoragePort>(
    store: &S,
    snap: &NamespaceSnapshot,
    query: &EffectQuery,
) -> Result<Vec<TermEffectSummary>, StoreError> {
    snap.validate()?;
    validate_effect_query(query)?;

    let EffectQuery {
        filter_mode,
        min_ct_level,
        path_prefix,
    } = query;

    let by_root = build_terms_by_root_index(snap);
    let mut cache: BTreeMap<(Blake3Hex32, Blake3Hex32), CachedTermAnalysis> = BTreeMap::new();
    let mut out: Vec<TermEffectSummary> = Vec::new();

    for path in snap.terms.keys() {
        if let Some(ref prefix) = path_prefix {
            if !path.starts_with(prefix.as_str()) {
                continue;
            }
        }
        let parsed_path = UcmPath::parse(path)?;
        let profile = compute_transitive_term_effects_with_cache(
            store,
            snap,
            &by_root,
            &parsed_path,
            &mut cache,
        )?;
        let effect_ok = match filter_mode {
            EffectFilterMode::Any => true,
            EffectFilterMode::PureOnly => profile.transitive_effects().is_pure(),
            EffectFilterMode::WithinBudget(budget) => {
                profile.transitive_effects().is_subset_of(*budget)
            }
        };
        if !effect_ok {
            continue;
        }
        if let Some(min_ct) = min_ct_level {
            if profile.static_ct_level() < *min_ct {
                continue;
            }
        }
        if out.len() >= MAX_UCM_TERMS {
            return Err(effects_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("find_terms_by_effects result cap {MAX_UCM_TERMS} exceeded"),
            ));
        }
        out.push(TermEffectSummary { profile });
    }
    Ok(out)
}
