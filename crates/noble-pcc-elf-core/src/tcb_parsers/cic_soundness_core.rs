//! Verus-verified `#![no_std]` CIC Typing Soundness & Admission-Monitor Meta-Property Core.
//!
//! Formalizes five foundational meta-properties of Noble's `#![no_std]` Lean 4.35 CIC proof
//! checker and `ByteArrayRef` admission reference monitor in pure Verus (`--no-cheating`),
//! with ZERO caller-assertable trust booleans:
//! 1. **Universe level well-foundedness & strict monotonicity** (`spec_univ_lt`,
//!    `lemma_univ_lt_irrefl`, `lemma_univ_lt_trans`, `spec_imax_sound`,
//!    `lemma_univ_succ_strict_lt`, `check_univ_strict_succ_and_imax`): evaluates actual
//!    closed `LevelNode` DAG entries at `base_idx` / `succ_idx` inside `levels: &[LevelNode]`.
//! 2. **Definitional equality equivalence relation** (`spec_defeq_refl`, `spec_defeq_symm`,
//!    `spec_defeq_trans`, constructive normal-form equivalence `lemma_nf_defeq_is_equivalence`).
//! 3. **Pi-application domain matching & codomain substitution soundness**
//!    (`check_pi_app_domain_match`, sealed `VerifiedPiAppWitness`, negative-control refutations):
//!    structurally inspects `CicExprNode` / `CicTypeTag` arena nodes for Pi tag, domain equality,
//!    de Bruijn codomain substitution `B[a/0]`, and `Sort` typing.
//! 4. **Environment monotonicity for closed-term typing** (`check_env_fresh_extension`,
//!    `lemma_env_extension_preserves_typing`: appending fresh declarations preserves existing
//!    declaration uniqueness and closed-term typing judgments without shadowing).
//! 5. **End-to-end `ByteArrayRef` code-binding completeness**
//!    (`verify_cic_bytearray_ref_admission`, `lemma_cic_bytearray_ref_admission_complete`):
//!    verifies structural root declaration, environment freshness, constant-reference closure,
//!    permitted Lean 4.35 axiom names, and real BLAKE3-256 hashing over `code_bytes` via
//!    `bytearray_reflect_core::verify_bytearray_ref_binding_from_slice`.
//!
//! Single-source design: zero `unsafe`, zero `#[allow]`, zero `#[cfg(test)]`, zero `..`
//! struct wildcards, zero external dependencies, zero heap allocation.

use crate::lean_kernel_ind_core::{classify_permitted_axiom_name, PermittedAxiomKind};
use crate::lean_kernel_level_core::{LevelNode, LevelNodeKind};
use crate::tcb_parsers::bytearray_reflect_core::{
    parse_bytearray_ref_hex32, verify_bytearray_ref_binding_from_slice, ByteArrayRefBindingWitness,
    CoreByteArrayReflectError, BYTEARRAY_REF_MAX_CODE_BYTES,
};

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_ind_core::spec_permitted_axiom_kind;
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::{
    spec_eval_level, spec_imax, spec_layered_get, spec_layered_len, spec_level_dag_wf, spec_max,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_whnf_core::spec_def_eq_is_equivalence;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::bytearray_reflect_core::{
    spec_bytearray_ref_valid, spec_hex_pair_byte, spec_is_valid_hex64, spec_witness_blake3_digest,
    spec_witness_code_len, spec_witness_digest_matched, spec_witness_digest_nonzero,
    spec_witness_length_matched, BYTEARRAY_REF_DIGEST_LEN,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::option_b_dag_core::spec_digest32_nonzero;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Permitted Lean 4.35 axiom bitmask (`0x07`: `propext | Classical.choice | Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_SOUNDNESS_PERMITTED_AXIOM_MASK: u32 = 0x07u32;

/// Maximum permitted universe level depth in soundness checks (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_SOUNDNESS_MAX_UNIV_DEPTH: u32 = 64u32;

/// Maximum permitted level DAG length in stack-allocated ground evaluation (`65`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_SOUNDNESS_MAX_LEVEL_NODES: usize = 65usize;

/// Maximum structural recursion fuel for CIC expression equality and substitution checks (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_SOUNDNESS_MAX_STRUCT_FUEL: u32 = 32u32;

/// Maximum permitted declaration count in a checked environment slice (`1_048_576`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CIC_SOUNDNESS_MAX_ENV_DECLS: usize = 1_048_576usize;

/// Closed fail-closed error enum for CIC soundness & admission-monitor checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicSoundnessError {
    InvalidUniverseNode,
    UniverseDepthExceeded,
    NotPiType,
    PiDomainMismatch,
    CodomainSubstInvalid,
    CodomainSortInvalid,
    EnvTooLarge,
    EnvShadowsExistingDecl,
    NonMonomorphicRoot,
    ByteArrayRefNotReferenced,
    ForbiddenSorryAxiom,
    ForbiddenNativeAxiom,
    UnpermittedAxiomMask,
    ZeroCodeDigest,
    CodeLengthExceeded,
    CodeLengthMismatch,
    CodeDigestMismatch,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CicSoundnessError {
    /// Stable diagnostic error code string.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            CicSoundnessError::InvalidUniverseNode => "E_CIC_SOUND_INVALID_UNIV_NODE",
            CicSoundnessError::UniverseDepthExceeded => "E_CIC_SOUND_UNIV_DEPTH_EXCEEDED",
            CicSoundnessError::NotPiType => "E_CIC_SOUND_NOT_PI_TYPE",
            CicSoundnessError::PiDomainMismatch => "E_CIC_SOUND_PI_DOMAIN_MISMATCH",
            CicSoundnessError::CodomainSubstInvalid => "E_CIC_SOUND_CODOMAIN_SUBST_INVALID",
            CicSoundnessError::CodomainSortInvalid => "E_CIC_SOUND_CODOMAIN_SORT_INVALID",
            CicSoundnessError::EnvTooLarge => "E_CIC_SOUND_ENV_TOO_LARGE",
            CicSoundnessError::EnvShadowsExistingDecl => "E_CIC_SOUND_ENV_SHADOWS_DECL",
            CicSoundnessError::NonMonomorphicRoot => "E_CIC_SOUND_NON_MONOMORPHIC_ROOT",
            CicSoundnessError::ByteArrayRefNotReferenced => {
                "E_CIC_SOUND_BYTEARRAY_REF_NOT_REFERENCED"
            }
            CicSoundnessError::ForbiddenSorryAxiom => "E_CIC_SOUND_FORBIDDEN_SORRY_AXIOM",
            CicSoundnessError::ForbiddenNativeAxiom => "E_CIC_SOUND_FORBIDDEN_NATIVE_AXIOM",
            CicSoundnessError::UnpermittedAxiomMask => "E_CIC_SOUND_UNPERMITTED_AXIOM_MASK",
            CicSoundnessError::ZeroCodeDigest => "E_CIC_SOUND_ZERO_CODE_DIGEST",
            CicSoundnessError::CodeLengthExceeded => "E_CIC_SOUND_CODE_LEN_EXCEEDED",
            CicSoundnessError::CodeLengthMismatch => "E_CIC_SOUND_CODE_LEN_MISMATCH",
            CicSoundnessError::CodeDigestMismatch => "E_CIC_SOUND_CODE_DIGEST_MISMATCH",
        }
    }
}

/// Closed CIC expression/type constructor tag for structural Pi-application validation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicTypeTag {
    Sort,
    Const,
    BVar,
    App,
    Lam,
    Pi,
}

/// Structured POD CIC expression/type arena node (`#![no_std]`, zero heap).
///
/// Field semantics by `tag`:
/// - `Sort`: `a` = universe level (`<= CIC_SOUNDNESS_MAX_UNIV_DEPTH`), `b == 0`
/// - `Const`: `a` = canonical declaration ID, `b` = universe instantiation digest tag
/// - `BVar`: `a` = de Bruijn index, `b == 0`
/// - `App`: `a` = function expression ID, `b` = argument expression ID
/// - `Lam`: `a` = binder domain type ID, `b` = lambda body expression ID
/// - `Pi`: `a` = domain type ID (`A`), `b` = codomain type ID (`B`)
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicExprNode {
    pub tag: CicTypeTag,
    pub a: u32,
    pub b: u32,
}

/// Structured POD descriptor for a Pi-application type-checking obligation (`f a : B[a/0]`).
/// Contains ZERO caller-assertable trust booleans: every check is performed structurally on
/// the `CicExprNode` arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PiAppCheckInput {
    pub fn_expr_id: u32,
    pub fn_ty_id: u32,
    pub arg_expr_id: u32,
    pub arg_ty_id: u32,
    pub subst_cod_ty_id: u32,
    pub subst_cod_sort_ty_id: u32,
}

/// Closed declaration kind enum for structural environment & root-theorem checking.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CicDeclKind {
    Theorem,
    Definition,
    Axiom,
    Inductive,
}

/// POD declaration metadata record used for environment monotonicity & root admission proofs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicTypingDecl {
    pub decl_id: u32,
    pub type_expr_id: u32,
    pub level_param_count: u32,
    pub kind: CicDeclKind,
}

/// Non-forgeable private-field witness minted ONLY by [`check_pi_app_domain_match`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_soundness_core::VerifiedPiAppWitness;
/// let _forged = VerifiedPiAppWitness {
///     fn_expr_id: 1,
///     arg_expr_id: 2,
///     pi_dom_ty_id: 3,
///     arg_ty_id: 3,
///     subst_cod_ty_id: 4,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_soundness_core::VerifiedPiAppWitness;
/// fn read_priv(w: &VerifiedPiAppWitness) -> u32 {
///     w.subst_cod_ty_id
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPiAppWitness {
    fn_expr_id: u32,
    arg_expr_id: u32,
    pi_dom_ty_id: u32,
    arg_ty_id: u32,
    subst_cod_ty_id: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPiAppWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pi_app_witness_fn_id(*self))
    )]
    pub const fn fn_expr_id(&self) -> u32 {
        self.fn_expr_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pi_app_witness_arg_id(*self))
    )]
    pub const fn arg_expr_id(&self) -> u32 {
        self.arg_expr_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pi_app_witness_dom_ty(*self))
    )]
    pub const fn pi_dom_ty_id(&self) -> u32 {
        self.pi_dom_ty_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pi_app_witness_arg_ty(*self))
    )]
    pub const fn arg_ty_id(&self) -> u32 {
        self.arg_ty_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_pi_app_witness_subst_cod_ty(*self))
    )]
    pub const fn subst_cod_ty_id(&self) -> u32 {
        self.subst_cod_ty_id
    }
}

/// Non-forgeable private-field witness minted ONLY by [`check_env_fresh_extension`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_soundness_core::VerifiedEnvExtensionWitness;
/// let _forged = VerifiedEnvExtensionWitness {
///     base_len: 10,
///     fresh_decl_id: 99,
///     new_len: 11,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedEnvExtensionWitness {
    base_len: usize,
    fresh_decl_id: u32,
    new_len: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedEnvExtensionWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_ext_witness_base_len(*self))
    )]
    pub const fn base_len(&self) -> usize {
        self.base_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_ext_witness_fresh_id(*self))
    )]
    pub const fn fresh_decl_id(&self) -> u32 {
        self.fresh_decl_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_env_ext_witness_new_len(*self))
    )]
    pub const fn new_len(&self) -> usize {
        self.new_len
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cic_bytearray_ref_admission`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_soundness_core::VerifiedCicByteArrayAdmissionWitness;
/// let _forged = VerifiedCicByteArrayAdmissionWitness {
///     code_len: 4096,
///     code_digest: [0x5Au8; 32],
///     observed_axiom_mask: 0x07,
///     root_is_monomorphic_thm: true,
///     bytearray_ref_bound: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cic_soundness_core::VerifiedCicByteArrayAdmissionWitness;
/// fn leak_digest(w: &VerifiedCicByteArrayAdmissionWitness) -> [u8; 32] {
///     w.code_digest
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCicByteArrayAdmissionWitness {
    code_len: u64,
    code_digest: [u8; 32],
    observed_axiom_mask: u32,
    root_is_monomorphic_thm: bool,
    bytearray_ref_bound: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCicByteArrayAdmissionWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ba_admit_witness_code_len(*self))
    )]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ba_admit_witness_code_digest(*self))
    )]
    pub const fn code_digest(&self) -> [u8; 32] {
        self.code_digest
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ba_admit_witness_axiom_mask(*self))
    )]
    pub const fn observed_axiom_mask(&self) -> u32 {
        self.observed_axiom_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ba_admit_witness_mono_thm(*self))
    )]
    pub const fn root_is_monomorphic_thm(&self) -> bool {
        self.root_is_monomorphic_thm
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_ba_admit_witness_bound(*self))
    )]
    pub const fn bytearray_ref_bound(&self) -> bool {
        self.bytearray_ref_bound
    }
}

#[cfg(verus_keep_ghost)]
verus! {

// ---- Ghost accessors for private-field witnesses ----

pub closed spec fn spec_pi_app_witness_fn_id(w: VerifiedPiAppWitness) -> u32 {
    w.fn_expr_id
}

pub closed spec fn spec_pi_app_witness_arg_id(w: VerifiedPiAppWitness) -> u32 {
    w.arg_expr_id
}

pub closed spec fn spec_pi_app_witness_dom_ty(w: VerifiedPiAppWitness) -> u32 {
    w.pi_dom_ty_id
}

pub closed spec fn spec_pi_app_witness_arg_ty(w: VerifiedPiAppWitness) -> u32 {
    w.arg_ty_id
}

pub closed spec fn spec_pi_app_witness_subst_cod_ty(w: VerifiedPiAppWitness) -> u32 {
    w.subst_cod_ty_id
}

pub closed spec fn spec_env_ext_witness_base_len(w: VerifiedEnvExtensionWitness) -> usize {
    w.base_len
}

pub closed spec fn spec_env_ext_witness_fresh_id(w: VerifiedEnvExtensionWitness) -> u32 {
    w.fresh_decl_id
}

pub closed spec fn spec_env_ext_witness_new_len(w: VerifiedEnvExtensionWitness) -> usize {
    w.new_len
}

pub closed spec fn spec_ba_admit_witness_code_len(w: VerifiedCicByteArrayAdmissionWitness) -> u64 {
    w.code_len
}

pub closed spec fn spec_ba_admit_witness_code_digest(
    w: VerifiedCicByteArrayAdmissionWitness,
) -> [u8; 32] {
    w.code_digest
}

pub closed spec fn spec_ba_admit_witness_axiom_mask(
    w: VerifiedCicByteArrayAdmissionWitness,
) -> u32 {
    w.observed_axiom_mask
}

pub closed spec fn spec_ba_admit_witness_mono_thm(w: VerifiedCicByteArrayAdmissionWitness) -> bool {
    w.root_is_monomorphic_thm
}

pub closed spec fn spec_ba_admit_witness_bound(w: VerifiedCicByteArrayAdmissionWitness) -> bool {
    w.bytearray_ref_bound
}

// ============================================================================
// 1. Universe Level Well-Foundedness, Strict Monotonicity & IMax Soundness
// ============================================================================

/// Strict universe level ordering under parameter valuation `env`.
pub open spec fn spec_univ_lt(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    lhs: int,
    rhs: int,
    env: spec_fn(u32) -> nat,
) -> bool {
    spec_level_dag_wf(base, delta)
        && 0 <= lhs < spec_layered_len(base, delta)
        && 0 <= rhs < spec_layered_len(base, delta)
        && spec_eval_level(base, delta, lhs, env) < spec_eval_level(base, delta, rhs, env)
}

/// Closed (parameter-free) well-formed level DAG prefix predicate on `levels[0..prefix_len]`.
pub open spec fn spec_closed_level_prefix_wf(levels: Seq<LevelNode>, prefix_len: int) -> bool {
    0 <= prefix_len <= levels.len()
        && (prefix_len > 0 ==> levels[0].kind == LevelNodeKind::Zero)
        && forall|k: int|
            0 <= k < prefix_len ==> {
                let n = #[trigger] levels[k];
                match n.kind {
                    LevelNodeKind::Zero => true,
                    LevelNodeKind::Param => false,
                    LevelNodeKind::Succ => (n.a as int) < k,
                    LevelNodeKind::Max => (n.a as int) < k && (n.b as int) < k,
                    LevelNodeKind::IMax => (n.a as int) < k && (n.b as int) < k,
                }
            }
}

/// Valuation-independent denotational evaluation of a closed level DAG node.
pub open spec fn spec_eval_closed_level(levels: Seq<LevelNode>, id: int) -> nat
    decreases id,
{
    if id < 0 || id >= levels.len() || !spec_closed_level_prefix_wf(levels, id + 1) {
        0nat
    } else {
        let n = levels[id];
        match n.kind {
            LevelNodeKind::Zero => 0nat,
            LevelNodeKind::Param => 0nat,
            LevelNodeKind::Succ => spec_eval_closed_level(levels, n.a as int) + 1nat,
            LevelNodeKind::Max => spec_max(
                spec_eval_closed_level(levels, n.a as int),
                spec_eval_closed_level(levels, n.b as int),
            ),
            LevelNodeKind::IMax => spec_imax(
                spec_eval_closed_level(levels, n.a as int),
                spec_eval_closed_level(levels, n.b as int),
            ),
        }
    }
}

proof fn lemma_closed_level_prefix_implies_dag_wf(levels: Seq<LevelNode>)
    requires
        levels.len() > 0,
        spec_closed_level_prefix_wf(levels, levels.len() as int),
    ensures
        spec_level_dag_wf(levels, Seq::empty()),
{
    let empty: Seq<LevelNode> = Seq::empty();
    assert(spec_layered_len(levels, empty) == levels.len());
    assert(spec_layered_get(levels, empty, 0) == levels[0]);
    assert forall|i: int| #![trigger spec_layered_get(levels, empty, i)]
        0 <= i < spec_layered_len(levels, empty) implies {
            let n = spec_layered_get(levels, empty, i);
            match n.kind {
                LevelNodeKind::Zero => true,
                LevelNodeKind::Param => true,
                LevelNodeKind::Succ => (n.a as int) < i,
                LevelNodeKind::Max => (n.a as int) < i && (n.b as int) < i,
                LevelNodeKind::IMax => (n.a as int) < i && (n.b as int) < i,
            }
        } by {
        assert(spec_layered_get(levels, empty, i) == levels[i]);
    }
}

proof fn lemma_closed_level_eval_agrees_with_env(
    levels: Seq<LevelNode>,
    id: int,
    env: spec_fn(u32) -> nat,
)
    requires
        levels.len() > 0,
        spec_closed_level_prefix_wf(levels, levels.len() as int),
        0 <= id < levels.len(),
    ensures
        spec_level_dag_wf(levels, Seq::empty()),
        spec_eval_level(levels, Seq::empty(), id, env) == spec_eval_closed_level(levels, id),
    decreases id,
{
    lemma_closed_level_prefix_implies_dag_wf(levels);
    let empty: Seq<LevelNode> = Seq::empty();
    assert(spec_closed_level_prefix_wf(levels, id + 1));
    assert(spec_layered_get(levels, empty, id) == levels[id]);
    let n = levels[id];
    match n.kind {
        LevelNodeKind::Zero => {}
        LevelNodeKind::Param => {
            assert(false);
        }
        LevelNodeKind::Succ => {
            lemma_closed_level_eval_agrees_with_env(levels, n.a as int, env);
        }
        LevelNodeKind::Max => {
            lemma_closed_level_eval_agrees_with_env(levels, n.a as int, env);
            lemma_closed_level_eval_agrees_with_env(levels, n.b as int, env);
        }
        LevelNodeKind::IMax => {
            lemma_closed_level_eval_agrees_with_env(levels, n.a as int, env);
            lemma_closed_level_eval_agrees_with_env(levels, n.b as int, env);
        }
    }
}

/// Soundness predicate for Lean 4.35 `imax(x, y)`:
/// - impredicative collapse to `0` (`Prop`) when `y == 0`,
/// - predicative `max(x, y)` whenever `y > 0`,
/// - bounded above by `max(x, y)` and below by `y`.
pub open spec fn spec_imax_sound(x: nat, y: nat, out: nat) -> bool {
    (y == 0nat ==> out == 0nat)
        && (y > 0nat ==> out == spec_max(x, y))
        && out <= spec_max(x, y)
        && y <= out
}

/// Irreflexivity of strict universe ordering (blocks `Type u : Type u` paradoxes).
pub proof fn lemma_univ_lt_irrefl(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    u: int,
    env: spec_fn(u32) -> nat,
)
    ensures
        !spec_univ_lt(base, delta, u, u, env),
{
}

/// Transitivity of strict universe ordering.
pub proof fn lemma_univ_lt_trans(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    a: int,
    b: int,
    c: int,
    env: spec_fn(u32) -> nat,
)
    requires
        spec_univ_lt(base, delta, a, b, env),
        spec_univ_lt(base, delta, b, c, env),
    ensures
        spec_univ_lt(base, delta, a, c, env),
{
}

/// Asymmetry of strict universe ordering (well-foundedness prevents 2-cycles).
pub proof fn lemma_univ_lt_asymm(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    a: int,
    b: int,
    env: spec_fn(u32) -> nat,
)
    requires
        spec_univ_lt(base, delta, a, b, env),
    ensures
        !spec_univ_lt(base, delta, b, a, env),
{
}

/// Strict monotonicity of `Succ`: for any `Succ(child)` node in a well-formed DAG,
/// `child < Succ(child)` holds under EVERY universe parameter valuation `env`.
pub proof fn lemma_univ_succ_strict_lt(
    base: Seq<LevelNode>,
    delta: Seq<LevelNode>,
    succ_idx: int,
    env: spec_fn(u32) -> nat,
)
    requires
        spec_level_dag_wf(base, delta),
        0 <= succ_idx < spec_layered_len(base, delta),
        spec_layered_get(base, delta, succ_idx).kind == LevelNodeKind::Succ,
    ensures
        spec_univ_lt(
            base,
            delta,
            spec_layered_get(base, delta, succ_idx).a as int,
            succ_idx,
            env,
        ),
{
    let n = spec_layered_get(base, delta, succ_idx);
    assert((n.a as int) < succ_idx);
    assert(spec_eval_level(base, delta, succ_idx, env)
        == spec_eval_level(base, delta, n.a as int, env) + 1nat);
}

/// Exact soundness of `spec_imax` with respect to `spec_imax_sound`.
pub proof fn lemma_imax_sound(x: nat, y: nat)
    ensures
        spec_imax_sound(x, y, spec_imax(x, y)),
{
}

// ============================================================================
// 2. Definitional Equality Equivalence Relation
// ============================================================================

/// Reflexivity property of an abstract definitional equality relation `rel`.
pub open spec fn spec_defeq_refl(rel: spec_fn(u32, u32) -> bool, x: u32) -> bool {
    rel(x, x)
}

/// Symmetry property of an abstract definitional equality relation `rel`.
pub open spec fn spec_defeq_symm(rel: spec_fn(u32, u32) -> bool, x: u32, y: u32) -> bool {
    rel(x, y) ==> rel(y, x)
}

/// Transitivity property of an abstract definitional equality relation `rel`.
pub open spec fn spec_defeq_trans(rel: spec_fn(u32, u32) -> bool, x: u32, y: u32, z: u32) -> bool {
    rel(x, y) && rel(y, z) ==> rel(x, z)
}

/// Any equivalence-compliant definitional equality satisfies `spec_defeq_refl`,
/// `spec_defeq_symm`, and `spec_defeq_trans`.
pub proof fn lemma_defeq_equivalence_laws(
    rel: spec_fn(u32, u32) -> bool,
    x: u32,
    y: u32,
    z: u32,
)
    requires
        spec_def_eq_is_equivalence(rel),
    ensures
        spec_defeq_refl(rel, x),
        spec_defeq_symm(rel, x, y),
        spec_defeq_trans(rel, x, y, z),
{
    assert(rel(x, x));
    if rel(x, y) {
        assert(rel(y, x));
    }
    if rel(x, y) && rel(y, z) {
        assert(rel(x, z));
    }
}

/// Constructive proof that canonical normal-form equality `nf(x) == nf(y)` forms a full
/// CIC definitional equality equivalence relation.
pub proof fn lemma_nf_defeq_is_equivalence(nf: spec_fn(u32) -> u32)
    ensures
        spec_def_eq_is_equivalence(|a: u32, b: u32| nf(a) == nf(b)),
{
    let rel = |a: u32, b: u32| nf(a) == nf(b);
    assert(forall|x: u32| #![trigger rel(x, x)] rel(x, x));
    assert(forall|x: u32, y: u32| #![trigger rel(x, y)] rel(x, y) ==> rel(y, x));
    assert(forall|x: u32, y: u32, z: u32|
        #![trigger rel(x, y), rel(y, z)]
        rel(x, y) && rel(y, z) ==> rel(x, z));
}

// ============================================================================
// 3. Structural Pi-Application Domain Matching & Codomain Substitution Soundness
// ============================================================================

/// Bounded structural equality over a `CicExprNode` arena (fail-closed on out-of-bounds
/// or fuel exhaustion).
pub open spec fn spec_cic_expr_struct_eq(
    exprs: Seq<CicExprNode>,
    lhs_id: u32,
    rhs_id: u32,
    fuel: nat,
) -> bool
    decreases fuel,
{
    if fuel == 0nat || (lhs_id as int) >= exprs.len() || (rhs_id as int) >= exprs.len() {
        false
    } else {
        let l = exprs[lhs_id as int];
        let r = exprs[rhs_id as int];
        if l.tag != r.tag {
            false
        } else {
            match l.tag {
                CicTypeTag::Sort | CicTypeTag::Const | CicTypeTag::BVar => {
                    l.a == r.a && l.b == r.b
                }
                CicTypeTag::App | CicTypeTag::Lam | CicTypeTag::Pi => {
                    spec_cic_expr_struct_eq(exprs, l.a, r.a, (fuel - 1) as nat)
                        && spec_cic_expr_struct_eq(exprs, l.b, r.b, (fuel - 1) as nat)
                }
            }
        }
    }
}

/// Bounded structural de Bruijn single-binder substitution relation `subst_id == cod_id[arg_id/depth]`.
/// Fail-closed on out-of-bounds, fuel exhaustion, or un-lifted substitution under binders.
pub open spec fn spec_cic_bvar_subst_matches(
    exprs: Seq<CicExprNode>,
    cod_id: u32,
    arg_id: u32,
    subst_id: u32,
    depth: u32,
    fuel: nat,
) -> bool
    decreases fuel,
{
    if fuel == 0nat
        || (cod_id as int) >= exprs.len()
        || (arg_id as int) >= exprs.len()
        || (subst_id as int) >= exprs.len()
    {
        false
    } else {
        let c = exprs[cod_id as int];
        let s = exprs[subst_id as int];
        match c.tag {
            CicTypeTag::Sort | CicTypeTag::Const => {
                s.tag == c.tag && s.a == c.a && s.b == c.b
            }
            CicTypeTag::BVar => {
                if c.a < depth {
                    s.tag == CicTypeTag::BVar && s.a == c.a && s.b == 0u32
                } else if c.a == depth {
                    depth == 0u32
                        && spec_cic_expr_struct_eq(exprs, subst_id, arg_id, (fuel - 1) as nat)
                } else {
                    s.tag == CicTypeTag::BVar && s.a == (c.a - 1) as u32 && s.b == 0u32
                }
            }
            CicTypeTag::App => {
                s.tag == CicTypeTag::App
                    && spec_cic_bvar_subst_matches(
                        exprs,
                        c.a,
                        arg_id,
                        s.a,
                        depth,
                        (fuel - 1) as nat,
                    )
                    && spec_cic_bvar_subst_matches(
                        exprs,
                        c.b,
                        arg_id,
                        s.b,
                        depth,
                        (fuel - 1) as nat,
                    )
            }
            CicTypeTag::Lam | CicTypeTag::Pi => {
                s.tag == c.tag
                    && depth < u32::MAX
                    && spec_cic_bvar_subst_matches(
                        exprs,
                        c.a,
                        arg_id,
                        s.a,
                        depth,
                        (fuel - 1) as nat,
                    )
                    && spec_cic_bvar_subst_matches(
                        exprs,
                        c.b,
                        arg_id,
                        s.b,
                        (depth + 1) as u32,
                        (fuel - 1) as nat,
                    )
            }
        }
    }
}

/// Pure structural soundness specification for CIC application typing over `exprs`:
/// `exprs[fn_ty_id] == Pi(A, B)`, `A == arg_ty`, `subst_cod_ty == B[arg/0]`, and
/// `exprs[subst_cod_sort_ty_id] == Sort u` with `u <= CIC_SOUNDNESS_MAX_UNIV_DEPTH`.
pub open spec fn spec_pi_app_domain_match_valid(
    exprs: Seq<CicExprNode>,
    inp: PiAppCheckInput,
) -> bool {
    (inp.fn_expr_id as int) < exprs.len()
        && (inp.fn_ty_id as int) < exprs.len()
        && (inp.arg_expr_id as int) < exprs.len()
        && (inp.arg_ty_id as int) < exprs.len()
        && (inp.subst_cod_ty_id as int) < exprs.len()
        && (inp.subst_cod_sort_ty_id as int) < exprs.len()
        && exprs[inp.fn_ty_id as int].tag == CicTypeTag::Pi
        && (exprs[inp.fn_ty_id as int].a as int) < exprs.len()
        && (exprs[inp.fn_ty_id as int].b as int) < exprs.len()
        && spec_cic_expr_struct_eq(
            exprs,
            exprs[inp.fn_ty_id as int].a,
            inp.arg_ty_id,
            CIC_SOUNDNESS_MAX_STRUCT_FUEL as nat,
        )
        && spec_cic_bvar_subst_matches(
            exprs,
            exprs[inp.fn_ty_id as int].b,
            inp.arg_expr_id,
            inp.subst_cod_ty_id,
            0u32,
            CIC_SOUNDNESS_MAX_STRUCT_FUEL as nat,
        )
        && exprs[inp.subst_cod_sort_ty_id as int].tag == CicTypeTag::Sort
        && exprs[inp.subst_cod_sort_ty_id as int].a <= CIC_SOUNDNESS_MAX_UNIV_DEPTH
        && exprs[inp.subst_cod_sort_ty_id as int].b == 0u32
}

/// Negative control: non-Pi (or out-of-bounds) function type is universally rejected.
pub proof fn lemma_pi_app_non_pi_rejected(exprs: Seq<CicExprNode>, inp: PiAppCheckInput)
    requires
        (inp.fn_ty_id as int) >= exprs.len()
            || exprs[inp.fn_ty_id as int].tag != CicTypeTag::Pi,
    ensures
        !spec_pi_app_domain_match_valid(exprs, inp),
{
}

/// Negative control: argument type not structurally matching Pi domain is universally rejected.
pub proof fn lemma_pi_app_domain_mismatch_rejected(exprs: Seq<CicExprNode>, inp: PiAppCheckInput)
    requires
        (inp.fn_ty_id as int) < exprs.len(),
        !spec_cic_expr_struct_eq(
            exprs,
            exprs[inp.fn_ty_id as int].a,
            inp.arg_ty_id,
            CIC_SOUNDNESS_MAX_STRUCT_FUEL as nat,
        ),
    ensures
        !spec_pi_app_domain_match_valid(exprs, inp),
{
}

/// Negative control: invalid codomain substitution or non-Sort codomain type is rejected.
pub proof fn lemma_pi_app_codomain_invalid_rejected(exprs: Seq<CicExprNode>, inp: PiAppCheckInput)
    requires
        (inp.fn_ty_id as int) < exprs.len(),
        !spec_cic_bvar_subst_matches(
            exprs,
            exprs[inp.fn_ty_id as int].b,
            inp.arg_expr_id,
            inp.subst_cod_ty_id,
            0u32,
            CIC_SOUNDNESS_MAX_STRUCT_FUEL as nat,
        ) || (inp.subst_cod_sort_ty_id as int) >= exprs.len()
            || exprs[inp.subst_cod_sort_ty_id as int].tag != CicTypeTag::Sort
            || exprs[inp.subst_cod_sort_ty_id as int].a > CIC_SOUNDNESS_MAX_UNIV_DEPTH
            || exprs[inp.subst_cod_sort_ty_id as int].b != 0u32,
    ensures
        !spec_pi_app_domain_match_valid(exprs, inp),
{
}

// ============================================================================
// 4. Environment Monotonicity (Closed-Term Typing Preservation under Extension)
// ============================================================================

/// Pairwise uniqueness of declaration IDs in a CIC environment.
pub open spec fn spec_env_ids_unique(env: Seq<CicTypingDecl>) -> bool {
    forall|i: int, j: int|
        #![trigger env[i], env[j]]
        0 <= i < j < env.len() ==> env[i].decl_id != env[j].decl_id
}

/// Freshness predicate: `fresh_id` does not collide with any existing declaration ID in `env`.
pub open spec fn spec_env_fresh_id(env: Seq<CicTypingDecl>, fresh_id: u32) -> bool {
    forall|i: int| #![trigger env[i]] 0 <= i < env.len() ==> env[i].decl_id != fresh_id
}

/// Freshness predicate over a raw slice of existing declaration IDs.
pub open spec fn spec_decl_id_fresh_in_slice(base_ids: Seq<u32>, fresh_id: u32) -> bool {
    forall|i: int| #![trigger base_ids[i]] 0 <= i < base_ids.len() ==> base_ids[i] != fresh_id
}

/// Closed-term typing judgment anchored at declaration index `decl_idx` in `env`.
pub open spec fn spec_closed_term_typed_in_env(
    env: Seq<CicTypingDecl>,
    decl_idx: int,
    expected_decl_id: u32,
    expected_ty_id: u32,
) -> bool {
    0 <= decl_idx < env.len()
        && env[decl_idx].decl_id == expected_decl_id
        && env[decl_idx].type_expr_id == expected_ty_id
}

/// All constant references of a closed expression resolve inside `env`.
pub open spec fn spec_closed_refs_in_env(
    env: Seq<CicTypingDecl>,
    ref_indices: Seq<int>,
) -> bool {
    forall|k: int| #![trigger ref_indices[k]] 0 <= k < ref_indices.len() ==>
        0 <= ref_indices[k] < env.len()
}

/// **Environment Monotonicity Theorem:**
/// Appending a fresh declaration `fresh_decl` to a well-formed environment `env`:
/// 1. preserves pairwise declaration-ID uniqueness (`spec_env_ids_unique`),
/// 2. preserves every existing closed-term typing judgment identically,
/// 3. preserves every existing closed-term constant-reference closure identically.
pub proof fn lemma_env_extension_preserves_typing(
    env: Seq<CicTypingDecl>,
    fresh_decl: CicTypingDecl,
    decl_idx: int,
    expected_decl_id: u32,
    expected_ty_id: u32,
    ref_indices: Seq<int>,
)
    requires
        spec_env_ids_unique(env),
        spec_env_fresh_id(env, fresh_decl.decl_id),
        spec_closed_term_typed_in_env(env, decl_idx, expected_decl_id, expected_ty_id),
        spec_closed_refs_in_env(env, ref_indices),
    ensures
        spec_env_ids_unique(env.push(fresh_decl)),
        spec_closed_term_typed_in_env(
            env.push(fresh_decl),
            decl_idx,
            expected_decl_id,
            expected_ty_id,
        ),
        spec_closed_refs_in_env(env.push(fresh_decl), ref_indices),
{
    let ext = env.push(fresh_decl);
    assert(ext.len() == env.len() + 1);
    assert forall|i: int, j: int|
        #![trigger ext[i], ext[j]]
        0 <= i < j < ext.len() implies ext[i].decl_id != ext[j].decl_id by {
        if j < env.len() {
            assert(ext[i] == env[i]);
            assert(ext[j] == env[j]);
        } else {
            assert(j == env.len());
            assert(ext[i] == env[i]);
            assert(ext[j] == fresh_decl);
            assert(env[i].decl_id != fresh_decl.decl_id);
        }
    }
    assert(ext[decl_idx] == env[decl_idx]);
    assert forall|k: int| #![trigger ref_indices[k]] 0 <= k < ref_indices.len() implies
        0 <= ref_indices[k] < ext.len() by {
        assert(0 <= ref_indices[k] < env.len());
    }
}

// ============================================================================
// 5. End-to-End `ByteArrayRef` Code-Binding Completeness Theorem
// ============================================================================

/// Pure specification of permitted Lean 4.35 axiom bitmask (`⊆ {propext, choice, quot.sound}`).
pub open spec fn spec_cic_soundness_axiom_mask_ok(mask: u32) -> bool {
    (mask & !CIC_SOUNDNESS_PERMITTED_AXIOM_MASK) == 0u32
}

/// Structural monomorphic theorem predicate on `CicTypingDecl`.
pub open spec fn spec_root_is_monomorphic_thm(root: CicTypingDecl) -> bool {
    root.kind == CicDeclKind::Theorem && root.level_param_count == 0u32
}

/// Structural membership predicate: `target_id` appears in `refs`.
pub open spec fn spec_const_id_referenced(refs: Seq<u32>, target_id: u32) -> bool {
    exists|k: int| 0 <= k < refs.len() && #[trigger] refs[k] == target_id
}

/// Structural permitted-axiom predicate: every observed axiom name lies in
/// `{"propext", "Classical.choice", "Quot.sound"}`.
pub open spec fn spec_all_axiom_names_permitted(axioms: Seq<Seq<u8>>) -> bool {
    forall|k: int|
        0 <= k < axioms.len() ==> spec_permitted_axiom_kind(#[trigger] axioms[k]).is_some()
}

/// Complete structural end-to-end CIC `ByteArrayRef` admission predicate (zero caller booleans).
pub open spec fn spec_cic_bytearray_ref_admission_valid(
    base_decl_ids: Seq<u32>,
    root_decl: CicTypingDecl,
    root_referenced_const_ids: Seq<u32>,
    bytearray_ref_const_id: u32,
    observed_axioms: Seq<Seq<u8>>,
    observed_axiom_mask: u32,
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
) -> bool {
    spec_root_is_monomorphic_thm(root_decl)
        && base_decl_ids.len() < CIC_SOUNDNESS_MAX_ENV_DECLS
        && spec_decl_id_fresh_in_slice(base_decl_ids, root_decl.decl_id)
        && spec_const_id_referenced(root_referenced_const_ids, bytearray_ref_const_id)
        && spec_all_axiom_names_permitted(observed_axioms)
        && spec_cic_soundness_axiom_mask_ok(observed_axiom_mask)
        && spec_bytearray_ref_valid(
            declared_len,
            declared_digest,
            actual_len,
            actual_digest,
        )
}

/// Bitmask equivalence helper: `mask & !0x07 == 0 <==> mask <= 7`.
pub proof fn lemma_soundness_axiom_mask_le_seven(mask: u32)
    ensures
        spec_cic_soundness_axiom_mask_ok(mask) <==> (mask <= 7u32),
{
    assert(((mask & !0x07u32) == 0u32) <==> (mask <= 7u32)) by (bit_vector);
}

proof fn lemma_permitted_axiom_mask_or_ok(mask: u32, bit: u32)
    requires
        spec_cic_soundness_axiom_mask_ok(mask),
        bit == 0x01u32 || bit == 0x02u32 || bit == 0x04u32,
    ensures
        spec_cic_soundness_axiom_mask_ok(mask | bit),
{
    assert(
        ((mask & !0x07u32) == 0u32 && (bit == 0x01u32 || bit == 0x02u32 || bit == 0x04u32))
            ==> (((mask | bit) & !0x07u32) == 0u32)
    ) by (bit_vector);
}

/// **End-to-End `ByteArrayRef` Code-Binding Completeness Theorem:**
/// If the structural CIC admission predicate holds for a monomorphic `Thm` root referencing
/// `ByteArrayRef(declared_len, declared_digest)` with matching BLAKE3-256 `actual_digest`,
/// then ALL six invariants hold simultaneously with zero bypass.
pub proof fn lemma_cic_bytearray_ref_admission_complete(
    base_decl_ids: Seq<u32>,
    root_decl: CicTypingDecl,
    root_referenced_const_ids: Seq<u32>,
    bytearray_ref_const_id: u32,
    observed_axioms: Seq<Seq<u8>>,
    observed_axiom_mask: u32,
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        spec_cic_bytearray_ref_admission_valid(
            base_decl_ids,
            root_decl,
            root_referenced_const_ids,
            bytearray_ref_const_id,
            observed_axioms,
            observed_axiom_mask,
            declared_len,
            declared_digest,
            actual_len,
            actual_digest,
        ),
    ensures
        root_decl.kind == CicDeclKind::Theorem,
        root_decl.level_param_count == 0u32,
        spec_decl_id_fresh_in_slice(base_decl_ids, root_decl.decl_id),
        spec_const_id_referenced(root_referenced_const_ids, bytearray_ref_const_id),
        spec_all_axiom_names_permitted(observed_axioms),
        observed_axiom_mask <= CIC_SOUNDNESS_PERMITTED_AXIOM_MASK,
        declared_len <= BYTEARRAY_REF_MAX_CODE_BYTES,
        actual_len == declared_len,
        declared_digest.len() == BYTEARRAY_REF_DIGEST_LEN as int,
        actual_digest.len() == BYTEARRAY_REF_DIGEST_LEN as int,
        spec_digest32_nonzero(declared_digest),
        spec_digest_eq(actual_digest, declared_digest),
        forall|i: int| 0 <= i < 32 ==> #[trigger] actual_digest[i] == declared_digest[i],
{
    lemma_soundness_axiom_mask_le_seven(observed_axiom_mask);
}

/// Negative control: non-monomorphic root or unreferenced `ByteArrayRef` is rejected.
pub proof fn lemma_cic_bytearray_ref_unreferenced_or_poly_rejected(
    base_decl_ids: Seq<u32>,
    root_decl: CicTypingDecl,
    root_referenced_const_ids: Seq<u32>,
    bytearray_ref_const_id: u32,
    observed_axioms: Seq<Seq<u8>>,
    observed_axiom_mask: u32,
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        !spec_root_is_monomorphic_thm(root_decl)
            || !spec_const_id_referenced(root_referenced_const_ids, bytearray_ref_const_id),
    ensures
        !spec_cic_bytearray_ref_admission_valid(
            base_decl_ids,
            root_decl,
            root_referenced_const_ids,
            bytearray_ref_const_id,
            observed_axioms,
            observed_axiom_mask,
            declared_len,
            declared_digest,
            actual_len,
            actual_digest,
        ),
{
}

/// Negative control: any unpermitted axiom name or unpermitted axiom bit is rejected.
pub proof fn lemma_cic_bytearray_ref_forbidden_axiom_rejected(
    base_decl_ids: Seq<u32>,
    root_decl: CicTypingDecl,
    root_referenced_const_ids: Seq<u32>,
    bytearray_ref_const_id: u32,
    observed_axioms: Seq<Seq<u8>>,
    observed_axiom_mask: u32,
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
)
    requires
        !spec_all_axiom_names_permitted(observed_axioms)
            || !spec_cic_soundness_axiom_mask_ok(observed_axiom_mask),
    ensures
        !spec_cic_bytearray_ref_admission_valid(
            base_decl_ids,
            root_decl,
            root_referenced_const_ids,
            bytearray_ref_const_id,
            observed_axioms,
            observed_axiom_mask,
            declared_len,
            declared_digest,
            actual_len,
            actual_digest,
        ),
{
}

/// Local scalar bit-flip inequality helper for bit-vector discharge.
proof fn lemma_soundness_bit_flip_ne_u8(b: u8, bit: u8)
    requires
        bit < 8u8,
    ensures
        (b ^ (1u8 << bit)) != b,
{
    assert((b ^ (1u8 << bit)) != b) by (bit_vector)
        requires
            bit < 8u8;
}

/// Negative control: any 1-bit flip in the 32-byte code digest is rejected.
pub proof fn lemma_cic_bytearray_ref_1bit_tamper_rejected(
    base_decl_ids: Seq<u32>,
    root_decl: CicTypingDecl,
    root_referenced_const_ids: Seq<u32>,
    bytearray_ref_const_id: u32,
    observed_axioms: Seq<Seq<u8>>,
    observed_axiom_mask: u32,
    declared_len: u64,
    declared_digest: Seq<u8>,
    actual_len: u64,
    actual_digest: Seq<u8>,
    flip_idx: int,
    flip_bit: u8,
)
    requires
        declared_digest.len() == 32,
        actual_digest.len() == 32,
        0 <= flip_idx < 32,
        flip_bit < 8u8,
        actual_digest[flip_idx] == (declared_digest[flip_idx] ^ (1u8 << flip_bit)),
    ensures
        !spec_cic_bytearray_ref_admission_valid(
            base_decl_ids,
            root_decl,
            root_referenced_const_ids,
            bytearray_ref_const_id,
            observed_axioms,
            observed_axiom_mask,
            declared_len,
            declared_digest,
            actual_len,
            actual_digest,
        ),
{
    lemma_soundness_bit_flip_ne_u8(declared_digest[flip_idx], flip_bit);
    assert(actual_digest[flip_idx] != declared_digest[flip_idx]);
}

} // verus!

/// Executable validator inspecting and evaluating a concrete closed `LevelNode` DAG at
/// `base_idx` and `succ_idx`, proving `levels[succ_idx] == Succ(base_idx)`, strict
/// monotonicity `spec_univ_lt(..., base_idx, succ_idx, env)` under EVERY valuation `env`,
/// and exact `spec_imax_sound(eval(succ_idx), eval(base_idx), imax_val)` computed directly
/// from the real level values in `levels`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(imax_val) => {
                    spec_level_dag_wf(levels@, Seq::empty())
                        && (base_idx as int) < levels@.len()
                        && (succ_idx as int) < levels@.len()
                        && levels@[succ_idx as int].kind == LevelNodeKind::Succ
                        && (levels@[succ_idx as int].a as int) == (base_idx as int)
                        && (forall|env: spec_fn(u32) -> nat|
                            #![trigger spec_univ_lt(levels@, Seq::empty(), base_idx as int, succ_idx as int, env)]
                            spec_univ_lt(
                                levels@,
                                Seq::empty(),
                                base_idx as int,
                                succ_idx as int,
                                env,
                            ))
                        && (forall|env: spec_fn(u32) -> nat|
                            #![trigger spec_eval_level(levels@, Seq::empty(), succ_idx as int, env)]
                            spec_imax_sound(
                                spec_eval_level(levels@, Seq::empty(), succ_idx as int, env),
                                spec_eval_level(levels@, Seq::empty(), base_idx as int, env),
                                imax_val as nat,
                            ))
                        && imax_val <= CIC_SOUNDNESS_MAX_UNIV_DEPTH
                },
                Err(e) => {
                    e == CicSoundnessError::InvalidUniverseNode
                        || e == CicSoundnessError::UniverseDepthExceeded
                },
            }
    )
)]
pub fn check_univ_strict_succ_and_imax(
    levels: &[LevelNode],
    base_idx: usize,
    succ_idx: usize,
) -> Result<u32, CicSoundnessError> {
    if levels.is_empty() {
        return Err(CicSoundnessError::InvalidUniverseNode);
    }
    if levels.len() > CIC_SOUNDNESS_MAX_LEVEL_NODES {
        return Err(CicSoundnessError::UniverseDepthExceeded);
    }
    if !matches!(levels[0].kind, LevelNodeKind::Zero) {
        return Err(CicSoundnessError::InvalidUniverseNode);
    }
    let mut vals: [u32; 65] = [0u32; 65];
    let n = levels.len();
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                n == levels@.len(),
                1 <= n <= CIC_SOUNDNESS_MAX_LEVEL_NODES,
                0 <= i <= n,
                levels@[0].kind == LevelNodeKind::Zero,
                spec_closed_level_prefix_wf(levels@, i as int),
                forall|k: int|
                    0 <= k < i as int ==> {
                        vals@[k] <= CIC_SOUNDNESS_MAX_UNIV_DEPTH
                            && (vals@[k] as nat) == spec_eval_closed_level(levels@, k)
                    },
            decreases n - i,
        )
    )]
    while i < n {
        let node = levels[i];
        let val = match node.kind {
            LevelNodeKind::Zero => 0u32,
            LevelNodeKind::Param => {
                return Err(CicSoundnessError::InvalidUniverseNode);
            }
            LevelNodeKind::Succ => {
                let a_idx = node.a as usize;
                if a_idx >= i {
                    return Err(CicSoundnessError::InvalidUniverseNode);
                }
                let av = vals[a_idx];
                if av >= CIC_SOUNDNESS_MAX_UNIV_DEPTH {
                    return Err(CicSoundnessError::UniverseDepthExceeded);
                }
                av + 1u32
            }
            LevelNodeKind::Max => {
                let a_idx = node.a as usize;
                let b_idx = node.b as usize;
                if a_idx >= i || b_idx >= i {
                    return Err(CicSoundnessError::InvalidUniverseNode);
                }
                let av = vals[a_idx];
                let bv = vals[b_idx];
                if av >= bv {
                    av
                } else {
                    bv
                }
            }
            LevelNodeKind::IMax => {
                let a_idx = node.a as usize;
                let b_idx = node.b as usize;
                if a_idx >= i || b_idx >= i {
                    return Err(CicSoundnessError::InvalidUniverseNode);
                }
                let av = vals[a_idx];
                let bv = vals[b_idx];
                if bv == 0u32 {
                    0u32
                } else if av >= bv {
                    av
                } else {
                    bv
                }
            }
        };
        vals[i] = val;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_closed_level_prefix_wf(levels@, (i + 1) as int));
            assert((vals@[i as int] as nat) == spec_eval_closed_level(levels@, i as int));
        }
        i = i + 1usize;
    }

    if base_idx >= n || succ_idx >= n {
        return Err(CicSoundnessError::InvalidUniverseNode);
    }
    let succ_node = levels[succ_idx];
    if !matches!(succ_node.kind, LevelNodeKind::Succ) {
        return Err(CicSoundnessError::InvalidUniverseNode);
    }
    if (succ_node.a as usize) != base_idx {
        return Err(CicSoundnessError::InvalidUniverseNode);
    }
    let base_val = vals[base_idx];
    let succ_val = vals[succ_idx];
    let imax_val = if base_val == 0u32 {
        0u32
    } else if succ_val >= base_val {
        succ_val
    } else {
        base_val
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_closed_level_prefix_implies_dag_wf(levels@);
        assert forall|env: spec_fn(u32) -> nat|
            #![trigger spec_univ_lt(levels@, Seq::empty(), base_idx as int, succ_idx as int, env)]
            spec_univ_lt(levels@, Seq::empty(), base_idx as int, succ_idx as int, env) by {
            lemma_univ_succ_strict_lt(levels@, Seq::empty(), succ_idx as int, env);
        }
        assert forall|env: spec_fn(u32) -> nat|
            #![trigger spec_eval_level(levels@, Seq::empty(), succ_idx as int, env)]
            spec_imax_sound(
                spec_eval_level(levels@, Seq::empty(), succ_idx as int, env),
                spec_eval_level(levels@, Seq::empty(), base_idx as int, env),
                imax_val as nat,
            ) by {
            lemma_closed_level_eval_agrees_with_env(levels@, base_idx as int, env);
            lemma_closed_level_eval_agrees_with_env(levels@, succ_idx as int, env);
            lemma_imax_sound(succ_val as nat, base_val as nat);
        }
    }
    Ok(imax_val)
}

/// Private Verus-verified structural equality over a `CicExprNode` arena.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_cic_expr_struct_eq(exprs@, lhs_id, rhs_id, fuel as nat),
        decreases fuel,
    )
)]
fn cic_expr_struct_eq(exprs: &[CicExprNode], lhs_id: u32, rhs_id: u32, fuel: u32) -> bool {
    if fuel == 0u32 {
        return false;
    }
    if (lhs_id as usize) >= exprs.len() || (rhs_id as usize) >= exprs.len() {
        return false;
    }
    let l = exprs[lhs_id as usize];
    let r = exprs[rhs_id as usize];
    match (l.tag, r.tag) {
        (CicTypeTag::Sort, CicTypeTag::Sort)
        | (CicTypeTag::Const, CicTypeTag::Const)
        | (CicTypeTag::BVar, CicTypeTag::BVar) => l.a == r.a && l.b == r.b,
        (CicTypeTag::App, CicTypeTag::App)
        | (CicTypeTag::Lam, CicTypeTag::Lam)
        | (CicTypeTag::Pi, CicTypeTag::Pi) => {
            cic_expr_struct_eq(exprs, l.a, r.a, fuel - 1u32)
                && cic_expr_struct_eq(exprs, l.b, r.b, fuel - 1u32)
        }
        (CicTypeTag::Sort, _)
        | (CicTypeTag::Const, _)
        | (CicTypeTag::BVar, _)
        | (CicTypeTag::App, _)
        | (CicTypeTag::Lam, _)
        | (CicTypeTag::Pi, _) => false,
    }
}

/// Private Verus-verified structural de Bruijn substitution checker `subst_id == cod_id[arg_id/depth]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_cic_bvar_subst_matches(exprs@, cod_id, arg_id, subst_id, depth, fuel as nat),
        decreases fuel,
    )
)]
fn cic_bvar_subst_matches(
    exprs: &[CicExprNode],
    cod_id: u32,
    arg_id: u32,
    subst_id: u32,
    depth: u32,
    fuel: u32,
) -> bool {
    if fuel == 0u32 {
        return false;
    }
    if (cod_id as usize) >= exprs.len()
        || (arg_id as usize) >= exprs.len()
        || (subst_id as usize) >= exprs.len()
    {
        return false;
    }
    let c = exprs[cod_id as usize];
    let s = exprs[subst_id as usize];
    match c.tag {
        CicTypeTag::Sort => matches!(s.tag, CicTypeTag::Sort) && s.a == c.a && s.b == c.b,
        CicTypeTag::Const => matches!(s.tag, CicTypeTag::Const) && s.a == c.a && s.b == c.b,
        CicTypeTag::BVar => {
            if c.a < depth {
                matches!(s.tag, CicTypeTag::BVar) && s.a == c.a && s.b == 0u32
            } else if c.a == depth {
                depth == 0u32 && cic_expr_struct_eq(exprs, subst_id, arg_id, fuel - 1u32)
            } else {
                matches!(s.tag, CicTypeTag::BVar) && s.a == c.a - 1u32 && s.b == 0u32
            }
        }
        CicTypeTag::App => {
            matches!(s.tag, CicTypeTag::App)
                && cic_bvar_subst_matches(exprs, c.a, arg_id, s.a, depth, fuel - 1u32)
                && cic_bvar_subst_matches(exprs, c.b, arg_id, s.b, depth, fuel - 1u32)
        }
        CicTypeTag::Lam => {
            matches!(s.tag, CicTypeTag::Lam)
                && depth < u32::MAX
                && cic_bvar_subst_matches(exprs, c.a, arg_id, s.a, depth, fuel - 1u32)
                && cic_bvar_subst_matches(exprs, c.b, arg_id, s.b, depth + 1u32, fuel - 1u32)
        }
        CicTypeTag::Pi => {
            matches!(s.tag, CicTypeTag::Pi)
                && depth < u32::MAX
                && cic_bvar_subst_matches(exprs, c.a, arg_id, s.a, depth, fuel - 1u32)
                && cic_bvar_subst_matches(exprs, c.b, arg_id, s.b, depth + 1u32, fuel - 1u32)
        }
    }
}

/// Executable Verus-verified structural Pi-application domain matching & codomain substitution gate.
///
/// Inspects actual `CicExprNode` entries in `exprs` to verify `Pi` constructor tag, structural
/// domain match, structural de Bruijn codomain substitution `B[a/0]`, and codomain `Sort` typing.
/// Bidirectionally mints [`VerifiedPiAppWitness`] iff [`spec_pi_app_domain_match_valid`] holds.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_pi_app_domain_match_valid(exprs@, inp),
            match res {
                Ok(w) => {
                    spec_pi_app_domain_match_valid(exprs@, inp)
                        && spec_pi_app_witness_fn_id(w) == inp.fn_expr_id
                        && spec_pi_app_witness_arg_id(w) == inp.arg_expr_id
                        && spec_pi_app_witness_dom_ty(w) == exprs@[inp.fn_ty_id as int].a
                        && spec_pi_app_witness_arg_ty(w) == inp.arg_ty_id
                        && spec_pi_app_witness_subst_cod_ty(w) == inp.subst_cod_ty_id
                },
                Err(e) => {
                    !spec_pi_app_domain_match_valid(exprs@, inp)
                        && (e == CicSoundnessError::NotPiType
                            || e == CicSoundnessError::PiDomainMismatch
                            || e == CicSoundnessError::CodomainSubstInvalid
                            || e == CicSoundnessError::CodomainSortInvalid)
                },
            }
    )
)]
pub fn check_pi_app_domain_match(
    exprs: &[CicExprNode],
    inp: PiAppCheckInput,
) -> Result<VerifiedPiAppWitness, CicSoundnessError> {
    let n = exprs.len();
    if (inp.fn_expr_id as usize) >= n || (inp.fn_ty_id as usize) >= n {
        return Err(CicSoundnessError::NotPiType);
    }
    let fn_ty = exprs[inp.fn_ty_id as usize];
    if !matches!(fn_ty.tag, CicTypeTag::Pi) {
        return Err(CicSoundnessError::NotPiType);
    }
    let pi_dom_ty_id = fn_ty.a;
    let pi_cod_ty_id = fn_ty.b;
    if (pi_dom_ty_id as usize) >= n || (inp.arg_ty_id as usize) >= n {
        return Err(CicSoundnessError::PiDomainMismatch);
    }
    if !cic_expr_struct_eq(
        exprs,
        pi_dom_ty_id,
        inp.arg_ty_id,
        CIC_SOUNDNESS_MAX_STRUCT_FUEL,
    ) {
        return Err(CicSoundnessError::PiDomainMismatch);
    }
    if (pi_cod_ty_id as usize) >= n
        || (inp.arg_expr_id as usize) >= n
        || (inp.subst_cod_ty_id as usize) >= n
    {
        return Err(CicSoundnessError::CodomainSubstInvalid);
    }
    if !cic_bvar_subst_matches(
        exprs,
        pi_cod_ty_id,
        inp.arg_expr_id,
        inp.subst_cod_ty_id,
        0u32,
        CIC_SOUNDNESS_MAX_STRUCT_FUEL,
    ) {
        return Err(CicSoundnessError::CodomainSubstInvalid);
    }
    if (inp.subst_cod_sort_ty_id as usize) >= n {
        return Err(CicSoundnessError::CodomainSortInvalid);
    }
    let sort_node = exprs[inp.subst_cod_sort_ty_id as usize];
    if !matches!(sort_node.tag, CicTypeTag::Sort)
        || sort_node.a > CIC_SOUNDNESS_MAX_UNIV_DEPTH
        || sort_node.b != 0u32
    {
        return Err(CicSoundnessError::CodomainSortInvalid);
    }
    Ok(VerifiedPiAppWitness {
        fn_expr_id: inp.fn_expr_id,
        arg_expr_id: inp.arg_expr_id,
        pi_dom_ty_id,
        arg_ty_id: inp.arg_ty_id,
        subst_cod_ty_id: inp.subst_cod_ty_id,
    })
}

/// Executable Verus-verified non-shadowing environment extension check.
///
/// Proves that `fresh_decl_id` does not appear anywhere in `base_decl_ids` and that
/// `base_decl_ids.len() < CIC_SOUNDNESS_MAX_ENV_DECLS`, minting [`VerifiedEnvExtensionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                base_decl_ids@.len() < CIC_SOUNDNESS_MAX_ENV_DECLS
                    && spec_decl_id_fresh_in_slice(base_decl_ids@, fresh_decl_id)
            ),
            match res {
                Ok(w) => {
                    base_decl_ids@.len() < CIC_SOUNDNESS_MAX_ENV_DECLS
                        && spec_decl_id_fresh_in_slice(base_decl_ids@, fresh_decl_id)
                        && spec_env_ext_witness_base_len(w) == base_decl_ids@.len()
                        && spec_env_ext_witness_fresh_id(w) == fresh_decl_id
                        && spec_env_ext_witness_new_len(w) == base_decl_ids@.len() + 1
                },
                Err(e) => {
                    e == CicSoundnessError::EnvTooLarge
                        || e == CicSoundnessError::EnvShadowsExistingDecl
                },
            }
    )
)]
pub fn check_env_fresh_extension(
    base_decl_ids: &[u32],
    fresh_decl_id: u32,
) -> Result<VerifiedEnvExtensionWitness, CicSoundnessError> {
    if base_decl_ids.len() >= CIC_SOUNDNESS_MAX_ENV_DECLS {
        return Err(CicSoundnessError::EnvTooLarge);
    }
    let n = base_decl_ids.len();
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                n == base_decl_ids@.len(),
                0 <= i <= n,
                forall|k: int| 0 <= k < i as int ==> #[trigger] base_decl_ids@[k] != fresh_decl_id,
            decreases n - i,
        )
    )]
    while i < n {
        if base_decl_ids[i] == fresh_decl_id {
            return Err(CicSoundnessError::EnvShadowsExistingDecl);
        }
        i = i + 1usize;
    }
    Ok(VerifiedEnvExtensionWitness {
        base_len: n,
        fresh_decl_id,
        new_len: n + 1usize,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_sorry_ax_name(name: &[u8]) -> bool {
    name.len() == 7usize
        && name[0] == 0x73u8
        && name[1] == 0x6fu8
        && name[2] == 0x72u8
        && name[3] == 0x72u8
        && name[4] == 0x79u8
        && name[5] == 0x41u8
        && name[6] == 0x78u8
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_native_axiom_name(name: &[u8]) -> bool {
    let is_reduce_bool = name.len() == 17usize
        && name[0] == 0x4cu8
        && name[1] == 0x65u8
        && name[2] == 0x61u8
        && name[3] == 0x6eu8
        && name[4] == 0x2eu8
        && name[5] == 0x6fu8
        && name[6] == 0x66u8
        && name[7] == 0x52u8
        && name[8] == 0x65u8
        && name[9] == 0x64u8
        && name[10] == 0x75u8
        && name[11] == 0x63u8
        && name[12] == 0x65u8
        && name[13] == 0x42u8
        && name[14] == 0x6fu8
        && name[15] == 0x6fu8
        && name[16] == 0x6cu8;
    let is_trust_compiler = name.len() == 18usize
        && name[0] == 0x4cu8
        && name[1] == 0x65u8
        && name[2] == 0x61u8
        && name[3] == 0x6eu8
        && name[4] == 0x2eu8
        && name[5] == 0x74u8
        && name[6] == 0x72u8
        && name[7] == 0x75u8
        && name[8] == 0x73u8
        && name[9] == 0x74u8
        && name[10] == 0x43u8
        && name[11] == 0x6fu8
        && name[12] == 0x6du8
        && name[13] == 0x70u8
        && name[14] == 0x69u8
        && name[15] == 0x6cu8
        && name[16] == 0x65u8
        && name[17] == 0x72u8;
    is_reduce_bool || is_trust_compiler
}

/// Executable Verus-verified end-to-end CIC `ByteArrayRef` admission gate & witness minter.
///
/// Accepts ZERO caller-assertable trust booleans:
/// - Verifies `root_decl` is a monomorphic `CicDeclKind::Theorem` (`level_param_count == 0`),
/// - Verifies `root_decl.decl_id` is fresh in `base_decl_ids` via [`check_env_fresh_extension`],
/// - Verifies `bytearray_ref_const_id` appears in `root_referenced_const_ids`,
/// - Classifies every name in `observed_axiom_names` strictly against
///   `⊆ {"propext", "Classical.choice", "Quot.sound"}` via `classify_permitted_axiom_name`,
/// - Parses `declared_digest_hex` via `parse_bytearray_ref_hex32` and executes REAL
///   Verus-verified BLAKE3-256 hashing over `code_bytes` via
///   [`verify_bytearray_ref_binding_from_slice`], inspecting the minted
///   [`ByteArrayRefBindingWitness`] before minting [`VerifiedCicByteArrayAdmissionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => {
                    spec_root_is_monomorphic_thm(root_decl)
                        && base_decl_ids@.len() < CIC_SOUNDNESS_MAX_ENV_DECLS
                        && spec_decl_id_fresh_in_slice(base_decl_ids@, root_decl.decl_id)
                        && spec_const_id_referenced(
                            root_referenced_const_ids@,
                            bytearray_ref_const_id,
                        )
                        && (forall|k: int|
                            0 <= k < observed_axiom_names@.len() ==>
                                spec_permitted_axiom_kind(
                                    (#[trigger] observed_axiom_names@[k])@,
                                ).is_some())
                        && spec_cic_soundness_axiom_mask_ok(spec_ba_admit_witness_axiom_mask(w))
                        && spec_is_valid_hex64(declared_digest_hex@)
                        && spec_ba_admit_witness_code_len(w) == declared_len
                        && spec_ba_admit_witness_code_len(w) as int == code_bytes@.len()
                        && spec_ba_admit_witness_code_len(w) <= BYTEARRAY_REF_MAX_CODE_BYTES
                        && spec_digest32_nonzero(spec_ba_admit_witness_code_digest(w)@)
                        && (forall|j: int|
                            0 <= j < 32 ==> #[trigger] spec_ba_admit_witness_code_digest(w)@[j]
                                == spec_hex_pair_byte(
                                    declared_digest_hex@[2 * j],
                                    declared_digest_hex@[2 * j + 1],
                                ))
                        && spec_ba_admit_witness_mono_thm(w)
                        && spec_ba_admit_witness_bound(w)
                },
                Err(e) => {
                    e == CicSoundnessError::NonMonomorphicRoot
                        || e == CicSoundnessError::EnvTooLarge
                        || e == CicSoundnessError::EnvShadowsExistingDecl
                        || e == CicSoundnessError::ByteArrayRefNotReferenced
                        || e == CicSoundnessError::ForbiddenSorryAxiom
                        || e == CicSoundnessError::ForbiddenNativeAxiom
                        || e == CicSoundnessError::UnpermittedAxiomMask
                        || e == CicSoundnessError::ZeroCodeDigest
                        || e == CicSoundnessError::CodeLengthExceeded
                        || e == CicSoundnessError::CodeLengthMismatch
                        || e == CicSoundnessError::CodeDigestMismatch
                },
            }
    )
)]
pub fn verify_cic_bytearray_ref_admission(
    base_decl_ids: &[u32],
    root_decl: CicTypingDecl,
    root_referenced_const_ids: &[u32],
    bytearray_ref_const_id: u32,
    observed_axiom_names: &[&[u8]],
    declared_len: u64,
    declared_digest_hex: &[u8],
    code_bytes: &[u8],
) -> Result<VerifiedCicByteArrayAdmissionWitness, CicSoundnessError> {
    if !matches!(root_decl.kind, CicDeclKind::Theorem) || root_decl.level_param_count != 0u32 {
        return Err(CicSoundnessError::NonMonomorphicRoot);
    }
    let _env_witness = check_env_fresh_extension(base_decl_ids, root_decl.decl_id)?;

    let ref_len = root_referenced_const_ids.len();
    let mut ref_idx: usize = 0usize;
    let mut found_ref = false;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                ref_len == root_referenced_const_ids@.len(),
                0 <= ref_idx <= ref_len,
                found_ref ==> spec_const_id_referenced(
                    root_referenced_const_ids@,
                    bytearray_ref_const_id,
                ),
            decreases ref_len - ref_idx,
        )
    )]
    while ref_idx < ref_len {
        if root_referenced_const_ids[ref_idx] == bytearray_ref_const_id {
            found_ref = true;
        }
        ref_idx = ref_idx + 1usize;
    }
    if !found_ref {
        return Err(CicSoundnessError::ByteArrayRefNotReferenced);
    }

    let ax_len = observed_axiom_names.len();
    let mut ax_idx: usize = 0usize;
    let mut axiom_mask: u32 = 0u32;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_soundness_axiom_mask_le_seven(0u32);
    }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                ax_len == observed_axiom_names@.len(),
                0 <= ax_idx <= ax_len,
                spec_cic_soundness_axiom_mask_ok(axiom_mask),
                forall|k: int|
                    0 <= k < ax_idx as int ==>
                        spec_permitted_axiom_kind((#[trigger] observed_axiom_names@[k])@).is_some(),
            decreases ax_len - ax_idx,
        )
    )]
    while ax_idx < ax_len {
        let name = observed_axiom_names[ax_idx];
        let bit = match classify_permitted_axiom_name(name) {
            Some(PermittedAxiomKind::Propext) => 0x01u32,
            Some(PermittedAxiomKind::ClassicalChoice) => 0x02u32,
            Some(PermittedAxiomKind::QuotSound) => 0x04u32,
            None => {
                if is_sorry_ax_name(name) {
                    return Err(CicSoundnessError::ForbiddenSorryAxiom);
                }
                if is_native_axiom_name(name) {
                    return Err(CicSoundnessError::ForbiddenNativeAxiom);
                }
                return Err(CicSoundnessError::UnpermittedAxiomMask);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_permitted_axiom_mask_or_ok(axiom_mask, bit);
        }
        axiom_mask = axiom_mask | bit;
        ax_idx = ax_idx + 1usize;
    }

    if code_bytes.len() > (BYTEARRAY_REF_MAX_CODE_BYTES as usize) {
        return Err(CicSoundnessError::CodeLengthExceeded);
    }
    let decoded_digest = match parse_bytearray_ref_hex32(declared_digest_hex) {
        Ok(d) => d,
        Err(_) => return Err(CicSoundnessError::CodeDigestMismatch),
    };
    let binding: ByteArrayRefBindingWitness =
        match verify_bytearray_ref_binding_from_slice(declared_len, &decoded_digest, code_bytes) {
            Ok(w) => w,
            Err(CoreByteArrayReflectError::ZeroDigest) => {
                return Err(CicSoundnessError::ZeroCodeDigest);
            }
            Err(CoreByteArrayReflectError::CodeTooLarge) => {
                return Err(CicSoundnessError::CodeLengthExceeded);
            }
            Err(CoreByteArrayReflectError::LengthMismatch) => {
                return Err(CicSoundnessError::CodeLengthMismatch);
            }
            Err(
                CoreByteArrayReflectError::DigestMismatch
                | CoreByteArrayReflectError::InvalidDigestLength
                | CoreByteArrayReflectError::InvalidHexDigest
                | CoreByteArrayReflectError::InvalidDecimalLength
                | CoreByteArrayReflectError::InvalidTypeExpr
                | CoreByteArrayReflectError::InvalidValueExpr,
            ) => {
                return Err(CicSoundnessError::CodeDigestMismatch);
            }
        };
    if !binding.digest_nonzero() {
        return Err(CicSoundnessError::ZeroCodeDigest);
    }
    if !binding.length_matched() {
        return Err(CicSoundnessError::CodeLengthMismatch);
    }
    if !binding.digest_matched() {
        return Err(CicSoundnessError::CodeDigestMismatch);
    }
    let verified_len = binding.code_len();
    let verified_digest = binding.blake3_digest();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_witness_code_len(binding) == declared_len);
        assert(spec_witness_code_len(binding) as int == code_bytes@.len());
        assert(spec_witness_code_len(binding) <= BYTEARRAY_REF_MAX_CODE_BYTES);
        assert(spec_digest32_nonzero(spec_witness_blake3_digest(binding)@));
        assert forall|j: int| 0 <= j < 32 implies
            #[trigger] verified_digest@[j]
                == spec_hex_pair_byte(
                    declared_digest_hex@[2 * j],
                    declared_digest_hex@[2 * j + 1],
                ) by {
            assert(verified_digest@[j] == decoded_digest@[j]);
        }
    }
    Ok(VerifiedCicByteArrayAdmissionWitness {
        code_len: verified_len,
        code_digest: verified_digest,
        observed_axiom_mask: axiom_mask,
        root_is_monomorphic_thm: true,
        bytearray_ref_bound: true,
    })
}
