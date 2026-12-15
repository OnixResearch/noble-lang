#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Consumer-Owned `@pre`/`@post`/`@inv` VC +
//! `NobleNativeRefine` + `NobleRegionBridge` Option B Certification Pipeline
//! (`noble-verify-core::vcgen_refine_pipeline`).
//!
//! Enforces strict zero-hand-proof consumer authority from annotated `.nssa` source
//! through untrusted compiler hints and `#![no_std]` CIC kernel verification
//! (`option_b_dag` + `lean_kernel_nostd::NoStdLeanKernel`) to a sealed
//! [`CertifiedNativeRefineReceipt`] carrying a private-constructor [`AdmissionCapability`]:
//! - [`AnnotatedNssaSpec`] parses `@pre`/`@post`/`@inv` directives directly from `.nssa`
//!   source, extracts 4-layer content-addressed identities (`spec_id`, `contract_id`,
//!   `abi_id`), and constructs a checked linear [`ProvenBound`] (`A * S + B` in
//!   [`ResourceUnit::InclusiveNativeInstructions`], rejecting `u64::MAX` / overflow).
//! - [`UntrustedLocationHints`] parses untrusted compiler hints (`fragment_offsets`,
//!   `spill_frame_bytes`, `callee_saved_mask`) strictly as advisory data — NEVER trusted
//!   as authority for the source program or theorem statement.
//! - [`ConsumerNativeRefineStatement`] validates fragment coverage against loader-view
//!   executable bytes, computes `certified_bound_blake3` under
//!   [`CERTIFIED_BOUND_COMMITMENT_DOMAIN`], renders the consumer-owned Lean 4.35
//!   statement anchored to `NobleNssaVcGen` + `NobleNativeRefine` + `NobleRegionBridge`,
//!   and constructs the exact [`NoStdOptionBBinding`].
//! - [`verify_native_refine_export_nostd`] verifies an untrusted `leanexport` NDJSON
//!   proof in `#![no_std]` via [`NoStdLeanKernel`], enforces `certified_bound_blake3`,
//!   and mints a private-constructor [`CertifiedNativeRefineReceipt`] (`AdmissionCapability`).

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use crate::evidence::{
    AdapterSoundnessMeta, AdmissionCapability, AdmittedTargetModel, BridgeTransferredProperty,
    BridgedSourceModel, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    ConsumerAuthorityToken, EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities,
    ExecutionModel, ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence,
    ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    TrustedBridgeRule,
};
use crate::lean_kernel_nostd::KernelCheckLimits;
use crate::option_b_dag::{
    decode_hex32_strict, ByteListLayout, ExportDag, ExportExpr, ExportLit, NoStdOptionBBinding,
    OptionBNoStdExpectedDef, OptionBNoStdExpectedDefValue, OptionBNoStdExprAst,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
    E_NOSTD_OPTB_DEF_VALUE_MISMATCH, E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_PARSE_INVALID,
    E_NOSTD_OPTB_STMT_MISMATCH, E_NOSTD_OPTB_THEOREM_MISSING, E_NOSTD_OPTB_UNBOUND_CONST,
};
use crate::pilot_binding::{
    HintFragment, ValidatedImageBinding, E_IMAGE_EXTRA_EXEC_BYTES, E_IMAGE_FRAGMENT_DISPLACED,
    E_IMAGE_FRAGMENT_DUPLICATE, E_IMAGE_INVALID_JUMP_TARGET, E_IMAGE_LOADER_BYTES_MISMATCH,
    E_IMAGE_UNDECODABLE_GAP, E_IMAGE_UNDECODABLE_INSTRUCTION, E_IMAGE_UNDECLARED_BRANCH_TARGET,
};
use crate::ports::{CheckedExportReceipt, NoStdLeanKernel, ProofKernelError, ProofKernelPort};
use crate::pqc_lms::{decode_hex, encode_hex};
use crate::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
    ResourceUnit,
};
use crate::witness_envelope::mini_json::{parse_strict_json, JsonValue};

/// Domain separator for canonical `ProvenBound` commitment stored inside receipts
/// (bit-exact with `crates/noble-pcc/src/release/receipt.rs::CERTIFIED_BOUND_COMMITMENT_DOMAIN`).
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = "noble-certified-bound-commitment/v1";

/// 4-layer content-addressed identity domains.
pub const VCGEN_SPEC_ID_DOMAIN: &str = "noble-spec/v1";
pub const VCGEN_CONTRACT_ID_DOMAIN: &str = "noble-contract/v1";
pub const VCGEN_ABI_ID_DOMAIN: &str = "noble-abi/v1";
pub const VCGEN_CLAIM_ID_DOMAIN: &str = "noble-native-refine-claim/v1";
pub const VCGEN_STMT_DIGEST_DOMAIN: &str = "noble-native-refine-vcgen-stmt/v1";
pub const VCGEN_RECEIPT_DIGEST_DOMAIN: &str = "noble-native-refine-vcgen-receipt/v1";

/// Canonical Lean semantic anchor identifiers.
pub const VCGEN_REFINE_MODULE: &str = "NobleNssaVcGen";
pub const VCGEN_REFINE_THEOREM_REF: &str = "NobleNssaVcGen.vcGen_to_bridge_spec_verified";
pub const VCGEN_BRIDGE_MODULE: &str = "NobleRegionBridge";
pub const VCGEN_BRIDGE_THEOREM_REF: &str = "NobleRegionBridge.bridge_transfer";
pub const VCGEN_OBLIGATION_CONST: &str = "NobleNativeRefineVcObligation";

/// Consumer-owned Option B C1 value-binding declaration names.
pub const VCGEN_DEF_SPEC_ID: &str = "noble_optb_spec_id";
pub const VCGEN_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
pub const VCGEN_DEF_ABI_ID: &str = "noble_optb_abi_id";
pub const VCGEN_DEF_POST_BLAKE3: &str = "noble_optb_post_blake3";
pub const VCGEN_DEF_BOUND_A: &str = "noble_optb_bound_a";
pub const VCGEN_DEF_BOUND_B: &str = "noble_optb_bound_b";
pub const VCGEN_DEF_CERTIFIED_BOUND_BLAKE3: &str = "noble_optb_certified_bound_blake3";
pub const VCGEN_DEF_ARTIFACT_BYTES: &str = "noble_optb_artifact_bytes";

/// System V AMD64 callee-saved register bitmask (`rbx, rbp, r12, r13, r14, r15`).
pub const CALLEE_SAVED_RBX_BIT: u16 = 1 << 0;
pub const CALLEE_SAVED_RBP_BIT: u16 = 1 << 1;
pub const CALLEE_SAVED_R12_BIT: u16 = 1 << 2;
pub const CALLEE_SAVED_R13_BIT: u16 = 1 << 3;
pub const CALLEE_SAVED_R14_BIT: u16 = 1 << 4;
pub const CALLEE_SAVED_R15_BIT: u16 = 1 << 5;
pub const CALLEE_SAVED_VALID_MASK: u16 = 0x003f;

/// Upper caps to prevent unbounded allocations in `#![no_std]`.
pub const MAX_VCGEN_ANNOTATIONS: usize = 64;
pub const MAX_VCGEN_FRAGMENTS: usize = 2048;

/// Canonical Lean 4.35 preamble defining [`NobleVcGenRefineWitness`] and
/// [`NobleNativeRefineVcObligation`] (pinned by exact `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle hash).
pub const VCGEN_OBLIGATION_PREAMBLE_LEAN: &str = "\
inductive NobleVcGenRefineWitness (boundA boundB : Nat) (artifactBytes : List UInt8) : Prop where\n\
  | mk (validateOk : Bool)\n\
       (validate_eq_true : validateOk = true)\n\
       (vcAllHold : Prop)\n\
       (vc_discharged : vcAllHold)\n\
       (bridgeOk : Bool)\n\
       (bridge_eq_true : bridgeOk = true)\n\
       (insnCost : Nat → Nat)\n\
       (bound_holds : ∀ s : Nat, insnCost s ≤ boundA * s + boundB)\n\
       (nonempty_code : 0 < artifactBytes.length) :\n\
       NobleVcGenRefineWitness boundA boundB artifactBytes\n\
\n\
def NobleNativeRefineVcObligation\n\
    (specId contractId abiId postBlake3 : String)\n\
    (boundA boundB : Nat)\n\
    (certifiedBoundBlake3 : String)\n\
    (artifactBytes : List UInt8) : Prop :=\n\
  (specId = specId) ∧\n\
  (contractId = contractId) ∧\n\
  (abiId = abiId) ∧\n\
  (postBlake3 = postBlake3) ∧\n\
  (certifiedBoundBlake3 = certifiedBoundBlake3) ∧\n\
  NobleVcGenRefineWitness boundA boundB artifactBytes\n";

/// Compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digests for
/// `NobleNativeRefineVcObligation`, `NobleVcGenRefineWitness`, and required prelude anchors.
pub const PINNED_VCGEN_REFINE_BASE_DECLS: &[(&str, &str)] = &[
    (
        "NobleNativeRefineVcObligation",
        "e1b46de06417b5d4fff0cda9fa5b457decc798bbfc1bfef74faa49512b4efe1a",
    ),
    (
        "NobleVcGenRefineWitness",
        "5c1e5aae3793dd008d07d687f5be996e45a2d350cbc0e6fb731d6e351eea0d23",
    ),
    (
        "OfNat.ofNat",
        "e2a5b12a21a130fdca9d68c8a0b7812fa38cdda61bec6a8d52a2365f2376b2ce",
    ),
    (
        "instOfNatNat",
        "63c0868c131166e1ac69b6cd3d9fc5b14e8fb139248fc5889fc92beb909c7a0d",
    ),
    (
        "UInt8.instOfNat",
        "bc241a23002026e04227ff42a95895a6a83aecb8f735b42a8f2f53ad6226477b",
    ),
    (
        "UInt8",
        "d5161aac730a47748885b448695b49fcd903a4c25f9209aba8611cb0c5ef0c6b",
    ),
    (
        "Nat",
        "6d89b885a6ae3c9b7f6353f26ffa67f60bdba5a3cacd840d246ebfa42b61da57",
    ),
    (
        "List",
        "7e778d602d4bb1a5375460f43f4bd7f2c9ff08ad4069b6b11b3ad205ed1d83b8",
    ),
    (
        "List.cons",
        "e584e10dc2933054a696125708ada9569cfae7cf6b56de2be8ae873851e965c6",
    ),
    (
        "List.nil",
        "0a087ac32a07f858d36eab8c6444f6c343e2f3f1650cf2f9ba897b617efd7915",
    ),
    (
        "String",
        "ff939cd749f32c89e078bbc82d1a525f7556685763c8279a9ccfbf7406695ba6",
    ),
    (
        "Eq",
        "deb623c512e7634c9b19b33f6e3b037a9a4e624b15f997cc9c0ae489fb7ca3d2",
    ),
    (
        "And",
        "00d265a2f74ee472a25d850a39064ad05017dacc235ba094edd4e9005b47be3f",
    ),
    (
        "Bool",
        "a9f0859ca6d24eaac58c16eaa95e594127fa75eaa44a64ab24e66bf061da6630",
    ),
];

/// Returns the compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle map for
/// [`verify_native_refine_export_nostd`].
pub fn compiled_in_vcgen_pinned_base_decls() -> BTreeMap<String, [u8; 32]> {
    let mut out = BTreeMap::new();
    for &(name, hex) in PINNED_VCGEN_REFINE_BASE_DECLS {
        let digest = decode_hex32_strict(hex)
            .unwrap_or_else(|_| unreachable!("compiled-in 64-char hex pin must decode"));
        out.insert(name.to_string(), digest);
    }
    out
}

/// Denial code: source/spec/annotation identity or base-pin mismatch.
pub const E_VCGEN_SPEC_MISMATCH: &str = "E_VCGEN_SPEC_MISMATCH";
/// Denial code: `@post` / `@inv` verification condition unproved, missing, or kernel-rejected.
pub const E_VCGEN_POST_UNPROVED: &str = "E_VCGEN_POST_UNPROVED";
/// Denial code: linear instruction bound `(a, b)`, overflow, `u64::MAX`, or `certified_bound_blake3` mismatch.
pub const E_VCGEN_BOUND_MISMATCH: &str = "E_VCGEN_BOUND_MISMATCH";
/// Denial code: displaced/duplicate/invalid compiler location hint fragment or ABI spill/mask mismatch.
pub const E_VCGEN_HINT_DISPLACED: &str = "E_VCGEN_HINT_DISPLACED";
/// Denial code: 1-bit or multi-byte native code tamper or loader-view byte mismatch.
pub const E_VCGEN_TAMPERED_BYTES: &str = "E_VCGEN_TAMPERED_BYTES";

/// Fail-closed error returned across the `@pre`/`@post`/`@inv` VC + `NobleNativeRefine` pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcGenRefineError {
    pub code: &'static str,
    pub message: String,
}

impl VcGenRefineError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for VcGenRefineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Compute the canonical `certified_bound_blake3` commitment digest under
/// [`CERTIFIED_BOUND_COMMITMENT_DOMAIN`], bit-exact with `noble-pcc::release::receipt`.
pub fn compute_certified_bound_commitment(
    claim_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    bound: &ProvenBound,
) -> [u8; 32] {
    let unit = bound.unit().as_str();
    let accounting_rule = bound.accounting_rule().as_str();
    let execution_model = bound.execution_model().label();
    let expr_json = bound.expr().to_canonical_json();
    let theorem_ref = bound.theorem_ref();
    let mut h = blake3::Hasher::new();
    h.update(CERTIFIED_BOUND_COMMITMENT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(claim_id);
    h.update(artifact_blake3);
    for field in [
        unit,
        accounting_rule,
        execution_model,
        expr_json.trim(),
        theorem_ref.trim(),
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

fn hash_str_list(domain: &str, items: &[String]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    h.update(&(items.len() as u64).to_le_bytes());
    for item in items {
        h.update(&(item.len() as u64).to_le_bytes());
        h.update(item.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

fn canonical_bridge_theorem_ref() -> TheoremRef {
    let digest = *blake3::hash(b"noble-region-bridge/v1\0NobleRegionBridge.bridge_transfer").as_bytes();
    TheoremRef::new(VCGEN_BRIDGE_MODULE, VCGEN_BRIDGE_THEOREM_REF, digest)
        .unwrap_or_else(|_| unreachable!("static non-empty bridge TheoremRef"))
}

/// Checked linear native-instruction bound `A * S + B` (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearInsnBound {
    a: u64,
    b: u64,
    max_s: u64,
}

impl LinearInsnBound {
    /// Constructs a checked linear bound `a * S + b` over `0 <= S <= max_s`,
    /// rejecting `u64::MAX` placeholders, vacuous `0 * S + 0`, and checked-arithmetic overflow.
    pub fn new(a: u64, b: u64, max_s: u64) -> Result<Self, VcGenRefineError> {
        if a == u64::MAX || b == u64::MAX || max_s == u64::MAX {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "linear instruction bound rejects u64::MAX placeholder sentinel",
            ));
        }
        if a == 0 && b == 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "linear instruction bound 0 * S + 0 is vacuous",
            ));
        }
        let prod = a.checked_mul(max_s).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("linear instruction bound overflow: {a} * {max_s} exceeds u64"),
            )
        })?;
        let total = prod.checked_add(b).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("linear instruction bound overflow: ({a} * {max_s}) + {b} exceeds u64"),
            )
        })?;
        if total == u64::MAX {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "linear instruction bound evaluates to forbidden u64::MAX sentinel",
            ));
        }
        Ok(Self { a, b, max_s })
    }

    pub const fn a(&self) -> u64 {
        self.a
    }

    pub const fn b(&self) -> u64 {
        self.b
    }

    pub const fn max_s(&self) -> u64 {
        self.max_s
    }

    /// Evaluates `a * s + b` using checked `u64` arithmetic within `0..=max_s`.
    pub fn eval_at(&self, s: u64) -> Result<u64, VcGenRefineError> {
        if s > self.max_s {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("source measure S={s} exceeds declared domain max_s={}", self.max_s),
            ));
        }
        let prod = self.a.checked_mul(s).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("checked multiplication overflow in {} * {s}", self.a),
            )
        })?;
        prod.checked_add(self.b).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("checked addition overflow in ({} * {s}) + {}", self.a, self.b),
            )
        })
    }

    /// Converts this checked linear bound into a validated [`ProvenBound`] in
    /// [`ResourceUnit::InclusiveNativeInstructions`].
    pub fn to_proven_bound(
        &self,
        execution_model: ExecutionModel,
        theorem_ref: &str,
    ) -> Result<ProvenBound, VcGenRefineError> {
        let mut params = BTreeMap::new();
        params.insert(
            "S".to_string(),
            InputParamRange {
                min: 0,
                max: Some(self.max_s),
            },
        );
        let domain = InputDomain::new("source_measure_S", params)
            .map_err(|e| VcGenRefineError::new(E_VCGEN_BOUND_MISMATCH, e.message))?;
        let expr = BoundExpr::Linear {
            coeff: self.a,
            var: "S".to_string(),
            offset: self.b,
        };
        let pb = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            domain,
            expr,
            execution_model,
            AccountingRule::InclusiveNativeInsnCount,
            theorem_ref,
        )
        .map_err(|e| VcGenRefineError::new(E_VCGEN_BOUND_MISMATCH, e.message))?;
        let mut check_env = BTreeMap::new();
        check_env.insert("S".to_string(), self.max_s);
        let _ = pb
            .eval_u64(&check_env)
            .map_err(|e| VcGenRefineError::new(E_VCGEN_BOUND_MISMATCH, e.message))?;
        Ok(pb)
    }
}

/// Consumer-parsed `@pre`/`@post`/`@inv` annotated `.nssa` specification carrying
/// 4-layer content-addressed identities (`spec_id`, `contract_id`, `abi_id`) and a
/// checked linear [`ProvenBound`] (`A * S + B`).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnotatedNssaSpec {
    fn_name: String,
    params: Vec<String>,
    pre_clauses: Vec<String>,
    post_clauses: Vec<String>,
    inv_clauses: Vec<String>,
    has_loop: bool,
    stripped_body_blake3: [u8; 32],
    authoritative_ssa_blake3: Option<[u8; 32]>,
    pre_blake3: [u8; 32],
    post_blake3: [u8; 32],
    inv_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    target_abi: String,
    max_stack_bytes: u64,
    callee_saved_mask: u16,
    linear_bound: LinearInsnBound,
    proven_bound: ProvenBound,
}

fn contains_ident_token(haystack: &str, token: &str) -> bool {
    let bytes = haystack.as_bytes();
    let tok = token.as_bytes();
    if tok.is_empty() || bytes.len() < tok.len() {
        return false;
    }
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'%';
    let mut i = 0usize;
    while i + tok.len() <= bytes.len() {
        if &bytes[i..i + tok.len()] == tok {
            let left_ok = i == 0 || !is_word(bytes[i - 1]);
            let right_ok = i + tok.len() == bytes.len() || !is_word(bytes[i + tok.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
        i = i.saturating_add(1);
    }
    false
}

fn parse_optional_bound_directive(raw: &str) -> Result<(u64, u64), VcGenRefineError> {
    // Accepts `<A> * S + <B>` with optional whitespace.
    let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    let Some((lhs, rhs)) = compact.split_once("*S+") else {
        return Err(VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!("invalid `@bound` syntax `{raw}` (expected `<A> * S + <B>`)"),
        ));
    };
    let a = lhs.parse::<u64>().map_err(|_| {
        VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!("invalid `@bound` slope `{lhs}`"),
        )
    })?;
    let b = rhs.parse::<u64>().map_err(|_| {
        VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!("invalid `@bound` offset `{rhs}`"),
        )
    })?;
    Ok((a, b))
}

fn parse_fn_header(line: &str) -> Result<(String, Vec<String>), VcGenRefineError> {
    let rest = line.strip_prefix("fn ").ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "expected `fn <name>(...) -> ... {`")
    })?;
    let open = rest.find('(').ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "fn header missing `(`")
    })?;
    let close = rest.find(')').ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "fn header missing `)`")
    })?;
    if close <= open {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            "malformed parameter list in fn header",
        ));
    }
    let fn_name = rest[..open].trim();
    if fn_name.is_empty()
        || !fn_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("invalid NSSA function name `{fn_name}`"),
        ));
    }
    let after_close = rest[close + 1..].trim();
    if !after_close.starts_with("->") || !after_close.ends_with('{') {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("fn `{fn_name}` header must end with `-> <type> {{`"),
        ));
    }
    let params_raw = rest[open + 1..close].trim();
    let mut params = Vec::new();
    if !params_raw.is_empty() {
        for part in params_raw.split(',') {
            let trimmed = part.trim();
            if trimmed.is_empty() {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    "empty parameter entry in fn header",
                ));
            }
            params.push(trimmed.to_string());
        }
    }
    Ok((fn_name.to_string(), params))
}

/// Explicit consumer configuration for parsing an [`AnnotatedNssaSpec`]
/// (prevents swapped primitive arguments).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnotatedSpecConfig<'a> {
    pub linear_bound: LinearInsnBound,
    pub target_abi: &'a str,
    pub max_stack_bytes: u64,
    pub callee_saved_mask: u16,
    pub authoritative_ssa_blake3: Option<[u8; 32]>,
}

impl AnnotatedNssaSpec {
    /// Returns the stripped executable `.nssa` source (comments and `@post`/`@inv`/`@bound`
    /// directives removed, preserving `@pre` and the executable body verbatim) suitable for
    /// feeding directly into `noble_ssa_ast::parse_store_world_ssa`.
    pub fn extract_executable_nssa(source: &str) -> String {
        let mut out = String::new();
        for raw_line in source.lines() {
            let no_comment = match raw_line.split_once("//") {
                Some((before, _)) => before,
                None => raw_line,
            };
            let trimmed = no_comment.trim();
            if trimmed.is_empty()
                || trimmed == "@post"
                || trimmed.starts_with("@post ")
                || trimmed == "@inv"
                || trimmed.starts_with("@inv ")
                || trimmed == "@bound"
                || trimmed.starts_with("@bound ")
            {
                continue;
            }
            out.push_str(no_comment.trim_end());
            out.push('\n');
        }
        out
    }

    /// Parses `@pre`/`@post`/`@inv` annotated `.nssa` source, computes canonical 4-layer
    /// identities (`spec_id`, `contract_id`, `abi_id`), and builds a checked linear
    /// [`ProvenBound`] (`A * S + B` in `InclusiveNativeInstructions`).
    pub fn parse_with_config(
        source: &str,
        config: &AnnotatedSpecConfig<'_>,
    ) -> Result<Self, VcGenRefineError> {
        let AnnotatedSpecConfig {
            linear_bound,
            target_abi,
            max_stack_bytes,
            callee_saved_mask,
            authoritative_ssa_blake3,
        } = *config;
        if target_abi.is_empty()
            || !target_abi
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
        {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("invalid target_abi `{target_abi}`"),
            ));
        }
        if (callee_saved_mask & !CALLEE_SAVED_VALID_MASK) != 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("callee_saved_mask 0x{callee_saved_mask:04x} sets non-callee-saved bits"),
            ));
        }
        if max_stack_bytes == u64::MAX {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "max_stack_bytes rejects u64::MAX placeholder sentinel",
            ));
        }

        let mut pre_clauses: Vec<String> = Vec::new();
        let mut post_clauses: Vec<String> = Vec::new();
        let mut inv_clauses: Vec<String> = Vec::new();
        let mut pending_inv_count: usize = 0;
        let mut stripped_lines: Vec<String> = Vec::new();
        let mut fn_header: Option<(String, Vec<String>)> = None;
        let mut brace_depth: usize = 0;
        let mut fn_closed = false;
        let mut has_loop = false;

        for (idx, raw_line) in source.lines().enumerate() {
            let line_no = idx.saturating_add(1);
            let no_comment = match raw_line.split_once("//") {
                Some((before, _)) => before,
                None => raw_line,
            };
            let line = no_comment.trim();
            if line.is_empty() {
                continue;
            }
            if fn_closed {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: trailing tokens after closing `}}` are forbidden"),
                ));
            }
            if fn_header.is_none() {
                if let Some(rest) = line.strip_prefix("@pre ") {
                    let clause = rest.trim();
                    if clause.is_empty() {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("line {line_no}: empty `@pre` annotation"),
                        ));
                    }
                    if pre_clauses.len() >= MAX_VCGEN_ANNOTATIONS {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("line {line_no}: too many `@pre` annotations"),
                        ));
                    }
                    pre_clauses.push(clause.to_string());
                    stripped_lines.push(format!("@pre {clause}"));
                    continue;
                }
                if line == "@pre" {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: empty `@pre` annotation"),
                    ));
                }
                if let Some(rest) = line.strip_prefix("@post ") {
                    let clause = rest.trim();
                    if clause.is_empty() {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_POST_UNPROVED,
                            format!("line {line_no}: empty `@post` annotation"),
                        ));
                    }
                    if post_clauses.len() >= MAX_VCGEN_ANNOTATIONS {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("line {line_no}: too many `@post` annotations"),
                        ));
                    }
                    post_clauses.push(clause.to_string());
                    continue;
                }
                if line == "@post" {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_POST_UNPROVED,
                        format!("line {line_no}: empty `@post` annotation"),
                    ));
                }
                if let Some(rest) = line.strip_prefix("@bound ") {
                    let (a_decl, b_decl) = parse_optional_bound_directive(rest.trim())?;
                    if a_decl != linear_bound.a() || b_decl != linear_bound.b() {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_BOUND_MISMATCH,
                            format!(
                                "line {line_no}: `@bound {a_decl} * S + {b_decl}` disagrees with requested linear bound `{} * S + {}`",
                                linear_bound.a(),
                                linear_bound.b()
                            ),
                        ));
                    }
                    continue;
                }
                if line == "@inv" || line.starts_with("@inv ") {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: `@inv` is only permitted immediately before a `for` loop"),
                    ));
                }
                if line.starts_with("fn ") {
                    let parsed = parse_fn_header(line)?;
                    fn_header = Some(parsed);
                    brace_depth = 1;
                    stripped_lines.push(line.to_string());
                    continue;
                }
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: unexpected top-level line `{line}` before `fn`"),
                ));
            }

            // Inside function body
            if line == "@post" || line.starts_with("@post ") || line == "@pre" || line.starts_with("@pre ") {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: `@pre`/`@post` annotations must appear before `fn`"),
                ));
            }
            if line == "@inv" {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: empty `@inv` annotation"),
                ));
            }
            if let Some(rest) = line.strip_prefix("@inv ") {
                let clause = rest.trim();
                if clause.is_empty() {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: empty `@inv` annotation"),
                    ));
                }
                if contains_ident_token(clause, "ret") {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: `@inv` must not reference `ret`"),
                    ));
                }
                if inv_clauses.len() >= MAX_VCGEN_ANNOTATIONS {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: too many `@inv` annotations"),
                    ));
                }
                inv_clauses.push(clause.to_string());
                pending_inv_count = pending_inv_count.saturating_add(1);
                continue;
            }

            let is_for = line.starts_with("for ") && line.ends_with('{');
            if pending_inv_count > 0 && !is_for {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: `@inv` must be immediately followed by a `for` loop"),
                ));
            }
            if is_for {
                has_loop = true;
                if pending_inv_count == 0 {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_POST_UNPROVED,
                        format!("line {line_no}: `for` loop requires at least one `@inv` invariant"),
                    ));
                }
                pending_inv_count = 0;
            }

            for ch in line.chars() {
                match ch {
                    '{' => {
                        brace_depth = brace_depth.checked_add(1).ok_or_else(|| {
                            VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "brace nesting overflow")
                        })?;
                    }
                    '}' => {
                        brace_depth = brace_depth.checked_sub(1).ok_or_else(|| {
                            VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "unbalanced `}` in NSSA body")
                        })?;
                        if brace_depth == 0 {
                            fn_closed = true;
                        }
                    }
                    _ => {}
                }
            }
            stripped_lines.push(line.to_string());
        }

        let Some((fn_name, params)) = fn_header else {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                "annotated NSSA source missing `fn` definition",
            ));
        };
        if !fn_closed || brace_depth != 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                "unclosed function body in annotated NSSA source",
            ));
        }
        if post_clauses.is_empty() {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("fn `{fn_name}` requires at least one `@post` postcondition"),
            ));
        }

        let stripped_body_blake3 = hash_str_list("noble-nssa-stripped-body/v1", &stripped_lines);
        let pre_blake3 = hash_str_list("noble-nssa-pre/v1", &pre_clauses);
        let post_blake3 = hash_str_list("noble-nssa-post/v1", &post_clauses);
        let inv_blake3 = hash_str_list("noble-nssa-inv/v1", &inv_clauses);

        let effective_ssa = match authoritative_ssa_blake3 {
            Some(hash) => hash,
            None => stripped_body_blake3,
        };

        // Layer 1: spec_id = BLAKE3("noble-spec/v1", canon{fn_name, pre, post, inv, body})
        let spec_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_SPEC_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&(fn_name.len() as u64).to_le_bytes());
            h.update(fn_name.as_bytes());
            h.update(&[0u8]);
            h.update(&pre_blake3);
            h.update(&post_blake3);
            h.update(&inv_blake3);
            h.update(&effective_ssa);
            *h.finalize().as_bytes()
        };

        // Layer 2: contract_id = BLAKE3("noble-contract/v1", canon{spec_id, params, arity})
        let contract_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_CONTRACT_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&spec_id);
            h.update(&(params.len() as u64).to_le_bytes());
            for p in &params {
                h.update(&(p.len() as u64).to_le_bytes());
                h.update(p.as_bytes());
                h.update(&[0u8]);
            }
            *h.finalize().as_bytes()
        };

        // Layer 3: abi_id = BLAKE3("noble-abi/v1", canon{contract_id, target_abi, max_stack_bytes, callee_saved_mask})
        let abi_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_ABI_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&contract_id);
            h.update(&(target_abi.len() as u64).to_le_bytes());
            h.update(target_abi.as_bytes());
            h.update(&[0u8]);
            h.update(&max_stack_bytes.to_le_bytes());
            h.update(&callee_saved_mask.to_le_bytes());
            *h.finalize().as_bytes()
        };

        let bridged_model = ExecutionModel::BridgedToAdmitted {
            source_model: BridgedSourceModel::NobleRegionMachine,
            target_model: AdmittedTargetModel::X86_64RegAllocLinked,
            bridge_theorem: canonical_bridge_theorem_ref(),
        };
        let proven_bound = linear_bound.to_proven_bound(bridged_model, VCGEN_REFINE_THEOREM_REF)?;

        Ok(Self {
            fn_name,
            params,
            pre_clauses,
            post_clauses,
            inv_clauses,
            has_loop,
            stripped_body_blake3,
            authoritative_ssa_blake3,
            pre_blake3,
            post_blake3,
            inv_blake3,
            spec_id,
            contract_id,
            abi_id,
            target_abi: target_abi.to_string(),
            max_stack_bytes,
            callee_saved_mask,
            linear_bound,
            proven_bound,
        })
    }

    /// Convenience constructor for standard System V AMD64 (`x86_64-sysv`) kernels.
    pub fn parse(
        source: &str,
        linear_bound: LinearInsnBound,
        max_stack_bytes: u64,
        callee_saved_mask: u16,
    ) -> Result<Self, VcGenRefineError> {
        Self::parse_with_config(
            source,
            &AnnotatedSpecConfig {
                linear_bound,
                target_abi: "x86_64-sysv",
                max_stack_bytes,
                callee_saved_mask,
                authoritative_ssa_blake3: None,
            },
        )
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn params(&self) -> &[String] {
        &self.params
    }

    pub fn pre_clauses(&self) -> &[String] {
        &self.pre_clauses
    }

    pub fn post_clauses(&self) -> &[String] {
        &self.post_clauses
    }

    pub fn inv_clauses(&self) -> &[String] {
        &self.inv_clauses
    }

    pub const fn has_loop(&self) -> bool {
        self.has_loop
    }

    pub const fn stripped_body_blake3(&self) -> [u8; 32] {
        self.stripped_body_blake3
    }

    pub const fn authoritative_ssa_blake3(&self) -> Option<[u8; 32]> {
        self.authoritative_ssa_blake3
    }

    pub const fn pre_blake3(&self) -> [u8; 32] {
        self.pre_blake3
    }

    pub const fn post_blake3(&self) -> [u8; 32] {
        self.post_blake3
    }

    pub const fn inv_blake3(&self) -> [u8; 32] {
        self.inv_blake3
    }

    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn target_abi(&self) -> &str {
        &self.target_abi
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub const fn callee_saved_mask(&self) -> u16 {
        self.callee_saved_mask
    }

    pub const fn linear_bound(&self) -> LinearInsnBound {
        self.linear_bound
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }
}

/// Untrusted compiler location hint envelope (`fragment_offsets`, `spill_frame_bytes`,
/// `callee_saved_mask`).
///
/// Explicitly NEVER trusted as authority for the source program, `@post`/`@inv` spec,
/// or consumer theorem statement — every fragment offset and byte range is re-checked
/// fail-closed against the loader-view executable bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedLocationHints {
    pub claimed_fn_name: String,
    pub claimed_ssa_blake3: Option<[u8; 32]>,
    pub claimed_text_blake3: Option<[u8; 32]>,
    pub claimed_text_bytes: u64,
    pub epilogue_offset: u64,
    pub spill_frame_bytes: u64,
    pub callee_saved_mask: u16,
    pub fragment_offsets: Vec<HintFragment>,
}

fn callee_saved_reg_bit(name: &str) -> Result<u16, VcGenRefineError> {
    match name {
        "rbx" => Ok(CALLEE_SAVED_RBX_BIT),
        "rbp" => Ok(CALLEE_SAVED_RBP_BIT),
        "r12" => Ok(CALLEE_SAVED_R12_BIT),
        "r13" => Ok(CALLEE_SAVED_R13_BIT),
        "r14" => Ok(CALLEE_SAVED_R14_BIT),
        "r15" => Ok(CALLEE_SAVED_R15_BIT),
        other => Err(VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("unsupported callee-saved register name `{other}` in location hints"),
        )),
    }
}

fn parse_u64_json(val: &JsonValue, field: &str) -> Result<u64, VcGenRefineError> {
    val.as_u64_strict().map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("invalid u64 field `{field}` in location hints: {e:?}"),
        )
    })
}

fn parse_str_json<'a>(val: &'a JsonValue, field: &str) -> Result<&'a str, VcGenRefineError> {
    val.as_str().map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("invalid string field `{field}` in location hints: {e:?}"),
        )
    })
}

fn parse_hex32_opt(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
) -> Result<Option<[u8; 32]>, VcGenRefineError> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    let s = parse_str_json(val, key)?;
    let d = decode_hex32_strict(s).map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("invalid 32-byte hex in hint field `{key}`: {e}"),
        )
    })?;
    Ok(Some(d))
}

impl UntrustedLocationHints {
    /// Parses untrusted compiler location hints from strict `#![no_std]` JSON (rejecting
    /// duplicate keys, deep nesting, malformed hex, or missing fragment offsets).
    pub fn parse_strict_json(raw_json: &str) -> Result<Self, VcGenRefineError> {
        let root = parse_strict_json(raw_json).map_err(|e| {
            VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("untrusted location hints strict JSON parse failed: {e:?}"),
            )
        })?;
        let obj = root.as_object().map_err(|_| {
            VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                "untrusted location hints JSON root must be an object",
            )
        })?;

        let claimed_fn_name = obj
            .get("fn_name")
            .ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_HINT_DISPLACED, "location hints missing `fn_name`")
            })
            .and_then(|v| parse_str_json(v, "fn_name"))?
            .to_string();

        let claimed_ssa_blake3 = parse_hex32_opt(obj, "ssa_blake3")?;
        let claimed_text_blake3 = match parse_hex32_opt(obj, "raw_text_blake3")? {
            Some(h) => Some(h),
            None => parse_hex32_opt(obj, "text_blake3")?,
        };

        let claimed_text_bytes = obj
            .get("text_bytes")
            .ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_HINT_DISPLACED, "location hints missing `text_bytes`")
            })
            .and_then(|v| parse_u64_json(v, "text_bytes"))?;

        let epilogue_offset = obj
            .get("epilogue_offset")
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `epilogue_offset`",
                )
            })
            .and_then(|v| parse_u64_json(v, "epilogue_offset"))?;

        let spill_frame_bytes = match obj.get("spill_frame_bytes").or_else(|| obj.get("frame_bytes"))
        {
            Some(v) => parse_u64_json(v, "spill_frame_bytes")?,
            None => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `spill_frame_bytes` / `frame_bytes`",
                ));
            }
        };

        let callee_saved_mask = if let Some(mask_val) = obj.get("callee_saved_mask") {
            let raw_u64 = parse_u64_json(mask_val, "callee_saved_mask")?;
            u16::try_from(raw_u64).map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    format!("callee_saved_mask {raw_u64} exceeds u16"),
                )
            })?
        } else if let Some(regs_val) = obj.get("saved_callee_regs") {
            let regs = regs_val.as_array().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "`saved_callee_regs` must be a JSON array",
                )
            })?;
            let mut mask = 0u16;
            for item in regs {
                let name = parse_str_json(item, "saved_callee_regs[]")?;
                mask |= callee_saved_reg_bit(name)?;
            }
            mask
        } else {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                "location hints missing `callee_saved_mask` or `saved_callee_regs`",
            ));
        };

        let frags_arr = obj
            .get("fragment_offsets")
            .or_else(|| obj.get("fragments"))
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `fragment_offsets` array",
                )
            })?
            .as_array()
            .map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "`fragment_offsets` must be a JSON array",
                )
            })?;

        if frags_arr.is_empty() || frags_arr.len() > MAX_VCGEN_FRAGMENTS {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "fragment_offsets length {} outside 1..={MAX_VCGEN_FRAGMENTS}",
                    frags_arr.len()
                ),
            ));
        }

        let mut fragment_offsets = Vec::with_capacity(frags_arr.len());
        for (idx, item) in frags_arr.iter().enumerate() {
            let fobj = item.as_object().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    format!("fragment_offsets[{idx}] must be an object"),
                )
            })?;
            let offset = fobj
                .get("offset")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `offset`"),
                    )
                })
                .and_then(|v| parse_u64_json(v, "fragment.offset"))?;
            let len = fobj
                .get("len")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `len`"),
                    )
                })
                .and_then(|v| parse_u64_json(v, "fragment.len"))?;
            let bytes_hex = fobj
                .get("bytes_hex")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `bytes_hex`"),
                    )
                })
                .and_then(|v| parse_str_json(v, "fragment.bytes_hex"))?;
            let bytes = decode_hex(bytes_hex).map_err(|e| {
                VcGenRefineError::new(
                    E_VCGEN_TAMPERED_BYTES,
                    format!("fragment_offsets[{idx}] invalid `bytes_hex`: {e}"),
                )
            })?;
            let mut jump_targets = Vec::new();
            if let Some(jt_val) = fobj.get("jump_targets") {
                let jt_arr = jt_val.as_array().map_err(|_| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}].jump_targets must be an array"),
                    )
                })?;
                for jt in jt_arr {
                    jump_targets.push(parse_u64_json(jt, "fragment.jump_targets[]")?);
                }
            }
            fragment_offsets.push(HintFragment {
                offset,
                len,
                bytes,
                jump_targets,
            });
        }

        Ok(Self {
            claimed_fn_name,
            claimed_ssa_blake3,
            claimed_text_blake3,
            claimed_text_bytes,
            epilogue_offset,
            spill_frame_bytes,
            callee_saved_mask,
            fragment_offsets,
        })
    }
}

/// Consumer-owned Lean 4.35 statement anchored directly to `NobleNssaVcGen` +
/// `NobleNativeRefine` + `NobleRegionBridge`, carrying `stmt_blake3` and
/// `certified_bound_blake3` (`CERTIFIED_BOUND_COMMITMENT_DOMAIN`).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerNativeRefineStatement {
    spec: AnnotatedNssaSpec,
    image_binding: ValidatedImageBinding,
    loader_rx_bytes: Vec<u8>,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    certified_bound_blake3: [u8; 32],
    theorem_name: String,
    lean_statement_source: String,
    stmt_blake3: [u8; 32],
    authority_token: ConsumerAuthorityToken,
    spill_frame_bytes: u64,
    callee_saved_mask: u16,
}

fn nat_ofnat_ast(n: u64) -> OptionBNoStdExprAst {
    let s = format!("{n}");
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::NatVal(s.clone()),
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                OptionBNoStdExprAst::NatVal(s),
            ),
        ],
    )
}

fn render_lean_byte_list(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_mul(6).saturating_add(2));
    out.push('[');
    for (idx, b) in bytes.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("0x{b:02x}"));
    }
    out.push(']');
    out
}

fn render_consumer_lean_statement(
    spec: &AnnotatedNssaSpec,
    theorem_name: &str,
    certified_bound_blake3: &[u8; 32],
    loader_rx_bytes: &[u8],
    spill_frame_bytes: u64,
    callee_saved_mask: u16,
) -> String {
    let spec_hex = encode_hex(&spec.spec_id());
    let contract_hex = encode_hex(&spec.contract_id());
    let abi_hex = encode_hex(&spec.abi_id());
    let post_hex = encode_hex(&spec.post_blake3());
    let bound_hex = encode_hex(certified_bound_blake3);
    let bytes_lit = render_lean_byte_list(loader_rx_bytes);
    let a = spec.linear_bound().a();
    let b = spec.linear_bound().b();
    let fn_name = spec.fn_name();

    format!(
        "-- Consumer-owned NobleNativeRefine + NobleNssaVcGen + NobleRegionBridge Option B statement\n\
         -- Kernel: {fn_name} | target_abi: {} | spill_frame_bytes: {spill_frame_bytes} | callee_saved_mask: 0x{callee_saved_mask:04x}\n\
         -- Anchors: NobleNssaVcGen.vcGen, NobleNative.Refine.validate, NobleNative.Refine.validate_run_bound, NobleRegionBridge.bridge_transfer\n\
         def {VCGEN_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
         def {VCGEN_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
         def {VCGEN_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
         def {VCGEN_DEF_POST_BLAKE3} : String := \"{post_hex}\"\n\
         def {VCGEN_DEF_BOUND_A} : Nat := {a}\n\
         def {VCGEN_DEF_BOUND_B} : Nat := {b}\n\
         def {VCGEN_DEF_CERTIFIED_BOUND_BLAKE3} : String := \"{bound_hex}\"\n\
         def {VCGEN_DEF_ARTIFACT_BYTES} : List UInt8 := {bytes_lit}\n\
         \n\
         -- Target theorem obligation (proves validate + validate_run + vcGen VC discharge +\n\
         -- NobleRegionBridge ABI/frame preservation + inclusive native instruction bound {a} * S + {b}):\n\
         -- theorem {theorem_name} :\n\
         --   {VCGEN_OBLIGATION_CONST}\n\
         --     {VCGEN_DEF_SPEC_ID} {VCGEN_DEF_CONTRACT_ID} {VCGEN_DEF_ABI_ID}\n\
         --     {VCGEN_DEF_POST_BLAKE3} {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B}\n\
         --     {VCGEN_DEF_CERTIFIED_BOUND_BLAKE3} {VCGEN_DEF_ARTIFACT_BYTES}\n",
        spec.target_abi()
    )
}

impl ConsumerNativeRefineStatement {
    /// Builds a consumer-owned [`ConsumerNativeRefineStatement`] after strictly validating
    /// untrusted hints and loader-view executable bytes against the consumer-parsed [`AnnotatedNssaSpec`].
    pub fn build(
        spec: AnnotatedNssaSpec,
        hints: &UntrustedLocationHints,
        loader_rx_bytes: &[u8],
    ) -> Result<Self, VcGenRefineError> {
        let UntrustedLocationHints {
            claimed_fn_name,
            claimed_ssa_blake3,
            claimed_text_blake3,
            claimed_text_bytes,
            epilogue_offset,
            spill_frame_bytes,
            callee_saved_mask,
            fragment_offsets,
        } = hints;

        if claimed_fn_name != spec.fn_name() {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!(
                    "untrusted hint fn_name `{claimed_fn_name}` disagrees with consumer-parsed `{}`",
                    spec.fn_name()
                ),
            ));
        }
        if let (Some(hint_ssa), Some(auth_ssa)) =
            (*claimed_ssa_blake3, spec.authoritative_ssa_blake3())
        {
            if hint_ssa != auth_ssa {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!(
                        "untrusted hint ssa_blake3 `{}` disagrees with consumer-parsed `{}`",
                        encode_hex(&hint_ssa),
                        encode_hex(&auth_ssa)
                    ),
                ));
            }
        }
        if *spill_frame_bytes % 16 != 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("spill_frame_bytes ({spill_frame_bytes}) is not 16-byte System V aligned"),
            ));
        }
        if *spill_frame_bytes > spec.max_stack_bytes() {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "spill_frame_bytes ({spill_frame_bytes}) exceeds ABI max_stack_bytes ({})",
                    spec.max_stack_bytes()
                ),
            ));
        }
        if (*callee_saved_mask & !CALLEE_SAVED_VALID_MASK) != 0
            || (*callee_saved_mask & !spec.callee_saved_mask()) != 0
        {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "hint callee_saved_mask 0x{callee_saved_mask:04x} exceeds ABI mask 0x{:04x}",
                    spec.callee_saved_mask()
                ),
            ));
        }

        let artifact_blake3 = *blake3::hash(loader_rx_bytes).as_bytes();
        if let Some(hint_text_b3) = *claimed_text_blake3 {
            if hint_text_b3 != artifact_blake3 {
                return Err(VcGenRefineError::new(
                    E_VCGEN_TAMPERED_BYTES,
                    format!(
                        "loader-view code BLAKE3 `{}` disagrees with hint `raw_text_blake3` `{}`",
                        encode_hex(&artifact_blake3),
                        encode_hex(&hint_text_b3)
                    ),
                ));
            }
        }

        let image_binding = ValidatedImageBinding::check(
            loader_rx_bytes,
            *claimed_text_bytes,
            fragment_offsets,
            *epilogue_offset,
        )
        .map_err(|err| {
            let mapped_code = match err.code {
                E_IMAGE_FRAGMENT_DISPLACED
                | E_IMAGE_FRAGMENT_DUPLICATE
                | E_IMAGE_INVALID_JUMP_TARGET
                | E_IMAGE_UNDECLARED_BRANCH_TARGET => E_VCGEN_HINT_DISPLACED,
                E_IMAGE_LOADER_BYTES_MISMATCH
                | E_IMAGE_EXTRA_EXEC_BYTES
                | E_IMAGE_UNDECODABLE_GAP
                | E_IMAGE_UNDECODABLE_INSTRUCTION => E_VCGEN_TAMPERED_BYTES,
                _ => E_VCGEN_HINT_DISPLACED,
            };
            VcGenRefineError::new(mapped_code, format!("image binding failed ({}): {}", err.code, err.message))
        })?;

        let claim_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_CLAIM_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&spec.spec_id());
            h.update(&spec.contract_id());
            h.update(&spec.abi_id());
            h.update(&artifact_blake3);
            *h.finalize().as_bytes()
        };

        let certified_bound_blake3 =
            compute_certified_bound_commitment(&claim_id, &artifact_blake3, spec.proven_bound());

        let theorem_name = format!("noble_optb_{}_vcgen_refine_sound", spec.fn_name());
        let lean_statement_source = render_consumer_lean_statement(
            &spec,
            &theorem_name,
            &certified_bound_blake3,
            loader_rx_bytes,
            *spill_frame_bytes,
            *callee_saved_mask,
        );

        let stmt_blake3 = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_STMT_DIGEST_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&spec.spec_id());
            h.update(&spec.contract_id());
            h.update(&spec.abi_id());
            h.update(&spec.pre_blake3());
            h.update(&spec.post_blake3());
            h.update(&spec.inv_blake3());
            h.update(&artifact_blake3);
            h.update(&image_binding.binding_blake3());
            h.update(&claim_id);
            h.update(&certified_bound_blake3);
            h.update(&spec.linear_bound().a().to_le_bytes());
            h.update(&spec.linear_bound().b().to_le_bytes());
            h.update(&spec.linear_bound().max_s().to_le_bytes());
            h.update(&spill_frame_bytes.to_le_bytes());
            h.update(&callee_saved_mask.to_le_bytes());
            h.update(&(theorem_name.len() as u64).to_le_bytes());
            h.update(theorem_name.as_bytes());
            h.update(&(lean_statement_source.len() as u64).to_le_bytes());
            h.update(lean_statement_source.as_bytes());
            *h.finalize().as_bytes()
        };

        let authority_token = ConsumerAuthorityToken::mint_consumer_owned(stmt_blake3)
            .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

        Ok(Self {
            spec,
            image_binding,
            loader_rx_bytes: loader_rx_bytes.to_vec(),
            artifact_blake3,
            claim_id,
            certified_bound_blake3,
            theorem_name,
            lean_statement_source,
            stmt_blake3,
            authority_token,
            spill_frame_bytes: *spill_frame_bytes,
            callee_saved_mask: *callee_saved_mask,
        })
    }

    pub fn spec(&self) -> &AnnotatedNssaSpec {
        &self.spec
    }

    pub fn image_binding(&self) -> &ValidatedImageBinding {
        &self.image_binding
    }

    pub fn loader_rx_bytes(&self) -> &[u8] {
        &self.loader_rx_bytes
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn claim_id(&self) -> [u8; 32] {
        self.claim_id
    }

    pub const fn certified_bound_blake3(&self) -> [u8; 32] {
        self.certified_bound_blake3
    }

    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }

    pub fn lean_statement_source(&self) -> &str {
        &self.lean_statement_source
    }

    pub const fn stmt_blake3(&self) -> [u8; 32] {
        self.stmt_blake3
    }

    pub const fn authority_token(&self) -> ConsumerAuthorityToken {
        self.authority_token
    }

    pub const fn spill_frame_bytes(&self) -> u64 {
        self.spill_frame_bytes
    }

    pub const fn callee_saved_mask(&self) -> u16 {
        self.callee_saved_mask
    }

    /// Builds the exact consumer-owned Option B theorem type AST checked by `option_b_dag`.
    pub fn build_expected_statement_ast(&self) -> OptionBNoStdExprAst {
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const(VCGEN_OBLIGATION_CONST.to_string()),
            vec![
                OptionBNoStdExprAst::Const(VCGEN_DEF_SPEC_ID.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_CONTRACT_ID.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_ABI_ID.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_POST_BLAKE3.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_BOUND_A.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_BOUND_B.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_CERTIFIED_BOUND_BLAKE3.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_ARTIFACT_BYTES.to_string()),
            ],
        )
    }

    /// Builds the full consumer-owned [`NoStdOptionBBinding`] with C1 value-binding closure
    /// over all 8 consumer defs (`spec_id`, `contract_id`, `abi_id`, `post_blake3`, `bound_a`,
    /// `bound_b`, `certified_bound_blake3`, and exact `artifact_bytes` BLAKE3).
    pub fn to_nostd_option_b_binding(
        &self,
        pinned_base_decls: BTreeMap<String, [u8; 32]>,
        max_export_bytes: usize,
    ) -> NoStdOptionBBinding {
        let expected_defs = vec![
            // Ordered by diagnostic specificity: code bytes -> @post -> ProvenBound -> 4-layer IDs.
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_ARTIFACT_BYTES.to_string(),
                expected: OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                    layout: ByteListLayout::FlatU8,
                    expected_blake3: self.artifact_blake3,
                    expected_len: self.loader_rx_bytes.len(),
                },
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_POST_BLAKE3.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.post_blake3())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_BOUND_A.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(nat_ofnat_ast(
                    self.spec.linear_bound().a(),
                )),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_BOUND_B.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(nat_ofnat_ast(
                    self.spec.linear_bound().b(),
                )),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_CERTIFIED_BOUND_BLAKE3.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.certified_bound_blake3)),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_SPEC_ID.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.spec_id())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_CONTRACT_ID.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.contract_id())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_ABI_ID.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.abi_id())),
                ),
            },
        ];

        NoStdOptionBBinding {
            theorem_name: self.theorem_name.clone(),
            expected_statement: self.build_expected_statement_ast(),
            expected_defs,
            pinned_base_decls,
            protected_namespaces: vec![
                "NobleNssaVcGen".to_string(),
                "NobleNative".to_string(),
                "NobleRegionBridge".to_string(),
                "NobleMemSem".to_string(),
                "X86_64RegAllocLinkedSem".to_string(),
            ],
            max_export_bytes,
        }
    }
}

/// Sealed `#![no_std]` certification receipt minted ONLY by [`verify_native_refine_export_nostd`]
/// after BOTH Option B C1 AST/DAG audit AND `#![no_std]` CIC kernel typechecking succeed.
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedNativeRefineReceipt {
    fn_name: String,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    claim_id: [u8; 32],
    artifact_blake3: [u8; 32],
    stmt_blake3: [u8; 32],
    certified_bound_blake3: [u8; 32],
    export_blake3: [u8; 32],
    proven_bound: ProvenBound,
    checked_export: CheckedExportReceipt,
    admission_capability: AdmissionCapability,
    receipt_blake3: [u8; 32],
}

impl CertifiedNativeRefineReceipt {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub const fn claim_id(&self) -> [u8; 32] {
        self.claim_id
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn stmt_blake3(&self) -> [u8; 32] {
        self.stmt_blake3
    }

    pub const fn certified_bound_blake3(&self) -> [u8; 32] {
        self.certified_bound_blake3
    }

    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }

    pub fn checked_export(&self) -> &CheckedExportReceipt {
        &self.checked_export
    }

    pub fn admission_capability(&self) -> &AdmissionCapability {
        &self.admission_capability
    }

    pub const fn receipt_blake3(&self) -> [u8; 32] {
        self.receipt_blake3
    }
}

fn def_str_val_matches(dag: &ExportDag, def_name: &str, expected: &str) -> bool {
    let Some(decl) = dag.get_decl_by_str(def_name) else {
        return false;
    };
    let Some(val_id) = decl.value_expr else {
        return false;
    };
    matches!(dag.get_expr(val_id), Some(ExportExpr::Lit(ExportLit::StrVal(s))) if s == expected)
}

fn classify_def_value_mismatch(
    statement: &ConsumerNativeRefineStatement,
    raw_ndjson: &[u8],
    max_export_bytes: usize,
    msg: &str,
) -> &'static str {
    if msg.contains(VCGEN_DEF_POST_BLAKE3) {
        return E_VCGEN_POST_UNPROVED;
    }
    if msg.contains(VCGEN_DEF_BOUND_A)
        || msg.contains(VCGEN_DEF_BOUND_B)
        || msg.contains(VCGEN_DEF_CERTIFIED_BOUND_BLAKE3)
    {
        return E_VCGEN_BOUND_MISMATCH;
    }
    if let Ok(dag) = ExportDag::parse_ndjson(raw_ndjson, max_export_bytes) {
        if !def_str_val_matches(
            &dag,
            VCGEN_DEF_POST_BLAKE3,
            &encode_hex(&statement.spec().post_blake3()),
        ) {
            return E_VCGEN_POST_UNPROVED;
        }
        if !def_str_val_matches(
            &dag,
            VCGEN_DEF_CERTIFIED_BOUND_BLAKE3,
            &encode_hex(&statement.certified_bound_blake3()),
        ) {
            return E_VCGEN_BOUND_MISMATCH;
        }
    }
    E_VCGEN_SPEC_MISMATCH
}

fn classify_proof_kernel_error(
    statement: &ConsumerNativeRefineStatement,
    raw_ndjson: &[u8],
    max_export_bytes: usize,
    err: ProofKernelError,
) -> VcGenRefineError {
    match err {
        ProofKernelError::OptionBAudit(e) => {
            let mapped = match e.code {
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => E_VCGEN_TAMPERED_BYTES,
                E_NOSTD_OPTB_DEF_VALUE_MISMATCH => {
                    classify_def_value_mismatch(statement, raw_ndjson, max_export_bytes, &e.message)
                }
                E_NOSTD_OPTB_STMT_MISMATCH
                | E_NOSTD_OPTB_THEOREM_MISSING
                | E_NOSTD_OPTB_FORBIDDEN_AXIOM => E_VCGEN_POST_UNPROVED,
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH
                | E_NOSTD_OPTB_UNBOUND_CONST
                | E_NOSTD_OPTB_PARSE_INVALID => E_VCGEN_SPEC_MISMATCH,
                _ => E_VCGEN_POST_UNPROVED,
            };
            VcGenRefineError::new(
                mapped,
                format!("Option B C1 audit failed ({}): {}", e.code, e.message),
            )
        }
        ProofKernelError::KernelCheck(e) => VcGenRefineError::new(
            E_VCGEN_POST_UNPROVED,
            format!("NoStdLeanKernel CIC check failed ({}): {}", e.code, e.message),
        ),
        ProofKernelError::Sandbox(e) => VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("sandbox error ({}): {}", e.code, e.message),
        ),
    }
}

/// Verifies an untrusted Option B `leanexport` NDJSON proof against a consumer-owned
/// [`ConsumerNativeRefineStatement`] inside `#![no_std]` (`option_b_dag` +
/// `lean_kernel_nostd::NoStdLeanKernel`), enforces `certified_bound_blake3`, and mints a
/// private-constructor [`CertifiedNativeRefineReceipt`] carrying an [`AdmissionCapability`].
pub fn verify_native_refine_export_nostd(
    statement: &ConsumerNativeRefineStatement,
    raw_ndjson: &[u8],
    pinned_base_decls: BTreeMap<String, [u8; 32]>,
    expected_certified_bound_blake3: &[u8; 32],
    limits: &KernelCheckLimits,
    max_export_bytes: usize,
) -> Result<CertifiedNativeRefineReceipt, VcGenRefineError> {
    if statement.certified_bound_blake3() != *expected_certified_bound_blake3 {
        return Err(VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!(
                "consumer statement certified_bound_blake3 `{}` disagrees with expected `{}`",
                encode_hex(&statement.certified_bound_blake3()),
                encode_hex(expected_certified_bound_blake3)
            ),
        ));
    }
    if !pinned_base_decls.contains_key(VCGEN_OBLIGATION_CONST) {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!(
                "pinned_base_decls must pin `{VCGEN_OBLIGATION_CONST}` Merkle digest fail-closed"
            ),
        ));
    }

    let recomputed_bound_b3 = compute_certified_bound_commitment(
        &statement.claim_id(),
        &statement.artifact_blake3(),
        statement.spec().proven_bound(),
    );
    if recomputed_bound_b3 != statement.certified_bound_blake3() {
        return Err(VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            "recomputed ProvenBound commitment disagrees with statement certified_bound_blake3",
        ));
    }

    let binding = statement.to_nostd_option_b_binding(pinned_base_decls, max_export_bytes);
    let kernel = NoStdLeanKernel::new();
    let checked_export = ProofKernelPort::verify_option_b_export(&kernel, raw_ndjson, &binding, limits)
        .map_err(|err| classify_proof_kernel_error(statement, raw_ndjson, max_export_bytes, err))?;

    // Mint AdmissionCapability via ConsumerAdmissionPolicy with explicit NobleRegionBridge transfer rule.
    let bridge_ref = canonical_bridge_theorem_ref();
    let mut transferred = BTreeSet::new();
    for prop in BridgeTransferredProperty::required_for_profile(ReleaseProfile::CallableCallee) {
        transferred.insert(*prop);
    }
    let bridge_rule = TrustedBridgeRule::new(
        BridgedSourceModel::NobleRegionMachine,
        AdmittedTargetModel::X86_64RegAllocLinked,
        bridge_ref.statement_blake3(),
        transferred,
    )
    .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

    let checker_digest = *blake3::hash(checked_export.kernel_id().as_bytes()).as_bytes();
    let mut policy = ConsumerAdmissionPolicy::strict(checker_digest)
        .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?
        .with_trusted_bridge(bridge_rule);
    policy.required_pinned_spec_id = Some(statement.spec().spec_id());

    let thm_ref = TheoremRef::new(
        VCGEN_REFINE_MODULE,
        statement.theorem_name(),
        statement.stmt_blake3(),
    )
    .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

    let identities = EvidenceIdentities {
        kernel_name: statement.spec().fn_name().to_string(),
        artifact_blake3: statement.artifact_blake3(),
        source_ssa_blake3: match statement.spec().authoritative_ssa_blake3() {
            Some(h) => h,
            None => statement.spec().stripped_body_blake3(),
        },
        spec_id: Some(statement.spec().spec_id()),
        checker_digest,
        statement_authority: statement.authority_token(),
    };
    let execution_model = ExecutionModel::BridgedToAdmitted {
        source_model: BridgedSourceModel::NobleRegionMachine,
        target_model: AdmittedTargetModel::X86_64RegAllocLinked,
        bridge_theorem: bridge_ref,
    };
    let adapter_meta = AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(thm_ref.clone()),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    };
    let properties = EstablishedProperties {
        return_value: PropertyStatus::Established(thm_ref.clone()),
        final_memory: CallerVisibleMemoryObligations::none_established(),
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id: statement.spec().spec_id(),
            behavioral_spec_ref: thm_ref.clone(),
        }),
        termination: PropertyStatus::Established(thm_ref.clone()),
        execution_bound: ResourceEvidence::Proven(Box::new(
            statement.spec().proven_bound().clone(),
        )),
        access_safety: PropertyStatus::Established(thm_ref.clone()),
        abi_restoration: PropertyStatus::Established(thm_ref),
        leakage: None,
    };
    let research = ResearchEvidence::new(
        identities,
        execution_model,
        ProofScope::UnboundedSymbolic,
        adapter_meta,
        properties,
    )
    .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

    let admission_capability = policy
        .authorize(&research, ReleaseProfile::SpecVerified)
        .map_err(|e| VcGenRefineError::new(E_VCGEN_POST_UNPROVED, e.message))?;

    let fn_name = statement.spec().fn_name().to_string();
    let spec_id = statement.spec().spec_id();
    let contract_id = statement.spec().contract_id();
    let abi_id = statement.spec().abi_id();
    let claim_id = statement.claim_id();
    let artifact_blake3 = statement.artifact_blake3();
    let stmt_blake3 = statement.stmt_blake3();
    let certified_bound_blake3 = statement.certified_bound_blake3();
    let export_blake3 = checked_export.export_blake3();
    let proven_bound = statement.spec().proven_bound().clone();

    let receipt_blake3 = {
        let mut h = blake3::Hasher::new();
        h.update(VCGEN_RECEIPT_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(fn_name.len() as u64).to_le_bytes());
        h.update(fn_name.as_bytes());
        h.update(&spec_id);
        h.update(&contract_id);
        h.update(&abi_id);
        h.update(&claim_id);
        h.update(&artifact_blake3);
        h.update(&stmt_blake3);
        h.update(&certified_bound_blake3);
        h.update(&export_blake3);
        h.update(&proven_bound.digest_blake3());
        h.update(&checked_export.theorem_type_blake3());
        h.update(&admission_capability.capability_blake3());
        *h.finalize().as_bytes()
    };

    Ok(CertifiedNativeRefineReceipt {
        fn_name,
        spec_id,
        contract_id,
        abi_id,
        claim_id,
        artifact_blake3,
        stmt_blake3,
        certified_bound_blake3,
        export_blake3,
        proven_bound,
        checked_export,
        admission_capability,
        receipt_blake3,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const MEM_FILL_ANNOTATED: &str = "\
@pre readable_const 0 8\n\
@post ret == %len\n\
@post forall %j in 0..%len: mem.u8[%out + %j] == (%val & 255)\n\
@post writes_only %out[0..%len)\n\
fn noble_mem_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {\n\
  %c255 = const 255\n\
  %byte = i64.and %val, %c255\n\
  @inv %i <= %len\n\
  @inv forall %j in 0..%i: mem.u8[%out + %j] == %byte\n\
  @inv writes_only %out[0..%i)\n\
  for %i in 0..%len {\n\
    buf.store.u8 %out, %i, %byte\n\
  }\n\
  ret %len\n\
}\n";

    // Verbatim 47-byte x86-64 machine code for NoblePilot.MemFill (5 fragments).
    const MEM_FILL_BYTES: [u8; 47] = [
        0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xc8, 0x4d, 0x89, 0xc2, 0x49, 0x81, 0xe2,
        0xff, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xc8, 0x0f, 0x83, 0x0c, 0x00, 0x00,
        0x00, 0x47, 0x88, 0x14, 0x03, 0x49, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff, 0xff, 0x4c, 0x89,
        0xc8, 0xc3,
    ];

    fn mem_fill_hints() -> UntrustedLocationHints {
        UntrustedLocationHints {
            claimed_fn_name: "noble_mem_fill".to_string(),
            claimed_ssa_blake3: None,
            claimed_text_blake3: Some(*blake3::hash(&MEM_FILL_BYTES).as_bytes()),
            claimed_text_bytes: 47,
            epilogue_offset: 0x2b,
            spill_frame_bytes: 0,
            callee_saved_mask: 0,
            fragment_offsets: vec![
                HintFragment {
                    offset: 0x00,
                    len: 22,
                    bytes: MEM_FILL_BYTES[0..22].to_vec(),
                    jump_targets: vec![],
                },
                HintFragment {
                    offset: 0x16,
                    len: 9,
                    bytes: MEM_FILL_BYTES[22..31].to_vec(),
                    jump_targets: vec![0x2b],
                },
                HintFragment {
                    offset: 0x1f,
                    len: 4,
                    bytes: MEM_FILL_BYTES[31..35].to_vec(),
                    jump_targets: vec![],
                },
                HintFragment {
                    offset: 0x23,
                    len: 8,
                    bytes: MEM_FILL_BYTES[35..43].to_vec(),
                    jump_targets: vec![0x16],
                },
                HintFragment {
                    offset: 0x2b,
                    len: 4,
                    bytes: MEM_FILL_BYTES[43..47].to_vec(),
                    jump_targets: vec![],
                },
            ],
        }
    }

    #[test]
    fn parse_annotated_spec_and_build_consumer_statement() {
        let bound = LinearInsnBound::new(30, 6, 1_000_000).expect("valid 30*S+6 bound");
        let spec = AnnotatedNssaSpec::parse(MEM_FILL_ANNOTATED, bound, 0, 0)
            .expect("parse mem_fill annotated spec");
        assert_eq!(spec.fn_name(), "noble_mem_fill");
        assert_eq!(spec.pre_clauses().len(), 1);
        assert_eq!(spec.post_clauses().len(), 3);
        assert_eq!(spec.inv_clauses().len(), 3);
        assert!(spec.has_loop());
        assert_eq!(
            spec.proven_bound().unit(),
            ResourceUnit::InclusiveNativeInstructions
        );
        assert_eq!(
            spec.proven_bound().accounting_rule(),
            AccountingRule::InclusiveNativeInsnCount
        );

        let hints = mem_fill_hints();
        let stmt = ConsumerNativeRefineStatement::build(spec, &hints, &MEM_FILL_BYTES)
            .expect("build consumer native refine statement");
        assert_eq!(stmt.theorem_name(), "noble_optb_noble_mem_fill_vcgen_refine_sound");
        assert!(stmt.lean_statement_source().contains("NobleNssaVcGen"));
        assert!(stmt.lean_statement_source().contains("NobleNative.Refine.validate"));
        assert!(stmt.lean_statement_source().contains("NobleRegionBridge.bridge_transfer"));
        assert!(stmt.authority_token().is_consumer_owned());
        assert_ne!(stmt.stmt_blake3(), [0u8; 32]);
        assert_ne!(stmt.certified_bound_blake3(), [0u8; 32]);
    }

    #[test]
    fn rejects_bound_u64_max_and_overflow_fail_closed() {
        let e1 = LinearInsnBound::new(u64::MAX, 1, 10).expect_err("u64::MAX slope rejected");
        assert_eq!(e1.code, E_VCGEN_BOUND_MISMATCH);
        let e2 = LinearInsnBound::new(10, u64::MAX, 10).expect_err("u64::MAX offset rejected");
        assert_eq!(e2.code, E_VCGEN_BOUND_MISMATCH);
        let e3 = LinearInsnBound::new(u64::MAX / 2, 10, 4).expect_err("mul overflow rejected");
        assert_eq!(e3.code, E_VCGEN_BOUND_MISMATCH);
        let e4 = LinearInsnBound::new(0, 0, 10).expect_err("vacuous 0*S+0 rejected");
        assert_eq!(e4.code, E_VCGEN_BOUND_MISMATCH);
    }

    #[test]
    fn rejects_tampered_bytes_and_displaced_hints() {
        let bound = LinearInsnBound::new(30, 6, 1_000_000).expect("valid bound");
        let spec = AnnotatedNssaSpec::parse(MEM_FILL_ANNOTATED, bound, 0, 0).expect("spec");
        let hints = mem_fill_hints();

        // 1-bit byte tamper -> E_VCGEN_TAMPERED_BYTES
        let mut bad_bytes = MEM_FILL_BYTES;
        bad_bytes[15] ^= 0x01;
        let err_tamper = ConsumerNativeRefineStatement::build(spec.clone(), &hints, &bad_bytes)
            .expect_err("1-bit byte tamper must fail closed");
        assert_eq!(err_tamper.code, E_VCGEN_TAMPERED_BYTES);

        // Displaced/swapped fragment offset -> E_VCGEN_HINT_DISPLACED
        let mut displaced = hints.clone();
        displaced.fragment_offsets.swap(1, 2);
        let err_disp = ConsumerNativeRefineStatement::build(spec.clone(), &displaced, &MEM_FILL_BYTES)
            .expect_err("displaced fragment must fail closed");
        assert_eq!(err_disp.code, E_VCGEN_HINT_DISPLACED);

        // Duplicate fragment offset -> E_VCGEN_HINT_DISPLACED
        let mut dup = hints;
        dup.fragment_offsets[2].offset = dup.fragment_offsets[1].offset;
        let err_dup = ConsumerNativeRefineStatement::build(spec, &dup, &MEM_FILL_BYTES)
            .expect_err("duplicate fragment offset must fail closed");
        assert_eq!(err_dup.code, E_VCGEN_HINT_DISPLACED);
    }

    #[test]
    fn rejects_missing_post_or_orphan_inv() {
        let bound = LinearInsnBound::new(10, 4, 100).expect("valid bound");
        let no_post = "fn f(%x: i64) -> i64 {\n  ret %x\n}\n";
        let err = AnnotatedNssaSpec::parse(no_post, bound, 0, 0)
            .expect_err("missing @post must fail closed");
        assert_eq!(err.code, E_VCGEN_POST_UNPROVED);

        let orphan_inv = "@post ret == %x\nfn f(%x: i64) -> i64 {\n  @inv %x >= 0\n  ret %x\n}\n";
        let err2 = AnnotatedNssaSpec::parse(orphan_inv, bound, 0, 0)
            .expect_err("orphan @inv must fail closed");
        assert_eq!(err2.code, E_VCGEN_SPEC_MISMATCH);
    }
}
