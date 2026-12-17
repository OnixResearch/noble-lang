#![forbid(unsafe_code)]
//! Consumer-owned first-order `.nssa` refinement types, canonical `refine_type_id`
//! hashing, capture-avoiding desugaring into `@pre`/`@post` VC obligations, fail-closed
//! forgery rejection (`E_REFINE_INVARIANT_FORGERY`), and contravariant-input /
//! covariant-output subtyping variance verification (`check_refinement_subtyping_variance`,
//! `E_NSTO_SUBTYPE_VARIANCE_VIOLATION`).
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO POSIX, ZERO `..` struct
//! wildcards, ZERO raw `bool` parameters on public APIs. Extracted submodule of [`super`]
//! to preserve the bedrock LOC ceiling on `vcgen_refine_pipeline.rs`.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::blake3_core::blake3_hash_domain_nul_payload;

use super::{encode_hex, VcGenRefineError, VCGEN_CONTRACT_ID_DOMAIN, VCGEN_SPEC_ID_DOMAIN};

/// Content-addressed domain separator for `refine_type_id` (bit-exact with `noble-ssa-ast`).
pub const REFINE_TYPE_ID_DOMAIN: &str = "noble-refine-type/v1";

/// Content-addressed domain separator for canonical POD struct refinement digests.
pub const REFINE_STRUCT_ID_DOMAIN: &str = "noble-refine-struct/v1";

/// Content-addressed domain separator for refinement subtyping edges (`A <: B`).
pub const REFINE_SUBTYPE_EDGE_DOMAIN: &str = "noble-refine-subtype-edge/v1";

/// Content-addressed domain separator for callee upgrade variance certificates (`C -> C'`).
pub const REFINE_UPGRADE_CERT_DOMAIN: &str = "noble-refine-upgrade-cert/v1";

/// Content-addressed domain separator for desugared refinement VC obligations.
pub const REFINE_VC_OBLIGATION_DOMAIN: &str = "noble-refine-vc-obligation/v1";

/// Canonical wire format version byte (bit-exact with `noble-ssa-ast`).
pub const REFINE_CANON_FORMAT_VERSION: u8 = 1;

/// Machine-checkable fail-closed denial codes.
pub const E_REFINE_UNSUPPORTED_PRED: &str = "E_REFINE_UNSUPPORTED_PRED";
pub const E_REFINE_ALIAS_CYCLE: &str = "E_REFINE_ALIAS_CYCLE";
pub const E_REFINE_UNKNOWN_ALIAS: &str = "E_REFINE_UNKNOWN_ALIAS";
pub const E_REFINE_DUPLICATE_DECL: &str = "E_REFINE_DUPLICATE_DECL";
pub const E_REFINE_BINDER_CAPTURE: &str = "E_REFINE_BINDER_CAPTURE";
pub const E_REFINE_PARSE: &str = "E_REFINE_PARSE";
pub const E_REFINE_DEPTH_EXCEEDED: &str = "E_REFINE_DEPTH_EXCEEDED";
pub const E_REFINE_CAPACITY_EXCEEDED: &str = "E_REFINE_CAPACITY_EXCEEDED";
pub const E_REFINE_INVARIANT_FORGERY: &str = "E_REFINE_INVARIANT_FORGERY";
pub const E_NSTO_SUBTYPE_VARIANCE_VIOLATION: &str = "E_NSTO_SUBTYPE_VARIANCE_VIOLATION";

/// Deterministic structural limits.
pub const MAX_REFINE_PRED_DEPTH: usize = 32;
pub const MAX_REFINE_ALIASES: usize = 256;
pub const MAX_REFINE_STRUCTS: usize = 128;
pub const MAX_REFINE_STRUCT_FIELDS: usize = 64;
pub const MAX_REFINE_PARAMS: usize = 16;
pub const MAX_REFINE_CONJUNCTS: usize = 64;
pub const MAX_REFINE_ALIAS_CHAIN: usize = 32;
pub const MAX_REFINE_TOKENS: usize = 1024;
pub const MAX_REFINE_SUBTYPE_SPLITS: usize = 8;
pub const MAX_REFINE_EXCLUDED_VALS: usize = 64;

/// Private-constructor 32-byte content-addressed refinement type digest (`refine_type_id`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RefineTypeId([u8; 32]);

impl RefineTypeId {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.0)
    }
}

impl fmt::Display for RefineTypeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Closed enum of first-order scalar primitive types permitted in `.nssa` refinement types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefinePrimType {
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    Bool,
}

impl RefinePrimType {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "bool" => Some(Self::Bool),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::Bool => "bool",
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 3,
            Self::U64 => 4,
            Self::I8 => 5,
            Self::I16 => 6,
            Self::I32 => 7,
            Self::I64 => 8,
            Self::Bool => 9,
        }
    }

    pub const fn value_bounds(self) -> (i128, i128) {
        match self {
            Self::U8 => (0, u8::MAX as i128),
            Self::U16 => (0, u16::MAX as i128),
            Self::U32 => (0, u32::MAX as i128),
            Self::U64 => (0, u64::MAX as i128),
            Self::I8 => (i8::MIN as i128, i8::MAX as i128),
            Self::I16 => (i16::MIN as i128, i16::MAX as i128),
            Self::I32 => (i32::MIN as i128, i32::MAX as i128),
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::Bool => (0, 1),
        }
    }
}

/// Pure first-order arithmetic / bitwise binary operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefineArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
}

impl RefineArithOp {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Div => 4,
            Self::Rem => 5,
            Self::Band => 6,
            Self::Bor => 7,
            Self::Bxor => 8,
            Self::Shl => 9,
            Self::Shr => 10,
        }
    }

    pub const fn is_commutative(self) -> bool {
        matches!(self, Self::Add | Self::Mul | Self::Band | Self::Bor | Self::Bxor)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Band => "&",
            Self::Bor => "|",
            Self::Bxor => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
        }
    }
}

/// Surface comparison operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefineCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Canonical comparison operators (`Gt` and `Ge` statically eliminated).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CanonCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
}

impl CanonCmpOp {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Eq => 1,
            Self::Ne => 2,
            Self::Lt => 3,
            Self::Le => 4,
        }
    }

    pub const fn is_symmetric(self) -> bool {
        matches!(self, Self::Eq | Self::Ne)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefineExpr {
    SelfBinder,
    DeBruijn(u32),
    Var(String),
    FieldRef { base: String, field: String },
    Imm(u64),
    BinOp { op: RefineArithOp, lhs: Box<RefineExpr>, rhs: Box<RefineExpr> },
    BitNot(Box<RefineExpr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefinePred {
    BoolLit(bool),
    Cmp { op: RefineCmpOp, lhs: RefineExpr, rhs: RefineExpr },
    Not(Box<RefinePred>),
    And(Box<RefinePred>, Box<RefinePred>),
    Or(Box<RefinePred>, Box<RefinePred>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CanonFieldBase {
    DeBruijn(u32),
    Var(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonRefineExpr {
    DeBruijn(u32),
    Imm(u64),
    Var(String),
    FieldRef { base: CanonFieldBase, field: String },
    BinOp { op: RefineArithOp, lhs: Box<CanonRefineExpr>, rhs: Box<CanonRefineExpr> },
    BitNot(Box<CanonRefineExpr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonRefinePred {
    BoolLit(bool),
    Cmp { op: CanonCmpOp, lhs: CanonRefineExpr, rhs: CanonRefineExpr },
    Not(Box<CanonRefinePred>),
    And(Vec<CanonRefinePred>),
    Or(Vec<CanonRefinePred>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefineBaseType {
    Prim(RefinePrimType),
    Alias(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinedTypeRef {
    pub base: RefineBaseType,
    pub inline_binder: Option<String>,
    pub inline_pred: Option<RefinePred>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAliasDecl {
    pub name: String,
    pub base: RefineBaseType,
    pub binder: Option<String>,
    pub pred: RefinePred,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PodFieldDecl {
    pub name: String,
    pub ty: RefinedTypeRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PodStructDecl {
    pub name: String,
    pub fields: Vec<PodFieldDecl>,
    pub invariants: Vec<RefinePred>,
}

/// Private-constructor canonical refinement type carrying `refine_type_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalRefinedType {
    base_prim: RefinePrimType,
    canon_pred: CanonRefinePred,
    canon_bytes: Vec<u8>,
    refine_type_id: RefineTypeId,
}

impl CanonicalRefinedType {
    pub const fn base_prim(&self) -> RefinePrimType {
        self.base_prim
    }

    pub fn canon_pred(&self) -> &CanonRefinePred {
        &self.canon_pred
    }

    pub fn canon_bytes(&self) -> &[u8] {
        &self.canon_bytes
    }

    pub const fn refine_type_id(&self) -> RefineTypeId {
        self.refine_type_id
    }

    pub fn canon_pred_string(&self) -> String {
        format_canon_pred(&self.canon_pred)
    }

    /// Construct an unrefined primitive canonical type (`pred = true`).
    pub fn unrefined(base_prim: RefinePrimType) -> Result<Self, VcGenRefineError> {
        let canon_pred = CanonRefinePred::BoolLit(true);
        let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &canon_pred)?;
        Ok(Self {
            base_prim,
            canon_pred,
            canon_bytes,
            refine_type_id,
        })
    }
}

/// Canonicalized POD struct definition carrying per-field canonical types and cross-field `@inv`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalPodStruct {
    name: String,
    fields: Vec<(String, CanonicalRefinedType)>,
    canon_invariants: Vec<CanonRefinePred>,
    struct_type_id: RefineTypeId,
}

impl CanonicalPodStruct {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn fields(&self) -> &[(String, CanonicalRefinedType)] {
        &self.fields
    }

    pub fn field_type(&self, field_name: &str) -> Option<&CanonicalRefinedType> {
        self.fields
            .iter()
            .find(|(n, _)| n == field_name)
            .map(|(_, ty)| ty)
    }

    pub fn canon_invariants(&self) -> &[CanonRefinePred] {
        &self.canon_invariants
    }

    pub const fn struct_type_id(&self) -> RefineTypeId {
        self.struct_type_id
    }
}

/// Origin classification for each consumer-desugared refinement VC obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefinementObligationOrigin {
    ParamRefinementPre,
    ParamPodFieldPre,
    ParamPodStructInvPre,
    ExplicitPre,
    ReturnRefinementPost,
    ReturnPodFieldPost,
    ReturnPodStructInvPost,
    ExplicitPost,
    CallSiteArgCheck,
    PodConstructorFieldCheck,
    PodConstructorStructInvCheck,
    PodUpdaterFieldCheck,
    PodUpdaterStructInvCheck,
}

impl RefinementObligationOrigin {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ParamRefinementPre => "param_refinement_pre",
            Self::ParamPodFieldPre => "param_pod_field_pre",
            Self::ParamPodStructInvPre => "param_pod_struct_inv_pre",
            Self::ExplicitPre => "explicit_pre",
            Self::ReturnRefinementPost => "return_refinement_post",
            Self::ReturnPodFieldPost => "return_pod_field_post",
            Self::ReturnPodStructInvPost => "return_pod_struct_inv_post",
            Self::ExplicitPost => "explicit_post",
            Self::CallSiteArgCheck => "call_site_arg_check",
            Self::PodConstructorFieldCheck => "pod_constructor_field_check",
            Self::PodConstructorStructInvCheck => "pod_constructor_struct_inv_check",
            Self::PodUpdaterFieldCheck => "pod_updater_field_check",
            Self::PodUpdaterStructInvCheck => "pod_updater_struct_inv_check",
        }
    }
}

/// Single consumer-desugared refinement VC obligation bound by BLAKE3 digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DesugaredRefinementVc {
    origin: RefinementObligationOrigin,
    target_label: String,
    canon_pred: CanonRefinePred,
    canonical_clause: String,
    lean_obligation: String,
    digest_blake3: [u8; 32],
}

impl DesugaredRefinementVc {
    pub const fn origin(&self) -> RefinementObligationOrigin {
        self.origin
    }

    pub fn target_label(&self) -> &str {
        &self.target_label
    }

    pub fn canon_pred(&self) -> &CanonRefinePred {
        &self.canon_pred
    }

    pub fn canonical_clause(&self) -> &str {
        &self.canonical_clause
    }

    pub fn lean_obligation(&self) -> &str {
        &self.lean_obligation
    }

    pub const fn digest_blake3(&self) -> [u8; 32] {
        self.digest_blake3
    }
}

/// Resolved type of a parameter or return value (either refined scalar or POD struct).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedParamType {
    Scalar(CanonicalRefinedType),
    PodStruct(CanonicalPodStruct),
}

impl ResolvedParamType {
    pub const fn type_id(&self) -> RefineTypeId {
        match self {
            Self::Scalar(s) => s.refine_type_id(),
            Self::PodStruct(p) => p.struct_type_id(),
        }
    }
}

/// Consumer-owned desugared specification for one `.nssa` function carrying canonical
/// `refine_type_id`s, desugared `@pre`/`@post` VC obligations, checked call/struct-site
/// obligations, zero-overhead stripped executable `.nssa`, and Layer 1/2 `spec_id`/`contract_id`.
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DesugaredRefinementSpec {
    fn_name: String,
    param_names: Vec<String>,
    param_types: Vec<ResolvedParamType>,
    return_type: ResolvedParamType,
    desugared_pre_obligations: Vec<DesugaredRefinementVc>,
    desugared_post_obligations: Vec<DesugaredRefinementVc>,
    checked_site_obligations: Vec<DesugaredRefinementVc>,
    executable_nssa_lines: Vec<String>,
    runtime_checks_injected: usize,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
}

impl DesugaredRefinementSpec {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn param_names(&self) -> &[String] {
        &self.param_names
    }

    pub fn param_types(&self) -> &[ResolvedParamType] {
        &self.param_types
    }

    pub fn return_type(&self) -> &ResolvedParamType {
        &self.return_type
    }

    pub fn desugared_pre_obligations(&self) -> &[DesugaredRefinementVc] {
        &self.desugared_pre_obligations
    }

    pub fn desugared_post_obligations(&self) -> &[DesugaredRefinementVc] {
        &self.desugared_post_obligations
    }

    pub fn checked_site_obligations(&self) -> &[DesugaredRefinementVc] {
        &self.checked_site_obligations
    }

    pub fn executable_nssa_lines(&self) -> &[String] {
        &self.executable_nssa_lines
    }

    pub const fn runtime_checks_injected(&self) -> usize {
        self.runtime_checks_injected
    }

    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }
}

/// Content-addressed refinement subtyping certificate edge `sub_type_id <: sup_type_id`.
/// Private constructor — minted only after semantic entailment succeeds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefinementSubtypeEdge {
    sub_type_id: RefineTypeId,
    sup_type_id: RefineTypeId,
    edge_digest_blake3: [u8; 32],
}

impl RefinementSubtypeEdge {
    pub const fn sub_type_id(&self) -> RefineTypeId {
        self.sub_type_id
    }

    pub const fn sup_type_id(&self) -> RefineTypeId {
        self.sup_type_id
    }

    pub const fn edge_digest_blake3(&self) -> [u8; 32] {
        self.edge_digest_blake3
    }
}

/// Callee contract descriptor for contravariant-input / covariant-output upgrade checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementCalleeContract {
    pub param_types: Vec<CanonicalRefinedType>,
    pub return_type: CanonicalRefinedType,
    pub max_stack_bytes: u64,
    pub max_insn_bound: u64,
}

impl RefinementCalleeContract {
    /// Compute canonical Layer-2 contract digest over parameter & return `refine_type_id`s
    /// and resource bounds (invariant to alias names and conjunct ordering).
    pub fn canonical_contract_id(&self) -> Result<[u8; 32], VcGenRefineError> {
        let Self {
            param_types,
            return_type,
            max_stack_bytes,
            max_insn_bound,
        } = self;
        let mut payload = Vec::new();
        encode_u32_le(param_types.len(), "callee_params", &mut payload)?;
        for pt in param_types {
            payload.extend_from_slice(pt.refine_type_id().as_bytes());
        }
        payload.extend_from_slice(return_type.refine_type_id().as_bytes());
        payload.extend_from_slice(&max_stack_bytes.to_le_bytes());
        payload.extend_from_slice(&max_insn_bound.to_le_bytes());
        Ok(blake3_hash_domain_nul_payload(
            VCGEN_CONTRACT_ID_DOMAIN.as_bytes(),
            &payload,
        ))
    }
}

/// Content-addressed zero-reproof live callee upgrade certificate (`C -> C'`) proving:
/// - contravariant input widening (`in_C[i] <: in_C'[i]` for all `i`),
/// - covariant output narrowing (`out_C' <: out_C`), and
/// - monotone resource bounds (`stack' <= stack && insn' <= insn`).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementUpgradeCertificate {
    input_edges: Vec<RefinementSubtypeEdge>,
    output_edge: RefinementSubtypeEdge,
    old_contract_id: [u8; 32],
    new_contract_id: [u8; 32],
    certificate_blake3: [u8; 32],
}

impl RefinementUpgradeCertificate {
    pub fn input_edges(&self) -> &[RefinementSubtypeEdge] {
        &self.input_edges
    }

    pub const fn output_edge(&self) -> RefinementSubtypeEdge {
        self.output_edge
    }

    pub const fn old_contract_id(&self) -> [u8; 32] {
        self.old_contract_id
    }

    pub const fn new_contract_id(&self) -> [u8; 32] {
        self.new_contract_id
    }

    pub const fn certificate_blake3(&self) -> [u8; 32] {
        self.certificate_blake3
    }
}

/// Capture-avoiding fresh binder allocator emitting deterministic `__nref_<k>` names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FreshBinderGen {
    next_id: u64,
    reserved: BTreeSet<String>,
}

impl FreshBinderGen {
    pub fn new(reserved: BTreeSet<String>) -> Self {
        Self { next_id: 0, reserved }
    }

    pub fn reserve(&mut self, name: impl Into<String>) {
        self.reserved.insert(name.into());
    }

    pub fn fresh_binder(&mut self) -> String {
        loop {
            let candidate = format!("__nref_{}", self.next_id);
            self.next_id = self.next_id.saturating_add(1);
            if !self.reserved.contains(&candidate) {
                self.reserved.insert(candidate.clone());
                return candidate;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Tokenizer & Strict First-Order Predicate Parser (bit-exact with noble-ssa-ast)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Imm(u64),
    True,
    False,
    LParen,
    RParen,
    Dot,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Shl,
    Shr,
    EqEq,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    Bang,
}

fn is_forbidden_pred_keyword(ident: &str) -> bool {
    matches!(
        ident,
        "fn"
            | "move"
            | "lambda"
            | "fun"
            | "forall"
            | "exists"
            | "dyn"
            | "impl"
            | "alloc"
            | "malloc"
            | "free"
            | "mem"
            | "old"
            | "buf"
            | "load"
            | "store"
            | "call"
            | "call_sw"
            | "deref"
            | "mut"
            | "ptr"
            | "unsafe"
            | "async"
            | "await"
    )
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn tokenize_refine_pred(raw: &str) -> Result<Vec<Tok>, VcGenRefineError> {
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    let mut toks = Vec::new();
    while i < bytes.len() {
        if toks.len() >= MAX_REFINE_TOKENS {
            return Err(VcGenRefineError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!("refinement predicate exceeds token cap ({MAX_REFINE_TOKENS})"),
            ));
        }
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i = i.saturating_add(1);
            continue;
        }
        if matches!(b, b'[' | b']' | b'{' | b'}' | b';' | b'"' | b'\'' | b'@' | b'$' | b'?' | b':') {
            return Err(VcGenRefineError::new(
                E_REFINE_UNSUPPORTED_PRED,
                format!("forbidden non-first-order token `{}` in refinement predicate", char::from(b)),
            ));
        }
        if i + 1 < bytes.len() {
            match (b, bytes[i + 1]) {
                (b'=', b'>') => {
                    return Err(VcGenRefineError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        "closure / implication arrow `=>` is forbidden in refinement predicates",
                    ));
                }
                (b'-', b'>') => {
                    return Err(VcGenRefineError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        "function arrow `->` is forbidden in refinement predicates",
                    ));
                }
                (b'=', b'=') => {
                    toks.push(Tok::EqEq);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'!', b'=') => {
                    toks.push(Tok::BangEq);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'<', b'=') => {
                    toks.push(Tok::Le);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'>', b'=') => {
                    toks.push(Tok::Ge);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'<', b'<') => {
                    toks.push(Tok::Shl);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'>', b'>') => {
                    toks.push(Tok::Shr);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'&', b'&') => {
                    toks.push(Tok::AndAnd);
                    i = i.saturating_add(2);
                    continue;
                }
                (b'|', b'|') => {
                    toks.push(Tok::OrOr);
                    i = i.saturating_add(2);
                    continue;
                }
                _ => {}
            }
        }
        match b {
            b'(' => {
                toks.push(Tok::LParen);
                i = i.saturating_add(1);
            }
            b')' => {
                toks.push(Tok::RParen);
                i = i.saturating_add(1);
            }
            b'.' => {
                toks.push(Tok::Dot);
                i = i.saturating_add(1);
            }
            b'+' => {
                toks.push(Tok::Plus);
                i = i.saturating_add(1);
            }
            b'-' => {
                toks.push(Tok::Minus);
                i = i.saturating_add(1);
            }
            b'*' => {
                toks.push(Tok::Star);
                i = i.saturating_add(1);
            }
            b'/' => {
                toks.push(Tok::Slash);
                i = i.saturating_add(1);
            }
            b'&' => {
                toks.push(Tok::Amp);
                i = i.saturating_add(1);
            }
            b'|' => {
                toks.push(Tok::Pipe);
                i = i.saturating_add(1);
            }
            b'^' => {
                toks.push(Tok::Caret);
                i = i.saturating_add(1);
            }
            b'~' => {
                toks.push(Tok::Tilde);
                i = i.saturating_add(1);
            }
            b'<' => {
                toks.push(Tok::Lt);
                i = i.saturating_add(1);
            }
            b'>' => {
                toks.push(Tok::Gt);
                i = i.saturating_add(1);
            }
            b'!' => {
                toks.push(Tok::Bang);
                i = i.saturating_add(1);
            }
            b'=' => {
                return Err(VcGenRefineError::new(
                    E_REFINE_UNSUPPORTED_PRED,
                    "assignment `=` is forbidden inside refinement predicates",
                ));
            }
            b'%' => {
                if i + 1 < bytes.len() && is_ident_start(bytes[i + 1]) {
                    let start = i;
                    i = i.saturating_add(2);
                    while i < bytes.len() && is_ident_cont(bytes[i]) {
                        i = i.saturating_add(1);
                    }
                    let ident = &raw[start..i];
                    let bare = ident.strip_prefix('%').unwrap_or(ident);
                    if is_forbidden_pred_keyword(bare) {
                        return Err(VcGenRefineError::new(
                            E_REFINE_UNSUPPORTED_PRED,
                            format!("forbidden identifier `{ident}` in refinement predicate"),
                        ));
                    }
                    toks.push(Tok::Ident(ident.to_string()));
                } else {
                    toks.push(Tok::Percent);
                    i = i.saturating_add(1);
                }
            }
            b'0'..=b'9' => {
                let start = i;
                if b == b'0' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'x' | b'X') {
                    i = i.saturating_add(2);
                    let hex_start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                        i = i.saturating_add(1);
                    }
                    let clean: String = raw[hex_start..i].chars().filter(|&c| c != '_').collect();
                    if clean.is_empty() {
                        return Err(VcGenRefineError::new(E_REFINE_PARSE, "empty hex literal"));
                    }
                    let v = u64::from_str_radix(&clean, 16).map_err(|_| {
                        VcGenRefineError::new(
                            E_REFINE_PARSE,
                            format!("invalid hex literal `{}`", &raw[start..i]),
                        )
                    })?;
                    toks.push(Tok::Imm(v));
                } else {
                    while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i = i.saturating_add(1);
                    }
                    let clean: String = raw[start..i].chars().filter(|&c| c != '_').collect();
                    let v = clean.parse::<u64>().map_err(|_| {
                        VcGenRefineError::new(
                            E_REFINE_PARSE,
                            format!("invalid integer literal `{}`", &raw[start..i]),
                        )
                    })?;
                    toks.push(Tok::Imm(v));
                }
            }
            _ if is_ident_start(b) => {
                let start = i;
                i = i.saturating_add(1);
                while i < bytes.len() && is_ident_cont(bytes[i]) {
                    i = i.saturating_add(1);
                }
                let ident = &raw[start..i];
                if ident == "true" {
                    toks.push(Tok::True);
                } else if ident == "false" {
                    toks.push(Tok::False);
                } else if is_forbidden_pred_keyword(ident) {
                    return Err(VcGenRefineError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        format!("forbidden non-first-order keyword `{ident}` in refinement predicate"),
                    ));
                } else {
                    toks.push(Tok::Ident(ident.to_string()));
                }
            }
            _ => {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!("unexpected character `{}` in refinement predicate", char::from(b)),
                ));
            }
        }
    }
    if toks.is_empty() {
        return Err(VcGenRefineError::new(E_REFINE_PARSE, "empty refinement predicate"));
    }
    Ok(toks)
}

enum ParsedTerm {
    Expr(RefineExpr),
    Pred(RefinePred),
}

struct PredParser {
    toks: Vec<Tok>,
    pos: usize,
}

impl PredParser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn bump(&mut self) -> Option<Tok> {
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos = self.pos.saturating_add(1);
            Some(t)
        } else {
            None
        }
    }

    fn check_depth(depth: usize) -> Result<usize, VcGenRefineError> {
        let next = depth.saturating_add(1);
        if next > MAX_REFINE_PRED_DEPTH {
            return Err(VcGenRefineError::new(
                E_REFINE_DEPTH_EXCEEDED,
                format!("refinement predicate nesting exceeds cap ({MAX_REFINE_PRED_DEPTH})"),
            ));
        }
        Ok(next)
    }

    fn expect_expr(term: ParsedTerm, ctx: &str) -> Result<RefineExpr, VcGenRefineError> {
        match term {
            ParsedTerm::Expr(e) => Ok(e),
            ParsedTerm::Pred(_) => Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                format!("expected scalar expression in {ctx}, found boolean predicate"),
            )),
        }
    }

    fn expect_pred(term: ParsedTerm, ctx: &str) -> Result<RefinePred, VcGenRefineError> {
        match term {
            ParsedTerm::Pred(p) => Ok(p),
            ParsedTerm::Expr(_) => Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                format!("expected boolean predicate in {ctx}, found scalar expression"),
            )),
        }
    }

    fn parse_or(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_and(depth)?;
        while matches!(self.peek(), Some(Tok::OrOr)) {
            self.bump();
            let lp = Self::expect_pred(lhs, "LHS of `||`")?;
            let rp = Self::expect_pred(self.parse_and(depth)?, "RHS of `||`")?;
            lhs = ParsedTerm::Pred(RefinePred::Or(Box::new(lp), Box::new(rp)));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_cmp(depth)?;
        while matches!(self.peek(), Some(Tok::AndAnd)) {
            self.bump();
            let lp = Self::expect_pred(lhs, "LHS of `&&`")?;
            let rp = Self::expect_pred(self.parse_cmp(depth)?, "RHS of `&&`")?;
            lhs = ParsedTerm::Pred(RefinePred::And(Box::new(lp), Box::new(rp)));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let lhs = self.parse_bor(depth)?;
        let op = match self.peek() {
            Some(Tok::EqEq) => Some(RefineCmpOp::Eq),
            Some(Tok::BangEq) => Some(RefineCmpOp::Ne),
            Some(Tok::Lt) => Some(RefineCmpOp::Lt),
            Some(Tok::Le) => Some(RefineCmpOp::Le),
            Some(Tok::Gt) => Some(RefineCmpOp::Gt),
            Some(Tok::Ge) => Some(RefineCmpOp::Ge),
            _ => None,
        };
        let Some(cmp_op) = op else {
            return Ok(lhs);
        };
        self.bump();
        let le = Self::expect_expr(lhs, "LHS of comparison")?;
        let re = Self::expect_expr(self.parse_bor(depth)?, "RHS of comparison")?;
        if matches!(
            self.peek(),
            Some(Tok::EqEq | Tok::BangEq | Tok::Lt | Tok::Le | Tok::Gt | Tok::Ge)
        ) {
            return Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                "chained comparisons without `&&` are forbidden",
            ));
        }
        Ok(ParsedTerm::Pred(RefinePred::Cmp { op: cmp_op, lhs: le, rhs: re }))
    }

    fn parse_bor(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_bxor(depth)?;
        while matches!(self.peek(), Some(Tok::Pipe)) {
            self.bump();
            let le = Self::expect_expr(lhs, "LHS of `|`")?;
            let re = Self::expect_expr(self.parse_bxor(depth)?, "RHS of `|`")?;
            lhs = ParsedTerm::Expr(RefineExpr::BinOp {
                op: RefineArithOp::Bor,
                lhs: Box::new(le),
                rhs: Box::new(re),
            });
        }
        Ok(lhs)
    }

    fn parse_bxor(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_band(depth)?;
        while matches!(self.peek(), Some(Tok::Caret)) {
            self.bump();
            let le = Self::expect_expr(lhs, "LHS of `^`")?;
            let re = Self::expect_expr(self.parse_band(depth)?, "RHS of `^`")?;
            lhs = ParsedTerm::Expr(RefineExpr::BinOp {
                op: RefineArithOp::Bxor,
                lhs: Box::new(le),
                rhs: Box::new(re),
            });
        }
        Ok(lhs)
    }

    fn parse_band(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_shift(depth)?;
        while matches!(self.peek(), Some(Tok::Amp)) {
            self.bump();
            let le = Self::expect_expr(lhs, "LHS of `&`")?;
            let re = Self::expect_expr(self.parse_shift(depth)?, "RHS of `&`")?;
            lhs = ParsedTerm::Expr(RefineExpr::BinOp {
                op: RefineArithOp::Band,
                lhs: Box::new(le),
                rhs: Box::new(re),
            });
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_add(depth)?;
        loop {
            let op = match self.peek() {
                Some(Tok::Shl) => RefineArithOp::Shl,
                Some(Tok::Shr) => RefineArithOp::Shr,
                _ => break,
            };
            self.bump();
            let le = Self::expect_expr(lhs, "LHS of shift")?;
            let re = Self::expect_expr(self.parse_add(depth)?, "RHS of shift")?;
            lhs = ParsedTerm::Expr(RefineExpr::BinOp {
                op,
                lhs: Box::new(le),
                rhs: Box::new(re),
            });
        }
        Ok(lhs)
    }

    fn parse_add(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_mul(depth)?;
        loop {
            let op = match self.peek() {
                Some(Tok::Plus) => RefineArithOp::Add,
                Some(Tok::Minus) => RefineArithOp::Sub,
                _ => break,
            };
            self.bump();
            let le = Self::expect_expr(lhs, "LHS of `+`/`-`")?;
            let re = Self::expect_expr(self.parse_mul(depth)?, "RHS of `+`/`-`")?;
            lhs = ParsedTerm::Expr(RefineExpr::BinOp {
                op,
                lhs: Box::new(le),
                rhs: Box::new(re),
            });
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        let mut lhs = self.parse_unary(depth)?;
        loop {
            let op = match self.peek() {
                Some(Tok::Star) => RefineArithOp::Mul,
                Some(Tok::Slash) => RefineArithOp::Div,
                Some(Tok::Percent) => RefineArithOp::Rem,
                _ => break,
            };
            self.bump();
            let le = Self::expect_expr(lhs, "LHS of `*`/`/`/`%`")?;
            let re = Self::expect_expr(self.parse_unary(depth)?, "RHS of `*`/`/`/`%`")?;
            lhs = ParsedTerm::Expr(RefineExpr::BinOp {
                op,
                lhs: Box::new(le),
                rhs: Box::new(re),
            });
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        match self.peek() {
            Some(Tok::Bang) => {
                let d = Self::check_depth(depth)?;
                self.bump();
                let inner = Self::expect_pred(self.parse_unary(d)?, "operand of `!`")?;
                Ok(ParsedTerm::Pred(RefinePred::Not(Box::new(inner))))
            }
            Some(Tok::Tilde) => {
                let d = Self::check_depth(depth)?;
                self.bump();
                let inner = Self::expect_expr(self.parse_unary(d)?, "operand of `~`")?;
                Ok(ParsedTerm::Expr(RefineExpr::BitNot(Box::new(inner))))
            }
            Some(Tok::Pipe | Tok::OrOr) => Err(VcGenRefineError::new(
                E_REFINE_UNSUPPORTED_PRED,
                "closure syntax `|...|` is forbidden in first-order refinement predicates",
            )),
            Some(Tok::Star) => Err(VcGenRefineError::new(
                E_REFINE_UNSUPPORTED_PRED,
                "pointer dereference `*` is forbidden in first-order refinement predicates",
            )),
            Some(Tok::Amp) => Err(VcGenRefineError::new(
                E_REFINE_UNSUPPORTED_PRED,
                "address-of `&` is forbidden in first-order refinement predicates",
            )),
            _ => self.parse_primary(depth),
        }
    }

    fn parse_primary(&mut self, depth: usize) -> Result<ParsedTerm, VcGenRefineError> {
        match self.bump() {
            Some(Tok::True) => Ok(ParsedTerm::Pred(RefinePred::BoolLit(true))),
            Some(Tok::False) => Ok(ParsedTerm::Pred(RefinePred::BoolLit(false))),
            Some(Tok::Imm(v)) => Ok(ParsedTerm::Expr(RefineExpr::Imm(v))),
            Some(Tok::Ident(ident)) => {
                if matches!(self.peek(), Some(Tok::LParen)) {
                    return Err(VcGenRefineError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        format!("function call `{ident}(...)` is forbidden in refinement predicates"),
                    ));
                }
                if matches!(self.peek(), Some(Tok::Dot)) {
                    self.bump();
                    let Some(Tok::Ident(field)) = self.bump() else {
                        return Err(VcGenRefineError::new(
                            E_REFINE_PARSE,
                            format!("expected field name after `{ident}.`"),
                        ));
                    };
                    if matches!(self.peek(), Some(Tok::LParen)) {
                        return Err(VcGenRefineError::new(
                            E_REFINE_UNSUPPORTED_PRED,
                            format!("method call `{ident}.{field}(...)` is forbidden in refinement predicates"),
                        ));
                    }
                    if matches!(self.peek(), Some(Tok::Dot)) {
                        return Err(VcGenRefineError::new(
                            E_REFINE_UNSUPPORTED_PRED,
                            format!("nested path `{ident}.{field}.*` is forbidden in flat POD predicates"),
                        ));
                    }
                    Ok(ParsedTerm::Expr(RefineExpr::FieldRef { base: ident, field }))
                } else if ident == "self" {
                    Ok(ParsedTerm::Expr(RefineExpr::SelfBinder))
                } else {
                    Ok(ParsedTerm::Expr(RefineExpr::Var(ident)))
                }
            }
            Some(Tok::LParen) => {
                let d = Self::check_depth(depth)?;
                let inner = self.parse_or(d)?;
                match self.bump() {
                    Some(Tok::RParen) => Ok(inner),
                    _ => Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        "unclosed `(` in refinement predicate",
                    )),
                }
            }
            Some(other) => Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                format!("unexpected token `{other:?}` in refinement predicate"),
            )),
            None => Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                "unexpected end of refinement predicate",
            )),
        }
    }
}

pub fn parse_refine_pred(raw: &str) -> Result<RefinePred, VcGenRefineError> {
    let toks = tokenize_refine_pred(raw)?;
    let mut parser = PredParser { toks, pos: 0 };
    let term = parser.parse_or(0)?;
    if parser.pos != parser.toks.len() {
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("trailing token `{:?}` in refinement predicate", parser.toks[parser.pos]),
        ));
    }
    PredParser::expect_pred(term, "top-level refinement predicate")
}

// ---------------------------------------------------------------------------
// Canonicalization & Content-Addressed `refine_type_id` (bit-exact with noble-ssa-ast)
// ---------------------------------------------------------------------------

fn encode_u32_le(v: usize, label: &str, out: &mut Vec<u8>) -> Result<(), VcGenRefineError> {
    let narrow = u32::try_from(v).map_err(|_| {
        VcGenRefineError::new(
            E_REFINE_CAPACITY_EXCEEDED,
            format!("canonical length `{label}`={v} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn encode_canon_expr(expr: &CanonRefineExpr, out: &mut Vec<u8>) -> Result<(), VcGenRefineError> {
    match expr {
        CanonRefineExpr::DeBruijn(idx) => {
            out.push(0x01);
            out.extend_from_slice(&idx.to_le_bytes());
        }
        CanonRefineExpr::Imm(v) => {
            out.push(0x02);
            out.extend_from_slice(&v.to_le_bytes());
        }
        CanonRefineExpr::Var(name) => {
            out.push(0x03);
            encode_u32_le(name.len(), "var_name", out)?;
            out.extend_from_slice(name.as_bytes());
        }
        CanonRefineExpr::FieldRef { base, field } => {
            out.push(0x04);
            match base {
                CanonFieldBase::DeBruijn(idx) => {
                    out.push(0x01);
                    out.extend_from_slice(&idx.to_le_bytes());
                }
                CanonFieldBase::Var(bname) => {
                    out.push(0x02);
                    encode_u32_le(bname.len(), "field_base", out)?;
                    out.extend_from_slice(bname.as_bytes());
                }
            }
            encode_u32_le(field.len(), "field_name", out)?;
            out.extend_from_slice(field.as_bytes());
        }
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            out.push(0x05);
            out.push(op.canonical_tag());
            encode_canon_expr(lhs, out)?;
            encode_canon_expr(rhs, out)?;
        }
        CanonRefineExpr::BitNot(inner) => {
            out.push(0x06);
            encode_canon_expr(inner, out)?;
        }
    }
    Ok(())
}

fn canon_expr_bytes(expr: &CanonRefineExpr) -> Result<Vec<u8>, VcGenRefineError> {
    let mut buf = Vec::new();
    encode_canon_expr(expr, &mut buf)?;
    Ok(buf)
}

fn encode_canon_pred(pred: &CanonRefinePred, out: &mut Vec<u8>) -> Result<(), VcGenRefineError> {
    match pred {
        CanonRefinePred::BoolLit(b) => {
            out.push(0x10);
            out.push(if *b { 0x01 } else { 0x00 });
        }
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            out.push(0x11);
            out.push(op.canonical_tag());
            encode_canon_expr(lhs, out)?;
            encode_canon_expr(rhs, out)?;
        }
        CanonRefinePred::Not(inner) => {
            out.push(0x12);
            encode_canon_pred(inner, out)?;
        }
        CanonRefinePred::And(items) => {
            out.push(0x13);
            encode_u32_le(items.len(), "and_conjuncts", out)?;
            for item in items {
                encode_canon_pred(item, out)?;
            }
        }
        CanonRefinePred::Or(items) => {
            out.push(0x14);
            encode_u32_le(items.len(), "or_disjuncts", out)?;
            for item in items {
                encode_canon_pred(item, out)?;
            }
        }
    }
    Ok(())
}

fn canon_pred_bytes(pred: &CanonRefinePred) -> Result<Vec<u8>, VcGenRefineError> {
    let mut buf = Vec::new();
    encode_canon_pred(pred, &mut buf)?;
    Ok(buf)
}

fn fold_arith_const(op: RefineArithOp, a: u64, b: u64) -> Option<u64> {
    match op {
        RefineArithOp::Add => a.checked_add(b),
        RefineArithOp::Sub => a.checked_sub(b),
        RefineArithOp::Mul => a.checked_mul(b),
        RefineArithOp::Div => {
            if b == 0 {
                None
            } else {
                Some(a / b)
            }
        }
        RefineArithOp::Rem => {
            if b == 0 {
                None
            } else {
                Some(a % b)
            }
        }
        RefineArithOp::Band => Some(a & b),
        RefineArithOp::Bor => Some(a | b),
        RefineArithOp::Bxor => Some(a ^ b),
        RefineArithOp::Shl => {
            if b < 64 {
                a.checked_shl(b as u32).filter(|&res| (res >> (b as u32)) == a)
            } else {
                None
            }
        }
        RefineArithOp::Shr => {
            if b < 64 {
                a.checked_shr(b as u32)
            } else {
                None
            }
        }
    }
}

fn collect_expr_vars(expr: &RefineExpr, has_self: &mut bool, vars: &mut BTreeSet<String>) {
    match expr {
        RefineExpr::SelfBinder => *has_self = true,
        RefineExpr::DeBruijn(_) | RefineExpr::Imm(_) => {}
        RefineExpr::Var(name) => {
            vars.insert(name.clone());
        }
        RefineExpr::FieldRef { base, field: _ } => {
            if base == "self" {
                *has_self = true;
            } else {
                vars.insert(base.clone());
            }
        }
        RefineExpr::BinOp { op: _, lhs, rhs } => {
            collect_expr_vars(lhs, has_self, vars);
            collect_expr_vars(rhs, has_self, vars);
        }
        RefineExpr::BitNot(inner) => collect_expr_vars(inner, has_self, vars),
    }
}

fn collect_pred_vars(pred: &RefinePred, has_self: &mut bool, vars: &mut BTreeSet<String>) {
    match pred {
        RefinePred::BoolLit(_) => {}
        RefinePred::Cmp { op: _, lhs, rhs } => {
            collect_expr_vars(lhs, has_self, vars);
            collect_expr_vars(rhs, has_self, vars);
        }
        RefinePred::Not(inner) => collect_pred_vars(inner, has_self, vars),
        RefinePred::And(a, b) | RefinePred::Or(a, b) => {
            collect_pred_vars(a, has_self, vars);
            collect_pred_vars(b, has_self, vars);
        }
    }
}

fn normalize_expr(
    expr: &RefineExpr,
    primary_binders: &BTreeSet<String>,
    allowed_free_vars: &BTreeSet<String>,
    depth: usize,
) -> Result<CanonRefineExpr, VcGenRefineError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(VcGenRefineError::new(
            E_REFINE_DEPTH_EXCEEDED,
            "expression normalization depth exceeded",
        ));
    }
    let next_d = depth.saturating_add(1);
    match expr {
        RefineExpr::SelfBinder => Ok(CanonRefineExpr::DeBruijn(0)),
        RefineExpr::DeBruijn(k) => Ok(CanonRefineExpr::DeBruijn(*k)),
        RefineExpr::Imm(v) => Ok(CanonRefineExpr::Imm(*v)),
        RefineExpr::Var(name) => {
            if primary_binders.contains(name) {
                Ok(CanonRefineExpr::DeBruijn(0))
            } else if allowed_free_vars.contains(name) {
                Ok(CanonRefineExpr::Var(name.clone()))
            } else {
                Err(VcGenRefineError::new(
                    E_REFINE_BINDER_CAPTURE,
                    format!("unbound free variable `{name}` in refinement predicate"),
                ))
            }
        }
        RefineExpr::FieldRef { base, field } => {
            let canon_base = if base == "self" || primary_binders.contains(base) {
                CanonFieldBase::DeBruijn(0)
            } else if allowed_free_vars.contains(base) {
                CanonFieldBase::Var(base.clone())
            } else {
                return Err(VcGenRefineError::new(
                    E_REFINE_BINDER_CAPTURE,
                    format!("unbound field receiver `{base}.{field}` in refinement predicate"),
                ));
            };
            Ok(CanonRefineExpr::FieldRef {
                base: canon_base,
                field: field.clone(),
            })
        }
        RefineExpr::BitNot(inner) => {
            let c = normalize_expr(inner, primary_binders, allowed_free_vars, next_d)?;
            match c {
                CanonRefineExpr::Imm(v) => Ok(CanonRefineExpr::Imm(!v)),
                other => Ok(CanonRefineExpr::BitNot(Box::new(other))),
            }
        }
        RefineExpr::BinOp { op, lhs, rhs } => {
            let cl = normalize_expr(lhs, primary_binders, allowed_free_vars, next_d)?;
            let cr = normalize_expr(rhs, primary_binders, allowed_free_vars, next_d)?;
            if let (CanonRefineExpr::Imm(a), CanonRefineExpr::Imm(b)) = (&cl, &cr) {
                if let Some(folded) = fold_arith_const(*op, *a, *b) {
                    return Ok(CanonRefineExpr::Imm(folded));
                }
            }
            if op.is_commutative() {
                let lb = canon_expr_bytes(&cl)?;
                let rb = canon_expr_bytes(&cr)?;
                if lb <= rb {
                    Ok(CanonRefineExpr::BinOp {
                        op: *op,
                        lhs: Box::new(cl),
                        rhs: Box::new(cr),
                    })
                } else {
                    Ok(CanonRefineExpr::BinOp {
                        op: *op,
                        lhs: Box::new(cr),
                        rhs: Box::new(cl),
                    })
                }
            } else {
                Ok(CanonRefineExpr::BinOp {
                    op: *op,
                    lhs: Box::new(cl),
                    rhs: Box::new(cr),
                })
            }
        }
    }
}

fn orient_and_fold_cmp(
    op: RefineCmpOp,
    lhs: CanonRefineExpr,
    rhs: CanonRefineExpr,
) -> Result<CanonRefinePred, VcGenRefineError> {
    let (canon_op, l, r) = match op {
        RefineCmpOp::Eq => (CanonCmpOp::Eq, lhs, rhs),
        RefineCmpOp::Ne => (CanonCmpOp::Ne, lhs, rhs),
        RefineCmpOp::Lt => (CanonCmpOp::Lt, lhs, rhs),
        RefineCmpOp::Le => (CanonCmpOp::Le, lhs, rhs),
        RefineCmpOp::Gt => (CanonCmpOp::Lt, rhs, lhs),
        RefineCmpOp::Ge => (CanonCmpOp::Le, rhs, lhs),
    };
    if let (CanonRefineExpr::Imm(a), CanonRefineExpr::Imm(b)) = (&l, &r) {
        let res = match canon_op {
            CanonCmpOp::Eq => *a == *b,
            CanonCmpOp::Ne => *a != *b,
            CanonCmpOp::Lt => *a < *b,
            CanonCmpOp::Le => *a <= *b,
        };
        return Ok(CanonRefinePred::BoolLit(res));
    }
    if canon_op.is_symmetric() {
        let lb = canon_expr_bytes(&l)?;
        let rb = canon_expr_bytes(&r)?;
        if lb <= rb {
            Ok(CanonRefinePred::Cmp { op: canon_op, lhs: l, rhs: r })
        } else {
            Ok(CanonRefinePred::Cmp { op: canon_op, lhs: r, rhs: l })
        }
    } else {
        Ok(CanonRefinePred::Cmp { op: canon_op, lhs: l, rhs: r })
    }
}

fn normalize_not(inner: CanonRefinePred) -> Result<CanonRefinePred, VcGenRefineError> {
    match inner {
        CanonRefinePred::BoolLit(b) => Ok(CanonRefinePred::BoolLit(!b)),
        CanonRefinePred::Not(double) => Ok(*double),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            let inverted = match op {
                CanonCmpOp::Eq => RefineCmpOp::Ne,
                CanonCmpOp::Ne => RefineCmpOp::Eq,
                CanonCmpOp::Lt => RefineCmpOp::Ge,
                CanonCmpOp::Le => RefineCmpOp::Gt,
            };
            orient_and_fold_cmp(inverted, lhs, rhs)
        }
        other => Ok(CanonRefinePred::Not(Box::new(other))),
    }
}

fn flatten_and_sort_and(items: Vec<CanonRefinePred>) -> Result<CanonRefinePred, VcGenRefineError> {
    let mut flat = Vec::new();
    for item in items {
        match item {
            CanonRefinePred::BoolLit(true) => continue,
            CanonRefinePred::BoolLit(false) => return Ok(CanonRefinePred::BoolLit(false)),
            CanonRefinePred::And(sub) => flat.extend(sub),
            other => flat.push(other),
        }
    }
    if flat.is_empty() {
        return Ok(CanonRefinePred::BoolLit(true));
    }
    if flat.len() > MAX_REFINE_CONJUNCTS {
        return Err(VcGenRefineError::new(
            E_REFINE_CAPACITY_EXCEEDED,
            format!("conjunction exceeds cap ({MAX_REFINE_CONJUNCTS})"),
        ));
    }
    let mut keyed: Vec<(Vec<u8>, CanonRefinePred)> = Vec::with_capacity(flat.len());
    for item in flat {
        let key = canon_pred_bytes(&item)?;
        keyed.push((key, item));
    }
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    keyed.dedup_by(|a, b| a.0 == b.0);
    let mut deduped: Vec<CanonRefinePred> = keyed.into_iter().map(|(_, p)| p).collect();
    if deduped.len() == 1 {
        Ok(deduped.remove(0))
    } else {
        Ok(CanonRefinePred::And(deduped))
    }
}

fn flatten_and_sort_or(items: Vec<CanonRefinePred>) -> Result<CanonRefinePred, VcGenRefineError> {
    let mut flat = Vec::new();
    for item in items {
        match item {
            CanonRefinePred::BoolLit(false) => continue,
            CanonRefinePred::BoolLit(true) => return Ok(CanonRefinePred::BoolLit(true)),
            CanonRefinePred::Or(sub) => flat.extend(sub),
            other => flat.push(other),
        }
    }
    if flat.is_empty() {
        return Ok(CanonRefinePred::BoolLit(false));
    }
    if flat.len() > MAX_REFINE_CONJUNCTS {
        return Err(VcGenRefineError::new(
            E_REFINE_CAPACITY_EXCEEDED,
            format!("disjunction exceeds cap ({MAX_REFINE_CONJUNCTS})"),
        ));
    }
    let mut keyed: Vec<(Vec<u8>, CanonRefinePred)> = Vec::with_capacity(flat.len());
    for item in flat {
        let key = canon_pred_bytes(&item)?;
        keyed.push((key, item));
    }
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    keyed.dedup_by(|a, b| a.0 == b.0);
    let mut deduped: Vec<CanonRefinePred> = keyed.into_iter().map(|(_, p)| p).collect();
    if deduped.len() == 1 {
        Ok(deduped.remove(0))
    } else {
        Ok(CanonRefinePred::Or(deduped))
    }
}

fn normalize_pred(
    pred: &RefinePred,
    primary_binders: &BTreeSet<String>,
    allowed_free_vars: &BTreeSet<String>,
    depth: usize,
) -> Result<CanonRefinePred, VcGenRefineError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(VcGenRefineError::new(
            E_REFINE_DEPTH_EXCEEDED,
            "predicate normalization depth exceeded",
        ));
    }
    let next_d = depth.saturating_add(1);
    match pred {
        RefinePred::BoolLit(b) => Ok(CanonRefinePred::BoolLit(*b)),
        RefinePred::Cmp { op, lhs, rhs } => {
            let cl = normalize_expr(lhs, primary_binders, allowed_free_vars, next_d)?;
            let cr = normalize_expr(rhs, primary_binders, allowed_free_vars, next_d)?;
            orient_and_fold_cmp(*op, cl, cr)
        }
        RefinePred::Not(inner) => {
            let ci = normalize_pred(inner, primary_binders, allowed_free_vars, next_d)?;
            normalize_not(ci)
        }
        RefinePred::And(a, b) => {
            let ca = normalize_pred(a, primary_binders, allowed_free_vars, next_d)?;
            let cb = normalize_pred(b, primary_binders, allowed_free_vars, next_d)?;
            flatten_and_sort_and(vec![ca, cb])
        }
        RefinePred::Or(a, b) => {
            let ca = normalize_pred(a, primary_binders, allowed_free_vars, next_d)?;
            let cb = normalize_pred(b, primary_binders, allowed_free_vars, next_d)?;
            flatten_and_sort_or(vec![ca, cb])
        }
    }
}

pub fn compute_refine_type_id(
    base_prim: RefinePrimType,
    canon_pred: &CanonRefinePred,
) -> Result<(Vec<u8>, RefineTypeId), VcGenRefineError> {
    let mut payload = Vec::new();
    payload.push(REFINE_CANON_FORMAT_VERSION);
    payload.push(base_prim.canonical_tag());
    encode_canon_pred(canon_pred, &mut payload)?;
    let digest = blake3_hash_domain_nul_payload(REFINE_TYPE_ID_DOMAIN.as_bytes(), &payload);
    Ok((payload, RefineTypeId(digest)))
}

pub fn canonicalize_refinement_type(
    base_prim: RefinePrimType,
    raw_pred: &str,
    explicit_binder: Option<&str>,
    allowed_free_vars: &BTreeSet<String>,
) -> Result<CanonicalRefinedType, VcGenRefineError> {
    let pred = parse_refine_pred(raw_pred)?;
    canonicalize_pred_with_binder(base_prim, &pred, explicit_binder, allowed_free_vars)
}

fn canonicalize_pred_with_binder(
    base_prim: RefinePrimType,
    pred: &RefinePred,
    explicit_binder: Option<&str>,
    allowed_free_vars: &BTreeSet<String>,
) -> Result<CanonicalRefinedType, VcGenRefineError> {
    let mut primary_binders = BTreeSet::new();
    if let Some(b) = explicit_binder {
        primary_binders.insert(b.to_string());
        if let Some(stripped) = b.strip_prefix('%') {
            primary_binders.insert(stripped.to_string());
        }
    } else {
        let mut has_self = false;
        let mut vars = BTreeSet::new();
        collect_pred_vars(pred, &mut has_self, &mut vars);
        let non_outer: Vec<String> = vars
            .into_iter()
            .filter(|v| !allowed_free_vars.contains(v))
            .collect();
        if !has_self {
            if non_outer.len() == 1 {
                primary_binders.insert(non_outer[0].clone());
            } else if non_outer.len() > 1 {
                return Err(VcGenRefineError::new(
                    E_REFINE_BINDER_CAPTURE,
                    format!(
                        "refinement predicate references multiple unbound variables {:?}",
                        non_outer
                    ),
                ));
            }
        } else if !non_outer.is_empty() {
            return Err(VcGenRefineError::new(
                E_REFINE_BINDER_CAPTURE,
                format!("refinement predicate mixes `self` with unbound variables {:?}", non_outer),
            ));
        }
    }
    let canon_pred = normalize_pred(pred, &primary_binders, allowed_free_vars, 0)?;
    let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &canon_pred)?;
    Ok(CanonicalRefinedType {
        base_prim,
        canon_pred,
        canon_bytes,
        refine_type_id,
    })
}

pub fn format_canon_expr(expr: &CanonRefineExpr) -> String {
    match expr {
        CanonRefineExpr::DeBruijn(k) => format!("#{k}"),
        CanonRefineExpr::Imm(v) => format!("{v}"),
        CanonRefineExpr::Var(name) => name.clone(),
        CanonRefineExpr::FieldRef { base, field } => match base {
            CanonFieldBase::DeBruijn(k) => format!("#{k}.{field}"),
            CanonFieldBase::Var(v) => format!("{v}.{field}"),
        },
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            format!("({} {} {})", format_canon_expr(lhs), op.as_str(), format_canon_expr(rhs))
        }
        CanonRefineExpr::BitNot(inner) => format!("(~{})", format_canon_expr(inner)),
    }
}

pub fn format_canon_pred(pred: &CanonRefinePred) -> String {
    match pred {
        CanonRefinePred::BoolLit(true) => "true".to_string(),
        CanonRefinePred::BoolLit(false) => "false".to_string(),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            format!("({} {} {})", format_canon_expr(lhs), op.as_str(), format_canon_expr(rhs))
        }
        CanonRefinePred::Not(inner) => format!("(!{})", format_canon_pred(inner)),
        CanonRefinePred::And(items) => {
            let parts: Vec<String> = items.iter().map(format_canon_pred).collect();
            format!("({})", parts.join(" && "))
        }
        CanonRefinePred::Or(items) => {
            let parts: Vec<String> = items.iter().map(format_canon_pred).collect();
            format!("({})", parts.join(" || "))
        }
    }
}

fn format_lean_expr(expr: &CanonRefineExpr) -> String {
    match expr {
        CanonRefineExpr::DeBruijn(k) => format!("bvar_{k}"),
        CanonRefineExpr::Imm(v) => format!("({v} : Nat)"),
        CanonRefineExpr::Var(name) => name.trim_start_matches('%').to_string(),
        CanonRefineExpr::FieldRef { base, field } => match base {
            CanonFieldBase::DeBruijn(k) => format!("bvar_{k}_{field}"),
            CanonFieldBase::Var(v) => format!("{}_{field}", v.trim_start_matches('%')),
        },
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            let op_s = match op {
                RefineArithOp::Add => "+",
                RefineArithOp::Sub => "-",
                RefineArithOp::Mul => "*",
                RefineArithOp::Div => "/",
                RefineArithOp::Rem => "%",
                RefineArithOp::Band => "&&&",
                RefineArithOp::Bor => "|||",
                RefineArithOp::Bxor => "^^^",
                RefineArithOp::Shl => "<<<",
                RefineArithOp::Shr => ">>>",
            };
            format!("({} {op_s} {})", format_lean_expr(lhs), format_lean_expr(rhs))
        }
        CanonRefineExpr::BitNot(inner) => format!("(~~~{})", format_lean_expr(inner)),
    }
}

fn format_lean_pred(pred: &CanonRefinePred) -> String {
    match pred {
        CanonRefinePred::BoolLit(true) => "True".to_string(),
        CanonRefinePred::BoolLit(false) => "False".to_string(),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            let op_s = match op {
                CanonCmpOp::Eq => "=",
                CanonCmpOp::Ne => "≠",
                CanonCmpOp::Lt => "<",
                CanonCmpOp::Le => "≤",
            };
            format!("({} {op_s} {})", format_lean_expr(lhs), format_lean_expr(rhs))
        }
        CanonRefinePred::Not(inner) => format!("(¬ {})", format_lean_pred(inner)),
        CanonRefinePred::And(items) => {
            let parts: Vec<String> = items.iter().map(format_lean_pred).collect();
            format!("({})", parts.join(" ∧ "))
        }
        CanonRefinePred::Or(items) => {
            let parts: Vec<String> = items.iter().map(format_lean_pred).collect();
            format!("({})", parts.join(" ∨ "))
        }
    }
}

fn instantiate_canon_expr(
    expr: &CanonRefineExpr,
    target_expr: &CanonRefineExpr,
) -> CanonRefineExpr {
    match expr {
        CanonRefineExpr::DeBruijn(0) => target_expr.clone(),
        CanonRefineExpr::DeBruijn(k) => CanonRefineExpr::DeBruijn(*k),
        CanonRefineExpr::Imm(v) => CanonRefineExpr::Imm(*v),
        CanonRefineExpr::Var(v) => CanonRefineExpr::Var(v.clone()),
        CanonRefineExpr::FieldRef { base, field } => {
            let new_base = match base {
                CanonFieldBase::DeBruijn(0) => match target_expr {
                    CanonRefineExpr::Var(v) => CanonFieldBase::Var(v.clone()),
                    CanonRefineExpr::DeBruijn(k) => CanonFieldBase::DeBruijn(*k),
                    _ => CanonFieldBase::DeBruijn(0),
                },
                other => other.clone(),
            };
            CanonRefineExpr::FieldRef {
                base: new_base,
                field: field.clone(),
            }
        }
        CanonRefineExpr::BinOp { op, lhs, rhs } => CanonRefineExpr::BinOp {
            op: *op,
            lhs: Box::new(instantiate_canon_expr(lhs, target_expr)),
            rhs: Box::new(instantiate_canon_expr(rhs, target_expr)),
        },
        CanonRefineExpr::BitNot(inner) => {
            CanonRefineExpr::BitNot(Box::new(instantiate_canon_expr(inner, target_expr)))
        }
    }
}

fn instantiate_canon_pred(
    pred: &CanonRefinePred,
    target_expr: &CanonRefineExpr,
) -> CanonRefinePred {
    match pred {
        CanonRefinePred::BoolLit(b) => CanonRefinePred::BoolLit(*b),
        CanonRefinePred::Cmp { op, lhs, rhs } => CanonRefinePred::Cmp {
            op: *op,
            lhs: instantiate_canon_expr(lhs, target_expr),
            rhs: instantiate_canon_expr(rhs, target_expr),
        },
        CanonRefinePred::Not(inner) => {
            CanonRefinePred::Not(Box::new(instantiate_canon_pred(inner, target_expr)))
        }
        CanonRefinePred::And(items) => CanonRefinePred::And(
            items
                .iter()
                .map(|p| instantiate_canon_pred(p, target_expr))
                .collect(),
        ),
        CanonRefinePred::Or(items) => CanonRefinePred::Or(
            items
                .iter()
                .map(|p| instantiate_canon_pred(p, target_expr))
                .collect(),
        ),
    }
}

/// Replace struct field projections (`#0.<field>` or `Var(<field>)`) with concrete field
/// value expressions (used when checking POD struct constructors and field updaters).
fn instantiate_struct_inv_with_fields(
    inv: &CanonRefinePred,
    field_values: &BTreeMap<String, CanonRefineExpr>,
) -> CanonRefinePred {
    fn sub_e(
        expr: &CanonRefineExpr,
        fields: &BTreeMap<String, CanonRefineExpr>,
    ) -> CanonRefineExpr {
        match expr {
            CanonRefineExpr::FieldRef { base: CanonFieldBase::DeBruijn(0), field } => {
                if let Some(val) = fields.get(field) {
                    val.clone()
                } else {
                    expr.clone()
                }
            }
            CanonRefineExpr::Var(name) => {
                if let Some(val) = fields.get(name) {
                    val.clone()
                } else {
                    expr.clone()
                }
            }
            CanonRefineExpr::BinOp { op, lhs, rhs } => CanonRefineExpr::BinOp {
                op: *op,
                lhs: Box::new(sub_e(lhs, fields)),
                rhs: Box::new(sub_e(rhs, fields)),
            },
            CanonRefineExpr::BitNot(inner) => CanonRefineExpr::BitNot(Box::new(sub_e(inner, fields))),
            other => other.clone(),
        }
    }

    match inv {
        CanonRefinePred::BoolLit(b) => CanonRefinePred::BoolLit(*b),
        CanonRefinePred::Cmp { op, lhs, rhs } => CanonRefinePred::Cmp {
            op: *op,
            lhs: sub_e(lhs, field_values),
            rhs: sub_e(rhs, field_values),
        },
        CanonRefinePred::Not(inner) => {
            CanonRefinePred::Not(Box::new(instantiate_struct_inv_with_fields(inner, field_values)))
        }
        CanonRefinePred::And(items) => CanonRefinePred::And(
            items
                .iter()
                .map(|p| instantiate_struct_inv_with_fields(p, field_values))
                .collect(),
        ),
        CanonRefinePred::Or(items) => CanonRefinePred::Or(
            items
                .iter()
                .map(|p| instantiate_struct_inv_with_fields(p, field_values))
                .collect(),
        ),
    }
}

// ---------------------------------------------------------------------------
// Sound First-Order Interval + Bitmask + Predicate Entailment Checker
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct ScalarFact {
    lo: i128,
    hi: i128,
    must_be_zero: u64,
    must_be_one: u64,
    excluded: BTreeSet<i128>,
}

impl ScalarFact {
    fn from_prim(prim: RefinePrimType) -> Self {
        let (lo, hi) = prim.value_bounds();
        let must_be_zero = match prim {
            RefinePrimType::U8 => !u64::from(u8::MAX),
            RefinePrimType::U16 => !u64::from(u16::MAX),
            RefinePrimType::U32 => !u64::from(u32::MAX),
            RefinePrimType::Bool => !1u64,
            _ => 0u64,
        };
        Self {
            lo,
            hi,
            must_be_zero,
            must_be_one: 0u64,
            excluded: BTreeSet::new(),
        }
    }

    fn from_const(v: u64) -> Self {
        Self {
            lo: i128::from(v),
            hi: i128::from(v),
            must_be_zero: !v,
            must_be_one: v,
            excluded: BTreeSet::new(),
        }
    }

    fn tighten_endpoints(&mut self) {
        while self.lo <= self.hi && self.excluded.contains(&self.lo) {
            self.lo = self.lo.saturating_add(1);
        }
        while self.lo <= self.hi && self.excluded.contains(&self.hi) {
            self.hi = self.hi.saturating_sub(1);
        }
    }

    fn is_contradiction(&self) -> bool {
        if self.lo > self.hi {
            return true;
        }
        if (self.must_be_zero & self.must_be_one) != 0 {
            return true;
        }
        if self.lo == self.hi {
            if self.excluded.contains(&self.lo) {
                return true;
            }
            if self.lo >= 0 && self.lo <= i128::from(u64::MAX) {
                let v = self.lo as u64;
                if (v & self.must_be_zero) != 0 || (v & self.must_be_one) != self.must_be_one {
                    return true;
                }
            }
        }
        false
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EntailmentVerdict {
    Proven,
    Unproved,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AbstractFactEnv {
    facts: BTreeMap<String, ScalarFact>,
    known_preds: Vec<CanonRefinePred>,
    unreachable: bool,
}

impl AbstractFactEnv {
    fn new() -> Self {
        Self {
            facts: BTreeMap::new(),
            known_preds: Vec::new(),
            unreachable: false,
        }
    }

    fn bind_prim(&mut self, name: &str, prim: RefinePrimType) {
        self.facts.insert(name.to_string(), ScalarFact::from_prim(prim));
    }

    fn bind_const(&mut self, name: &str, val: u64) {
        self.facts.insert(name.to_string(), ScalarFact::from_const(val));
    }

    fn key_of_expr(expr: &CanonRefineExpr) -> Option<String> {
        match expr {
            CanonRefineExpr::DeBruijn(k) => Some(format!("#{k}")),
            CanonRefineExpr::Var(v) => Some(v.clone()),
            CanonRefineExpr::FieldRef { base, field } => match base {
                CanonFieldBase::DeBruijn(k) => Some(format!("#{k}.{field}")),
                CanonFieldBase::Var(v) => Some(format!("{v}.{field}")),
            },
            _ => None,
        }
    }

    fn fact_mut(&mut self, key: &str) -> &mut ScalarFact {
        self.facts
            .entry(key.to_string())
            .or_insert_with(|| ScalarFact::from_prim(RefinePrimType::U64))
    }

    fn assume_pred(&mut self, pred: &CanonRefinePred) {
        if self.unreachable {
            return;
        }
        match pred {
            CanonRefinePred::BoolLit(true) => {}
            CanonRefinePred::BoolLit(false) => {
                self.unreachable = true;
            }
            CanonRefinePred::And(items) => {
                for item in items {
                    self.assume_pred(item);
                }
            }
            CanonRefinePred::Not(inner) => {
                self.assume_negated_pred(inner);
            }
            CanonRefinePred::Or(_) => {
                self.known_preds.push(pred.clone());
            }
            CanonRefinePred::Cmp { op, lhs, rhs } => {
                self.known_preds.push(pred.clone());
                self.assume_cmp(*op, lhs, rhs);
            }
        }
    }

    fn assume_negated_pred(&mut self, pred: &CanonRefinePred) {
        if self.unreachable {
            return;
        }
        match pred {
            CanonRefinePred::BoolLit(b) => {
                if *b {
                    self.unreachable = true;
                }
            }
            CanonRefinePred::Not(inner) => self.assume_pred(inner),
            CanonRefinePred::Or(items) => {
                // De Morgan: !(A || B) => !A && !B
                for item in items {
                    self.assume_negated_pred(item);
                }
            }
            CanonRefinePred::Cmp { op, lhs, rhs } => {
                let inv = match op {
                    CanonCmpOp::Eq => RefineCmpOp::Ne,
                    CanonCmpOp::Ne => RefineCmpOp::Eq,
                    CanonCmpOp::Lt => RefineCmpOp::Ge,
                    CanonCmpOp::Le => RefineCmpOp::Gt,
                };
                if let Ok(neg) = orient_and_fold_cmp(inv, lhs.clone(), rhs.clone()) {
                    self.assume_pred(&neg);
                }
            }
            CanonRefinePred::And(_) => {
                self.known_preds.push(CanonRefinePred::Not(Box::new(pred.clone())));
            }
        }
    }

    fn assume_cmp(&mut self, op: CanonCmpOp, lhs: &CanonRefineExpr, rhs: &CanonRefineExpr) {
        // Pattern 1: `(x & mask) == val` (or symmetric `val == (x & mask)`).
        if op == CanonCmpOp::Eq {
            let bit_pair = match (lhs, rhs) {
                (
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                    CanonRefineExpr::Imm(val),
                )
                | (
                    CanonRefineExpr::Imm(val),
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                ) => match (bl.as_ref(), br.as_ref()) {
                    (v_expr, CanonRefineExpr::Imm(mask)) | (CanonRefineExpr::Imm(mask), v_expr) => {
                        Self::key_of_expr(v_expr).map(|k| (k, *mask, *val))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((key, mask, val)) = bit_pair {
                if (val & !mask) != 0 {
                    self.unreachable = true;
                    return;
                }
                let f = self.fact_mut(&key);
                f.must_be_one |= val;
                f.must_be_zero |= mask & !val;
                if f.is_contradiction() {
                    self.unreachable = true;
                }
                return;
            }
        }

        // Pattern 2: var <op> imm or imm <op> var.
        if let (Some(key), CanonRefineExpr::Imm(c)) = (Self::key_of_expr(lhs), rhs) {
            let ci = i128::from(*c);
            let f = self.fact_mut(&key);
            match op {
                CanonCmpOp::Eq => {
                    f.lo = f.lo.max(ci);
                    f.hi = f.hi.min(ci);
                    f.must_be_one |= *c;
                    f.must_be_zero |= !*c;
                }
                CanonCmpOp::Ne => {
                    if f.excluded.len() < MAX_REFINE_EXCLUDED_VALS {
                        f.excluded.insert(ci);
                    }
                }
                CanonCmpOp::Le => {
                    f.hi = f.hi.min(ci);
                }
                CanonCmpOp::Lt => {
                    f.hi = f.hi.min(ci.saturating_sub(1));
                }
            }
            f.tighten_endpoints();
            if f.is_contradiction() {
                self.unreachable = true;
            }
            return;
        }
        if let (CanonRefineExpr::Imm(c), Some(key)) = (lhs, Self::key_of_expr(rhs)) {
            let ci = i128::from(*c);
            let f = self.fact_mut(&key);
            match op {
                CanonCmpOp::Eq => {
                    f.lo = f.lo.max(ci);
                    f.hi = f.hi.min(ci);
                    f.must_be_one |= *c;
                    f.must_be_zero |= !*c;
                }
                CanonCmpOp::Ne => {
                    if f.excluded.len() < MAX_REFINE_EXCLUDED_VALS {
                        f.excluded.insert(ci);
                    }
                }
                CanonCmpOp::Le => {
                    f.lo = f.lo.max(ci);
                }
                CanonCmpOp::Lt => {
                    f.lo = f.lo.max(ci.saturating_add(1));
                }
            }
            f.tighten_endpoints();
            if f.is_contradiction() {
                self.unreachable = true;
            }
            return;
        }

        // Pattern 3: varA == varB (intersect bounds).
        if op == CanonCmpOp::Eq {
            if let (Some(ka), Some(kb)) = (Self::key_of_expr(lhs), Self::key_of_expr(rhs)) {
                let fa = self
                    .facts
                    .get(&ka)
                    .cloned()
                    .unwrap_or_else(|| ScalarFact::from_prim(RefinePrimType::U64));
                let fb = self
                    .facts
                    .get(&kb)
                    .cloned()
                    .unwrap_or_else(|| ScalarFact::from_prim(RefinePrimType::U64));
                let mut merged = ScalarFact {
                    lo: fa.lo.max(fb.lo),
                    hi: fa.hi.min(fb.hi),
                    must_be_zero: fa.must_be_zero | fb.must_be_zero,
                    must_be_one: fa.must_be_one | fb.must_be_one,
                    excluded: fa.excluded.union(&fb.excluded).copied().collect(),
                };
                merged.tighten_endpoints();
                let contra = merged.is_contradiction();
                self.facts.insert(ka, merged.clone());
                self.facts.insert(kb, merged);
                if contra {
                    self.unreachable = true;
                }
            }
        }
    }

    fn eval_interval(&self, expr: &CanonRefineExpr) -> Option<(i128, i128)> {
        let u64_max = i128::from(u64::MAX);
        match expr {
            CanonRefineExpr::Imm(v) => Some((i128::from(*v), i128::from(*v))),
            CanonRefineExpr::DeBruijn(_)
            | CanonRefineExpr::Var(_)
            | CanonRefineExpr::FieldRef { base: _, field: _ } => {
                let key = Self::key_of_expr(expr)?;
                self.facts.get(&key).map(|f| (f.lo, f.hi))
            }
            CanonRefineExpr::BinOp { op, lhs, rhs } => {
                let (l_lo, l_hi) = self.eval_interval(lhs)?;
                let (r_lo, r_hi) = self.eval_interval(rhs)?;
                match op {
                    // Unsigned mod-2^64 arithmetic: only propagate tight intervals when
                    // wraparound is provably impossible (`0 <= lo <= hi <= u64::MAX`).
                    RefineArithOp::Add => {
                        if l_lo >= 0 && r_lo >= 0 {
                            let lo = l_lo.checked_add(r_lo)?;
                            let hi = l_hi.checked_add(r_hi)?;
                            if hi <= u64_max {
                                Some((lo, hi))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    // Unsigned mod-2^64 subtraction: underflows whenever `l_lo < r_hi`.
                    RefineArithOp::Sub => {
                        if l_lo >= 0 && r_lo >= 0 && l_lo >= r_hi && l_hi <= u64_max {
                            let lo = l_lo.checked_sub(r_hi)?;
                            let hi = l_hi.checked_sub(r_lo)?;
                            if lo >= 0 && hi <= u64_max {
                                Some((lo, hi))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    // Unsigned mod-2^64 multiplication: wraps whenever `hi > u64::MAX`.
                    RefineArithOp::Mul => {
                        if l_lo >= 0 && r_lo >= 0 {
                            let lo = l_lo.checked_mul(r_lo)?;
                            let hi = l_hi.checked_mul(r_hi)?;
                            if hi <= u64_max {
                                Some((lo, hi))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    RefineArithOp::Band => {
                        if l_lo >= 0 && r_lo >= 0 {
                            Some((0, l_hi.min(r_hi).min(u64_max)))
                        } else {
                            None
                        }
                    }
                    RefineArithOp::Shr => {
                        if l_lo >= 0 && l_hi <= u64_max && r_lo == r_hi && (0..64).contains(&r_lo) {
                            let s = r_lo as u32;
                            Some((l_lo >> s, l_hi >> s))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            CanonRefineExpr::BitNot(_) => None,
        }
    }

    fn entails(&self, target: &CanonRefinePred) -> EntailmentVerdict {
        if self.unreachable {
            return EntailmentVerdict::Proven;
        }
        if self.known_preds.contains(target) {
            return EntailmentVerdict::Proven;
        }
        match target {
            CanonRefinePred::BoolLit(true) => EntailmentVerdict::Proven,
            CanonRefinePred::BoolLit(false) => EntailmentVerdict::Unproved,
            CanonRefinePred::And(items) => {
                if items
                    .iter()
                    .all(|p| self.entails(p) == EntailmentVerdict::Proven)
                {
                    EntailmentVerdict::Proven
                } else {
                    EntailmentVerdict::Unproved
                }
            }
            CanonRefinePred::Or(items) => {
                if items
                    .iter()
                    .any(|p| self.entails(p) == EntailmentVerdict::Proven)
                {
                    EntailmentVerdict::Proven
                } else {
                    EntailmentVerdict::Unproved
                }
            }
            CanonRefinePred::Not(inner) => match inner.as_ref() {
                CanonRefinePred::BoolLit(false) => EntailmentVerdict::Proven,
                _ => EntailmentVerdict::Unproved,
            },
            CanonRefinePred::Cmp { op, lhs, rhs } => self.entails_cmp(*op, lhs, rhs),
        }
    }

    fn entails_cmp(&self, op: CanonCmpOp, lhs: &CanonRefineExpr, rhs: &CanonRefineExpr) -> EntailmentVerdict {
        // Symmetric equality of identical expressions `e == e`.
        if op == CanonCmpOp::Eq && lhs == rhs {
            return EntailmentVerdict::Proven;
        }
        // Check bitmask equality `(x & mask) == val`.
        if op == CanonCmpOp::Eq {
            let bit_pair = match (lhs, rhs) {
                (
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                    CanonRefineExpr::Imm(val),
                )
                | (
                    CanonRefineExpr::Imm(val),
                    CanonRefineExpr::BinOp {
                        op: RefineArithOp::Band,
                        lhs: bl,
                        rhs: br,
                    },
                ) => match (bl.as_ref(), br.as_ref()) {
                    (v_expr, CanonRefineExpr::Imm(mask)) | (CanonRefineExpr::Imm(mask), v_expr) => {
                        Self::key_of_expr(v_expr).map(|k| (k, *mask, *val))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((key, mask, val)) = bit_pair {
                if let Some(f) = self.facts.get(&key) {
                    if (val & !mask) == 0
                        && (f.must_be_one & mask) == val
                        && (f.must_be_zero & mask) == (mask & !val)
                    {
                        return EntailmentVerdict::Proven;
                    }
                }
            }
        }
        // Check interval discharge.
        if let (Some((l_lo, l_hi)), Some((r_lo, r_hi))) =
            (self.eval_interval(lhs), self.eval_interval(rhs))
        {
            match op {
                CanonCmpOp::Le if l_hi <= r_lo => return EntailmentVerdict::Proven,
                CanonCmpOp::Lt if l_hi < r_lo => return EntailmentVerdict::Proven,
                CanonCmpOp::Eq if l_lo == l_hi && r_lo == r_hi && l_lo == r_lo => {
                    return EntailmentVerdict::Proven;
                }
                CanonCmpOp::Ne if l_hi < r_lo || r_hi < l_lo => return EntailmentVerdict::Proven,
                _ => {}
            }
        }
        // Check excluded-value and bitmask proof for `var != const_expr` (including singleton vars).
        if op == CanonCmpOp::Ne {
            let l_iv = self.eval_interval(lhs);
            let r_iv = self.eval_interval(rhs);
            let check_key_vs_singleton = |key: &str, c_i128: i128| -> bool {
                let Some(f) = self.facts.get(key) else {
                    return false;
                };
                if f.excluded.contains(&c_i128) {
                    return true;
                }
                if c_i128 >= 0 && c_i128 <= i128::from(u64::MAX) {
                    let c = c_i128 as u64;
                    if (f.must_be_one & !c) != 0 || (f.must_be_zero & c) != 0 {
                        return true;
                    }
                }
                false
            };
            if let (Some(key), Some((r_lo, r_hi))) = (Self::key_of_expr(lhs), r_iv) {
                if r_lo == r_hi && check_key_vs_singleton(&key, r_lo) {
                    return EntailmentVerdict::Proven;
                }
            }
            if let (Some((l_lo, l_hi)), Some(key)) = (l_iv, Self::key_of_expr(rhs)) {
                if l_lo == l_hi && check_key_vs_singleton(&key, l_lo) {
                    return EntailmentVerdict::Proven;
                }
            }
        }
        EntailmentVerdict::Unproved
    }
}

/// Sound subtyping entailment with bounded disjunction case-splitting (`sub_pred => sup_pred`).
fn check_pred_implies_with_splits(
    env: &AbstractFactEnv,
    assumption: &CanonRefinePred,
    goal: &CanonRefinePred,
    splits_left: usize,
) -> EntailmentVerdict {
    if env.unreachable {
        return EntailmentVerdict::Proven;
    }
    match assumption {
        CanonRefinePred::Or(branches) => {
            if splits_left == 0 || branches.len() > MAX_REFINE_CONJUNCTS {
                return EntailmentVerdict::Unproved;
            }
            for br in branches {
                if check_pred_implies_with_splits(
                    env,
                    br,
                    goal,
                    splits_left.saturating_sub(1),
                ) != EntailmentVerdict::Proven
                {
                    return EntailmentVerdict::Unproved;
                }
            }
            EntailmentVerdict::Proven
        }
        CanonRefinePred::And(items) => {
            // Split on first Or inside And if any, after assuming all non-Or items.
            let mut next_env = env.clone();
            let mut deferred_ors: Vec<&CanonRefinePred> = Vec::new();
            for item in items {
                match item {
                    CanonRefinePred::Or(_) => deferred_ors.push(item),
                    other => next_env.assume_pred(other),
                }
            }
            if next_env.entails(goal) == EntailmentVerdict::Proven {
                return EntailmentVerdict::Proven;
            }
            if let Some(first_or) = deferred_ors.first() {
                check_pred_implies_with_splits(
                    &next_env,
                    first_or,
                    goal,
                    splits_left.saturating_sub(1),
                )
            } else {
                EntailmentVerdict::Unproved
            }
        }
        other => {
            let mut next_env = env.clone();
            next_env.assume_pred(other);
            next_env.entails(goal)
        }
    }
}

// ---------------------------------------------------------------------------
// Public Subtyping & Contravariant/Covariant Upgrade Variance Verification
// ---------------------------------------------------------------------------

/// Verify semantic refinement subtyping `sub <: sup` and mint a content-addressed
/// [`RefinementSubtypeEdge`]. Rejects incompatible primitives or non-entailed predicates
/// fail-closed with [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`].
pub fn check_refinement_subtype(
    sub: &CanonicalRefinedType,
    sup: &CanonicalRefinedType,
) -> Result<RefinementSubtypeEdge, VcGenRefineError> {
    if sub.base_prim() != sup.base_prim() {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "refinement subtyping base primitive mismatch: `{}` is not a subtype of `{}`",
                sub.base_prim().as_str(),
                sup.base_prim().as_str()
            ),
        ));
    }
    let proven = if sub.refine_type_id() == sup.refine_type_id() {
        true
    } else {
        let mut env = AbstractFactEnv::new();
        env.bind_prim("#0", sub.base_prim());
        check_pred_implies_with_splits(
            &env,
            sub.canon_pred(),
            sup.canon_pred(),
            MAX_REFINE_SUBTYPE_SPLITS,
        ) == EntailmentVerdict::Proven
    };
    if !proven {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "refinement subtyping failed: `{}` does not imply `{}`",
                sub.canon_pred_string(),
                sup.canon_pred_string()
            ),
        ));
    }
    let mut payload = Vec::with_capacity(64);
    payload.extend_from_slice(sub.refine_type_id().as_bytes());
    payload.extend_from_slice(sup.refine_type_id().as_bytes());
    let edge_digest_blake3 =
        blake3_hash_domain_nul_payload(REFINE_SUBTYPE_EDGE_DOMAIN.as_bytes(), &payload);
    Ok(RefinementSubtypeEdge {
        sub_type_id: sub.refine_type_id(),
        sup_type_id: sup.refine_type_id(),
        edge_digest_blake3,
    })
}

/// Prove zero-reproof live callee upgrade admissibility (`old_callee -> new_callee`) via:
/// 1. Exact parameter arity equality;
/// 2. **Contravariant inputs:** `old_in[i] <: new_in[i]` (wider or equal input refinements);
/// 3. **Covariant output:** `new_out <: old_out` (narrower or equal output refinement);
/// 4. **Monotone resource bounds:** `new.max_stack_bytes <= old.max_stack_bytes` and
///    `new.max_insn_bound <= old.max_insn_bound`.
///
/// Rejects any inverted or weakened variance fail-closed with [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`].
pub fn check_refinement_subtyping_variance(
    old_callee: &RefinementCalleeContract,
    new_callee: &RefinementCalleeContract,
) -> Result<RefinementUpgradeCertificate, VcGenRefineError> {
    if old_callee.param_types.len() != new_callee.param_types.len() {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "callee upgrade arity mismatch: old={} vs new={}",
                old_callee.param_types.len(),
                new_callee.param_types.len()
            ),
        ));
    }
    if new_callee.max_stack_bytes > old_callee.max_stack_bytes {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "callee upgrade regresses max_stack_bytes: new={} > old={}",
                new_callee.max_stack_bytes, old_callee.max_stack_bytes
            ),
        ));
    }
    if new_callee.max_insn_bound > old_callee.max_insn_bound {
        return Err(VcGenRefineError::new(
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            format!(
                "callee upgrade regresses max_insn_bound: new={} > old={}",
                new_callee.max_insn_bound, old_callee.max_insn_bound
            ),
        ));
    }

    // Contravariant inputs: in_C[i] <: in_C'[i].
    let mut input_edges = Vec::with_capacity(old_callee.param_types.len());
    for (idx, (old_in, new_in)) in old_callee
        .param_types
        .iter()
        .zip(new_callee.param_types.iter())
        .enumerate()
    {
        let edge = check_refinement_subtype(old_in, new_in).map_err(|e| {
            VcGenRefineError::new(
                E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
                format!("contravariant input parameter #{idx} weakened: {}", e.message),
            )
        })?;
        input_edges.push(edge);
    }

    // Covariant output: out_C' <: out_C.
    let output_edge = check_refinement_subtype(&new_callee.return_type, &old_callee.return_type)
        .map_err(|e| {
            VcGenRefineError::new(
                E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
                format!("covariant output refinement weakened: {}", e.message),
            )
        })?;

    let old_contract_id = old_callee.canonical_contract_id()?;
    let new_contract_id = new_callee.canonical_contract_id()?;
    let mut cert_payload = Vec::new();
    cert_payload.extend_from_slice(&old_contract_id);
    cert_payload.extend_from_slice(&new_contract_id);
    encode_u32_le(input_edges.len(), "upgrade_input_edges", &mut cert_payload)?;
    for edge in &input_edges {
        cert_payload.extend_from_slice(&edge.edge_digest_blake3());
    }
    cert_payload.extend_from_slice(&output_edge.edge_digest_blake3());
    cert_payload.extend_from_slice(&new_callee.max_stack_bytes.to_le_bytes());
    cert_payload.extend_from_slice(&new_callee.max_insn_bound.to_le_bytes());
    let certificate_blake3 =
        blake3_hash_domain_nul_payload(REFINE_UPGRADE_CERT_DOMAIN.as_bytes(), &cert_payload);

    Ok(RefinementUpgradeCertificate {
        input_edges,
        output_edge,
        old_contract_id,
        new_contract_id,
        certificate_blake3,
    })
}

/// Fail-closed consumer check verifying whether a value known to satisfy `source_type`
/// can legally coerce into `target_type` (rejecting raw unvalidated values with
/// [`E_REFINE_INVARIANT_FORGERY`]).
pub fn verify_refined_value_coercion(
    source_type: &CanonicalRefinedType,
    target_type: &CanonicalRefinedType,
) -> Result<RefinementSubtypeEdge, VcGenRefineError> {
    check_refinement_subtype(source_type, target_type).map_err(|e| {
        VcGenRefineError::new(
            E_REFINE_INVARIANT_FORGERY,
            format!("unvalidated coercion into refined target rejected: {}", e.message),
        )
    })
}

// ---------------------------------------------------------------------------
// Module-Level Consumer-Owned Desugaring & Forgery Rejection Verifier
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AliasVisitState {
    Visiting,
    Visited,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ParsedFnDecl {
    name: String,
    params: Vec<(String, RefinedTypeRef)>,
    return_type: RefinedTypeRef,
    explicit_pres: Vec<RefinePred>,
    explicit_posts: Vec<RefinePred>,
    body_lines: Vec<String>,
}

fn validate_type_ident(raw: &str, kind: &str) -> Result<String, VcGenRefineError> {
    let s = raw.trim();
    let bytes = s.as_bytes();
    if bytes.is_empty() || !is_ident_start(bytes[0]) || !bytes.iter().all(|&b| is_ident_cont(b)) {
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("invalid {kind} identifier `{s}`"),
        ));
    }
    if RefinePrimType::parse(s).is_some() || matches!(s, "self" | "true" | "false" | "where" | "fn") {
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("reserved keyword `{s}` cannot be used as {kind} name"),
        ));
    }
    Ok(s.to_string())
}

fn validate_var_ident(raw: &str) -> Result<String, VcGenRefineError> {
    let s = raw.trim();
    let check = s.strip_prefix('%').unwrap_or(s);
    let bytes = check.as_bytes();
    if bytes.is_empty() || !is_ident_start(bytes[0]) || !bytes.iter().all(|&b| is_ident_cont(b)) {
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("invalid variable identifier `{s}`"),
        ));
    }
    Ok(s.to_string())
}

fn find_top_level_keyword(text: &str, kw: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let kw_bytes = kw.as_bytes();
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut i = 0usize;
    while i + kw_bytes.len() <= bytes.len() {
        match bytes[i] {
            b'(' => paren = paren.saturating_add(1),
            b')' => paren = paren.saturating_sub(1),
            b'{' => brace = brace.saturating_add(1),
            b'}' => brace = brace.saturating_sub(1),
            _ => {}
        }
        if paren == 0 && brace == 0 && &bytes[i..i + kw_bytes.len()] == kw_bytes {
            let left_ok = i == 0 || bytes[i - 1].is_ascii_whitespace();
            let right_ok =
                i + kw_bytes.len() == bytes.len() || bytes[i + kw_bytes.len()].is_ascii_whitespace();
            if left_ok && right_ok {
                return Some(i);
            }
        }
        i = i.saturating_add(1);
    }
    None
}

fn split_top_level_commas(text: &str) -> Result<Vec<String>, VcGenRefineError> {
    let mut out = Vec::new();
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut start = 0usize;
    for (idx, b) in text.bytes().enumerate() {
        match b {
            b'(' => paren = paren.saturating_add(1),
            b')' => {
                if paren == 0 {
                    return Err(VcGenRefineError::new(E_REFINE_PARSE, "unmatched `)`"));
                }
                paren = paren.saturating_sub(1);
            }
            b'{' => brace = brace.saturating_add(1),
            b'}' => {
                if brace == 0 {
                    return Err(VcGenRefineError::new(E_REFINE_PARSE, "unmatched `}`"));
                }
                brace = brace.saturating_sub(1);
            }
            b',' if paren == 0 && brace == 0 => {
                let seg = text[start..idx].trim();
                if seg.is_empty() {
                    return Err(VcGenRefineError::new(E_REFINE_PARSE, "empty comma-separated item"));
                }
                out.push(seg.to_string());
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    if paren != 0 || brace != 0 {
        return Err(VcGenRefineError::new(E_REFINE_PARSE, "unclosed delimiter"));
    }
    let tail = text[start..].trim();
    if !tail.is_empty() {
        out.push(tail.to_string());
    } else if !out.is_empty() {
        return Err(VcGenRefineError::new(E_REFINE_PARSE, "trailing comma"));
    }
    Ok(out)
}

fn parse_base_type(raw: &str) -> Result<RefineBaseType, VcGenRefineError> {
    let s = raw.trim();
    if let Some(prim) = RefinePrimType::parse(s) {
        return Ok(RefineBaseType::Prim(prim));
    }
    Ok(RefineBaseType::Alias(validate_type_ident(s, "type alias")?))
}

fn parse_refined_type_ref(raw: &str) -> Result<RefinedTypeRef, VcGenRefineError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(VcGenRefineError::new(E_REFINE_PARSE, "empty refinement type reference"));
    }
    if s.starts_with('{') && s.ends_with('}') {
        let inner = s[1..s.len() - 1].trim();
        let Some((binder_ty, pred_str)) = inner.split_once('|') else {
            return Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                format!("brace refinement `{s}` missing `|`"),
            ));
        };
        let Some((binder_raw, base_raw)) = binder_ty.split_once(':') else {
            return Err(VcGenRefineError::new(
                E_REFINE_PARSE,
                format!("brace refinement `{s}` missing `<binder>: <type>`"),
            ));
        };
        return Ok(RefinedTypeRef {
            base: parse_base_type(base_raw)?,
            inline_binder: Some(validate_var_ident(binder_raw)?),
            inline_pred: Some(parse_refine_pred(pred_str.trim())?),
        });
    }
    if let Some(where_idx) = find_top_level_keyword(s, "where") {
        let base_str = s[..where_idx].trim();
        let pred_str = s[where_idx + "where".len()..].trim();
        Ok(RefinedTypeRef {
            base: parse_base_type(base_str)?,
            inline_binder: None,
            inline_pred: Some(parse_refine_pred(pred_str)?),
        })
    } else {
        Ok(RefinedTypeRef {
            base: parse_base_type(s)?,
            inline_binder: None,
            inline_pred: None,
        })
    }
}

fn parse_type_alias_decl(line: &str) -> Result<TypeAliasDecl, VcGenRefineError> {
    let rest = line
        .trim()
        .strip_prefix("@type ")
        .ok_or_else(|| VcGenRefineError::new(E_REFINE_PARSE, "expected `@type ...`"))?
        .trim();
    let Some((lhs, rhs)) = rest.split_once('=') else {
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("`@type` declaration `{line}` missing `=`"),
        ));
    };
    let name = validate_type_ident(lhs, "type alias")?;
    let RefinedTypeRef {
        base,
        inline_binder,
        inline_pred,
    } = parse_refined_type_ref(rhs.trim())?;
    Ok(TypeAliasDecl {
        name,
        base,
        binder: inline_binder,
        pred: inline_pred.unwrap_or(RefinePred::BoolLit(true)),
    })
}

fn parse_fn_header(line: &str) -> Result<(String, Vec<(String, RefinedTypeRef)>, RefinedTypeRef), VcGenRefineError> {
    let rest = line
        .trim()
        .strip_prefix("fn ")
        .ok_or_else(|| VcGenRefineError::new(E_REFINE_PARSE, "expected `fn ...`"))?;
    let open = rest
        .find('(')
        .ok_or_else(|| VcGenRefineError::new(E_REFINE_PARSE, "fn header missing `(`"))?;
    let mut depth = 0usize;
    let mut close_opt = None;
    for (off, b) in rest[open..].bytes().enumerate() {
        match b {
            b'(' => depth = depth.saturating_add(1),
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_opt = Some(open.saturating_add(off));
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close_opt.ok_or_else(|| VcGenRefineError::new(E_REFINE_PARSE, "fn header missing `)`"))?;
    let name = validate_type_ident(rest[..open].trim(), "function")?;
    let params_str = rest[open + 1..close].trim();
    let mut params = Vec::new();
    let mut seen = BTreeSet::new();
    if !params_str.is_empty() {
        let items = split_top_level_commas(params_str)?;
        if items.len() > MAX_REFINE_PARAMS {
            return Err(VcGenRefineError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!("fn `{name}` exceeds max params ({MAX_REFINE_PARAMS})"),
            ));
        }
        for item in items {
            let Some((pn_raw, pt_raw)) = item.split_once(':') else {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!("fn `{name}` parameter `{item}` missing `: <type>`"),
                ));
            };
            let pn = validate_var_ident(pn_raw)?;
            if !seen.insert(pn.clone()) {
                return Err(VcGenRefineError::new(
                    E_REFINE_DUPLICATE_DECL,
                    format!("duplicate parameter `{pn}` in fn `{name}`"),
                ));
            }
            params.push((pn, parse_refined_type_ref(pt_raw)?));
        }
    }
    let after = rest[close + 1..].trim();
    let after_arrow = after
        .strip_prefix("->")
        .ok_or_else(|| VcGenRefineError::new(E_REFINE_PARSE, format!("fn `{name}` missing `->`")))?
        .trim();
    let ret_raw = after_arrow
        .strip_suffix('{')
        .ok_or_else(|| VcGenRefineError::new(E_REFINE_PARSE, format!("fn `{name}` missing `{{`")))?
        .trim();
    let return_type = parse_refined_type_ref(ret_raw)?;
    Ok((name, params, return_type))
}

struct ModuleTypeTable {
    aliases: BTreeMap<String, TypeAliasDecl>,
    structs: BTreeMap<String, PodStructDecl>,
}

impl ModuleTypeTable {
    fn validate_acyclic(&self) -> Result<(), VcGenRefineError> {
        let mut states: BTreeMap<String, AliasVisitState> = BTreeMap::new();
        for name in self.aliases.keys() {
            if !states.contains_key(name) {
                let mut stack = Vec::new();
                self.dfs(name, &mut states, &mut stack)?;
            }
        }
        for (sname, sdecl) in &self.structs {
            for f in &sdecl.fields {
                if let RefineBaseType::Alias(ref target) = f.ty.base {
                    if target == sname || self.structs.contains_key(target) {
                        return Err(VcGenRefineError::new(
                            E_REFINE_ALIAS_CYCLE,
                            format!(
                                "POD struct `{sname}` field `{}` references struct `{target}`",
                                f.name
                            ),
                        ));
                    }
                    if !self.aliases.contains_key(target) {
                        return Err(VcGenRefineError::new(
                            E_REFINE_UNKNOWN_ALIAS,
                            format!("POD struct `{sname}` field `{}` references unknown alias `{target}`", f.name),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn dfs(
        &self,
        name: &str,
        states: &mut BTreeMap<String, AliasVisitState>,
        stack: &mut Vec<String>,
    ) -> Result<(), VcGenRefineError> {
        if stack.len() > MAX_REFINE_ALIAS_CHAIN {
            return Err(VcGenRefineError::new(
                E_REFINE_ALIAS_CYCLE,
                format!("alias chain exceeds max depth at `{name}`"),
            ));
        }
        if let Some(&st) = states.get(name) {
            return match st {
                AliasVisitState::Visiting => Err(VcGenRefineError::new(
                    E_REFINE_ALIAS_CYCLE,
                    format!("cyclic `@type` refinement alias: {} -> {name}", stack.join(" -> ")),
                )),
                AliasVisitState::Visited => Ok(()),
            };
        }
        let Some(decl) = self.aliases.get(name) else {
            return Err(VcGenRefineError::new(
                E_REFINE_UNKNOWN_ALIAS,
                format!("unknown `@type` refinement alias `{name}`"),
            ));
        };
        states.insert(name.to_string(), AliasVisitState::Visiting);
        stack.push(name.to_string());
        if let RefineBaseType::Alias(ref next) = decl.base {
            self.dfs(next, states, stack)?;
        }
        stack.pop();
        states.insert(name.to_string(), AliasVisitState::Visited);
        Ok(())
    }

    fn resolve_alias_canonical(&self, alias: &str) -> Result<CanonicalRefinedType, VcGenRefineError> {
        let empty = BTreeSet::new();
        let mut chain = Vec::new();
        let mut cur = alias;
        let mut steps = 0usize;
        let base_prim = loop {
            if steps > MAX_REFINE_ALIAS_CHAIN {
                return Err(VcGenRefineError::new(
                    E_REFINE_ALIAS_CYCLE,
                    format!("alias chain depth exceeded at `{cur}`"),
                ));
            }
            steps = steps.saturating_add(1);
            let Some(decl) = self.aliases.get(cur) else {
                return Err(VcGenRefineError::new(
                    E_REFINE_UNKNOWN_ALIAS,
                    format!("unknown `@type` alias `{cur}`"),
                ));
            };
            let local = canonicalize_pred_with_binder(
                RefinePrimType::U64,
                &decl.pred,
                decl.binder.as_deref(),
                &empty,
            )?;
            chain.push(local.canon_pred);
            match &decl.base {
                RefineBaseType::Prim(pr) => break *pr,
                RefineBaseType::Alias(next) => cur = next.as_str(),
            }
        };
        let combined = flatten_and_sort_and(chain)?;
        let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &combined)?;
        Ok(CanonicalRefinedType {
            base_prim,
            canon_pred: combined,
            canon_bytes,
            refine_type_id,
        })
    }

    fn resolve_struct_canonical(&self, name: &str) -> Result<CanonicalPodStruct, VcGenRefineError> {
        let Some(decl) = self.structs.get(name) else {
            return Err(VcGenRefineError::new(
                E_REFINE_UNKNOWN_ALIAS,
                format!("unknown POD struct `{name}`"),
            ));
        };
        let empty = BTreeSet::new();
        let mut fields = Vec::with_capacity(decl.fields.len());
        let mut field_names = BTreeSet::new();
        for f in &decl.fields {
            let ct = self.resolve_scalar_type_ref(&f.ty, None, &empty)?;
            field_names.insert(f.name.clone());
            fields.push((f.name.clone(), ct));
        }
        let mut canon_invs = Vec::with_capacity(decl.invariants.len());
        let primary = BTreeSet::new();
        for inv in &decl.invariants {
            canon_invs.push(normalize_pred(inv, &primary, &field_names, 0)?);
        }
        let mut payload = Vec::new();
        payload.push(REFINE_CANON_FORMAT_VERSION);
        encode_u32_le(fields.len(), "struct_fields", &mut payload)?;
        for (fname, ct) in &fields {
            encode_u32_le(fname.len(), "struct_field_name", &mut payload)?;
            payload.extend_from_slice(fname.as_bytes());
            payload.extend_from_slice(ct.refine_type_id().as_bytes());
        }
        encode_u32_le(canon_invs.len(), "struct_invs", &mut payload)?;
        for inv in &canon_invs {
            encode_canon_pred(inv, &mut payload)?;
        }
        let digest = blake3_hash_domain_nul_payload(REFINE_STRUCT_ID_DOMAIN.as_bytes(), &payload);
        Ok(CanonicalPodStruct {
            name: name.to_string(),
            fields,
            canon_invariants: canon_invs,
            struct_type_id: RefineTypeId(digest),
        })
    }

    fn resolve_scalar_type_ref(
        &self,
        ty: &RefinedTypeRef,
        explicit_binder: Option<&str>,
        allowed_outer: &BTreeSet<String>,
    ) -> Result<CanonicalRefinedType, VcGenRefineError> {
        let RefinedTypeRef {
            base,
            inline_binder,
            inline_pred,
        } = ty;
        let (base_prim, base_pred) = match base {
            RefineBaseType::Prim(pr) => (*pr, CanonRefinePred::BoolLit(true)),
            RefineBaseType::Alias(al) => {
                let res = self.resolve_alias_canonical(al)?;
                (res.base_prim, res.canon_pred)
            }
        };
        let eff_binder = inline_binder.as_deref().or(explicit_binder);
        let combined = match inline_pred {
            Some(p) => {
                let mut primary = BTreeSet::new();
                if let Some(b) = eff_binder {
                    primary.insert(b.to_string());
                    if let Some(st) = b.strip_prefix('%') {
                        primary.insert(st.to_string());
                    }
                    if b == "result" || b == "ret" {
                        primary.insert("result".to_string());
                        primary.insert("ret".to_string());
                    }
                } else {
                    let c = canonicalize_pred_with_binder(base_prim, p, None, allowed_outer)?;
                    let merged = flatten_and_sort_and(vec![base_pred, c.canon_pred])?;
                    let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &merged)?;
                    return Ok(CanonicalRefinedType {
                        base_prim,
                        canon_pred: merged,
                        canon_bytes,
                        refine_type_id,
                    });
                }
                let cp = normalize_pred(p, &primary, allowed_outer, 0)?;
                flatten_and_sort_and(vec![base_pred, cp])?
            }
            None => base_pred,
        };
        let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &combined)?;
        Ok(CanonicalRefinedType {
            base_prim,
            canon_pred: combined,
            canon_bytes,
            refine_type_id,
        })
    }

    fn resolve_param_type(
        &self,
        ty: &RefinedTypeRef,
        explicit_binder: Option<&str>,
        allowed_outer: &BTreeSet<String>,
    ) -> Result<ResolvedParamType, VcGenRefineError> {
        if let RefineBaseType::Alias(ref name) = ty.base {
            if self.structs.contains_key(name) {
                if ty.inline_pred.is_some() {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("inline `where` on POD struct `{name}` must be declared via struct `@inv`"),
                    ));
                }
                return Ok(ResolvedParamType::PodStruct(self.resolve_struct_canonical(name)?));
            }
        }
        Ok(ResolvedParamType::Scalar(
            self.resolve_scalar_type_ref(ty, explicit_binder, allowed_outer)?,
        ))
    }
}

fn make_vc_obligation(
    origin: RefinementObligationOrigin,
    target_label: impl Into<String>,
    canon_pred: CanonRefinePred,
) -> Result<DesugaredRefinementVc, VcGenRefineError> {
    let target_label = target_label.into();
    let canonical_clause = format_canon_pred(&canon_pred);
    let lean_obligation = format_lean_pred(&canon_pred);
    let mut payload = Vec::new();
    payload.extend_from_slice(origin.as_str().as_bytes());
    payload.push(0u8);
    payload.extend_from_slice(target_label.as_bytes());
    payload.push(0u8);
    encode_canon_pred(&canon_pred, &mut payload)?;
    let digest_blake3 =
        blake3_hash_domain_nul_payload(REFINE_VC_OBLIGATION_DOMAIN.as_bytes(), &payload);
    Ok(DesugaredRefinementVc {
        origin,
        target_label,
        canon_pred,
        canonical_clause,
        lean_obligation,
        digest_blake3,
    })
}

fn parse_u64_lit(raw: &str) -> Option<u64> {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        s.parse::<u64>().ok()
    }
}

fn operand_to_canon_expr(raw: &str) -> Result<CanonRefineExpr, VcGenRefineError> {
    let t = raw.trim();
    if let Some(v) = parse_u64_lit(t) {
        return Ok(CanonRefineExpr::Imm(v));
    }
    if let Some((base, field)) = t.split_once('.') {
        let b = validate_var_ident(base)?;
        let f = validate_type_ident(field, "POD field")?;
        return Ok(CanonRefineExpr::FieldRef {
            base: CanonFieldBase::Var(b),
            field: f,
        });
    }
    let v = validate_var_ident(t)?;
    Ok(CanonRefineExpr::Var(v))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchExit {
    MayFallthrough,
    AlwaysReturns,
}

#[derive(Clone, Debug)]
struct FunctionSignatureSummary {
    param_types: Vec<ResolvedParamType>,
    return_type: ResolvedParamType,
}

struct BodyCheckContext<'a> {
    fn_name: &'a str,
    return_type: &'a ResolvedParamType,
    table: &'a ModuleTypeTable,
    callees: &'a BTreeMap<String, FunctionSignatureSummary>,
    struct_vars: BTreeMap<String, String>,
    site_obligations: &'a mut Vec<DesugaredRefinementVc>,
    fresh_gen: &'a mut FreshBinderGen,
}

fn check_body_block(
    lines: &[String],
    pos: &mut usize,
    env: &mut AbstractFactEnv,
    ctx: &mut BodyCheckContext<'_>,
    depth: usize,
) -> Result<BranchExit, VcGenRefineError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(VcGenRefineError::new(
            E_REFINE_DEPTH_EXCEEDED,
            "control-flow nesting depth exceeded",
        ));
    }
    while *pos < lines.len() {
        let line = lines[*pos].trim();
        *pos = pos.saturating_add(1);
        if line.is_empty() {
            continue;
        }
        if line == "}" {
            return Ok(BranchExit::MayFallthrough);
        }

        // `if <pred> {` ... `[} else { ... }]`
        if let Some(cond_rest) = line.strip_prefix("if ") {
            let cond_str = cond_rest
                .strip_suffix('{')
                .ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("`if` missing `{{` in `{line}`"))
                })?
                .trim();
            let raw_pred = parse_refine_pred(cond_str)?;
            let mut allowed = BTreeSet::new();
            for k in env.facts.keys() {
                allowed.insert(k.clone());
                if let Some((b, _)) = k.split_once('.') {
                    allowed.insert(b.to_string());
                }
            }
            for sv in ctx.struct_vars.keys() {
                allowed.insert(sv.clone());
            }
            let empty_primary = BTreeSet::new();
            let canon_cond = normalize_pred(&raw_pred, &empty_primary, &allowed, 0)?;

            let mut then_env = env.clone();
            then_env.assume_pred(&canon_cond);
            let saved_structs = ctx.struct_vars.clone();
            let then_exit = check_body_block(lines, pos, &mut then_env, ctx, depth.saturating_add(1))?;
            ctx.struct_vars = saved_structs.clone();

            // Check optional `else {` on next line.
            if *pos < lines.len() && lines[*pos].trim() == "else {" {
                *pos = pos.saturating_add(1);
                let mut else_env = env.clone();
                else_env.assume_negated_pred(&canon_cond);
                let else_exit =
                    check_body_block(lines, pos, &mut else_env, ctx, depth.saturating_add(1))?;
                ctx.struct_vars = saved_structs;
                if then_exit == BranchExit::AlwaysReturns && else_exit == BranchExit::AlwaysReturns {
                    return Ok(BranchExit::AlwaysReturns);
                }
            } else if then_exit == BranchExit::AlwaysReturns {
                // Early-return guard: fallthrough path satisfies `!cond`.
                env.assume_negated_pred(&canon_cond);
            }
            continue;
        }

        // Return statement: `ret <expr>`
        if let Some(ret_raw) = line.strip_prefix("ret ") {
            let ret_expr = operand_to_canon_expr(ret_raw)?;
            match ctx.return_type {
                ResolvedParamType::Scalar(ret_ty) => {
                    let goal = instantiate_canon_pred(ret_ty.canon_pred(), &ret_expr);
                    if env.entails(&goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "fn `{}` return value `{}` fails to prove return refinement `{}`",
                                ctx.fn_name,
                                ret_raw.trim(),
                                format_canon_pred(&goal)
                            ),
                        ));
                    }
                }
                ResolvedParamType::PodStruct(ret_struct) => {
                    let ret_var = ret_raw.trim();
                    let Some(var_sname) = ctx.struct_vars.get(ret_var) else {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "fn `{}` cannot forge POD struct `{}` from non-struct value `{ret_var}`",
                                ctx.fn_name,
                                ret_struct.name()
                            ),
                        ));
                    };
                    if var_sname != ret_struct.name() {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "fn `{}` POD struct return type mismatch: got `{var_sname}`, expected `{}`",
                                ctx.fn_name,
                                ret_struct.name()
                            ),
                        ));
                    }
                }
            }
            return Ok(BranchExit::AlwaysReturns);
        }

        // Assignment statement: `<lhs> = <rhs>`
        if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
            let lhs = validate_var_ident(lhs_raw)?;
            ctx.fresh_gen.reserve(lhs.clone());
            let rhs = rhs_raw.trim();

            // 1. Constant literal: `const.u64 <N>`
            if let Some(imm_str) = rhs.strip_prefix("const.u64 ") {
                let v = parse_u64_lit(imm_str).ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("invalid const.u64 `{imm_str}`"))
                })?;
                env.bind_const(&lhs, v);
                continue;
            }

            // 2. POD struct constructor: `struct.new <StructName> { f1: v1, ... }`
            if let Some(snew_rest) = rhs.strip_prefix("struct.new ") {
                let open = snew_rest.find('{').ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("struct.new missing `{{`: `{line}`"))
                })?;
                let close = snew_rest.rfind('}').ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("struct.new missing `}}`: `{line}`"))
                })?;
                let sname = validate_type_ident(&snew_rest[..open], "POD struct")?;
                let canon_struct = ctx.table.resolve_struct_canonical(&sname)?;
                let body = snew_rest[open + 1..close].trim();
                let mut provided: BTreeMap<String, CanonRefineExpr> = BTreeMap::new();
                if !body.is_empty() {
                    for entry in split_top_level_commas(body)? {
                        let Some((fn_raw, fv_raw)) = entry.split_once(':') else {
                            return Err(VcGenRefineError::new(
                                E_REFINE_PARSE,
                                format!("struct.new field `{entry}` missing `:`"),
                            ));
                        };
                        let fname = validate_type_ident(fn_raw, "POD field")?;
                        let fexpr = operand_to_canon_expr(fv_raw)?;
                        if provided.insert(fname.clone(), fexpr).is_some() {
                            return Err(VcGenRefineError::new(
                                E_REFINE_DUPLICATE_DECL,
                                format!("duplicate field `{fname}` in struct.new `{sname}`"),
                            ));
                        }
                    }
                }
                for (fname, fty) in canon_struct.fields() {
                    let Some(arg_expr) = provided.get(fname) else {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!("struct.new `{sname}` missing required field `{fname}`"),
                        ));
                    };
                    let goal = instantiate_canon_pred(fty.canon_pred(), arg_expr);
                    if env.entails(&goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "forged POD field `{sname}.{fname}`: argument `{}` fails refinement `{}`",
                                format_canon_expr(arg_expr),
                                format_canon_pred(&goal)
                            ),
                        ));
                    }
                    ctx.site_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::PodConstructorFieldCheck,
                        format!("{lhs}.{fname}"),
                        goal,
                    )?);
                }
                for inv in canon_struct.canon_invariants() {
                    let goal = instantiate_struct_inv_with_fields(inv, &provided);
                    if env.entails(&goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "POD constructor `{sname}` violates struct `@inv`: `{}`",
                                format_canon_pred(&goal)
                            ),
                        ));
                    }
                    ctx.site_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::PodConstructorStructInvCheck,
                        format!("{lhs}@{sname}"),
                        goal,
                    )?);
                }
                // Bind verified field facts for `lhs.<field>` into `env`.
                for (fname, fty) in canon_struct.fields() {
                    let fkey = format!("{lhs}.{fname}");
                    env.bind_prim(&fkey, fty.base_prim());
                    let fpred = instantiate_canon_pred(
                        fty.canon_pred(),
                        &CanonRefineExpr::FieldRef {
                            base: CanonFieldBase::Var(lhs.clone()),
                            field: fname.clone(),
                        },
                    );
                    env.assume_pred(&fpred);
                    if let Some(arg_expr) = provided.get(fname) {
                        let eq_pred = CanonRefinePred::Cmp {
                            op: CanonCmpOp::Eq,
                            lhs: CanonRefineExpr::FieldRef {
                                base: CanonFieldBase::Var(lhs.clone()),
                                field: fname.clone(),
                            },
                            rhs: arg_expr.clone(),
                        };
                        env.assume_pred(&eq_pred);
                    }
                }
                ctx.struct_vars.insert(lhs, sname);
                continue;
            }

            // 3. POD struct field updater: `struct.set %s.<field>, <val>`
            if let Some(sset_rest) = rhs.strip_prefix("struct.set ") {
                let parts = split_top_level_commas(sset_rest)?;
                if parts.len() != 2 {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.set expects `<var>.<field>, <val>` in `{line}`"),
                    ));
                }
                let Some((svar_raw, field_raw)) = parts[0].split_once('.') else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.set target `{}` missing `.field`", parts[0]),
                    ));
                };
                let svar = validate_var_ident(svar_raw)?;
                let field_name = validate_type_ident(field_raw, "POD field")?;
                let new_val = operand_to_canon_expr(&parts[1])?;
                let Some(sname) = ctx.struct_vars.get(&svar).cloned() else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!("struct.set receiver `{svar}` is not a verified POD struct"),
                    ));
                };
                let canon_struct = ctx.table.resolve_struct_canonical(&sname)?;
                let Some(fty) = canon_struct.field_type(&field_name) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("POD struct `{sname}` has no field `{field_name}`"),
                    ));
                };
                let field_goal = instantiate_canon_pred(fty.canon_pred(), &new_val);
                if env.entails(&field_goal) != EntailmentVerdict::Proven {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!(
                            "forged POD update `{svar}.{field_name}`: value `{}` fails refinement `{}`",
                            format_canon_expr(&new_val),
                            format_canon_pred(&field_goal)
                        ),
                    ));
                }
                ctx.site_obligations.push(make_vc_obligation(
                    RefinementObligationOrigin::PodUpdaterFieldCheck,
                    format!("{lhs}.{field_name}"),
                    field_goal,
                )?);
                let mut updated_fields = BTreeMap::new();
                for (fn_i, _) in canon_struct.fields() {
                    if fn_i == &field_name {
                        updated_fields.insert(fn_i.clone(), new_val.clone());
                    } else {
                        updated_fields.insert(
                            fn_i.clone(),
                            CanonRefineExpr::FieldRef {
                                base: CanonFieldBase::Var(svar.clone()),
                                field: fn_i.clone(),
                            },
                        );
                    }
                }
                for inv in canon_struct.canon_invariants() {
                    let inv_goal = instantiate_struct_inv_with_fields(inv, &updated_fields);
                    if env.entails(&inv_goal) != EntailmentVerdict::Proven {
                        return Err(VcGenRefineError::new(
                            E_REFINE_INVARIANT_FORGERY,
                            format!(
                                "POD update `{svar}.{field_name}` violates struct `@inv`: `{}`",
                                format_canon_pred(&inv_goal)
                            ),
                        ));
                    }
                    ctx.site_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::PodUpdaterStructInvCheck,
                        format!("{lhs}@{sname}"),
                        inv_goal,
                    )?);
                }
                // Bind verified fields onto `lhs`.
                for (fn_i, ft_i) in canon_struct.fields() {
                    let fkey = format!("{lhs}.{fn_i}");
                    env.bind_prim(&fkey, ft_i.base_prim());
                    let fp = instantiate_canon_pred(
                        ft_i.canon_pred(),
                        &CanonRefineExpr::FieldRef {
                            base: CanonFieldBase::Var(lhs.clone()),
                            field: fn_i.clone(),
                        },
                    );
                    env.assume_pred(&fp);
                    if let Some(expr_i) = updated_fields.get(fn_i) {
                        env.assume_pred(&CanonRefinePred::Cmp {
                            op: CanonCmpOp::Eq,
                            lhs: CanonRefineExpr::FieldRef {
                                base: CanonFieldBase::Var(lhs.clone()),
                                field: fn_i.clone(),
                            },
                            rhs: expr_i.clone(),
                        });
                    }
                }
                ctx.struct_vars.insert(lhs, sname);
                continue;
            }

            // 4. POD struct field read: `struct.get %s.<field>`
            if let Some(sget_rest) = rhs.strip_prefix("struct.get ") {
                let Some((svar_raw, field_raw)) = sget_rest.trim().split_once('.') else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("struct.get `{sget_rest}` missing `.field`"),
                    ));
                };
                let svar = validate_var_ident(svar_raw)?;
                let field_name = validate_type_ident(field_raw, "POD field")?;
                let Some(sname) = ctx.struct_vars.get(&svar) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!("struct.get receiver `{svar}` is not a verified POD struct"),
                    ));
                };
                let canon_struct = ctx.table.resolve_struct_canonical(sname)?;
                let Some(fty) = canon_struct.field_type(&field_name) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_PARSE,
                        format!("POD struct `{sname}` has no field `{field_name}`"),
                    ));
                };
                env.bind_prim(&lhs, fty.base_prim());
                let fp = instantiate_canon_pred(fty.canon_pred(), &CanonRefineExpr::Var(lhs.clone()));
                env.assume_pred(&fp);
                env.assume_pred(&CanonRefinePred::Cmp {
                    op: CanonCmpOp::Eq,
                    lhs: CanonRefineExpr::Var(lhs.clone()),
                    rhs: CanonRefineExpr::FieldRef {
                        base: CanonFieldBase::Var(svar),
                        field: field_name,
                    },
                });
                continue;
            }

            // 5. Callee invocation: `call_sw <callee>(<args...>)`
            if let Some(call_rest) = rhs.strip_prefix("call_sw ") {
                let open = call_rest.find('(').ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("call_sw missing `(` in `{line}`"))
                })?;
                let close = call_rest.rfind(')').ok_or_else(|| {
                    VcGenRefineError::new(E_REFINE_PARSE, format!("call_sw missing `)` in `{line}`"))
                })?;
                let callee_name = validate_type_ident(&call_rest[..open], "callee")?;
                let Some(callee_sig) = ctx.callees.get(&callee_name) else {
                    return Err(VcGenRefineError::new(
                        E_REFINE_UNKNOWN_ALIAS,
                        format!("unknown `call_sw` callee `{callee_name}`"),
                    ));
                };
                let args_raw = call_rest[open + 1..close].trim();
                let args = if args_raw.is_empty() {
                    Vec::new()
                } else {
                    split_top_level_commas(args_raw)?
                };
                if args.len() != callee_sig.param_types.len() {
                    return Err(VcGenRefineError::new(
                        E_REFINE_INVARIANT_FORGERY,
                        format!(
                            "call_sw `{callee_name}` arity mismatch: got {}, expected {}",
                            args.len(),
                            callee_sig.param_types.len()
                        ),
                    ));
                }
                for (idx, (arg_raw, expected_ty)) in
                    args.iter().zip(callee_sig.param_types.iter()).enumerate()
                {
                    match expected_ty {
                        ResolvedParamType::Scalar(target_ty) => {
                            let arg_expr = operand_to_canon_expr(arg_raw)?;
                            let goal = instantiate_canon_pred(target_ty.canon_pred(), &arg_expr);
                            if env.entails(&goal) != EntailmentVerdict::Proven {
                                return Err(VcGenRefineError::new(
                                    E_REFINE_INVARIANT_FORGERY,
                                    format!(
                                        "call_sw `{callee_name}` arg #{idx} (`{arg_raw}`) fails refinement `{}`",
                                        format_canon_pred(&goal)
                                    ),
                                ));
                            }
                            ctx.site_obligations.push(make_vc_obligation(
                                RefinementObligationOrigin::CallSiteArgCheck,
                                format!("{callee_name}.arg{idx}"),
                                goal,
                            )?);
                        }
                        ResolvedParamType::PodStruct(expected_struct) => {
                            let arg_var = arg_raw.trim();
                            let Some(got_sname) = ctx.struct_vars.get(arg_var) else {
                                return Err(VcGenRefineError::new(
                                    E_REFINE_INVARIANT_FORGERY,
                                    format!(
                                        "call_sw `{callee_name}` arg #{idx} (`{arg_var}`) is not a verified POD struct `{}`",
                                        expected_struct.name()
                                    ),
                                ));
                            };
                            if got_sname != expected_struct.name() {
                                return Err(VcGenRefineError::new(
                                    E_REFINE_INVARIANT_FORGERY,
                                    format!(
                                        "call_sw `{callee_name}` arg #{idx} struct mismatch: got `{got_sname}`, expected `{}`",
                                        expected_struct.name()
                                    ),
                                ));
                            }
                        }
                    }
                }
                // Assume callee's refined return postcondition onto `lhs`.
                match &callee_sig.return_type {
                    ResolvedParamType::Scalar(ret_ty) => {
                        env.bind_prim(&lhs, ret_ty.base_prim());
                        let ret_pred = instantiate_canon_pred(
                            ret_ty.canon_pred(),
                            &CanonRefineExpr::Var(lhs.clone()),
                        );
                        env.assume_pred(&ret_pred);
                    }
                    ResolvedParamType::PodStruct(ret_struct) => {
                        for (fn_i, ft_i) in ret_struct.fields() {
                            let fkey = format!("{lhs}.{fn_i}");
                            env.bind_prim(&fkey, ft_i.base_prim());
                            let fp = instantiate_canon_pred(
                                ft_i.canon_pred(),
                                &CanonRefineExpr::FieldRef {
                                    base: CanonFieldBase::Var(lhs.clone()),
                                    field: fn_i.clone(),
                                },
                            );
                            env.assume_pred(&fp);
                        }
                        ctx.struct_vars.insert(lhs, ret_struct.name().to_string());
                    }
                }
                continue;
            }

            // 6. Simple scalar ops (`band`, `add`, `sub`, `shr`, or copy):
            if let Some((op_name, ops_rest)) = rhs.split_once(' ') {
                let op_opt = match op_name {
                    "add" => Some(RefineArithOp::Add),
                    "sub" => Some(RefineArithOp::Sub),
                    "mul" => Some(RefineArithOp::Mul),
                    "band" => Some(RefineArithOp::Band),
                    "shr" => Some(RefineArithOp::Shr),
                    _ => None,
                };
                if let Some(op) = op_opt {
                    let ops = split_top_level_commas(ops_rest)?;
                    if ops.len() == 2 {
                        let ea = operand_to_canon_expr(&ops[0])?;
                        let eb = operand_to_canon_expr(&ops[1])?;
                        let expr = CanonRefineExpr::BinOp {
                            op,
                            lhs: Box::new(ea),
                            rhs: Box::new(eb),
                        };
                        let mut fact = ScalarFact::from_prim(RefinePrimType::U64);
                        if let Some((lo, hi)) = env.eval_interval(&expr) {
                            // Defense-in-depth: never narrow a `u64` result outside `[0, u64::MAX]`.
                            if lo >= 0 && hi <= i128::from(u64::MAX) && lo <= hi {
                                fact.lo = lo;
                                fact.hi = hi;
                            }
                        }
                        if op == RefineArithOp::Band {
                            if let CanonRefineExpr::Imm(mask) =
                                match &expr {
                                    CanonRefineExpr::BinOp { op: _, lhs: _, rhs } => rhs.as_ref(),
                                    _ => &expr,
                                }
                            {
                                fact.must_be_zero |= !*mask;
                            }
                        }
                        env.facts.insert(lhs, fact);
                        continue;
                    }
                }
            }

            // Copy from another variable or immediate.
            let rhs_expr = operand_to_canon_expr(rhs)?;
            env.bind_prim(&lhs, RefinePrimType::U64);
            env.assume_pred(&CanonRefinePred::Cmp {
                op: CanonCmpOp::Eq,
                lhs: CanonRefineExpr::Var(lhs),
                rhs: rhs_expr,
            });
            continue;
        }

        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("unsupported statement `{line}` in refined NSSA body"),
        ));
    }
    Ok(BranchExit::MayFallthrough)
}

/// Parse a `.nssa` module carrying `@type` refinement aliases, `@struct` POD field invariants,
/// and refined function definitions; desugar all refinements on the consumer side into
/// `@pre`/`@post` VC obligations and canonical Layer-1/2 `spec_id`/`contract_id`; and verify
/// all `call_sw`, POD constructor/updater, and `ret` boundaries fail-closed against
/// [`E_REFINE_INVARIANT_FORGERY`].
pub fn desugar_and_check_refinement_module(
    source: &str,
) -> Result<Vec<DesugaredRefinementSpec>, VcGenRefineError> {
    let mut table = ModuleTypeTable {
        aliases: BTreeMap::new(),
        structs: BTreeMap::new(),
    };
    let mut parsed_fns: Vec<ParsedFnDecl> = Vec::new();
    let lines: Vec<&str> = source.lines().collect();
    let mut idx = 0usize;
    let mut pending_pres: Vec<RefinePred> = Vec::new();
    let mut pending_posts: Vec<RefinePred> = Vec::new();

    while idx < lines.len() {
        let raw = lines[idx];
        idx = idx.saturating_add(1);
        let no_comment = match raw.split_once("//") {
            Some((before, _)) => before,
            None => raw,
        };
        let line = no_comment.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with("@type ") {
            let decl = parse_type_alias_decl(line)?;
            if table.aliases.len() >= MAX_REFINE_ALIASES {
                return Err(VcGenRefineError::new(
                    E_REFINE_CAPACITY_EXCEEDED,
                    "too many `@type` declarations",
                ));
            }
            if table.aliases.contains_key(&decl.name) || table.structs.contains_key(&decl.name) {
                return Err(VcGenRefineError::new(
                    E_REFINE_DUPLICATE_DECL,
                    format!("duplicate declaration `{}`", decl.name),
                ));
            }
            table.aliases.insert(decl.name.clone(), decl);
            continue;
        }
        if let Some(struct_rest) = line
            .strip_prefix("@struct ")
            .or_else(|| line.strip_prefix("struct "))
            .or_else(|| line.strip_prefix("@pod "))
        {
            let Some(open_brace) = struct_rest.find('{') else {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!("POD struct header `{line}` missing `{{`"),
                ));
            };
            let struct_name = validate_type_ident(struct_rest[..open_brace].trim(), "POD struct")?;
            let mut body_items: Vec<String> = Vec::new();
            let after_open = struct_rest[open_brace + 1..].trim();
            let mut closed = false;
            if let Some(before_close) = after_open.strip_suffix('}') {
                for item in split_top_level_commas(before_close.trim())? {
                    body_items.push(item);
                }
                closed = true;
            } else {
                if !after_open.is_empty() {
                    body_items.push(after_open.to_string());
                }
                while idx < lines.len() {
                    let sraw = lines[idx];
                    idx = idx.saturating_add(1);
                    let snc = match sraw.split_once("//") {
                        Some((b, _)) => b,
                        None => sraw,
                    };
                    let sl = snc.trim();
                    if sl.is_empty() {
                        continue;
                    }
                    if sl == "}" {
                        closed = true;
                        break;
                    }
                    if let Some(bc) = sl.strip_suffix('}') {
                        if !bc.trim().is_empty() {
                            body_items.push(bc.trim().to_string());
                        }
                        closed = true;
                        break;
                    }
                    body_items.push(sl.to_string());
                }
            }
            if !closed {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!("unclosed POD struct `{struct_name}`"),
                ));
            }
            let mut fields = Vec::new();
            let mut seen_fields = BTreeSet::new();
            let mut invariants = Vec::new();
            for item_raw in body_items {
                let item = item_raw.trim().trim_end_matches(',').trim_end_matches(';').trim();
                if item.is_empty() {
                    continue;
                }
                if let Some(inv_s) = item
                    .strip_prefix("@inv ")
                    .or_else(|| item.strip_prefix("where "))
                {
                    invariants.push(parse_refine_pred(inv_s.trim())?);
                } else {
                    if fields.len() >= MAX_REFINE_STRUCT_FIELDS {
                        return Err(VcGenRefineError::new(
                            E_REFINE_CAPACITY_EXCEEDED,
                            format!("POD struct `{struct_name}` exceeds field cap"),
                        ));
                    }
                    let Some((fn_raw, ft_raw)) = item.split_once(':') else {
                        return Err(VcGenRefineError::new(
                            E_REFINE_PARSE,
                            format!("POD struct `{struct_name}` field `{item}` missing `:`"),
                        ));
                    };
                    let fname = validate_type_ident(fn_raw, "POD field")?;
                    if !seen_fields.insert(fname.clone()) {
                        return Err(VcGenRefineError::new(
                            E_REFINE_DUPLICATE_DECL,
                            format!("duplicate field `{fname}` in `{struct_name}`"),
                        ));
                    }
                    fields.push(PodFieldDecl {
                        name: fname,
                        ty: parse_refined_type_ref(ft_raw)?,
                    });
                }
            }
            if table.structs.len() >= MAX_REFINE_STRUCTS {
                return Err(VcGenRefineError::new(
                    E_REFINE_CAPACITY_EXCEEDED,
                    "too many `@struct` declarations",
                ));
            }
            if table.structs.contains_key(&struct_name) || table.aliases.contains_key(&struct_name) {
                return Err(VcGenRefineError::new(
                    E_REFINE_DUPLICATE_DECL,
                    format!("duplicate declaration `{struct_name}`"),
                ));
            }
            table.structs.insert(
                struct_name.clone(),
                PodStructDecl {
                    name: struct_name,
                    fields,
                    invariants,
                },
            );
            continue;
        }
        if let Some(pre_s) = line.strip_prefix("@pre ") {
            pending_pres.push(parse_refine_pred(pre_s.trim())?);
            continue;
        }
        if let Some(post_s) = line.strip_prefix("@post ") {
            pending_posts.push(parse_refine_pred(post_s.trim())?);
            continue;
        }
        if line.starts_with("fn ") {
            let (name, params, return_type) = parse_fn_header(line)?;
            let mut body_lines = Vec::new();
            let mut depth = 1usize;
            let mut closed = false;
            while idx < lines.len() {
                let braw = lines[idx];
                idx = idx.saturating_add(1);
                let bnc = match braw.split_once("//") {
                    Some((b, _)) => b,
                    None => braw,
                };
                let bl = bnc.trim();
                if bl.is_empty() {
                    continue;
                }
                // Handle `} else {` cleanly by splitting into `}` and `else {`.
                if bl == "} else {" {
                    body_lines.push("}".to_string());
                    body_lines.push("else {".to_string());
                    continue;
                }
                for ch in bl.chars() {
                    if ch == '{' {
                        depth = depth.saturating_add(1);
                    } else if ch == '}' {
                        depth = depth.saturating_sub(1);
                    }
                }
                body_lines.push(bl.to_string());
                if depth == 0 {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(VcGenRefineError::new(
                    E_REFINE_PARSE,
                    format!("unclosed function `{name}`"),
                ));
            }
            parsed_fns.push(ParsedFnDecl {
                name,
                params,
                return_type,
                explicit_pres: core::mem::take(&mut pending_pres),
                explicit_posts: core::mem::take(&mut pending_posts),
                body_lines,
            });
            continue;
        }
        return Err(VcGenRefineError::new(
            E_REFINE_PARSE,
            format!("unexpected top-level line `{line}` in refined NSSA module"),
        ));
    }

    // Fail-closed acyclicity check before resolving any function signature.
    table.validate_acyclic()?;

    // Pass 1: Resolve all function signatures so forward/ordered `call_sw` checks have full types.
    let mut callee_sigs: BTreeMap<String, FunctionSignatureSummary> = BTreeMap::new();
    let mut resolved_fns: Vec<(ParsedFnDecl, Vec<ResolvedParamType>, ResolvedParamType)> =
        Vec::with_capacity(parsed_fns.len());
    for fdecl in parsed_fns {
        let mut outer_vars = BTreeSet::new();
        let mut ptypes = Vec::with_capacity(fdecl.params.len());
        for (pname, pty) in &fdecl.params {
            let rty = table.resolve_param_type(pty, Some(pname.as_str()), &outer_vars)?;
            ptypes.push(rty);
            outer_vars.insert(pname.clone());
            if let Some(st) = pname.strip_prefix('%') {
                outer_vars.insert(st.to_string());
            }
        }
        let rret = table.resolve_param_type(&fdecl.return_type, Some("result"), &outer_vars)?;
        if callee_sigs
            .insert(
                fdecl.name.clone(),
                FunctionSignatureSummary {
                    param_types: ptypes.clone(),
                    return_type: rret.clone(),
                },
            )
            .is_some()
        {
            return Err(VcGenRefineError::new(
                E_REFINE_DUPLICATE_DECL,
                format!("duplicate function `{}`", fdecl.name),
            ));
        }
        resolved_fns.push((fdecl, ptypes, rret));
    }

    // Pass 2: Consumer-owned desugaring + fail-closed body forgery verification.
    let mut specs = Vec::with_capacity(resolved_fns.len());
    for (fdecl, ptypes, rret) in resolved_fns {
        let mut pre_obligations: Vec<DesugaredRefinementVc> = Vec::new();
        let mut post_obligations: Vec<DesugaredRefinementVc> = Vec::new();
        let mut site_obligations: Vec<DesugaredRefinementVc> = Vec::new();
        let mut env = AbstractFactEnv::new();
        let mut struct_vars: BTreeMap<String, String> = BTreeMap::new();
        let mut reserved_names = BTreeSet::new();
        let mut param_names = Vec::with_capacity(fdecl.params.len());

        // Desugar parameter refinements and POD field invariants into `@pre` obligations.
        for ((pname, _), pty) in fdecl.params.iter().zip(ptypes.iter()) {
            param_names.push(pname.clone());
            reserved_names.insert(pname.clone());
            match pty {
                ResolvedParamType::Scalar(ct) => {
                    env.bind_prim(pname, ct.base_prim());
                    let inst = instantiate_canon_pred(
                        ct.canon_pred(),
                        &CanonRefineExpr::Var(pname.clone()),
                    );
                    env.assume_pred(&inst);
                    if inst != CanonRefinePred::BoolLit(true) {
                        pre_obligations.push(make_vc_obligation(
                            RefinementObligationOrigin::ParamRefinementPre,
                            pname.clone(),
                            inst,
                        )?);
                    }
                }
                ResolvedParamType::PodStruct(ps) => {
                    struct_vars.insert(pname.clone(), ps.name().to_string());
                    let mut field_map = BTreeMap::new();
                    for (fname, fty) in ps.fields() {
                        let fkey = format!("{pname}.{fname}");
                        env.bind_prim(&fkey, fty.base_prim());
                        let fexpr = CanonRefineExpr::FieldRef {
                            base: CanonFieldBase::Var(pname.clone()),
                            field: fname.clone(),
                        };
                        field_map.insert(fname.clone(), fexpr.clone());
                        let inst = instantiate_canon_pred(fty.canon_pred(), &fexpr);
                        env.assume_pred(&inst);
                        if inst != CanonRefinePred::BoolLit(true) {
                            pre_obligations.push(make_vc_obligation(
                                RefinementObligationOrigin::ParamPodFieldPre,
                                fkey,
                                inst,
                            )?);
                        }
                    }
                    for inv in ps.canon_invariants() {
                        let inst = instantiate_struct_inv_with_fields(inv, &field_map);
                        env.assume_pred(&inst);
                        pre_obligations.push(make_vc_obligation(
                            RefinementObligationOrigin::ParamPodStructInvPre,
                            format!("{pname}@{}", ps.name()),
                            inst,
                        )?);
                    }
                }
            }
        }

        // Normalize and assume explicit `@pre` clauses.
        let mut allowed_vars = reserved_names.clone();
        for (p, _) in &fdecl.params {
            if let Some(st) = p.strip_prefix('%') {
                allowed_vars.insert(st.to_string());
            }
        }
        let empty_primary = BTreeSet::new();
        for raw_pre in &fdecl.explicit_pres {
            let cp = normalize_pred(raw_pre, &empty_primary, &allowed_vars, 0)?;
            env.assume_pred(&cp);
            pre_obligations.push(make_vc_obligation(
                RefinementObligationOrigin::ExplicitPre,
                fdecl.name.clone(),
                cp,
            )?);
        }

        // Desugar return refinement / POD field invariants into `@post` obligations.
        match &rret {
            ResolvedParamType::Scalar(ct) => {
                let inst = instantiate_canon_pred(
                    ct.canon_pred(),
                    &CanonRefineExpr::Var("result".to_string()),
                );
                if inst != CanonRefinePred::BoolLit(true) {
                    post_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::ReturnRefinementPost,
                        "result",
                        inst,
                    )?);
                }
            }
            ResolvedParamType::PodStruct(ps) => {
                let mut field_map = BTreeMap::new();
                for (fname, fty) in ps.fields() {
                    let fexpr = CanonRefineExpr::FieldRef {
                        base: CanonFieldBase::Var("result".to_string()),
                        field: fname.clone(),
                    };
                    field_map.insert(fname.clone(), fexpr.clone());
                    let inst = instantiate_canon_pred(fty.canon_pred(), &fexpr);
                    if inst != CanonRefinePred::BoolLit(true) {
                        post_obligations.push(make_vc_obligation(
                            RefinementObligationOrigin::ReturnPodFieldPost,
                            format!("result.{fname}"),
                            inst,
                        )?);
                    }
                }
                for inv in ps.canon_invariants() {
                    let inst = instantiate_struct_inv_with_fields(inv, &field_map);
                    post_obligations.push(make_vc_obligation(
                        RefinementObligationOrigin::ReturnPodStructInvPost,
                        format!("result@{}", ps.name()),
                        inst,
                    )?);
                }
            }
        }
        let mut post_allowed = allowed_vars.clone();
        post_allowed.insert("result".to_string());
        post_allowed.insert("ret".to_string());
        for raw_post in &fdecl.explicit_posts {
            let cp = normalize_pred(raw_post, &empty_primary, &post_allowed, 0)?;
            post_obligations.push(make_vc_obligation(
                RefinementObligationOrigin::ExplicitPost,
                fdecl.name.clone(),
                cp,
            )?);
        }

        // Verify body fail-closed against forgery at every call_sw, struct.new, struct.set, and ret.
        let mut fresh_gen = FreshBinderGen::new(reserved_names);
        let mut ctx = BodyCheckContext {
            fn_name: &fdecl.name,
            return_type: &rret,
            table: &table,
            callees: &callee_sigs,
            struct_vars,
            site_obligations: &mut site_obligations,
            fresh_gen: &mut fresh_gen,
        };
        let mut pos = 0usize;
        let _exit = check_body_block(&fdecl.body_lines, &mut pos, &mut env, &mut ctx, 0)?;

        // Build zero-overhead executable `.nssa` lines (all refinement annotations erased).
        let erased_params: Vec<String> = fdecl
            .params
            .iter()
            .zip(ptypes.iter())
            .map(|((pn, _), pt)| match pt {
                ResolvedParamType::Scalar(ct) => format!("{pn}: {}", ct.base_prim().as_str()),
                ResolvedParamType::PodStruct(ps) => format!("{pn}: {}", ps.name()),
            })
            .collect();
        let erased_ret = match &rret {
            ResolvedParamType::Scalar(ct) => ct.base_prim().as_str().to_string(),
            ResolvedParamType::PodStruct(ps) => ps.name().to_string(),
        };
        let mut executable_nssa_lines = Vec::with_capacity(fdecl.body_lines.len().saturating_add(1));
        executable_nssa_lines.push(format!(
            "fn {}({}) -> {erased_ret} {{",
            fdecl.name,
            erased_params.join(", ")
        ));
        executable_nssa_lines.extend(fdecl.body_lines.iter().cloned());

        // Compute Layer 1 `spec_id` and Layer 2 `contract_id` strictly from canonical digests
        // (zero alias-name or conjunct-order dependency -> preserves text_early_cutoff!).
        let mut spec_payload = Vec::new();
        encode_u32_le(fdecl.name.len(), "fn_name", &mut spec_payload)?;
        spec_payload.extend_from_slice(fdecl.name.as_bytes());
        encode_u32_le(pre_obligations.len(), "pre_obs", &mut spec_payload)?;
        for ob in &pre_obligations {
            spec_payload.extend_from_slice(&ob.digest_blake3());
        }
        encode_u32_le(post_obligations.len(), "post_obs", &mut spec_payload)?;
        for ob in &post_obligations {
            spec_payload.extend_from_slice(&ob.digest_blake3());
        }
        encode_u32_le(executable_nssa_lines.len(), "exec_lines", &mut spec_payload)?;
        for el in &executable_nssa_lines {
            encode_u32_le(el.len(), "exec_line", &mut spec_payload)?;
            spec_payload.extend_from_slice(el.as_bytes());
        }
        let spec_id =
            blake3_hash_domain_nul_payload(VCGEN_SPEC_ID_DOMAIN.as_bytes(), &spec_payload);

        let mut contract_payload = Vec::new();
        contract_payload.extend_from_slice(&spec_id);
        encode_u32_le(ptypes.len(), "contract_params", &mut contract_payload)?;
        for pt in &ptypes {
            contract_payload.extend_from_slice(pt.type_id().as_bytes());
        }
        contract_payload.extend_from_slice(rret.type_id().as_bytes());
        let contract_id =
            blake3_hash_domain_nul_payload(VCGEN_CONTRACT_ID_DOMAIN.as_bytes(), &contract_payload);

        specs.push(DesugaredRefinementSpec {
            fn_name: fdecl.name,
            param_names,
            param_types: ptypes,
            return_type: rret,
            desugared_pre_obligations: pre_obligations,
            desugared_post_obligations: post_obligations,
            checked_site_obligations: site_obligations,
            executable_nssa_lines,
            runtime_checks_injected: 0,
            spec_id,
            contract_id,
        });
    }

    Ok(specs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn port_and_tcp_port_desugar_to_bit_exact_refine_type_id_and_contract_id() {
        let mod_a = r#"
@type Port = u64 where 1 <= p && p <= 65535
fn echo_port(%port: Port) -> Port {
    ret %port
}
"#;
        let mod_b = r#"
@type TcpPort = u64 where x <= 65535 && x >= 1
fn echo_port(%port: TcpPort) -> TcpPort {
    ret %port
}
"#;
        let specs_a = desugar_and_check_refinement_module(mod_a).expect("desugar A");
        let specs_b = desugar_and_check_refinement_module(mod_b).expect("desugar B");
        assert_eq!(specs_a.len(), 1);
        assert_eq!(specs_b.len(), 1);

        assert_eq!(
            specs_a[0].param_types()[0].type_id(),
            specs_b[0].param_types()[0].type_id()
        );
        assert_eq!(
            specs_a[0].return_type().type_id(),
            specs_b[0].return_type().type_id()
        );
        assert_eq!(specs_a[0].spec_id(), specs_b[0].spec_id());
        assert_eq!(specs_a[0].contract_id(), specs_b[0].contract_id());
        assert_eq!(specs_a[0].runtime_checks_injected(), 0);

        // Cross-check bit-exact BLAKE3 domain hash via blake3_hash_nostd.
        let ResolvedParamType::Scalar(port_ct) = &specs_a[0].param_types()[0] else {
            panic!("expected scalar Port");
        };
        let mut raw_in = Vec::new();
        raw_in.extend_from_slice(REFINE_TYPE_ID_DOMAIN.as_bytes());
        raw_in.push(0u8);
        raw_in.extend_from_slice(port_ct.canon_bytes());
        let expected = noble_pcc_elf_core::text_early_cutoff::blake3_hash_nostd(&raw_in);
        assert_eq!(port_ct.refine_type_id().as_bytes(), &expected);
    }

    #[test]
    fn chained_alias_and_pod_struct_invariants_desugar_and_discharge() {
        let src = r#"
@type Port = u64 where 1 <= self && self <= 65535
@type PrivPort = Port where self <= 1023
@struct PacketHdr {
    src_port: Port,
    dst_port: PrivPort,
    payload_len: u64 where 1 <= self && self <= 1500,
    @inv self.src_port != self.dst_port
}
fn make_http_hdr() -> PacketHdr {
    %s = const.u64 8080
    %d = const.u64 80
    %l = const.u64 512
    %hdr = struct.new PacketHdr { src_port: %s, dst_port: %d, payload_len: %l }
    ret %hdr
}
fn update_dst(%hdr: PacketHdr) -> PacketHdr {
    %https = const.u64 443
    if %hdr.src_port != 443 {
        %hdr2 = struct.set %hdr.dst_port, %https
        ret %hdr2
    }
    ret %hdr
}
"#;
        let specs = desugar_and_check_refinement_module(src).expect("desugar POD module");
        assert_eq!(specs.len(), 2);
        assert_eq!(specs[0].fn_name(), "make_http_hdr");
        assert_eq!(specs[0].desugared_post_obligations().len(), 4);
        assert_eq!(specs[0].checked_site_obligations().len(), 4);
        assert_eq!(specs[0].runtime_checks_injected(), 0);
        assert_eq!(specs[1].fn_name(), "update_dst");
        assert_eq!(specs[1].desugared_pre_obligations().len(), 4);
    }

    #[test]
    fn rejects_alias_cycle_impure_pred_and_binder_capture_fail_closed() {
        let cyc = r#"
@type A = B where self >= 1
@type B = A where self <= 10
fn f(%x: A) -> u64 {
    ret %x
}
"#;
        let err_cyc = desugar_and_check_refinement_module(cyc).unwrap_err();
        assert_eq!(err_cyc.code, E_REFINE_ALIAS_CYCLE);

        let impure = r#"
@type Bad = u64 where mem.u64[self] == 0
fn f(%x: Bad) -> u64 {
    ret %x
}
"#;
        let err_impure = desugar_and_check_refinement_module(impure).unwrap_err();
        assert_eq!(err_impure.code, E_REFINE_UNSUPPORTED_PRED);

        let closure = r#"
@type Bad = u64 where |v| v > 0
fn f(%x: Bad) -> u64 {
    ret %x
}
"#;
        let err_closure = desugar_and_check_refinement_module(closure).unwrap_err();
        assert_eq!(err_closure.code, E_REFINE_UNSUPPORTED_PRED);

        let capture = r#"
@type Leaky = u64 where self <= outer_secret
fn f(%x: Leaky) -> u64 {
    ret %x
}
"#;
        let err_cap = desugar_and_check_refinement_module(capture).unwrap_err();
        assert_eq!(err_cap.code, E_REFINE_BINDER_CAPTURE);
    }

    #[test]
    fn rejects_raw_u64_and_out_of_range_forgery_into_priv_port_and_admits_validated_branch() {
        // Forgery 1: raw unvalidated u64 passed directly to PrivPort callee.
        let forged_raw = r#"
@type Port = u64 where 1 <= self && self <= 65535
@type PrivPort = Port where self <= 1023
fn bind_priv(%p: PrivPort) -> PrivPort {
    ret %p
}
fn caller_forged(%raw: u64) -> PrivPort {
    %r = call_sw bind_priv(%raw)
    ret %r
}
"#;
        let err_raw = desugar_and_check_refinement_module(forged_raw).unwrap_err();
        assert_eq!(err_raw.code, E_REFINE_INVARIANT_FORGERY);

        // Forgery 2: out-of-range constant 0 or 8080 passed to PrivPort callee.
        for bad_const in [0u64, 8080u64] {
            let forged_const = format!(
                r#"
@type Port = u64 where 1 <= self && self <= 65535
@type PrivPort = Port where self <= 1023
fn bind_priv(%p: PrivPort) -> PrivPort {{
    ret %p
}}
fn caller_bad() -> PrivPort {{
    %c = const.u64 {bad_const}
    %r = call_sw bind_priv(%c)
    ret %r
}}
"#
            );
            let err_c = desugar_and_check_refinement_module(&forged_const).unwrap_err();
            assert_eq!(err_c.code, E_REFINE_INVARIANT_FORGERY);
        }

        // Forgery 3: POD struct field forgery + cross-field `@inv` forgery.
        let forged_pod = r#"
@type Port = u64 where 1 <= self && self <= 65535
@type PrivPort = Port where self <= 1023
@struct PacketHdr {
    src_port: Port,
    dst_port: PrivPort,
    @inv self.src_port != self.dst_port
}
fn bad_hdr() -> PacketHdr {
    %p = const.u64 80
    %hdr = struct.new PacketHdr { src_port: %p, dst_port: %p }
    ret %hdr
}
"#;
        let err_pod = desugar_and_check_refinement_module(forged_pod).unwrap_err();
        assert_eq!(err_pod.code, E_REFINE_INVARIANT_FORGERY);

        // Positive: validated branch (`if 1 <= %x && %x <= 1023`) discharges cleanly!
        let validated = r#"
@type Port = u64 where 1 <= self && self <= 65535
@type PrivPort = Port where self <= 1023
fn bind_priv(%p: PrivPort) -> PrivPort {
    ret %p
}
fn caller_validated(%x: u64) -> u64 {
    if 1 <= %x && %x <= 1023 {
        %r = call_sw bind_priv(%x)
        ret %r
    }
    %fallback = const.u64 0
    ret %fallback
}
fn caller_early_guard(%x: u64) -> u64 {
    if %x < 1 || %x > 1023 {
        %z = const.u64 0
        ret %z
    }
    %r = call_sw bind_priv(%x)
    ret %r
}
"#;
        let specs = desugar_and_check_refinement_module(validated).expect("validated branches");
        assert_eq!(specs.len(), 3);
        assert_eq!(specs[1].runtime_checks_injected(), 0);
        assert_eq!(specs[2].runtime_checks_injected(), 0);

        // Standalone raw coercion check rejects raw u64 -> PrivPort with E_REFINE_INVARIANT_FORGERY.
        let raw_u64 = CanonicalRefinedType::unrefined(RefinePrimType::U64).expect("raw u64");
        let priv_port = canonicalize_refinement_type(
            RefinePrimType::U64,
            "1 <= self && self <= 1023",
            None,
            &BTreeSet::new(),
        )
        .expect("priv_port");
        let coerce_err = verify_refined_value_coercion(&raw_u64, &priv_port).unwrap_err();
        assert_eq!(coerce_err.code, E_REFINE_INVARIANT_FORGERY);
    }

    #[test]
    fn subtyping_variance_accepts_contravariant_input_covariant_output_and_rejects_weakening() {
        let empty = BTreeSet::new();
        let port = canonicalize_refinement_type(
            RefinePrimType::U64,
            "1 <= p && p <= 65535",
            None,
            &empty,
        )
        .expect("Port");
        let tcp_port = canonicalize_refinement_type(
            RefinePrimType::U64,
            "x <= 65535 && x >= 1",
            None,
            &empty,
        )
        .expect("TcpPort");
        let priv_port = canonicalize_refinement_type(
            RefinePrimType::U64,
            "1 <= self && self <= 1023",
            None,
            &empty,
        )
        .expect("PrivPort");
        let http_ports = canonicalize_refinement_type(
            RefinePrimType::U64,
            "self == 80 || self == 443",
            None,
            &empty,
        )
        .expect("HttpPorts");
        let aligned_page = canonicalize_refinement_type(
            RefinePrimType::U64,
            "(self & 4095) == 0",
            None,
            &empty,
        )
        .expect("AlignedPage");
        let page_addr = canonicalize_refinement_type(
            RefinePrimType::U64,
            "self != 0 && (self & 4095) == 0",
            None,
            &empty,
        )
        .expect("PageAddr");

        // Subtyping edge sanity checks:
        assert_eq!(port.refine_type_id(), tcp_port.refine_type_id());
        assert!(check_refinement_subtype(&priv_port, &port).is_ok());
        assert!(check_refinement_subtype(&http_ports, &priv_port).is_ok());
        assert!(check_refinement_subtype(&page_addr, &aligned_page).is_ok());
        assert_eq!(
            check_refinement_subtype(&port, &priv_port).unwrap_err().code,
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION
        );
        assert_eq!(
            check_refinement_subtype(&aligned_page, &page_addr).unwrap_err().code,
            E_NSTO_SUBTYPE_VARIANCE_VIOLATION
        );

        // Positive upgrade: C(PrivPort) -> Port upgraded to C'(TcpPort) -> PrivPort
        // (contravariant wider input PrivPort <: TcpPort, covariant narrower output PrivPort <: Port,
        // tighter stack/insn bounds).
        let old_c = RefinementCalleeContract {
            param_types: vec![priv_port.clone()],
            return_type: port.clone(),
            max_stack_bytes: 256,
            max_insn_bound: 120,
        };
        let good_upgrade = RefinementCalleeContract {
            param_types: vec![tcp_port.clone()],
            return_type: priv_port.clone(),
            max_stack_bytes: 192,
            max_insn_bound: 96,
        };
        let cert = check_refinement_subtyping_variance(&old_c, &good_upgrade)
            .expect("contravariant-in / covariant-out upgrade must pass");
        assert_eq!(cert.input_edges().len(), 1);
        assert_eq!(cert.input_edges()[0].sub_type_id(), priv_port.refine_type_id());
        assert_eq!(cert.input_edges()[0].sup_type_id(), port.refine_type_id());
        assert_eq!(cert.output_edge().sub_type_id(), priv_port.refine_type_id());
        assert_eq!(cert.output_edge().sup_type_id(), port.refine_type_id());

        // Negative 1: narrowed input (Port -> PrivPort) violates contravariance.
        let base_wide_in = RefinementCalleeContract {
            param_types: vec![port.clone()],
            return_type: port.clone(),
            max_stack_bytes: 256,
            max_insn_bound: 120,
        };
        let bad_narrow_in = RefinementCalleeContract {
            param_types: vec![priv_port.clone()],
            return_type: port.clone(),
            max_stack_bytes: 256,
            max_insn_bound: 120,
        };
        let err_in = check_refinement_subtyping_variance(&base_wide_in, &bad_narrow_in).unwrap_err();
        assert_eq!(err_in.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

        // Negative 2: widened output (PrivPort -> Port) violates covariance.
        let base_narrow_out = RefinementCalleeContract {
            param_types: vec![priv_port.clone()],
            return_type: priv_port.clone(),
            max_stack_bytes: 256,
            max_insn_bound: 120,
        };
        let bad_wide_out = RefinementCalleeContract {
            param_types: vec![priv_port.clone()],
            return_type: port.clone(),
            max_stack_bytes: 256,
            max_insn_bound: 120,
        };
        let err_out =
            check_refinement_subtyping_variance(&base_narrow_out, &bad_wide_out).unwrap_err();
        assert_eq!(err_out.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

        // Negative 3: regressed stack budget fails closed.
        let bad_stack = RefinementCalleeContract {
            param_types: vec![tcp_port],
            return_type: priv_port,
            max_stack_bytes: 512,
            max_insn_bound: 96,
        };
        let err_stack = check_refinement_subtyping_variance(&old_c, &bad_stack).unwrap_err();
        assert_eq!(err_stack.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);
    }

    #[test]
    fn fresh_binder_gen_avoids_reserved_and_user_nref_collisions() {
        let mut gen = FreshBinderGen::new(BTreeSet::from([
            "p".to_string(),
            "__nref_0".to_string(),
            "__nref_1".to_string(),
        ]));
        assert_eq!(gen.fresh_binder(), "__nref_2");
        assert_eq!(gen.fresh_binder(), "__nref_3");
    }

    #[test]
    fn mod_2_64_wraparound_prevents_add_sub_mul_refinement_forgery() {
        // Negative exploit 1: `add %a, %b` where `%a >= 10, %b >= 10` can wrap mod 2^64 to 0
        // (e.g. a = 10, b = u64::MAX - 9 => a.wrapping_add(b) == 0).
        // Must NOT prove `%c != 0` or `%c >= 1`!
        let add_nonzero_exploit = r#"
@type Ge10 = u64 where self >= 10
@type NonZero = u64 where self != 0
fn forge_add_nonzero(%a: Ge10, %b: Ge10) -> NonZero {
    %c = add %a, %b
    ret %c
}
"#;
        let err_add_ne0 = desugar_and_check_refinement_module(add_nonzero_exploit).unwrap_err();
        assert_eq!(err_add_ne0.code, E_REFINE_INVARIANT_FORGERY);

        let add_ge1_exploit = r#"
@type Ge10 = u64 where self >= 10
@type Pos = u64 where self >= 1
fn forge_add_pos(%a: Ge10, %b: Ge10) -> Pos {
    %c = add %a, %b
    ret %c
}
"#;
        let err_add_ge1 = desugar_and_check_refinement_module(add_ge1_exploit).unwrap_err();
        assert_eq!(err_add_ge1.code, E_REFINE_INVARIANT_FORGERY);

        // Negative exploit 2: `sub %a, %b` where `%a <= 10`, `20 <= %b <= 30` underflows mod 2^64
        // (e.g. a = 10, b = 30 => a.wrapping_sub(b) == u64::MAX - 19 > 100).
        // Must NOT prove `%c <= 100`!
        let sub_underflow_exploit = r#"
@type Le10 = u64 where self <= 10
@type Range20To30 = u64 where self >= 20 && self <= 30
@type Le100 = u64 where self <= 100
fn forge_sub_le100(%a: Le10, %b: Range20To30) -> Le100 {
    %c = sub %a, %b
    ret %c
}
"#;
        let err_sub = desugar_and_check_refinement_module(sub_underflow_exploit).unwrap_err();
        assert_eq!(err_sub.code, E_REFINE_INVARIANT_FORGERY);

        // Negative exploit 3: `mul %a, %b` where `%a >= 2, %b >= 2` can wrap mod 2^64 to 0
        // (e.g. a = 1 << 32, b = 1 << 32 => a.wrapping_mul(b) == 0).
        let mul_overflow_exploit = r#"
@type Ge2 = u64 where self >= 2
@type NonZero = u64 where self != 0
fn forge_mul_nonzero(%a: Ge2, %b: Ge2) -> NonZero {
    %c = mul %a, %b
    ret %c
}
"#;
        let err_mul = desugar_and_check_refinement_module(mul_overflow_exploit).unwrap_err();
        assert_eq!(err_mul.code, E_REFINE_INVARIANT_FORGERY);

        // Positive control: bounded non-wrapping add/sub/mul STILL discharge cleanly!
        let safe_bounded = r#"
@type Small = u64 where self >= 10 && self <= 1000
@type Mid = u64 where self >= 20 && self <= 2000
@type Tiny = u64 where self >= 1 && self <= 5
@type SafeSub = u64 where self >= 5 && self <= 999
@type SafeMul = u64 where self >= 10 && self <= 5000
fn safe_arith(%a: Small, %b: Small, %t: Tiny) -> Mid {
    %sum = add %a, %b
    ret %sum
}
fn safe_sub(%a: Small, %t: Tiny) -> SafeSub {
    %diff = sub %a, %t
    ret %diff
}
fn safe_mul(%a: Small, %t: Tiny) -> SafeMul {
    %prod = mul %a, %t
    ret %prod
}
"#;
        let ok = desugar_and_check_refinement_module(safe_bounded)
            .expect("bounded non-wrapping u64 add/sub/mul must verify");
        assert_eq!(ok.len(), 3);
    }
}
