#![forbid(unsafe_code)]
//! First-order inline refinement types, `@type` refinement aliases, POD struct field
//! invariants, capture-avoiding alpha-renaming (`__nref_<k>`), cycle detection, and
//! canonical content-addressed `refine_type_id` hashing (`noble-ssa-ast`).
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO POSIX, ZERO `..`
//! struct wildcards, ZERO raw `bool` parameters on public APIs.
//!
//! All canonical digests delegate directly to the Verus-verified `#![no_std]` BLAKE3 core
//! (`noble_pcc_elf_core::blake3_core::blake3_hash_domain_nul_payload`).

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

use noble_ssa_ast::ast::{AstError, Blake3Hex};

/// Domain separator for content-addressed canonical refinement type digests:
/// `refine_type_id = BLAKE3("noble-refine-type/v1" || 0x00 || canon_bytes)`.
pub const REFINE_TYPE_ID_DOMAIN: &str = "noble-refine-type/v1";

/// Domain separator for canonical POD struct refinement digests.
pub const REFINE_STRUCT_ID_DOMAIN: &str = "noble-refine-struct/v1";

/// Domain separator for Layer-2 canonical contract identity folding `refine_type_id`s.
pub const REFINE_CONTRACT_ID_DOMAIN: &str = "noble-contract/v1";

/// Canonical wire format version byte for `refine_type_id` payloads.
pub const REFINE_CANON_FORMAT_VERSION: u8 = 1;

/// Machine-checkable error codes (fail-closed).
pub const E_REFINE_UNSUPPORTED_PRED: &str = "E_REFINE_UNSUPPORTED_PRED";
pub const E_REFINE_ALIAS_CYCLE: &str = "E_REFINE_ALIAS_CYCLE";
pub const E_REFINE_UNKNOWN_ALIAS: &str = "E_REFINE_UNKNOWN_ALIAS";
pub const E_REFINE_DUPLICATE_DECL: &str = "E_REFINE_DUPLICATE_DECL";
pub const E_REFINE_BINDER_CAPTURE: &str = "E_REFINE_BINDER_CAPTURE";
pub const E_REFINE_PARSE: &str = "E_REFINE_PARSE";
pub const E_REFINE_DEPTH_EXCEEDED: &str = "E_REFINE_DEPTH_EXCEEDED";
pub const E_REFINE_CAPACITY_EXCEEDED: &str = "E_REFINE_CAPACITY_EXCEEDED";

/// Deterministic bounded structural limits preventing recursion / allocation DoS.
pub const MAX_REFINE_PRED_DEPTH: usize = 32;
pub const MAX_REFINE_ALIASES: usize = 256;
pub const MAX_REFINE_STRUCTS: usize = 128;
pub const MAX_REFINE_STRUCT_FIELDS: usize = 64;
pub const MAX_REFINE_PARAMS: usize = 16;
pub const MAX_REFINE_CONJUNCTS: usize = 64;
pub const MAX_REFINE_ALIAS_CHAIN: usize = 32;
pub const MAX_REFINE_TOKENS: usize = 1024;
pub const MAX_REFINE_STRUCT_INVS: usize = 64;

/// Private-constructor 32-byte content-addressed refinement type digest (`refine_type_id`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RefineTypeId([u8; 32]);

impl RefineTypeId {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> Blake3Hex {
        Blake3Hex::from_digest_bytes(&self.0)
    }
}

impl fmt::Display for RefineTypeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.to_hex().as_str())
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

/// Strictly first-order pure arithmetic / bitwise binary operators.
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
        matches!(
            self,
            Self::Add | Self::Mul | Self::Band | Self::Bor | Self::Bxor
        )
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

/// Surface comparison operators parsed from `.nssa` refinement predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefineCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Canonical comparison operators — `Gt` and `Ge` are statically unrepresentable
/// because canonicalization always orients `a > b` to `b < a` and `a >= b` to `b <= a`.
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

/// Surface first-order scalar expression AST inside a refinement predicate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefineExpr {
    SelfBinder,
    DeBruijn(u32),
    Var(String),
    FieldRef {
        base: String,
        field: String,
    },
    Imm(u64),
    BinOp {
        op: RefineArithOp,
        lhs: Box<RefineExpr>,
        rhs: Box<RefineExpr>,
    },
    BitNot(Box<RefineExpr>),
}

/// Surface first-order boolean predicate AST inside a refinement type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefinePred {
    BoolLit(bool),
    Cmp {
        op: RefineCmpOp,
        lhs: RefineExpr,
        rhs: RefineExpr,
    },
    Not(Box<RefinePred>),
    And(Box<RefinePred>, Box<RefinePred>),
    Or(Box<RefinePred>, Box<RefinePred>),
}

/// Canonical field-projection base (alpha-normalized `#0` or outer parameter variable).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CanonFieldBase {
    DeBruijn(u32),
    Var(String),
}

/// Canonical first-order scalar expression AST (binders alpha-normalized to `#0`,
/// literals constant-folded, commutative ops ordered by canonical byte stream).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonRefineExpr {
    DeBruijn(u32),
    Imm(u64),
    Var(String),
    FieldRef {
        base: CanonFieldBase,
        field: String,
    },
    BinOp {
        op: RefineArithOp,
        lhs: Box<CanonRefineExpr>,
        rhs: Box<CanonRefineExpr>,
    },
    BitNot(Box<CanonRefineExpr>),
}

/// Canonical first-order predicate AST (`>`/`>=` eliminated via [`CanonCmpOp`],
/// `&&`/`||` flattened, deduplicated, and lexicographically sorted by canonical bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonRefinePred {
    BoolLit(bool),
    Cmp {
        op: CanonCmpOp,
        lhs: CanonRefineExpr,
        rhs: CanonRefineExpr,
    },
    Not(Box<CanonRefinePred>),
    And(Vec<CanonRefinePred>),
    Or(Vec<CanonRefinePred>),
}

/// Base type in a refinement declaration or inline refinement (`u64` or alias `Port`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefineBaseType {
    Prim(RefinePrimType),
    Alias(String),
}

/// Inline or aliased type reference appearing in parameters, returns, or POD struct fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinedTypeRef {
    pub base: RefineBaseType,
    pub inline_binder: Option<String>,
    pub inline_pred: Option<RefinePred>,
}

/// Parsed `@type <Alias> = <Prim|Alias> where <pred>` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAliasDecl {
    pub name: String,
    pub base: RefineBaseType,
    pub binder: Option<String>,
    pub pred: RefinePred,
}

/// Single field of a POD struct carrying a refined type or alias.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PodFieldDecl {
    pub name: String,
    pub ty: RefinedTypeRef,
}

/// Parsed `@struct <Name> { <field>: <RefinedType>, ..., @inv <pred> }` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PodStructDecl {
    pub name: String,
    pub fields: Vec<PodFieldDecl>,
    pub invariants: Vec<RefinePred>,
}

/// Parameter entry in a refined `.nssa` function signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinedParamDecl {
    pub name: String,
    pub ty: RefinedTypeRef,
}

/// Refined `.nssa` function signature (`fn name(p: T, ...) -> R {`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinedFnSignature {
    pub name: String,
    pub params: Vec<RefinedParamDecl>,
    pub return_type: RefinedTypeRef,
}

/// Canonicalized, cycle-free, alpha-normalized refinement type carrying its content-addressed
/// `refine_type_id` = `BLAKE3("noble-refine-type/v1" || 0x00 || canon_bytes)`.
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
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
    pub fn unrefined(base_prim: RefinePrimType) -> Result<Self, AstError> {
        let canon_pred = CanonRefinePred::BoolLit(true);
        let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &canon_pred)?;
        Ok(Self {
            base_prim,
            canon_pred,
            canon_bytes,
            refine_type_id,
        })
    }

    /// Validate a canonical [`CanonRefinePred`] directly in canonical normal form and
    /// construct a content-addressed [`CanonicalRefinedType`] without lossy surface
    /// round-tripping or depth amplification.
    pub(crate) fn from_validated_canon_pred(
        base_prim: RefinePrimType,
        canon_pred: CanonRefinePred,
    ) -> Result<Self, AstError> {
        validate_canon_pred(&canon_pred, 0)?;
        let (canon_bytes, refine_type_id) = compute_refine_type_id(base_prim, &canon_pred)?;
        Ok(Self {
            base_prim,
            canon_pred,
            canon_bytes,
            refine_type_id,
        })
    }
}

/// Canonicalized POD struct definition carrying per-field canonical types, normalized
/// cross-field invariants, and its content-addressed `struct_type_id`.
///
/// Structural equality compares `(fields, canon_invariants, struct_type_id)` and ignores
/// the nominal `name`, preserving alpha-invariance across struct renames.
#[derive(Clone, Debug, Eq)]
pub struct CanonicalPodStruct {
    name: String,
    fields: Vec<(String, CanonicalRefinedType)>,
    canon_invariants: Vec<CanonRefinePred>,
    struct_type_id: RefineTypeId,
}

impl PartialEq for CanonicalPodStruct {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            name: _,
            fields,
            canon_invariants,
            struct_type_id,
        } = self;
        fields == &other.fields
            && canon_invariants == &other.canon_invariants
            && struct_type_id == &other.struct_type_id
    }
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

/// Capture-avoiding fresh binder allocator emitting deterministic `__nref_<k>` identifiers
/// guaranteed disjoint from all names in `reserved`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FreshBinderGenerator {
    next_id: u64,
    reserved: BTreeSet<String>,
}

impl FreshBinderGenerator {
    pub fn new(reserved: BTreeSet<String>) -> Self {
        Self {
            next_id: 0,
            reserved,
        }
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

    pub fn is_reserved(&self, name: &str) -> bool {
        self.reserved.contains(name)
    }
}

/// Closed policy enum for [`alpha_rename_pred_var`] controlling whether free-variable capture
/// triggers an error or allocates a capture-avoiding `__nref_<k>` binder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapturePolicy {
    RejectCapture,
    RenameWithFreshBinder,
}

/// Closed role enum distinguishing parameter/field binders from function return binders,
/// preventing silent variable capture between `result`/`ret` and outer parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderRole<'a> {
    /// Parameter or struct-field binding: binds ONLY `self` and the single explicit binder
    /// (never aliases `"result"` <-> `"ret"`).
    Param(Option<&'a str>),
    /// Function return binding: binds `self`, any inline brace binder, and `"result"`/`"ret"`
    /// only when they do not collide with `allowed_outer_vars`.
    Return(Option<&'a str>),
}

// ---------------------------------------------------------------------------
// Lexer & Strictly First-Order Whitelist Predicate Parser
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
        "fn" | "move"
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

fn tokenize_refine_pred_block_shared(i: &mut usize, bytes: &[u8]) {
    while *i < bytes.len() && is_ident_cont(bytes[*i]) {
        *i = (*i).saturating_add(1);
    }
}

fn tokenize_refine_pred(raw: &str) -> Result<Vec<Tok>, AstError> {
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    let mut toks = Vec::new();
    while i < bytes.len() {
        if toks.len() >= MAX_REFINE_TOKENS {
            return Err(AstError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!("refinement predicate exceeds token cap ({MAX_REFINE_TOKENS})"),
            ));
        }
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i = i.saturating_add(1);
            continue;
        }
        // Reject brackets, braces, semicolons, quotes, fat arrows (closures / memory indexing / blocks)
        if matches!(
            b,
            b'[' | b']' | b'{' | b'}' | b';' | b'"' | b'\'' | b'@' | b'$' | b'?' | b':'
        ) {
            return Err(AstError::new(
                E_REFINE_UNSUPPORTED_PRED,
                format!(
                    "forbidden non-first-order token `{}` in refinement predicate",
                    char::from(b)
                ),
            ));
        }
        // Two-character operators
        if i + 1 < bytes.len() {
            let pair = (b, bytes[i + 1]);
            match pair {
                (b'=', b'>') => {
                    return Err(AstError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        "closure / implication arrow `=>` is forbidden in first-order refinement predicates",
                    ));
                }
                (b'-', b'>') => {
                    return Err(AstError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        "function arrow `->` is forbidden in first-order refinement predicates",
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
        // Single-character operators
        match b {
            b'(' => {
                toks.push(Tok::LParen);
                i = i.saturating_add(1);
                continue;
            }
            b')' => {
                toks.push(Tok::RParen);
                i = i.saturating_add(1);
                continue;
            }
            b'.' => {
                toks.push(Tok::Dot);
                i = i.saturating_add(1);
                continue;
            }
            b'+' => {
                toks.push(Tok::Plus);
                i = i.saturating_add(1);
                continue;
            }
            b'-' => {
                toks.push(Tok::Minus);
                i = i.saturating_add(1);
                continue;
            }
            b'*' => {
                toks.push(Tok::Star);
                i = i.saturating_add(1);
                continue;
            }
            b'/' => {
                toks.push(Tok::Slash);
                i = i.saturating_add(1);
                continue;
            }
            b'&' => {
                toks.push(Tok::Amp);
                i = i.saturating_add(1);
                continue;
            }
            b'|' => {
                toks.push(Tok::Pipe);
                i = i.saturating_add(1);
                continue;
            }
            b'^' => {
                toks.push(Tok::Caret);
                i = i.saturating_add(1);
                continue;
            }
            b'~' => {
                toks.push(Tok::Tilde);
                i = i.saturating_add(1);
                continue;
            }
            b'<' => {
                toks.push(Tok::Lt);
                i = i.saturating_add(1);
                continue;
            }
            b'>' => {
                toks.push(Tok::Gt);
                i = i.saturating_add(1);
                continue;
            }
            b'!' => {
                toks.push(Tok::Bang);
                i = i.saturating_add(1);
                continue;
            }
            b'=' => {
                return Err(AstError::new(
                    E_REFINE_UNSUPPORTED_PRED,
                    "assignment `=` is forbidden inside first-order refinement predicates",
                ));
            }
            b'%' => {
                // `%ident` is an NSSA SSA variable; standalone `%` is remainder operator.
                if i + 1 < bytes.len() && is_ident_start(bytes[i + 1]) {
                    let start = i;
                    i = i.saturating_add(2);
                    tokenize_refine_pred_block_shared(&mut i, bytes);
                    let ident = &raw[start..i];
                    let bare = ident.strip_prefix('%').unwrap_or(ident);
                    if is_forbidden_pred_keyword(bare) {
                        return Err(AstError::new(
                            E_REFINE_UNSUPPORTED_PRED,
                            format!("forbidden identifier `{ident}` in refinement predicate"),
                        ));
                    }
                    toks.push(Tok::Ident(ident.to_string()));
                } else {
                    toks.push(Tok::Percent);
                    i = i.saturating_add(1);
                }
                continue;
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
                        return Err(AstError::new(
                            E_REFINE_PARSE,
                            "empty hexadecimal integer literal",
                        ));
                    }
                    let v = u64::from_str_radix(&clean, 16).map_err(|_| {
                        AstError::new(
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
                        AstError::new(
                            E_REFINE_PARSE,
                            format!("invalid integer literal `{}`", &raw[start..i]),
                        )
                    })?;
                    toks.push(Tok::Imm(v));
                }
                continue;
            }
            _ if is_ident_start(b) => {
                let start = i;
                i = i.saturating_add(1);
                tokenize_refine_pred_block_shared(&mut i, bytes);
                let ident = &raw[start..i];
                if ident == "true" {
                    toks.push(Tok::True);
                } else if ident == "false" {
                    toks.push(Tok::False);
                } else if is_forbidden_pred_keyword(ident) {
                    return Err(AstError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        format!(
                            "forbidden non-first-order keyword `{ident}` in refinement predicate"
                        ),
                    ));
                } else {
                    toks.push(Tok::Ident(ident.to_string()));
                }
                continue;
            }
            _ => {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    format!(
                        "unexpected character `{}` in refinement predicate",
                        char::from(b)
                    ),
                ));
            }
        }
    }
    if toks.is_empty() {
        return Err(AstError::new(E_REFINE_PARSE, "empty refinement predicate"));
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

    fn check_depth(depth: usize) -> Result<usize, AstError> {
        let next = depth.saturating_add(1);
        if next > MAX_REFINE_PRED_DEPTH {
            return Err(AstError::new(
                E_REFINE_DEPTH_EXCEEDED,
                format!("refinement predicate nesting exceeds cap ({MAX_REFINE_PRED_DEPTH})"),
            ));
        }
        Ok(next)
    }

    fn expect_expr(term: ParsedTerm, ctx: &str) -> Result<RefineExpr, AstError> {
        match term {
            ParsedTerm::Expr(e) => Ok(e),
            ParsedTerm::Pred(_) => Err(AstError::new(
                E_REFINE_PARSE,
                format!("expected scalar expression in {ctx}, found boolean predicate"),
            )),
        }
    }

    fn expect_pred(term: ParsedTerm, ctx: &str) -> Result<RefinePred, AstError> {
        match term {
            ParsedTerm::Pred(p) => Ok(p),
            ParsedTerm::Expr(_) => Err(AstError::new(
                E_REFINE_PARSE,
                format!("expected boolean predicate in {ctx}, found scalar expression"),
            )),
        }
    }

    fn parse_or(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
        let mut lhs = self.parse_and(depth)?;
        while matches!(self.peek(), Some(Tok::OrOr)) {
            self.bump();
            let lp = Self::expect_pred(lhs, "LHS of `||`")?;
            let rp = Self::expect_pred(self.parse_and(depth)?, "RHS of `||`")?;
            lhs = ParsedTerm::Pred(RefinePred::Or(Box::new(lp), Box::new(rp)));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
        let mut lhs = self.parse_cmp(depth)?;
        while matches!(self.peek(), Some(Tok::AndAnd)) {
            self.bump();
            let lp = Self::expect_pred(lhs, "LHS of `&&`")?;
            let rp = Self::expect_pred(self.parse_cmp(depth)?, "RHS of `&&`")?;
            lhs = ParsedTerm::Pred(RefinePred::And(Box::new(lp), Box::new(rp)));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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
            return Err(AstError::new(
                E_REFINE_PARSE,
                "chained comparisons without `&&` are forbidden (use explicit `&&`)",
            ));
        }
        Ok(ParsedTerm::Pred(RefinePred::Cmp {
            op: cmp_op,
            lhs: le,
            rhs: re,
        }))
    }

    fn parse_bor(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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

    fn parse_bxor(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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

    fn parse_band(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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

    fn parse_shift(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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

    fn parse_add(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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

    fn parse_mul(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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

    fn parse_unary(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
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
            Some(Tok::Pipe | Tok::OrOr) => Err(AstError::new(
                E_REFINE_UNSUPPORTED_PRED,
                "closure syntax `|...|` is forbidden in first-order refinement predicates",
            )),
            Some(Tok::Star) => Err(AstError::new(
                E_REFINE_UNSUPPORTED_PRED,
                "pointer dereference `*` is forbidden in first-order refinement predicates",
            )),
            Some(Tok::Amp) => Err(AstError::new(
                E_REFINE_UNSUPPORTED_PRED,
                "address-of `&` is forbidden in first-order refinement predicates",
            )),
            _ => self.parse_primary(depth),
        }
    }

    fn parse_primary(&mut self, depth: usize) -> Result<ParsedTerm, AstError> {
        match self.bump() {
            Some(Tok::True) => Ok(ParsedTerm::Pred(RefinePred::BoolLit(true))),
            Some(Tok::False) => Ok(ParsedTerm::Pred(RefinePred::BoolLit(false))),
            Some(Tok::Imm(v)) => Ok(ParsedTerm::Expr(RefineExpr::Imm(v))),
            Some(Tok::Ident(ident)) => {
                // Reject function calls `foo(...)` fail-closed.
                if matches!(self.peek(), Some(Tok::LParen)) {
                    return Err(AstError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        format!("function call `{ident}(...)` is forbidden in first-order refinement predicates"),
                    ));
                }
                if matches!(self.peek(), Some(Tok::Dot)) {
                    self.bump();
                    let Some(Tok::Ident(field)) = self.bump() else {
                        return Err(AstError::new(
                            E_REFINE_PARSE,
                            format!("expected POD field identifier after `{ident}.`"),
                        ));
                    };
                    if matches!(self.peek(), Some(Tok::LParen)) {
                        return Err(AstError::new(
                            E_REFINE_UNSUPPORTED_PRED,
                            format!("method call `{ident}.{field}(...)` is forbidden in first-order refinement predicates"),
                        ));
                    }
                    if matches!(self.peek(), Some(Tok::Dot)) {
                        return Err(AstError::new(
                            E_REFINE_UNSUPPORTED_PRED,
                            format!("nested path `{ident}.{field}.*` is forbidden in flat POD predicates"),
                        ));
                    }
                    Ok(ParsedTerm::Expr(RefineExpr::FieldRef {
                        base: ident,
                        field,
                    }))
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
                    _ => Err(AstError::new(
                        E_REFINE_PARSE,
                        "unclosed `(` in refinement predicate",
                    )),
                }
            }
            Some(other) => Err(AstError::new(
                E_REFINE_PARSE,
                format!("unexpected token `{other:?}` in refinement predicate"),
            )),
            None => Err(AstError::new(
                E_REFINE_PARSE,
                "unexpected end of refinement predicate",
            )),
        }
    }
}

/// Parse a strictly first-order refinement predicate string with whole-input exhaustion.
pub fn parse_refine_pred(raw: &str) -> Result<RefinePred, AstError> {
    let toks = tokenize_refine_pred(raw)?;
    let mut parser = PredParser { toks, pos: 0 };
    let term = parser.parse_or(0)?;
    if parser.pos != parser.toks.len() {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!(
                "trailing unparsed token `{:?}` in refinement predicate",
                parser.toks[parser.pos]
            ),
        ));
    }
    PredParser::expect_pred(term, "top-level refinement predicate")
}

// ---------------------------------------------------------------------------
// Declaration & Signature Parsers (`@type`, `@struct`, inline param/ret)
// ---------------------------------------------------------------------------

pub(crate) fn validate_type_ident(raw: &str, kind: &str) -> Result<String, AstError> {
    let s = raw.trim();
    let bytes = s.as_bytes();
    if bytes.is_empty() || !is_ident_start(bytes[0]) || !bytes.iter().all(|&b| is_ident_cont(b)) {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("invalid {kind} identifier `{s}`"),
        ));
    }
    if RefinePrimType::parse(s).is_some() || matches!(s, "self" | "true" | "false" | "where" | "fn")
    {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("reserved keyword `{s}` cannot be used as {kind} name"),
        ));
    }
    Ok(s.to_string())
}

pub(crate) fn validate_param_ident(raw: &str) -> Result<String, AstError> {
    let s = raw.trim();
    let check = s.strip_prefix('%').unwrap_or(s);
    let bytes = check.as_bytes();
    if bytes.is_empty() || !is_ident_start(bytes[0]) || !bytes.iter().all(|&b| is_ident_cont(b)) {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("invalid parameter identifier `{s}`"),
        ));
    }
    Ok(s.to_string())
}

fn parse_base_type(raw: &str) -> Result<RefineBaseType, AstError> {
    let s = raw.trim();
    if let Some(prim) = RefinePrimType::parse(s) {
        return Ok(RefineBaseType::Prim(prim));
    }
    let alias = validate_type_ident(s, "type alias")?;
    Ok(RefineBaseType::Alias(alias))
}

/// Split `text` on top-level `needle` outside `(...)` and `{...}`.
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
            let right_ok = i + kw_bytes.len() == bytes.len()
                || bytes[i + kw_bytes.len()].is_ascii_whitespace();
            if left_ok && right_ok {
                return Some(i);
            }
        }
        i = i.saturating_add(1);
    }
    None
}

pub(crate) fn split_top_level_commas(text: &str) -> Result<Vec<String>, AstError> {
    let mut out = Vec::new();
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut start = 0usize;
    for (idx, b) in text.bytes().enumerate() {
        match b {
            b'(' => paren = paren.saturating_add(1),
            b')' => {
                if paren == 0 {
                    return Err(AstError::new(
                        E_REFINE_PARSE,
                        "unmatched `)` in parameter list",
                    ));
                }
                paren = paren.saturating_sub(1);
            }
            b'{' => brace = brace.saturating_add(1),
            b'}' => {
                if brace == 0 {
                    return Err(AstError::new(
                        E_REFINE_PARSE,
                        "unmatched `}` in parameter list",
                    ));
                }
                brace = brace.saturating_sub(1);
            }
            b',' if paren == 0 && brace == 0 => {
                let seg = text[start..idx].trim();
                if seg.is_empty() {
                    return Err(AstError::new(
                        E_REFINE_PARSE,
                        "empty item in comma-separated list",
                    ));
                }
                out.push(seg.to_string());
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    if paren != 0 || brace != 0 {
        return Err(AstError::new(
            E_REFINE_PARSE,
            "unclosed delimiter in parameter list",
        ));
    }
    let tail = text[start..].trim();
    if !tail.is_empty() {
        out.push(tail.to_string());
    } else if !out.is_empty() {
        return Err(AstError::new(
            E_REFINE_PARSE,
            "trailing comma in parameter list",
        ));
    }
    Ok(out)
}

/// Parse an inline or aliased refinement type reference:
/// - `u64` / `Port`
/// - `u64 where 1 <= self && self <= 65535`
/// - `Port where self <= 1023`
/// - `{ v: u64 | 1 <= v && v <= 65535 }`
pub fn parse_refined_type_ref(raw: &str) -> Result<RefinedTypeRef, AstError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(AstError::new(
            E_REFINE_PARSE,
            "empty refinement type reference",
        ));
    }
    if s.starts_with('{') && s.ends_with('}') {
        let inner = s[1..s.len() - 1].trim();
        let Some((binder_ty, pred_str)) = inner.split_once('|') else {
            return Err(AstError::new(
                E_REFINE_PARSE,
                format!("brace refinement `{s}` missing `|` separator"),
            ));
        };
        let Some((binder_raw, base_raw)) = binder_ty.split_once(':') else {
            return Err(AstError::new(
                E_REFINE_PARSE,
                format!("brace refinement `{s}` missing `<binder>: <type>`"),
            ));
        };
        let binder = validate_param_ident(binder_raw)?;
        let base = parse_base_type(base_raw)?;
        let pred = parse_refine_pred(pred_str.trim())?;
        return Ok(RefinedTypeRef {
            base,
            inline_binder: Some(binder),
            inline_pred: Some(pred),
        });
    }
    if let Some(where_idx) = find_top_level_keyword(s, "where") {
        let base_str = s[..where_idx].trim();
        let pred_str = s[where_idx + "where".len()..].trim();
        let base = parse_base_type(base_str)?;
        let pred = parse_refine_pred(pred_str)?;
        Ok(RefinedTypeRef {
            base,
            inline_binder: None,
            inline_pred: Some(pred),
        })
    } else {
        let base = parse_base_type(s)?;
        Ok(RefinedTypeRef {
            base,
            inline_binder: None,
            inline_pred: None,
        })
    }
}

/// Parse `@type <Alias> = <Prim|Alias> [where <pred>]` or
/// `@type <Alias> = { <binder>: <Prim|Alias> | <pred> }`.
pub fn parse_type_alias_decl(line: &str) -> Result<TypeAliasDecl, AstError> {
    let rest = line
        .trim()
        .strip_prefix("@type ")
        .ok_or_else(|| {
            AstError::new(
                E_REFINE_PARSE,
                "expected `@type <Alias> = <Base> where <pred>`",
            )
        })?
        .trim();
    let Some((lhs, rhs)) = rest.split_once('=') else {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("`@type` declaration `{line}` missing `=`"),
        ));
    };
    let name = validate_type_ident(lhs, "type alias")?;
    let ty_ref = parse_refined_type_ref(rhs.trim())?;
    let RefinedTypeRef {
        base,
        inline_binder,
        inline_pred,
    } = ty_ref;
    let pred = inline_pred.unwrap_or(RefinePred::BoolLit(true));
    Ok(TypeAliasDecl {
        name,
        base,
        binder: inline_binder,
        pred,
    })
}

/// Parse a refined `.nssa` function header:
/// `fn <name>(<p1>: <T1>, ...) -> <RetType> {`
pub fn parse_refined_fn_signature(line: &str) -> Result<RefinedFnSignature, AstError> {
    let trimmed = line.trim();
    let rest = trimmed
        .strip_prefix("fn ")
        .ok_or_else(|| AstError::new(E_REFINE_PARSE, "expected `fn <name>(...) -> <RetType> {`"))?;
    let open = rest
        .find('(')
        .ok_or_else(|| AstError::new(E_REFINE_PARSE, "fn signature missing `(`"))?;
    // Find matching `)` at paren depth 1
    let mut depth = 0usize;
    let mut close_opt = None;
    for (offset, b) in rest[open..].bytes().enumerate() {
        match b {
            b'(' => depth = depth.saturating_add(1),
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_opt = Some(open.saturating_add(offset));
                    break;
                }
            }
            _ => {}
        }
    }
    let close =
        close_opt.ok_or_else(|| AstError::new(E_REFINE_PARSE, "fn signature missing `)`"))?;
    let name = validate_type_ident(rest[..open].trim(), "function")?;
    let params_str = rest[open + 1..close].trim();
    let mut params = Vec::new();
    let mut seen_params = BTreeSet::new();
    if !params_str.is_empty() {
        let items = split_top_level_commas(params_str)?;
        if items.len() > MAX_REFINE_PARAMS {
            return Err(AstError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!("fn `{name}` exceeds max parameter cap ({MAX_REFINE_PARAMS})"),
            ));
        }
        for item in items {
            let Some((p_name_raw, p_ty_raw)) = item.split_once(':') else {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    format!("fn `{name}` parameter `{item}` missing `: <type>`"),
                ));
            };
            let p_name = validate_param_ident(p_name_raw)?;
            if !seen_params.insert(p_name.clone()) {
                return Err(AstError::new(
                    E_REFINE_DUPLICATE_DECL,
                    format!("duplicate parameter `{p_name}` in fn `{name}`"),
                ));
            }
            let p_ty = parse_refined_type_ref(p_ty_raw)?;
            params.push(RefinedParamDecl {
                name: p_name,
                ty: p_ty,
            });
        }
    }
    let after = rest[close + 1..].trim();
    let after_arrow = after
        .strip_prefix("->")
        .ok_or_else(|| {
            AstError::new(
                E_REFINE_PARSE,
                format!("fn `{name}` missing `-> <RetType>`"),
            )
        })?
        .trim();
    let ret_raw = after_arrow.strip_suffix('{').unwrap_or(after_arrow).trim();
    let return_type = parse_refined_type_ref(ret_raw)?;
    Ok(RefinedFnSignature {
        name,
        params,
        return_type,
    })
}

// ---------------------------------------------------------------------------
// Free-Variable Inspection & Capture-Avoiding Alpha-Renaming
// ---------------------------------------------------------------------------

fn collect_expr_vars(expr: &RefineExpr, has_self: &mut bool, vars: &mut BTreeSet<String>) {
    match expr {
        RefineExpr::SelfBinder => {
            *has_self = true;
        }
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

fn collect_canon_expr_vars(expr: &CanonRefineExpr, out: &mut BTreeSet<String>) {
    match expr {
        CanonRefineExpr::DeBruijn(_) | CanonRefineExpr::Imm(_) => {}
        CanonRefineExpr::Var(v) => {
            out.insert(v.clone());
        }
        CanonRefineExpr::FieldRef { base, field: _ } => {
            if let CanonFieldBase::Var(v) = base {
                out.insert(v.clone());
            }
        }
        CanonRefineExpr::BinOp { op: _, lhs, rhs } => {
            collect_canon_expr_vars(lhs, out);
            collect_canon_expr_vars(rhs, out);
        }
        CanonRefineExpr::BitNot(inner) => collect_canon_expr_vars(inner, out),
    }
}

fn collect_canon_pred_vars(pred: &CanonRefinePred, out: &mut BTreeSet<String>) {
    match pred {
        CanonRefinePred::BoolLit(_) => {}
        CanonRefinePred::Cmp { op: _, lhs, rhs } => {
            collect_canon_expr_vars(lhs, out);
            collect_canon_expr_vars(rhs, out);
        }
        CanonRefinePred::Not(inner) => collect_canon_pred_vars(inner, out),
        CanonRefinePred::And(items) | CanonRefinePred::Or(items) => {
            for item in items {
                collect_canon_pred_vars(item, out);
            }
        }
    }
}

/// Capture-avoiding alpha-renaming of `from_var` to `to_var` inside a surface [`RefinePred`].
/// If `to_var` would capture an existing free variable in `pred` (or collides with
/// `forbidden_capture`), either rejects with `E_REFINE_BINDER_CAPTURE` or renames the
/// conflicting binder to a fresh `__nref_<k>` depending on [`CapturePolicy`].
pub fn alpha_rename_pred_var(
    pred: &RefinePred,
    from_var: &str,
    to_var: &str,
    forbidden_capture: &BTreeSet<String>,
    policy: CapturePolicy,
    gen: &mut FreshBinderGenerator,
) -> Result<(RefinePred, String), AstError> {
    let mut has_self = false;
    let mut free_vars = BTreeSet::new();
    collect_pred_vars(pred, &mut has_self, &mut free_vars);

    let collides_free = to_var != from_var && free_vars.contains(to_var);
    let collides_forbidden = forbidden_capture.contains(to_var);
    let effective_target = if collides_free || collides_forbidden {
        match policy {
            CapturePolicy::RejectCapture => {
                return Err(AstError::new(
                    E_REFINE_BINDER_CAPTURE,
                    format!(
                        "renaming `{from_var}` -> `{to_var}` would capture variable `{to_var}`"
                    ),
                ));
            }
            CapturePolicy::RenameWithFreshBinder => {
                for v in &free_vars {
                    gen.reserve(v.clone());
                }
                for v in forbidden_capture {
                    gen.reserve(v.clone());
                }
                gen.reserve(from_var.to_string());
                gen.reserve(to_var.to_string());
                gen.fresh_binder()
            }
        }
    } else {
        to_var.to_string()
    };

    fn subst_expr(expr: &RefineExpr, from: &str, to: &str) -> RefineExpr {
        match expr {
            RefineExpr::SelfBinder => {
                if from == "self" {
                    if to == "self" {
                        RefineExpr::SelfBinder
                    } else {
                        RefineExpr::Var(to.to_string())
                    }
                } else {
                    RefineExpr::SelfBinder
                }
            }
            RefineExpr::DeBruijn(i) => RefineExpr::DeBruijn(*i),
            RefineExpr::Var(v) => {
                if v == from {
                    RefineExpr::Var(to.to_string())
                } else {
                    RefineExpr::Var(v.clone())
                }
            }
            RefineExpr::FieldRef { base, field } => {
                let new_base = if base == from {
                    to.to_string()
                } else {
                    base.clone()
                };
                RefineExpr::FieldRef {
                    base: new_base,
                    field: field.clone(),
                }
            }
            RefineExpr::Imm(v) => RefineExpr::Imm(*v),
            RefineExpr::BinOp { op, lhs, rhs } => RefineExpr::BinOp {
                op: *op,
                lhs: Box::new(subst_expr(lhs, from, to)),
                rhs: Box::new(subst_expr(rhs, from, to)),
            },
            RefineExpr::BitNot(inner) => RefineExpr::BitNot(Box::new(subst_expr(inner, from, to))),
        }
    }

    fn subst_pred(pred: &RefinePred, from: &str, to: &str) -> RefinePred {
        match pred {
            RefinePred::BoolLit(b) => RefinePred::BoolLit(*b),
            RefinePred::Cmp { op, lhs, rhs } => RefinePred::Cmp {
                op: *op,
                lhs: subst_expr(lhs, from, to),
                rhs: subst_expr(rhs, from, to),
            },
            RefinePred::Not(inner) => RefinePred::Not(Box::new(subst_pred(inner, from, to))),
            RefinePred::And(a, b) => RefinePred::And(
                Box::new(subst_pred(a, from, to)),
                Box::new(subst_pred(b, from, to)),
            ),
            RefinePred::Or(a, b) => RefinePred::Or(
                Box::new(subst_pred(a, from, to)),
                Box::new(subst_pred(b, from, to)),
            ),
        }
    }

    Ok((
        subst_pred(pred, from_var, &effective_target),
        effective_target,
    ))
}

/// Capture-avoiding instantiation of `DeBruijn(0)` inside a canonical predicate with `target_expr`.
pub fn instantiate_canon_pred(
    pred: &CanonRefinePred,
    target_expr: &CanonRefineExpr,
) -> CanonRefinePred {
    fn subst_expr(expr: &CanonRefineExpr, target: &CanonRefineExpr) -> CanonRefineExpr {
        match expr {
            CanonRefineExpr::DeBruijn(0) => target.clone(),
            CanonRefineExpr::DeBruijn(k) => CanonRefineExpr::DeBruijn(*k),
            CanonRefineExpr::Imm(v) => CanonRefineExpr::Imm(*v),
            CanonRefineExpr::Var(v) => CanonRefineExpr::Var(v.clone()),
            CanonRefineExpr::FieldRef { base, field } => {
                let new_base = match base {
                    CanonFieldBase::DeBruijn(0) => match target {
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
                lhs: Box::new(subst_expr(lhs, target)),
                rhs: Box::new(subst_expr(rhs, target)),
            },
            CanonRefineExpr::BitNot(inner) => {
                CanonRefineExpr::BitNot(Box::new(subst_expr(inner, target)))
            }
        }
    }

    match pred {
        CanonRefinePred::BoolLit(b) => CanonRefinePred::BoolLit(*b),
        CanonRefinePred::Cmp { op, lhs, rhs } => CanonRefinePred::Cmp {
            op: *op,
            lhs: subst_expr(lhs, target_expr),
            rhs: subst_expr(rhs, target_expr),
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

/// Allocate a guaranteed capture-free fresh binder `__nref_<k>` disjoint from `existing_scope`
/// and any free variables appearing in `pred`, then instantiate `#0` to `Var(__nref_<k>)`.
pub fn instantiate_with_fresh_binder(
    pred: &CanonRefinePred,
    existing_scope: &BTreeSet<String>,
    gen: &mut FreshBinderGenerator,
) -> (String, CanonRefinePred) {
    let mut used = existing_scope.clone();
    collect_canon_pred_vars(pred, &mut used);
    for v in used {
        gen.reserve(v);
    }
    let fresh = gen.fresh_binder();
    let instantiated = instantiate_canon_pred(pred, &CanonRefineExpr::Var(fresh.clone()));
    (fresh, instantiated)
}

// ---------------------------------------------------------------------------
// Canonical Normalization, Constant Folding, Encoding & `refine_type_id`
// ---------------------------------------------------------------------------

pub(crate) fn encode_u32_le(v: usize, label: &str, out: &mut Vec<u8>) -> Result<(), AstError> {
    let narrow = noble_pcc_elf_core::nssa_merkle_core::checked_usize_to_u32(v).map_err(|_| {
        AstError::new(
            E_REFINE_CAPACITY_EXCEEDED,
            format!("canonical length `{label}`={v} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn encode_canon_expr(expr: &CanonRefineExpr, out: &mut Vec<u8>) -> Result<(), AstError> {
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

fn canon_expr_bytes(expr: &CanonRefineExpr) -> Result<Vec<u8>, AstError> {
    let mut buf = Vec::new();
    encode_canon_expr(expr, &mut buf)?;
    Ok(buf)
}

pub(crate) fn encode_canon_pred(pred: &CanonRefinePred, out: &mut Vec<u8>) -> Result<(), AstError> {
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

fn canon_pred_bytes(pred: &CanonRefinePred) -> Result<Vec<u8>, AstError> {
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
                a.checked_shl(b as u32)
                    .filter(|&res| (res >> (b as u32)) == a)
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

fn normalize_expr(
    expr: &RefineExpr,
    primary_binders: &BTreeSet<String>,
    allowed_free_vars: &BTreeSet<String>,
    depth: usize,
) -> Result<CanonRefineExpr, AstError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(AstError::new(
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
                Err(AstError::new(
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
                return Err(AstError::new(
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

pub(crate) fn orient_and_fold_cmp(
    op: RefineCmpOp,
    lhs: CanonRefineExpr,
    rhs: CanonRefineExpr,
) -> Result<CanonRefinePred, AstError> {
    // Orient `>` -> `<` and `>=` -> `<=` by swapping operands.
    let (canon_op, l, r) = match op {
        RefineCmpOp::Eq => (CanonCmpOp::Eq, lhs, rhs),
        RefineCmpOp::Ne => (CanonCmpOp::Ne, lhs, rhs),
        RefineCmpOp::Lt => (CanonCmpOp::Lt, lhs, rhs),
        RefineCmpOp::Le => (CanonCmpOp::Le, lhs, rhs),
        RefineCmpOp::Gt => (CanonCmpOp::Lt, rhs, lhs),
        RefineCmpOp::Ge => (CanonCmpOp::Le, rhs, lhs),
    };
    // Constant-fold literal comparisons.
    if let (CanonRefineExpr::Imm(a), CanonRefineExpr::Imm(b)) = (&l, &r) {
        let res = match canon_op {
            CanonCmpOp::Eq => *a == *b,
            CanonCmpOp::Ne => *a != *b,
            CanonCmpOp::Lt => *a < *b,
            CanonCmpOp::Le => *a <= *b,
        };
        return Ok(CanonRefinePred::BoolLit(res));
    }
    // Orient symmetric `==` and `!=` by canonical byte order so `self != 0` == `0 != self`.
    if canon_op.is_symmetric() {
        let lb = canon_expr_bytes(&l)?;
        let rb = canon_expr_bytes(&r)?;
        if lb <= rb {
            Ok(CanonRefinePred::Cmp {
                op: canon_op,
                lhs: l,
                rhs: r,
            })
        } else {
            Ok(CanonRefinePred::Cmp {
                op: canon_op,
                lhs: r,
                rhs: l,
            })
        }
    } else {
        Ok(CanonRefinePred::Cmp {
            op: canon_op,
            lhs: l,
            rhs: r,
        })
    }
}

fn normalize_not(inner: CanonRefinePred) -> Result<CanonRefinePred, AstError> {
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

fn sort_and_dedup_preds(
    flat: Vec<CanonRefinePred>,
    label: &str,
) -> Result<Vec<CanonRefinePred>, AstError> {
    if flat.len() > MAX_REFINE_CONJUNCTS {
        return Err(AstError::new(
            E_REFINE_CAPACITY_EXCEEDED,
            format!("{label} exceeds cap ({MAX_REFINE_CONJUNCTS})"),
        ));
    }
    let mut keyed: Vec<(Vec<u8>, CanonRefinePred)> = Vec::with_capacity(flat.len());
    for item in flat {
        let key = canon_pred_bytes(&item)?;
        keyed.push((key, item));
    }
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    keyed.dedup_by(|a, b| a.0 == b.0);
    Ok(keyed.into_iter().map(|(_, p)| p).collect())
}

pub(crate) fn flatten_and_sort_and(
    items: Vec<CanonRefinePred>,
) -> Result<CanonRefinePred, AstError> {
    let mut flat: Vec<CanonRefinePred> = Vec::new();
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
    let mut deduped = sort_and_dedup_preds(flat, "conjunction")?;
    if deduped.len() == 1 {
        Ok(deduped.remove(0))
    } else {
        Ok(CanonRefinePred::And(deduped))
    }
}

fn flatten_and_sort_or(items: Vec<CanonRefinePred>) -> Result<CanonRefinePred, AstError> {
    let mut flat: Vec<CanonRefinePred> = Vec::new();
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
    let mut deduped = sort_and_dedup_preds(flat, "disjunction")?;
    if deduped.len() == 1 {
        Ok(deduped.remove(0))
    } else {
        Ok(CanonRefinePred::Or(deduped))
    }
}

pub(crate) fn normalize_pred(
    pred: &RefinePred,
    primary_binders: &BTreeSet<String>,
    allowed_free_vars: &BTreeSet<String>,
    depth: usize,
) -> Result<CanonRefinePred, AstError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(AstError::new(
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

fn validate_canon_var_ident(name: &str, kind: &str) -> Result<(), AstError> {
    let validated = validate_param_ident(name)?;
    if validated != name {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("non-canonical whitespace in {kind} `{name}`"),
        ));
    }
    let bare = name.strip_prefix('%').unwrap_or(name);
    if is_forbidden_pred_keyword(bare)
        || matches!(bare, "self" | "true" | "false" | "where" | "fn")
        || RefinePrimType::parse(bare).is_some()
    {
        return Err(AstError::new(
            E_REFINE_UNSUPPORTED_PRED,
            format!("forbidden identifier `{name}` in canonical refinement predicate"),
        ));
    }
    Ok(())
}

fn validate_canon_field_ident(field: &str) -> Result<(), AstError> {
    let validated = validate_type_ident(field, "POD field")?;
    if validated != field {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("non-canonical whitespace in POD field `{field}`"),
        ));
    }
    if is_forbidden_pred_keyword(field) {
        return Err(AstError::new(
            E_REFINE_UNSUPPORTED_PRED,
            format!("forbidden POD field identifier `{field}` in canonical refinement predicate"),
        ));
    }
    Ok(())
}

fn validate_canon_expr(expr: &CanonRefineExpr, depth: usize) -> Result<(), AstError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(AstError::new(
            E_REFINE_DEPTH_EXCEEDED,
            format!("canonical expression depth exceeds cap ({MAX_REFINE_PRED_DEPTH})"),
        ));
    }
    let next_d = depth.saturating_add(1);
    match expr {
        CanonRefineExpr::DeBruijn(0) | CanonRefineExpr::Imm(_) => Ok(()),
        CanonRefineExpr::DeBruijn(k) => Err(AstError::new(
            E_REFINE_UNSUPPORTED_PRED,
            format!("non-zero DeBruijn index #{k} is forbidden in canonical refinement expression"),
        )),
        CanonRefineExpr::Var(name) => validate_canon_var_ident(name, "variable"),
        CanonRefineExpr::FieldRef { base, field } => {
            match base {
                CanonFieldBase::DeBruijn(0) => {}
                CanonFieldBase::DeBruijn(k) => {
                    return Err(AstError::new(
                        E_REFINE_UNSUPPORTED_PRED,
                        format!(
                            "non-zero DeBruijn field base #{k} is forbidden in canonical refinement expression"
                        ),
                    ));
                }
                CanonFieldBase::Var(bname) => {
                    validate_canon_var_ident(bname, "field receiver")?;
                }
            }
            validate_canon_field_ident(field)
        }
        CanonRefineExpr::BitNot(inner) => {
            if matches!(inner.as_ref(), CanonRefineExpr::Imm(_)) {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    "unfolded BitNot(Imm) is not in canonical normal form",
                ));
            }
            validate_canon_expr(inner, next_d)
        }
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            validate_canon_expr(lhs, next_d)?;
            validate_canon_expr(rhs, next_d)?;
            if let (CanonRefineExpr::Imm(a), CanonRefineExpr::Imm(b)) = (lhs.as_ref(), rhs.as_ref())
            {
                if fold_arith_const(*op, *a, *b).is_some() {
                    return Err(AstError::new(
                        E_REFINE_PARSE,
                        "unfolded constant BinOp(Imm, Imm) is not in canonical normal form",
                    ));
                }
            }
            if op.is_commutative() && canon_expr_bytes(lhs)? > canon_expr_bytes(rhs)? {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    "commutative BinOp operands are not in canonical byte order",
                ));
            }
            Ok(())
        }
    }
}

fn validate_canon_pred_list(
    items: &[CanonRefinePred],
    is_and: bool,
    next_d: usize,
) -> Result<(), AstError> {
    if items.len() < 2 {
        return Err(AstError::new(
            E_REFINE_PARSE,
            "canonical And/Or requires at least 2 items",
        ));
    }
    if items.len() > MAX_REFINE_CONJUNCTS {
        return Err(AstError::new(
            E_REFINE_CAPACITY_EXCEEDED,
            format!("canonical And/Or exceeds cap ({MAX_REFINE_CONJUNCTS})"),
        ));
    }
    let mut prev_bytes: Option<Vec<u8>> = None;
    for item in items {
        let nested_same = if is_and {
            matches!(item, CanonRefinePred::And(_))
        } else {
            matches!(item, CanonRefinePred::Or(_))
        };
        if matches!(item, CanonRefinePred::BoolLit(_)) || nested_same {
            return Err(AstError::new(
                E_REFINE_PARSE,
                "canonical And/Or cannot contain BoolLit or nested same connective",
            ));
        }
        validate_canon_pred(item, next_d)?;
        let cur_bytes = canon_pred_bytes(item)?;
        if let Some(ref prev) = prev_bytes {
            if prev >= &cur_bytes {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    "canonical And/Or items must be strictly sorted and deduplicated",
                ));
            }
        }
        prev_bytes = Some(cur_bytes);
    }
    Ok(())
}

fn validate_canon_pred(pred: &CanonRefinePred, depth: usize) -> Result<(), AstError> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(AstError::new(
            E_REFINE_DEPTH_EXCEEDED,
            format!("canonical predicate depth exceeds cap ({MAX_REFINE_PRED_DEPTH})"),
        ));
    }
    let next_d = depth.saturating_add(1);
    match pred {
        CanonRefinePred::BoolLit(_) => Ok(()),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            validate_canon_expr(lhs, next_d)?;
            validate_canon_expr(rhs, next_d)?;
            if matches!(
                (lhs, rhs),
                (CanonRefineExpr::Imm(_), CanonRefineExpr::Imm(_))
            ) {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    "unfolded constant Cmp(Imm, Imm) is not in canonical normal form",
                ));
            }
            if op.is_symmetric() && canon_expr_bytes(lhs)? > canon_expr_bytes(rhs)? {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    "symmetric Cmp operands are not in canonical byte order",
                ));
            }
            Ok(())
        }
        CanonRefinePred::Not(inner) => {
            if matches!(
                inner.as_ref(),
                CanonRefinePred::BoolLit(_)
                    | CanonRefinePred::Not(_)
                    | CanonRefinePred::Cmp {
                        op: _,
                        lhs: _,
                        rhs: _,
                    }
            ) {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    "non-canonical Not(BoolLit | Not | Cmp) is forbidden",
                ));
            }
            validate_canon_pred(inner, next_d)
        }
        CanonRefinePred::And(items) => validate_canon_pred_list(items, true, next_d),
        CanonRefinePred::Or(items) => validate_canon_pred_list(items, false, next_d),
    }
}

/// Compute canonical byte representation and `refine_type_id = BLAKE3("noble-refine-type/v1" || 0x00 || canon_bytes)`.
pub fn compute_refine_type_id(
    base_prim: RefinePrimType,
    canon_pred: &CanonRefinePred,
) -> Result<(Vec<u8>, RefineTypeId), AstError> {
    let mut payload = Vec::new();
    payload.push(REFINE_CANON_FORMAT_VERSION);
    payload.push(base_prim.canonical_tag());
    encode_canon_pred(canon_pred, &mut payload)?;
    let digest = blake3_hash_domain_nul_payload(REFINE_TYPE_ID_DOMAIN.as_bytes(), &payload);
    Ok((payload, RefineTypeId(digest)))
}

/// Normalize a surface refinement predicate (inferring single implicit binder like `p` or `x`
/// when `explicit_binder` is `None` and `self` is absent) into a [`CanonicalRefinedType`].
pub fn canonicalize_pred_with_binder(
    base_prim: RefinePrimType,
    pred: &RefinePred,
    explicit_binder: Option<&str>,
    allowed_free_vars: &BTreeSet<String>,
) -> Result<CanonicalRefinedType, AstError> {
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
                return Err(AstError::new(
                    E_REFINE_BINDER_CAPTURE,
                    format!(
                        "refinement predicate references multiple unbound variables {:?}; only 1 primary binder is permitted",
                        non_outer
                    ),
                ));
            }
        } else if !non_outer.is_empty() {
            return Err(AstError::new(
                E_REFINE_BINDER_CAPTURE,
                format!(
                    "refinement predicate mixes `self` with unbound variables {:?}",
                    non_outer
                ),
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

/// Format a [`CanonRefineExpr`] into deterministic human-readable canonical syntax.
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
            format!(
                "({} {} {})",
                format_canon_expr(lhs),
                op.as_str(),
                format_canon_expr(rhs)
            )
        }
        CanonRefineExpr::BitNot(inner) => format!("(~{})", format_canon_expr(inner)),
    }
}

/// Format a [`CanonRefinePred`] into deterministic human-readable canonical syntax.
pub fn format_canon_pred(pred: &CanonRefinePred) -> String {
    match pred {
        CanonRefinePred::BoolLit(true) => "true".to_string(),
        CanonRefinePred::BoolLit(false) => "false".to_string(),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            format!(
                "({} {} {})",
                format_canon_expr(lhs),
                op.as_str(),
                format_canon_expr(rhs)
            )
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

// ---------------------------------------------------------------------------
// Refinement Type Environment, Alias Cycle Detection & Module Parsing
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

pub(crate) fn parse_pod_struct_block(
    struct_rest: &str,
    line: &str,
    lines: &[&str],
    idx: &mut usize,
) -> Result<PodStructDecl, AstError> {
    let Some(open_brace) = struct_rest.find('{') else {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("POD struct header `{line}` missing `{{`"),
        ));
    };
    let struct_name = validate_type_ident(struct_rest[..open_brace].trim(), "POD struct")?;
    let mut body_lines: Vec<String> = Vec::new();
    let after_open = struct_rest[open_brace + 1..].trim();
    let mut brace_depth = 1usize;
    let mut closed = false;

    let find_struct_close = |text: &str, depth: &mut usize| -> Result<Option<usize>, AstError> {
        for (pos, b) in text.bytes().enumerate() {
            match b {
                b'{' => *depth = depth.saturating_add(1),
                b'}' => {
                    *depth = depth.saturating_sub(1);
                    if *depth == 0 {
                        if !text[pos + 1..].trim().is_empty() {
                            return Err(AstError::new(
                                E_REFINE_PARSE,
                                format!(
                                    "unexpected trailing tokens after POD struct `{struct_name}` closing `}}`"
                                ),
                            ));
                        }
                        return Ok(Some(pos));
                    }
                }
                _ => {}
            }
        }
        Ok(None)
    };

    if let Some(end_pos) = find_struct_close(after_open, &mut brace_depth)? {
        let before_close = after_open[..end_pos].trim();
        if !before_close.is_empty() {
            for part in split_top_level_commas(before_close)? {
                body_lines.push(part);
            }
        }
        closed = true;
    } else {
        if !after_open.is_empty() {
            body_lines.push(after_open.to_string());
        }
        while *idx < lines.len() {
            let sraw = lines[*idx];
            *idx = idx.saturating_add(1);
            let snc = match sraw.split_once("//") {
                Some((b, _)) => b,
                None => sraw,
            };
            let sline = snc.trim();
            if sline.is_empty() {
                continue;
            }
            if let Some(end_pos) = find_struct_close(sline, &mut brace_depth)? {
                let bt = sline[..end_pos].trim();
                if !bt.is_empty() {
                    body_lines.push(bt.to_string());
                }
                closed = true;
                break;
            }
            body_lines.push(sline.to_string());
        }
    }
    if !closed {
        return Err(AstError::new(
            E_REFINE_PARSE,
            format!("unclosed POD struct `{struct_name}`"),
        ));
    }
    let mut fields = Vec::new();
    let mut seen_fields = BTreeSet::new();
    let mut invariants = Vec::new();
    for bl in body_lines {
        let item = bl.trim().trim_end_matches(',').trim_end_matches(';').trim();
        if item.is_empty() {
            continue;
        }
        if let Some(inv_str) = item
            .strip_prefix("@inv ")
            .or_else(|| item.strip_prefix("where "))
        {
            if invariants.len() >= MAX_REFINE_STRUCT_INVS {
                return Err(AstError::new(
                    E_REFINE_CAPACITY_EXCEEDED,
                    format!("POD struct `{struct_name}` exceeds invariant cap"),
                ));
            }
            invariants.push(parse_refine_pred(inv_str.trim())?);
        } else {
            if fields.len() >= MAX_REFINE_STRUCT_FIELDS {
                return Err(AstError::new(
                    E_REFINE_CAPACITY_EXCEEDED,
                    format!("POD struct `{struct_name}` exceeds field cap"),
                ));
            }
            let Some((fname_raw, fty_raw)) = item.split_once(':') else {
                return Err(AstError::new(
                    E_REFINE_PARSE,
                    format!("POD struct `{struct_name}` field `{item}` missing `: <type>`"),
                ));
            };
            let fname = validate_type_ident(fname_raw, "POD field")?;
            if !seen_fields.insert(fname.clone()) {
                return Err(AstError::new(
                    E_REFINE_DUPLICATE_DECL,
                    format!("duplicate field `{fname}` in POD struct `{struct_name}`"),
                ));
            }
            let fty = parse_refined_type_ref(fty_raw)?;
            fields.push(PodFieldDecl {
                name: fname,
                ty: fty,
            });
        }
    }
    Ok(PodStructDecl {
        name: struct_name,
        fields,
        invariants,
    })
}

/// Environment holding `@type` refinement aliases and `@struct` POD struct declarations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementTypeEnv {
    aliases: BTreeMap<String, TypeAliasDecl>,
    structs: BTreeMap<String, PodStructDecl>,
}

impl RefinementTypeEnv {
    pub fn new() -> Self {
        Self {
            aliases: BTreeMap::new(),
            structs: BTreeMap::new(),
        }
    }

    pub fn aliases(&self) -> &BTreeMap<String, TypeAliasDecl> {
        &self.aliases
    }

    pub fn structs(&self) -> &BTreeMap<String, PodStructDecl> {
        &self.structs
    }

    pub fn add_alias(&mut self, decl: TypeAliasDecl) -> Result<(), AstError> {
        if self.aliases.len() >= MAX_REFINE_ALIASES {
            return Err(AstError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!("too many `@type` declarations (cap {MAX_REFINE_ALIASES})"),
            ));
        }
        if self.aliases.contains_key(&decl.name) || self.structs.contains_key(&decl.name) {
            return Err(AstError::new(
                E_REFINE_DUPLICATE_DECL,
                format!("duplicate type/struct declaration `{}`", decl.name),
            ));
        }
        self.aliases.insert(decl.name.clone(), decl);
        Ok(())
    }

    pub fn add_struct(&mut self, decl: PodStructDecl) -> Result<(), AstError> {
        if self.structs.len() >= MAX_REFINE_STRUCTS {
            return Err(AstError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!("too many `@struct` declarations (cap {MAX_REFINE_STRUCTS})"),
            ));
        }
        if decl.fields.len() > MAX_REFINE_STRUCT_FIELDS {
            return Err(AstError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!(
                    "POD struct `{}` exceeds field cap ({MAX_REFINE_STRUCT_FIELDS})",
                    decl.name
                ),
            ));
        }
        if decl.invariants.len() > MAX_REFINE_STRUCT_INVS {
            return Err(AstError::new(
                E_REFINE_CAPACITY_EXCEEDED,
                format!(
                    "POD struct `{}` exceeds invariant cap ({MAX_REFINE_STRUCT_INVS})",
                    decl.name
                ),
            ));
        }
        if self.structs.contains_key(&decl.name) || self.aliases.contains_key(&decl.name) {
            return Err(AstError::new(
                E_REFINE_DUPLICATE_DECL,
                format!("duplicate type/struct declaration `{}`", decl.name),
            ));
        }
        self.structs.insert(decl.name.clone(), decl);
        Ok(())
    }

    /// Parse all `@type`, `@struct`, and refined `fn` headers from a `.nssa` module source,
    /// immediately checking alias acyclicity (`E_REFINE_ALIAS_CYCLE`).
    pub fn parse_module_decls(source: &str) -> Result<(Self, Vec<RefinedFnSignature>), AstError> {
        let mut env = Self::new();
        let mut sigs = Vec::new();
        let lines: Vec<&str> = source.lines().collect();
        let mut idx = 0usize;

        while idx < lines.len() {
            let raw = lines[idx];
            let no_comment = match raw.split_once("//") {
                Some((before, _)) => before,
                None => raw,
            };
            let line = no_comment.trim();
            idx = idx.saturating_add(1);
            if line.is_empty() {
                continue;
            }
            if line.starts_with("@type ") {
                let decl = parse_type_alias_decl(line)?;
                env.add_alias(decl)?;
                continue;
            }
            if line == "@type" {
                return Err(AstError::new(E_REFINE_PARSE, "empty `@type` declaration"));
            }
            if let Some(struct_rest) = line
                .strip_prefix("@struct ")
                .or_else(|| line.strip_prefix("struct "))
                .or_else(|| line.strip_prefix("@pod "))
            {
                let decl = parse_pod_struct_block(struct_rest, line, &lines, &mut idx)?;
                env.add_struct(decl)?;
                continue;
            }
            if line.starts_with("fn ") {
                let sig = parse_refined_fn_signature(line)?;
                sigs.push(sig);
            }
        }

        env.validate_acyclic()?;
        Ok((env, sigs))
    }

    /// Verify all `@type` alias chains are strictly acyclic (`E_REFINE_ALIAS_CYCLE`)
    /// and reference only declared aliases (`E_REFINE_UNKNOWN_ALIAS`).
    pub fn validate_acyclic(&self) -> Result<(), AstError> {
        let mut states: BTreeMap<String, VisitState> = BTreeMap::new();
        for name in self.aliases.keys() {
            if !states.contains_key(name) {
                let mut stack = Vec::new();
                self.dfs_alias(name, &mut states, &mut stack)?;
            }
        }
        // Also validate struct field base aliases are declared and non-recursive (flat POD).
        for (sname, sdecl) in &self.structs {
            for field in &sdecl.fields {
                if let RefineBaseType::Alias(ref target) = field.ty.base {
                    if target == sname || self.structs.contains_key(target) {
                        return Err(AstError::new(
                            E_REFINE_ALIAS_CYCLE,
                            format!(
                                "POD struct `{sname}` field `{}` references struct `{target}` (nested/recursive structs forbidden)",
                                field.name
                            ),
                        ));
                    }
                    if !self.aliases.contains_key(target) {
                        return Err(AstError::new(
                            E_REFINE_UNKNOWN_ALIAS,
                            format!("POD struct `{sname}` field `{}` references unknown alias `{target}`", field.name),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn dfs_alias(
        &self,
        name: &str,
        states: &mut BTreeMap<String, VisitState>,
        stack: &mut Vec<String>,
    ) -> Result<(), AstError> {
        if stack.len() > MAX_REFINE_ALIAS_CHAIN {
            return Err(AstError::new(
                E_REFINE_ALIAS_CYCLE,
                format!("alias chain exceeds max depth ({MAX_REFINE_ALIAS_CHAIN}) at `{name}`"),
            ));
        }
        if let Some(&state) = states.get(name) {
            match state {
                VisitState::Visiting => {
                    return Err(AstError::new(
                        E_REFINE_ALIAS_CYCLE,
                        format!(
                            "cyclic `@type` refinement alias detected: {} -> {name}",
                            stack.join(" -> ")
                        ),
                    ));
                }
                VisitState::Visited => return Ok(()),
            }
        }
        let Some(decl) = self.aliases.get(name) else {
            return Err(AstError::new(
                E_REFINE_UNKNOWN_ALIAS,
                format!("unknown `@type` refinement alias `{name}`"),
            ));
        };
        states.insert(name.to_string(), VisitState::Visiting);
        stack.push(name.to_string());
        if let RefineBaseType::Alias(ref next) = decl.base {
            self.dfs_alias(next, states, stack)?;
        }
        stack.pop();
        states.insert(name.to_string(), VisitState::Visited);
        Ok(())
    }

    /// Expand a `@type` alias chain down to its base primitive type and conjoined canonical
    /// predicate, returning a content-addressed [`CanonicalRefinedType`].
    pub fn resolve_alias_canonical(
        &self,
        alias_name: &str,
    ) -> Result<CanonicalRefinedType, AstError> {
        self.validate_acyclic()?;
        self.resolve_alias_canonical_validated(alias_name)
    }

    pub(crate) fn resolve_alias_canonical_validated(
        &self,
        alias_name: &str,
    ) -> Result<CanonicalRefinedType, AstError> {
        let empty_outer = BTreeSet::new();
        let mut chain_preds: Vec<CanonRefinePred> = Vec::new();
        let mut cursor = alias_name;
        let mut steps = 0usize;
        let base_prim = loop {
            if steps > MAX_REFINE_ALIAS_CHAIN {
                return Err(AstError::new(
                    E_REFINE_ALIAS_CYCLE,
                    format!("alias resolution exceeded max chain length at `{cursor}`"),
                ));
            }
            steps = steps.saturating_add(1);
            let Some(decl) = self.aliases.get(cursor) else {
                return Err(AstError::new(
                    E_REFINE_UNKNOWN_ALIAS,
                    format!("unknown `@type` refinement alias `{cursor}`"),
                ));
            };
            let local = canonicalize_pred_with_binder(
                RefinePrimType::U64,
                &decl.pred,
                decl.binder.as_deref(),
                &empty_outer,
            )?;
            chain_preds.push(local.canon_pred);
            match &decl.base {
                RefineBaseType::Prim(prim) => break *prim,
                RefineBaseType::Alias(next) => cursor = next.as_str(),
            }
        };
        let combined = flatten_and_sort_and(chain_preds)?;
        CanonicalRefinedType::from_validated_canon_pred(base_prim, combined)
    }

    /// Resolve a [`RefinedTypeRef`] (primitive, alias, or alias + inline `where` predicate)
    /// into a content-addressed [`CanonicalRefinedType`] using parameter binder semantics
    /// (never aliasing `"result"` <-> `"ret"`).
    pub fn resolve_type_ref_canonical(
        &self,
        ty: &RefinedTypeRef,
        explicit_binder: Option<&str>,
        allowed_outer_vars: &BTreeSet<String>,
    ) -> Result<CanonicalRefinedType, AstError> {
        self.resolve_type_ref_canonical_with_role(
            ty,
            BinderRole::Param(explicit_binder),
            allowed_outer_vars,
        )
    }

    /// Resolve a [`RefinedTypeRef`] using an explicit [`BinderRole`] distinguishing parameter
    /// binders from return binders.
    pub fn resolve_type_ref_canonical_with_role(
        &self,
        ty: &RefinedTypeRef,
        role: BinderRole<'_>,
        allowed_outer_vars: &BTreeSet<String>,
    ) -> Result<CanonicalRefinedType, AstError> {
        if matches!(ty.base, RefineBaseType::Alias(_)) {
            self.validate_acyclic()?;
        }
        self.resolve_type_ref_canonical_validated(ty, role, allowed_outer_vars)
    }

    pub(crate) fn resolve_type_ref_canonical_validated(
        &self,
        ty: &RefinedTypeRef,
        role: BinderRole<'_>,
        allowed_outer_vars: &BTreeSet<String>,
    ) -> Result<CanonicalRefinedType, AstError> {
        let RefinedTypeRef {
            base,
            inline_binder,
            inline_pred,
        } = ty;
        let (base_prim, base_pred) = match base {
            RefineBaseType::Prim(prim) => (*prim, CanonRefinePred::BoolLit(true)),
            RefineBaseType::Alias(alias_name) => {
                let resolved = self.resolve_alias_canonical_validated(alias_name)?;
                (resolved.base_prim, resolved.canon_pred)
            }
        };
        let combined = match inline_pred {
            Some(pred) => {
                let inline_canon = match role {
                    BinderRole::Param(explicit_binder) => {
                        if let Some(ib) = inline_binder.as_deref() {
                            let bare = ib.strip_prefix('%').unwrap_or(ib);
                            if allowed_outer_vars.contains(ib) || allowed_outer_vars.contains(bare)
                            {
                                return Err(AstError::new(
                                    E_REFINE_BINDER_CAPTURE,
                                    format!("inline binder `{ib}` captures outer parameter `{ib}`"),
                                ));
                            }
                        }
                        let eff_binder = inline_binder.as_deref().or(explicit_binder);
                        canonicalize_pred_with_binder(
                            base_prim,
                            pred,
                            eff_binder,
                            allowed_outer_vars,
                        )?
                        .canon_pred
                    }
                    BinderRole::Return(role_binder) => {
                        let eff_inline = inline_binder.as_deref().or(role_binder);
                        let mut primary = BTreeSet::new();
                        if let Some(b) = eff_inline {
                            let bare = b.strip_prefix('%').unwrap_or(b);
                            if allowed_outer_vars.contains(b) || allowed_outer_vars.contains(bare) {
                                return Err(AstError::new(
                                    E_REFINE_BINDER_CAPTURE,
                                    format!("return binder `{b}` captures outer parameter `{b}`"),
                                ));
                            }
                            primary.insert(b.to_string());
                            if bare != b {
                                primary.insert(bare.to_string());
                            }
                            if !allowed_outer_vars.contains("result") {
                                primary.insert("result".to_string());
                            }
                            if !allowed_outer_vars.contains("ret") {
                                primary.insert("ret".to_string());
                            }
                        } else {
                            if allowed_outer_vars.contains("result")
                                || allowed_outer_vars.contains("ret")
                            {
                                return Err(AstError::new(
                                    E_REFINE_BINDER_CAPTURE,
                                    "implicit return binder (`result`/`ret`) collides with outer parameter; use explicit brace binder `{ v: T | ... }`",
                                ));
                            }
                            primary.insert("result".to_string());
                            primary.insert("ret".to_string());
                        }
                        normalize_pred(pred, &primary, allowed_outer_vars, 0)?
                    }
                };
                flatten_and_sort_and(vec![base_pred, inline_canon])?
            }
            None => base_pred,
        };
        CanonicalRefinedType::from_validated_canon_pred(base_prim, combined)
    }

    /// Canonicalize a POD struct declaration: expands every field's refinement type and
    /// normalizes all struct-level `@inv` cross-field predicates into a deterministic digest.
    pub fn resolve_struct_canonical(
        &self,
        struct_name: &str,
    ) -> Result<CanonicalPodStruct, AstError> {
        self.validate_acyclic()?;
        self.resolve_struct_canonical_validated(struct_name)
    }

    pub(crate) fn resolve_struct_canonical_validated(
        &self,
        struct_name: &str,
    ) -> Result<CanonicalPodStruct, AstError> {
        let Some(decl) = self.structs.get(struct_name) else {
            return Err(AstError::new(
                E_REFINE_UNKNOWN_ALIAS,
                format!("unknown POD struct `{struct_name}`"),
            ));
        };
        let empty = BTreeSet::new();
        let mut canon_fields = Vec::with_capacity(decl.fields.len());
        let mut field_names = BTreeSet::new();
        for f in &decl.fields {
            let ct =
                self.resolve_type_ref_canonical_validated(&f.ty, BinderRole::Param(None), &empty)?;
            field_names.insert(f.name.clone());
            canon_fields.push((f.name.clone(), ct));
        }
        let mut canon_invs = Vec::with_capacity(decl.invariants.len());
        for inv in &decl.invariants {
            // Struct-level invariants may reference `self.<field>` (normalized to `#0.<field>`)
            // or bare field names `<field>`.
            let primary = BTreeSet::new();
            let cp = normalize_pred(inv, &primary, &field_names, 0)?;
            canon_invs.push(cp);
        }
        let mut payload = Vec::new();
        payload.push(REFINE_CANON_FORMAT_VERSION);
        encode_u32_le(canon_fields.len(), "struct_fields", &mut payload)?;
        for (fname, ct) in &canon_fields {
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
            name: struct_name.to_string(),
            fields: canon_fields,
            canon_invariants: canon_invs,
            struct_type_id: RefineTypeId(digest),
        })
    }

    /// Compute Layer-2 canonical `contract_id` folding `spec_digest`, canonical parameter
    /// `refine_type_id`s, and canonical return `refine_type_id` — completely invariant to
    /// alias names (`Port` vs `TcpPort`) and conjunct reordering.
    pub fn compute_signature_contract_id(
        &self,
        sig: &RefinedFnSignature,
        spec_digest: &[u8; 32],
    ) -> Result<Blake3Hex, AstError> {
        self.validate_acyclic()?;
        let mut payload = Vec::new();
        payload.extend_from_slice(spec_digest);
        encode_u32_le(sig.params.len(), "contract_params", &mut payload)?;
        let mut outer_vars = BTreeSet::new();
        for p in &sig.params {
            let ct = self.resolve_type_ref_canonical_validated(
                &p.ty,
                BinderRole::Param(Some(p.name.as_str())),
                &outer_vars,
            )?;
            payload.extend_from_slice(ct.refine_type_id().as_bytes());
            outer_vars.insert(p.name.clone());
            if let Some(stripped) = p.name.strip_prefix('%') {
                outer_vars.insert(stripped.to_string());
            }
        }
        let ret_pred_norm = self
            .resolve_type_ref_canonical_validated(
                &sig.return_type,
                BinderRole::Return(None),
                &outer_vars,
            )?
            .refine_type_id();
        payload.extend_from_slice(ret_pred_norm.as_bytes());
        let digest = blake3_hash_domain_nul_payload(REFINE_CONTRACT_ID_DOMAIN.as_bytes(), &payload);
        Ok(Blake3Hex::from_digest_bytes(&digest))
    }
}
