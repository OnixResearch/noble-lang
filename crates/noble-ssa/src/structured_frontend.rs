#![forbid(unsafe_code)]
//! Strictly Untrusted Structured Rust-Subset -> Canonical StoreWorld `.nssa` Frontend.
//!
//! Parses a deterministic, first-order Rust-like surface syntax (`.nsrc`) and lowers it
//! into canonical `StoreWorld` `.nssa` verified end-to-end by `nssa_store_world_ir::parse_store_world_ssa`
//! (enforcing definite assignment, slot bounds, and alpha-normalized BLAKE3 identity).
//!
//! Supported surface constructs:
//! - Typed packed big-endian / little-endian wire struct views:
//!   `#[repr(packed)] struct Frame { magic: u32be, len: u16be, flags: u16be }`
//!   bound via `let hdr = Frame::view(buf, 0);` or `let mut hdr = Frame::view_mut(buf, off);`
//!   and lowered automatically to bounds-checked `buf.load_be.*` / `buf.store_be.*` / `buf.load.*` / `buf.store.*`.
//! - Precondition annotations (`@pre readable_const(buf, 64)`, `@pre writable_const(out, 64)`,
//!   `@pre readable_slice(buf, len, 4096)`, `@pre writable_table(tbl, cap, 64, 1024)`,
//!   `@pre arg_bounds(n, 0, 1024)`, `@pre has_world_token(true)`).
//! - Bounded structured loops `for i in 0..n` with inline `@invariant(...)` clauses and `break_if(cond);` / `if cond { break; }`.
//! - Direct `let x = ...;`, `let mut acc = 0;`, `if cond { ... } else { ... }`, arithmetic/bitwise/comparison
//!   expressions (`+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `~`, unary `-`).
//! - First-class `uses { ... }` effect declarations, lexical `split_mut(buf, mid) { |left, right| ... }`,
//!   and `par_split_mut(buf, mid) { |left, right| ... }` disjoint sub-slice annotations.
//!
//! Security & TCB invariants:
//! - `#![forbid(unsafe_code)]`, ZERO subprocess spawning, ZERO `#[allow(...)]`, ZERO `..` wildcards.
//! - Rejects `unsafe`, raw pointers (`*const`/`*mut`), unbounded `while`/`loop`, uninitialized vars,
//!   variable shadowing, immutable reassignment, read-only writes, out-of-bounds static struct/split accesses,
//!   frozen-parent accesses inside `split_mut`/`par_split_mut`, and trailing garbage (`E_STRUCTURED_*`).
//! - Strictly untrusted frontend: `LoweredStructuredProgram::execution_admitted() == false`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::effect_handlers::EffectCapKind;
use crate::ir::blake3_domain;
use crate::nssa_call_ir::{Blake3Hex, CalleeRegistry, LoadWidth, ScalarBinOp};
use crate::nssa_store_world_ir::{
    parse_store_world_ssa, parse_store_world_ssa_with_exact_imports, StoreWidth,
    StoreWorldSsaProgram, StoreWorldStmt,
};
use crate::os_roles::{
    ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitProductionSpec, PortableSwContract,
};
use crate::sw_merkle_bridge::hash_store_world_as_merkle_v2;

/// Canonical BLAKE3 domain tag for structured surface source digests.
pub const STRUCTURED_SOURCE_DOMAIN: &str = "noble-structured-frontend-src/v1";

/// Canonical BLAKE3 domain tag for sealed multi-worker `par_split_mut` native dispatch plans.
pub const PAR_SPLIT_NATIVE_PLAN_DOMAIN: &str = "noble-par-split-native-plan/v1";

/// Canonical BLAKE3 domain tag for unit-local helper `PortableSwContract` spec IDs.
const STRUCTURED_UNIT_SPEC_DOMAIN: &str = "noble-structured-unit-spec/v1";

/// Maximum accepted structured source size in bytes (256 KiB).
pub const MAX_STRUCTURED_SOURCE_BYTES: usize = 256 * 1024;

/// Maximum permitted tokens in a single structured source unit.
pub const MAX_STRUCTURED_TOKENS: usize = 32_768;

/// Maximum permitted control-flow / expression nesting depth.
pub const MAX_STRUCTURED_NESTING_DEPTH: usize = 64;

/// Maximum permitted packed struct definitions per unit.
pub const MAX_PACKED_STRUCTS: usize = 64;

/// Maximum permitted fields per packed struct.
pub const MAX_PACKED_STRUCT_FIELDS: usize = 64;

/// Maximum permitted wire enum definitions per unit.
pub const MAX_WIRE_ENUMS: usize = 64;

/// Maximum permitted variants per wire enum.
pub const MAX_WIRE_ENUM_VARIANTS: usize = 128;

/// Maximum permitted function declarations in a multi-function `.nsrc` unit.
pub const MAX_UNIT_FUNCTIONS: usize = 64;

/// Maximum permitted call depth during pure Rust multi-function unit evaluation.
const MAX_UNIT_EVAL_CALL_DEPTH: usize = 32;

/// Maximum loop iterations during pure Rust multi-function unit evaluation.
const MAX_UNIT_EVAL_FOR_ITERS: u64 = 1 << 20;

pub const E_STRUCTURED_SOURCE_TOO_LARGE: &str = "E_STRUCTURED_SOURCE_TOO_LARGE";
pub const E_STRUCTURED_UNSAFE_FORBIDDEN: &str = "E_STRUCTURED_UNSAFE_FORBIDDEN";
pub const E_STRUCTURED_RAW_POINTER_FORBIDDEN: &str = "E_STRUCTURED_RAW_POINTER_FORBIDDEN";
pub const E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN: &str = "E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN";
pub const E_STRUCTURED_LEX: &str = "E_STRUCTURED_LEX";
pub const E_STRUCTURED_PARSE: &str = "E_STRUCTURED_PARSE";
pub const E_STRUCTURED_TRAILING_SOURCE: &str = "E_STRUCTURED_TRAILING_SOURCE";
pub const E_STRUCTURED_SHADOWING: &str = "E_STRUCTURED_SHADOWING";
pub const E_STRUCTURED_UNINIT_VAR: &str = "E_STRUCTURED_UNINIT_VAR";
pub const E_STRUCTURED_IMMUTABLE_ASSIGN: &str = "E_STRUCTURED_IMMUTABLE_ASSIGN";
pub const E_STRUCTURED_RO_WRITE: &str = "E_STRUCTURED_RO_WRITE";
pub const E_STRUCTURED_BOUNDS_OOB: &str = "E_STRUCTURED_BOUNDS_OOB";
pub const E_STRUCTURED_PARENT_FROZEN: &str = "E_STRUCTURED_PARENT_FROZEN";
pub const E_STRUCTURED_LOOP_MUTATION: &str = "E_STRUCTURED_LOOP_MUTATION";
pub const E_STRUCTURED_BREAK_OUTSIDE_LOOP: &str = "E_STRUCTURED_BREAK_OUTSIDE_LOOP";
pub const E_STRUCTURED_NONTERMINAL_RETURN: &str = "E_STRUCTURED_NONTERMINAL_RETURN";
pub const E_STRUCTURED_UNREACHABLE_AFTER_RETURN: &str = "E_STRUCTURED_UNREACHABLE_AFTER_RETURN";
pub const E_STRUCTURED_MISSING_RETURN: &str = "E_STRUCTURED_MISSING_RETURN";
pub const E_STRUCTURED_NESTING_TOO_DEEP: &str = "E_STRUCTURED_NESTING_TOO_DEEP";
pub const E_STRUCTURED_UNKNOWN_STRUCT: &str = "E_STRUCTURED_UNKNOWN_STRUCT";
pub const E_STRUCTURED_UNKNOWN_FIELD: &str = "E_STRUCTURED_UNKNOWN_FIELD";
pub const E_STRUCTURED_INVALID_EFFECT: &str = "E_STRUCTURED_INVALID_EFFECT";
pub const E_STRUCTURED_NSSA_VERIFY: &str = "E_STRUCTURED_NSSA_VERIFY";
pub const E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT: &str =
    "E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT";
pub const E_STRUCTURED_NONEXHAUSTIVE_MATCH: &str = "E_STRUCTURED_NONEXHAUSTIVE_MATCH";
pub const E_STRUCTURED_UNKNOWN_ENUM: &str = "E_STRUCTURED_UNKNOWN_ENUM";
pub const E_STRUCTURED_UNKNOWN_VARIANT: &str = "E_STRUCTURED_UNKNOWN_VARIANT";
pub const E_STRUCTURED_DUPLICATE_MATCH_ARM: &str = "E_STRUCTURED_DUPLICATE_MATCH_ARM";
pub const E_STRUCTURED_RECURSION_FORBIDDEN: &str = "E_STRUCTURED_RECURSION_FORBIDDEN";
pub const E_STRUCTURED_UNKNOWN_FUNCTION: &str = "E_STRUCTURED_UNKNOWN_FUNCTION";
pub const E_STRUCTURED_ARITY_MISMATCH: &str = "E_STRUCTURED_ARITY_MISMATCH";
pub const E_STRUCTURED_PAR_BRANCH_ESCAPE: &str = "E_STRUCTURED_PAR_BRANCH_ESCAPE";
pub const E_STRUCTURED_MISSING_PAR_SPLIT: &str = "E_STRUCTURED_MISSING_PAR_SPLIT";

/// Structured fail-closed error returned by the Rust-subset frontend.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredError {
    code: &'static str,
    message: String,
    line: usize,
    col: usize,
}

impl StructuredError {
    fn new(code: &'static str, message: impl Into<String>, line: usize, col: usize) -> Self {
        Self {
            code,
            message: message.into(),
            line,
            col,
        }
    }

    pub const fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub const fn line(&self) -> usize {
        self.line
    }

    pub const fn col(&self) -> usize {
        self.col
    }
}

impl fmt::Display for StructuredError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (line {}, col {}): {}",
            self.code, self.line, self.col, self.message
        )
    }
}

impl std::error::Error for StructuredError {}

/// Source-span entry mapping an emitted `.nssa` line back to structured surface source coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSpan {
    pub nssa_line: usize,
    pub src_line: usize,
    pub src_col: usize,
    pub kind: String,
}

/// Wire scalar field type inside a `#[repr(packed)]` view struct.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireFieldType {
    U8,
    U16Be,
    U32Be,
    U64Be,
    U16Le,
    U32Le,
    U64Le,
}

impl WireFieldType {
    pub fn parse(ident: &str) -> Option<Self> {
        match ident {
            "u8" => Some(Self::U8),
            "u16be" => Some(Self::U16Be),
            "u32be" => Some(Self::U32Be),
            "u64be" => Some(Self::U64Be),
            "u16le" | "u16" => Some(Self::U16Le),
            "u32le" | "u32" => Some(Self::U32Le),
            "u64le" | "u64" => Some(Self::U64Le),
            _ => None,
        }
    }

    pub const fn byte_len(self) -> u64 {
        match self {
            Self::U8 => 1,
            Self::U16Be | Self::U16Le => 2,
            Self::U32Be | Self::U32Le => 4,
            Self::U64Be | Self::U64Le => 8,
        }
    }

    pub const fn is_be(self) -> bool {
        match self {
            Self::U16Be | Self::U32Be | Self::U64Be => true,
            Self::U8 | Self::U16Le | Self::U32Le | Self::U64Le => false,
        }
    }

    pub const fn nssa_load_op(self) -> &'static str {
        match self {
            Self::U8 => "buf.load.u8",
            Self::U16Be => "buf.load_be.u16",
            Self::U32Be => "buf.load_be.u32",
            Self::U64Be => "buf.load_be.u64",
            Self::U16Le => "buf.load.u16",
            Self::U32Le => "buf.load.u32",
            Self::U64Le => "buf.load.u64",
        }
    }

    pub const fn nssa_store_op(self) -> &'static str {
        match self {
            Self::U8 => "buf.store.u8",
            Self::U16Be => "buf.store_be.u16",
            Self::U32Be => "buf.store_be.u32",
            Self::U64Be => "buf.store_be.u64",
            Self::U16Le => "buf.store.u16",
            Self::U32Le => "buf.store.u32",
            Self::U64Le => "buf.store.u64",
        }
    }
}

/// One field inside a `#[repr(packed)]` wire struct definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedStructField {
    pub name: String,
    pub ty: WireFieldType,
    pub offset: u64,
}

/// Validated `#[repr(packed)]` wire struct layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedStructDef {
    pub name: String,
    pub fields: Vec<PackedStructField>,
    pub total_bytes: u64,
}

impl PackedStructDef {
    pub fn field(&self, name: &str) -> Option<&PackedStructField> {
        self.fields.iter().find(|f| f.name == name)
    }
}

/// One variant inside a tagged wire `enum` definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireEnumVariant {
    pub name: String,
    pub discriminant: i64,
}

/// Validated tagged wire `enum` with strictly unique `i64` discriminants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireEnumDef {
    pub name: String,
    pub variants: Vec<WireEnumVariant>,
}

impl WireEnumDef {
    pub fn variant(&self, name: &str) -> Option<&WireEnumVariant> {
        self.variants.iter().find(|v| v.name == name)
    }
}

/// Behavioral contract annotation kind (`@pre`/`@requires` vs `@post`/`@ensures`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructuredContractKind {
    Pre,
    Post,
}

/// Captured behavioral `@pre(...)` / `@post(...)` contract clause on a structured `.nsrc` fn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredContractClause {
    pub kind: StructuredContractKind,
    pub clause: String,
    pub src_line: usize,
    pub src_col: usize,
}

/// Captured `@invariant(...)` clause attached to a structured `for i in 0..n` loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredLoopInvariant {
    pub loop_index: usize,
    pub iter_var: String,
    pub bound_expr: String,
    pub clause: String,
    pub src_line: usize,
}

/// Disjoint lexical split annotation kind (`split_mut` vs `par_split_mut`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitAnnotationKind {
    SplitMut,
    ParSplitMut,
}

/// Disjoint split-borrow metadata discharged during structured lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisjointSplitAnnotation {
    pub kind: SplitAnnotationKind,
    pub parent_buf: String,
    pub split_offset: u64,
    pub left_name: String,
    pub right_name: String,
    pub left_offset: u64,
    pub left_len: u64,
    pub right_offset: u64,
    pub right_len: u64,
    pub src_line: usize,
}

/// Sealed lowered structured program minted SOLELY by [`lower_structured_to_nssa`] or
/// [`lower_structured_unit_to_nssa`].
///
/// All fields are strictly private (zero `pub fn new()`, zero `Default`, zero `Deserialize`) so
/// external callers cannot forge an unverified `nssa_source` / `ssa_blake3` pairing:
///
/// ```compile_fail,E0451
/// use noble_ssa::nssa_call_ir::Blake3Hex;
/// use noble_ssa::structured_frontend::LoweredStructuredProgram;
///
/// fn forge(h: Blake3Hex) -> LoweredStructuredProgram {
///     LoweredStructuredProgram {
///         fn_name: String::from("forged"),
///         param_names: Vec::new(),
///         nssa_source: String::new(),
///         ssa_blake3: h.clone(),
///         merkle_blake3: h.clone(),
///         structured_source_blake3: h,
///         source_spans: Vec::new(),
///         packed_structs: Vec::new(),
///         wire_enums: Vec::new(),
///         declared_effects: Vec::new(),
///         contract_clauses: Vec::new(),
///         loop_invariants: Vec::new(),
///         split_annotations: Vec::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredStructuredProgram {
    fn_name: String,
    param_names: Vec<String>,
    nssa_source: String,
    ssa_blake3: Blake3Hex,
    merkle_blake3: Blake3Hex,
    structured_source_blake3: Blake3Hex,
    source_spans: Vec<SourceSpan>,
    packed_structs: Vec<PackedStructDef>,
    wire_enums: Vec<WireEnumDef>,
    declared_effects: Vec<String>,
    contract_clauses: Vec<StructuredContractClause>,
    loop_invariants: Vec<StructuredLoopInvariant>,
    split_annotations: Vec<DisjointSplitAnnotation>,
}

impl LoweredStructuredProgram {
    /// Function identifier declared in the structured source.
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    /// Declared parameter identifiers in positional order.
    pub fn param_names(&self) -> &[String] {
        &self.param_names
    }

    /// Emitted canonical StoreWorld `.nssa` source, verified by `parse_store_world_ssa`.
    pub fn nssa_source(&self) -> &str {
        &self.nssa_source
    }

    /// Alpha-normalized `StoreWorld` SSA BLAKE3 digest (`noble-pcc-store-world-ssa/v1`).
    pub fn ssa_blake3(&self) -> &Blake3Hex {
        &self.ssa_blake3
    }

    /// Unified `noble-merkle-ssa/v1` (`store_world_v2`) alpha-normalized Merkle digest.
    pub fn merkle_blake3(&self) -> &Blake3Hex {
        &self.merkle_blake3
    }

    /// Domain-separated BLAKE3 digest of the raw structured surface source.
    pub fn structured_source_blake3(&self) -> &Blake3Hex {
        &self.structured_source_blake3
    }

    /// Line-level map from emitted `.nssa` lines back to structured source coordinates.
    pub fn source_spans(&self) -> &[SourceSpan] {
        &self.source_spans
    }

    /// Validated `#[repr(packed)]` wire struct layouts declared in this unit.
    pub fn packed_structs(&self) -> &[PackedStructDef] {
        &self.packed_structs
    }

    /// Validated tagged wire `enum` definitions declared in this unit.
    pub fn wire_enums(&self) -> &[WireEnumDef] {
        &self.wire_enums
    }

    /// First-class `uses { ... }` effects declared on the function.
    pub fn declared_effects(&self) -> &[String] {
        &self.declared_effects
    }

    /// Captured behavioral `@pre(...)` / `@post(...)` contract clauses declared on the function.
    pub fn contract_clauses(&self) -> &[StructuredContractClause] {
        &self.contract_clauses
    }

    /// Captured `@invariant(...)` clauses attached to bounded `for` loops.
    pub fn loop_invariants(&self) -> &[StructuredLoopInvariant] {
        &self.loop_invariants
    }

    /// Discharged lexical `split_mut` / `par_split_mut` disjoint partition annotations.
    pub fn split_annotations(&self) -> &[DisjointSplitAnnotation] {
        &self.split_annotations
    }

    /// Honest boundary: untrusted frontend lowering NEVER admits native execution.
    pub const fn execution_admitted(&self) -> bool {
        false
    }

    /// Honest boundary: untrusted frontend lowering NEVER mints a proof admission.
    pub const fn admitted(&self) -> bool {
        false
    }
}

/// Sealed multi-function `.nsrc` compilation unit minted SOLELY by
/// [`lower_structured_unit_to_nssa`].
///
/// Functions are verified acyclic (rejecting self/mutual recursion via
/// `E_STRUCTURED_RECURSION_FORBIDDEN`) and ordered topologically (callees before callers)
/// with exact `SwImportId` bindings for every `call_sw`.
///
/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use noble_ssa::nssa_call_ir::Blake3Hex;
/// use noble_ssa::os_roles::ExactImportCatalog;
/// use noble_ssa::structured_frontend::LoweredStructuredUnit;
///
/// fn forge(h: Blake3Hex) -> LoweredStructuredUnit {
///     LoweredStructuredUnit {
///         entrypoint: String::from("main"),
///         topological_order: Vec::new(),
///         functions: Vec::new(),
///         import_ids: BTreeMap::new(),
///         import_catalog: ExactImportCatalog::new(),
///         packed_structs: Vec::new(),
///         wire_enums: Vec::new(),
///         structured_source_blake3: h,
///     }
/// }
/// ```
#[derive(Clone, Debug)]
pub struct LoweredStructuredUnit {
    entrypoint: String,
    topological_order: Vec<String>,
    functions: Vec<LoweredStructuredProgram>,
    import_ids: BTreeMap<String, Blake3Hex>,
    import_catalog: ExactImportCatalog,
    packed_structs: Vec<PackedStructDef>,
    wire_enums: Vec<WireEnumDef>,
    structured_source_blake3: Blake3Hex,
}

impl LoweredStructuredUnit {
    pub fn entrypoint(&self) -> &str {
        &self.entrypoint
    }

    pub fn topological_order(&self) -> &[String] {
        &self.topological_order
    }

    pub fn functions(&self) -> &[LoweredStructuredProgram] {
        &self.functions
    }

    pub fn function(&self, name: &str) -> Option<&LoweredStructuredProgram> {
        self.functions.iter().find(|f| f.fn_name == name)
    }

    pub fn entrypoint_program(&self) -> Option<&LoweredStructuredProgram> {
        self.function(&self.entrypoint)
    }

    pub fn import_id(&self, fn_name: &str) -> Option<&Blake3Hex> {
        self.import_ids.get(fn_name)
    }

    pub fn import_ids(&self) -> &BTreeMap<String, Blake3Hex> {
        &self.import_ids
    }

    pub fn import_catalog(&self) -> &ExactImportCatalog {
        &self.import_catalog
    }

    pub fn packed_structs(&self) -> &[PackedStructDef] {
        &self.packed_structs
    }

    pub fn wire_enums(&self) -> &[WireEnumDef] {
        &self.wire_enums
    }

    pub fn structured_source_blake3(&self) -> &Blake3Hex {
        &self.structured_source_blake3
    }

    pub const fn execution_admitted(&self) -> bool {
        false
    }

    pub const fn admitted(&self) -> bool {
        false
    }
}

/// Sealed two-worker native `par_split_mut` dispatch plan minted SOLELY by
/// [`lower_par_split_mut_native_plan`].
///
/// External callers cannot forge disjoint worker `.nssa` entrypoints or partition bounds:
///
/// ```compile_fail,E0451
/// use noble_ssa::nssa_call_ir::Blake3Hex;
/// use noble_ssa::structured_frontend::ParSplitNativeDispatchPlan;
///
/// fn forge(h: Blake3Hex) -> ParSplitNativeDispatchPlan {
///     ParSplitNativeDispatchPlan {
///         fn_name: String::from("forged"),
///         parent_buf: String::from("buf"),
///         total_len: 64,
///         split_offset: 32,
///         left_name: String::from("left"),
///         right_name: String::from("right"),
///         left_offset: 0,
///         left_len: 32,
///         right_offset: 32,
///         right_len: 32,
///         captured_scalar_params: Vec::new(),
///         left_worker_fn: String::from("l"),
///         right_worker_fn: String::from("r"),
///         left_worker_nssa: String::new(),
///         right_worker_nssa: String::new(),
///         left_ssa_blake3: h.clone(),
///         right_ssa_blake3: h.clone(),
///         left_merkle_blake3: h.clone(),
///         right_merkle_blake3: h.clone(),
///         plan_blake3: h.clone(),
///         structured_source_blake3: h,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParSplitNativeDispatchPlan {
    fn_name: String,
    parent_buf: String,
    total_len: u64,
    split_offset: u64,
    left_name: String,
    right_name: String,
    left_offset: u64,
    left_len: u64,
    right_offset: u64,
    right_len: u64,
    captured_scalar_params: Vec<String>,
    left_worker_fn: String,
    right_worker_fn: String,
    left_worker_nssa: String,
    right_worker_nssa: String,
    left_ssa_blake3: Blake3Hex,
    right_ssa_blake3: Blake3Hex,
    left_merkle_blake3: Blake3Hex,
    right_merkle_blake3: Blake3Hex,
    plan_blake3: Blake3Hex,
    structured_source_blake3: Blake3Hex,
}

impl ParSplitNativeDispatchPlan {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn parent_buf(&self) -> &str {
        &self.parent_buf
    }

    pub const fn total_len(&self) -> u64 {
        self.total_len
    }

    pub const fn split_offset(&self) -> u64 {
        self.split_offset
    }

    pub fn left_name(&self) -> &str {
        &self.left_name
    }

    pub fn right_name(&self) -> &str {
        &self.right_name
    }

    pub const fn left_offset(&self) -> u64 {
        self.left_offset
    }

    pub const fn left_len(&self) -> u64 {
        self.left_len
    }

    pub const fn right_offset(&self) -> u64 {
        self.right_offset
    }

    pub const fn right_len(&self) -> u64 {
        self.right_len
    }

    pub fn captured_scalar_params(&self) -> &[String] {
        &self.captured_scalar_params
    }

    pub fn left_worker_fn(&self) -> &str {
        &self.left_worker_fn
    }

    pub fn right_worker_fn(&self) -> &str {
        &self.right_worker_fn
    }

    pub fn left_worker_nssa(&self) -> &str {
        &self.left_worker_nssa
    }

    pub fn right_worker_nssa(&self) -> &str {
        &self.right_worker_nssa
    }

    pub fn left_ssa_blake3(&self) -> &Blake3Hex {
        &self.left_ssa_blake3
    }

    pub fn right_ssa_blake3(&self) -> &Blake3Hex {
        &self.right_ssa_blake3
    }

    pub fn left_merkle_blake3(&self) -> &Blake3Hex {
        &self.left_merkle_blake3
    }

    pub fn right_merkle_blake3(&self) -> &Blake3Hex {
        &self.right_merkle_blake3
    }

    pub fn plan_blake3(&self) -> &Blake3Hex {
        &self.plan_blake3
    }

    pub fn structured_source_blake3(&self) -> &Blake3Hex {
        &self.structured_source_blake3
    }

    pub const fn execution_admitted(&self) -> bool {
        false
    }

    pub const fn admitted(&self) -> bool {
        false
    }
}

// ============================================================================
// Lexer (zero-unsafe, UTF-8 safe, line/col spans, immediate forbidden-construct checks)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokKind {
    Ident(String),
    Int(u64),
    At,
    Hash,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonColon,
    Semi,
    Dot,
    DotDot,
    Arrow,
    FatArrow,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Bang,
    Tilde,
    Shl,
    Shr,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    PlusEq,
    MinusEq,
    XorEq,
    OrEq,
    AndEq,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token {
    kind: TokKind,
    line: usize,
    col: usize,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn parse_int_literal(raw: &str, line: usize, col: usize) -> Result<u64, StructuredError> {
    let cleaned = raw.replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        if hex.is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_LEX,
                format!("empty hex integer literal `{raw}`"),
                line,
                col,
            ));
        }
        u64::from_str_radix(hex, 16).map_err(|_| {
            StructuredError::new(
                E_STRUCTURED_LEX,
                format!("invalid u64 hex literal `{raw}`"),
                line,
                col,
            )
        })
    } else {
        cleaned.parse::<u64>().map_err(|_| {
            StructuredError::new(
                E_STRUCTURED_LEX,
                format!("invalid u64 integer literal `{raw}`"),
                line,
                col,
            )
        })
    }
}

fn lex_structured(src: &str) -> Result<Vec<Token>, StructuredError> {
    if src.len() > MAX_STRUCTURED_SOURCE_BYTES {
        return Err(StructuredError::new(
            E_STRUCTURED_SOURCE_TOO_LARGE,
            format!(
                "source size {} exceeds maximum {} bytes",
                src.len(),
                MAX_STRUCTURED_SOURCE_BYTES
            ),
            1,
            1,
        ));
    }
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            col += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start_line = line;
            let start_col = col;
            i += 2;
            col += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                i += 1;
            }
            if !closed {
                return Err(StructuredError::new(
                    E_STRUCTURED_LEX,
                    "unterminated block comment `/*`",
                    start_line,
                    start_col,
                ));
            }
            continue;
        }

        if tokens.len() >= MAX_STRUCTURED_TOKENS {
            return Err(StructuredError::new(
                E_STRUCTURED_LEX,
                format!("token count exceeds cap {MAX_STRUCTURED_TOKENS}"),
                line,
                col,
            ));
        }

        let start_col = col;
        if is_ident_start(b) {
            let start = i;
            while i < bytes.len() && is_ident_cont(bytes[i]) {
                i += 1;
                col += 1;
            }
            let ident = &src[start..i];
            match ident {
                "unsafe" => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_UNSAFE_FORBIDDEN,
                        "`unsafe` is strictly forbidden in Noble structured frontend",
                        line,
                        start_col,
                    ));
                }
                "while" | "loop" => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN,
                        format!(
                            "unbounded `{ident}` loop is forbidden; use bounded `for i in 0..n`"
                        ),
                        line,
                        start_col,
                    ));
                }
                _ => {}
            }
            tokens.push(Token {
                kind: TokKind::Ident(ident.to_string()),
                line,
                col: start_col,
            });
            continue;
        }

        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                col += 2;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
            } else {
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
            }
            let val = parse_int_literal(&src[start..i], line, start_col)?;
            tokens.push(Token {
                kind: TokKind::Int(val),
                line,
                col: start_col,
            });
            continue;
        }

        let next = bytes.get(i + 1).copied();
        let (kind, advance) = match (b, next) {
            (b':', Some(b':')) => (TokKind::ColonColon, 2),
            (b'.', Some(b'.')) => (TokKind::DotDot, 2),
            (b'-', Some(b'>')) => (TokKind::Arrow, 2),
            (b'=', Some(b'>')) => (TokKind::FatArrow, 2),
            (b'<', Some(b'<')) => (TokKind::Shl, 2),
            (b'>', Some(b'>')) => (TokKind::Shr, 2),
            (b'=', Some(b'=')) => (TokKind::EqEq, 2),
            (b'!', Some(b'=')) => (TokKind::Ne, 2),
            (b'<', Some(b'=')) => (TokKind::Le, 2),
            (b'>', Some(b'=')) => (TokKind::Ge, 2),
            (b'+', Some(b'=')) => (TokKind::PlusEq, 2),
            (b'-', Some(b'=')) => (TokKind::MinusEq, 2),
            (b'^', Some(b'=')) => (TokKind::XorEq, 2),
            (b'|', Some(b'=')) => (TokKind::OrEq, 2),
            (b'&', Some(b'=')) => (TokKind::AndEq, 2),
            (b'@', _) => (TokKind::At, 1),
            (b'#', _) => (TokKind::Hash, 1),
            (b'(', _) => (TokKind::LParen, 1),
            (b')', _) => (TokKind::RParen, 1),
            (b'{', _) => (TokKind::LBrace, 1),
            (b'}', _) => (TokKind::RBrace, 1),
            (b'[', _) => (TokKind::LBracket, 1),
            (b']', _) => (TokKind::RBracket, 1),
            (b',', _) => (TokKind::Comma, 1),
            (b':', _) => (TokKind::Colon, 1),
            (b';', _) => (TokKind::Semi, 1),
            (b'.', _) => (TokKind::Dot, 1),
            (b'+', _) => (TokKind::Plus, 1),
            (b'-', _) => (TokKind::Minus, 1),
            (b'*', _) => (TokKind::Star, 1),
            (b'&', _) => (TokKind::Amp, 1),
            (b'|', _) => (TokKind::Pipe, 1),
            (b'^', _) => (TokKind::Caret, 1),
            (b'!', _) => (TokKind::Bang, 1),
            (b'~', _) => (TokKind::Tilde, 1),
            (b'=', _) => (TokKind::Eq, 1),
            (b'<', _) => (TokKind::Lt, 1),
            (b'>', _) => (TokKind::Gt, 1),
            _ => {
                let ch = src[i..].chars().next().unwrap_or('?');
                return Err(StructuredError::new(
                    E_STRUCTURED_LEX,
                    format!("unexpected character `{ch}`"),
                    line,
                    start_col,
                ));
            }
        };
        i += advance;
        col += advance;
        tokens.push(Token {
            kind,
            line,
            col: start_col,
        });
    }

    // Immediate post-lex pass catching raw pointer types `*const` / `*mut` anywhere.
    for pair in tokens.windows(2) {
        if pair[0].kind == TokKind::Star {
            if let TokKind::Ident(ref kw) = pair[1].kind {
                if kw == "const" || kw == "mut" {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RAW_POINTER_FORBIDDEN,
                        format!(
                            "raw pointer `*{kw}` is strictly forbidden; use `&[u8]` / `&mut [u8]` buffer parameters"
                        ),
                        pair[0].line,
                        pair[0].col,
                    ));
                }
            }
        }
    }

    Ok(tokens)
}

// ============================================================================
// AST Representation
// ============================================================================

#[derive(Clone, Debug)]
enum ArgRef {
    Index(usize),
    Name(String),
}

#[derive(Clone, Debug)]
enum PreClause {
    ReadableConst {
        arg: ArgRef,
        bytes: u64,
        line: usize,
        col: usize,
    },
    WritableConst {
        arg: ArgRef,
        bytes: u64,
        line: usize,
        col: usize,
    },
    ReadableSlice {
        ptr_arg: ArgRef,
        len_arg: ArgRef,
        max_len: u64,
        line: usize,
        col: usize,
    },
    WritableTable {
        ptr_arg: ArgRef,
        cap_arg: ArgRef,
        stride: u64,
        max_cap: u64,
        line: usize,
        col: usize,
    },
    ArgBounds {
        arg: ArgRef,
        lo: u64,
        hi: u64,
        line: usize,
        col: usize,
    },
    HasWorldToken {
        value: bool,
        line: usize,
        col: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamKind {
    BufRo,
    BufMut,
    Scalar,
}

#[derive(Clone, Debug)]
struct FnParam {
    name: String,
    kind: ParamKind,
    line: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BinOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
}

impl BinOp {
    const fn nssa_op(self) -> &'static str {
        match self {
            Self::Add => "i64.add",
            Self::Sub => "i64.sub",
            Self::Mul => "i64.mul",
            Self::Band => "i64.and",
            Self::Bor => "i64.or",
            Self::Bxor => "i64.xor",
            Self::Shl => "i64.shl",
            Self::Shr => "i64.shr",
            Self::Eq => "i64.eq",
            Self::Ne => "i64.ne",
            Self::Ult => "i64.ult",
            Self::Ule => "i64.ule",
            Self::Ugt => "i64.ugt",
            Self::Uge => "i64.uge",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnaryOp {
    LogicalNot,
    BitNot,
    Neg,
}

#[derive(Clone, Debug)]
enum Expr {
    Int(u64, usize, usize),
    Var(String, usize, usize),
    FieldRead {
        view: String,
        field: String,
        line: usize,
        col: usize,
    },
    BufLoad {
        buf: String,
        ty: WireFieldType,
        offset: Box<Expr>,
        line: usize,
        col: usize,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        line: usize,
        col: usize,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        line: usize,
        col: usize,
    },
    SignedCmp {
        is_le: bool,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        line: usize,
        col: usize,
    },
    EnumVariant {
        enum_name: String,
        variant_name: String,
        line: usize,
        col: usize,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
        line: usize,
        col: usize,
    },
}

impl Expr {
    fn span(&self) -> (usize, usize) {
        match self {
            Self::Int(_, l, c)
            | Self::Var(_, l, c)
            | Self::FieldRead {
                view: _,
                field: _,
                line: l,
                col: c,
            }
            | Self::BufLoad {
                buf: _,
                ty: _,
                offset: _,
                line: l,
                col: c,
            }
            | Self::Unary {
                op: _,
                expr: _,
                line: l,
                col: c,
            }
            | Self::Binary {
                op: _,
                lhs: _,
                rhs: _,
                line: l,
                col: c,
            }
            | Self::SignedCmp {
                is_le: _,
                lhs: _,
                rhs: _,
                line: l,
                col: c,
            }
            | Self::EnumVariant {
                enum_name: _,
                variant_name: _,
                line: l,
                col: c,
            }
            | Self::Call {
                callee: _,
                args: _,
                line: l,
                col: c,
            } => (*l, *c),
        }
    }
}

#[derive(Clone, Debug)]
enum MatchPattern {
    EnumVariant {
        enum_name: String,
        variant_name: String,
        line: usize,
        col: usize,
    },
    Int {
        value: i64,
        line: usize,
        col: usize,
    },
    Wildcard {
        line: usize,
        col: usize,
    },
}

#[derive(Clone, Debug)]
struct MatchArm {
    pattern: MatchPattern,
    body: Vec<Stmt>,
    line: usize,
    col: usize,
}

#[derive(Clone, Debug)]
enum Stmt {
    LetScalar {
        name: String,
        mutable: bool,
        init: Expr,
        line: usize,
        col: usize,
    },
    LetStructView {
        name: String,
        mutable: bool,
        struct_name: String,
        buf_name: String,
        offset: Expr,
        line: usize,
        col: usize,
    },
    AssignScalar {
        name: String,
        expr: Expr,
        line: usize,
        col: usize,
    },
    FieldWrite {
        view: String,
        field: String,
        val: Expr,
        line: usize,
        col: usize,
    },
    BufStore {
        buf: String,
        ty: WireFieldType,
        offset: Expr,
        val: Expr,
        line: usize,
        col: usize,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        line: usize,
        col: usize,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
        line: usize,
        col: usize,
    },
    For {
        iter_var: String,
        bound: Expr,
        bound_text: String,
        invariants: Vec<(String, usize)>,
        body: Vec<Stmt>,
        line: usize,
        col: usize,
    },
    Split {
        kind: SplitAnnotationKind,
        parent_buf: String,
        split_offset: u64,
        left_name: String,
        right_name: String,
        body: Vec<Stmt>,
        line: usize,
        col: usize,
    },
    CallDiscard {
        callee: String,
        args: Vec<Expr>,
        line: usize,
        col: usize,
    },
    Break {
        cond: Option<Expr>,
        line: usize,
        col: usize,
    },
    Return {
        expr: Expr,
        line: usize,
        col: usize,
    },
}

#[derive(Clone, Debug)]
struct ParsedFn {
    pre_clauses: Vec<PreClause>,
    contract_clauses: Vec<StructuredContractClause>,
    fn_name: String,
    params: Vec<FnParam>,
    declared_effects: Vec<String>,
    body: Vec<Stmt>,
    line: usize,
    col: usize,
}

struct ParsedMultiUnit {
    packed_structs: Vec<PackedStructDef>,
    wire_enums: Vec<WireEnumDef>,
    functions: Vec<ParsedFn>,
}

// ============================================================================
// Recursive-Descent Parser
// ============================================================================

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            depth: 0,
        }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn peek_n(&self, offset: usize) -> Option<&Token> {
        self.tokens.get(self.pos.saturating_add(offset))
    }

    fn eof_span(&self) -> (usize, usize) {
        self.tokens
            .last()
            .map(|t| (t.line, t.col))
            .unwrap_or((1, 1))
    }

    fn bump(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos).cloned()?;
        self.pos += 1;
        Some(tok)
    }

    fn expect(&mut self, expected: &TokKind, desc: &str) -> Result<Token, StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected EOF, expected {desc}"),
                l,
                c,
            ));
        };
        if &tok.kind != expected {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected {desc}, got `{:?}`", tok.kind),
                tok.line,
                tok.col,
            ));
        }
        Ok(tok)
    }

    fn expect_ident(&mut self, desc: &str) -> Result<(String, usize, usize), StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected EOF, expected {desc}"),
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Ident(s) => Ok((s, tok.line, tok.col)),
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected {desc}, got `{other:?}`"),
                tok.line,
                tok.col,
            )),
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(usize, usize), StructuredError> {
        let (ident, line, col) = self.expect_ident(kw)?;
        if ident != kw {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected keyword `{kw}`, got `{ident}`"),
                line,
                col,
            ));
        }
        Ok((line, col))
    }

    fn expect_int(&mut self, desc: &str) -> Result<(u64, usize, usize), StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected EOF, expected {desc}"),
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Int(v) => Ok((v, tok.line, tok.col)),
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected {desc}, got `{other:?}`"),
                tok.line,
                tok.col,
            )),
        }
    }

    fn is_ident(&self, kw: &str) -> bool {
        matches!(self.peek().map(|t| &t.kind), Some(TokKind::Ident(s)) if s == kw)
    }

    fn enter_depth(&mut self, line: usize, col: usize) -> Result<(), StructuredError> {
        if self.depth >= MAX_STRUCTURED_NESTING_DEPTH {
            return Err(StructuredError::new(
                E_STRUCTURED_NESTING_TOO_DEEP,
                format!("nesting depth exceeds cap {MAX_STRUCTURED_NESTING_DEPTH}"),
                line,
                col,
            ));
        }
        self.depth += 1;
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn parse_signed_i64_literal(
        &mut self,
        desc: &str,
    ) -> Result<(i64, usize, usize), StructuredError> {
        let neg = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Minus)) {
            let Some(m) = self.bump() else {
                let (l, c) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unexpected EOF, expected {desc}"),
                    l,
                    c,
                ));
            };
            Some((m.line, m.col))
        } else {
            None
        };
        let (mag, il, ic) = self.expect_int(desc)?;
        let (line, col) = neg.unwrap_or((il, ic));
        if neg.is_some() {
            const I64_MIN_MAG: u64 = 9_223_372_036_854_775_808;
            if mag > I64_MIN_MAG {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("signed i64 literal `-{mag}` underflows i64::MIN"),
                    line,
                    col,
                ));
            }
            let val = if mag == I64_MIN_MAG {
                i64::MIN
            } else {
                let pos = i64::try_from(mag).map_err(|_| {
                    StructuredError::new(E_STRUCTURED_PARSE, "i64 conversion overflow", line, col)
                })?;
                -pos
            };
            Ok((val, line, col))
        } else {
            let val = i64::try_from(mag).map_err(|_| {
                StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("signed i64 literal `{mag}` overflows i64::MAX"),
                    line,
                    col,
                )
            })?;
            Ok((val, line, col))
        }
    }

    fn parse_multi_unit(
        &mut self,
        allow_multiple_fns: bool,
    ) -> Result<ParsedMultiUnit, StructuredError> {
        let mut packed_structs = Vec::new();
        let mut seen_structs = BTreeSet::new();
        let mut wire_enums = Vec::new();
        let mut seen_enums = BTreeSet::new();
        let mut functions = Vec::new();
        let mut seen_fns = BTreeSet::new();
        let mut pending_pre: Vec<PreClause> = Vec::new();
        let mut pending_contracts: Vec<StructuredContractClause> = Vec::new();

        while let Some(tok) = self.peek().cloned() {
            match &tok.kind {
                TokKind::Hash => {
                    if !pending_pre.is_empty() || !pending_contracts.is_empty() {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            "`@pre`/`@post` annotations must immediately precede a `fn` declaration",
                            tok.line,
                            tok.col,
                        ));
                    }
                    if packed_structs.len() >= MAX_PACKED_STRUCTS {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("packed struct count exceeds cap {MAX_PACKED_STRUCTS}"),
                            tok.line,
                            tok.col,
                        ));
                    }
                    let def = self.parse_packed_struct()?;
                    if !seen_structs.insert(def.name.clone()) || seen_enums.contains(&def.name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("duplicate type definition `{}`", def.name),
                            tok.line,
                            tok.col,
                        ));
                    }
                    packed_structs.push(def);
                }
                TokKind::Ident(s) if s == "enum" => {
                    if !pending_pre.is_empty() || !pending_contracts.is_empty() {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            "`@pre`/`@post` annotations must immediately precede a `fn` declaration",
                            tok.line,
                            tok.col,
                        ));
                    }
                    if wire_enums.len() >= MAX_WIRE_ENUMS {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("wire enum count exceeds cap {MAX_WIRE_ENUMS}"),
                            tok.line,
                            tok.col,
                        ));
                    }
                    let def = self.parse_wire_enum()?;
                    if !seen_enums.insert(def.name.clone()) || seen_structs.contains(&def.name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("duplicate type definition `{}`", def.name),
                            tok.line,
                            tok.col,
                        ));
                    }
                    wire_enums.push(def);
                }
                TokKind::At => {
                    self.parse_fn_annotation(&mut pending_pre, &mut pending_contracts)?;
                }
                TokKind::Ident(s) if s == "fn" => {
                    if functions.len() >= MAX_UNIT_FUNCTIONS {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("function count exceeds cap {MAX_UNIT_FUNCTIONS}"),
                            tok.line,
                            tok.col,
                        ));
                    }
                    let pre_clauses = std::mem::take(&mut pending_pre);
                    let contract_clauses = std::mem::take(&mut pending_contracts);
                    let func = self.parse_fn_decl(pre_clauses, contract_clauses)?;
                    if !seen_fns.insert(func.fn_name.clone()) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("duplicate function declaration `{}`", func.fn_name),
                            func.line,
                            func.col,
                        ));
                    }
                    functions.push(func);
                    if !allow_multiple_fns {
                        break;
                    }
                }
                other => {
                    if !functions.is_empty() {
                        return Err(StructuredError::new(
                            E_STRUCTURED_TRAILING_SOURCE,
                            format!("unexpected trailing token `{other:?}` after function body"),
                            tok.line,
                            tok.col,
                        ));
                    }
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!(
                            "expected `#[repr(packed)] struct`, `enum`, `@pre`/`@post`, or `fn`, got `{other:?}`"
                        ),
                        tok.line,
                        tok.col,
                    ));
                }
            }
        }

        if let Some(trailing) = self.peek() {
            return Err(StructuredError::new(
                E_STRUCTURED_TRAILING_SOURCE,
                format!(
                    "unexpected trailing token `{:?}` after function body",
                    trailing.kind
                ),
                trailing.line,
                trailing.col,
            ));
        }

        if !pending_pre.is_empty() || !pending_contracts.is_empty() {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "dangling `@pre`/`@post` annotation without following `fn` declaration",
                l,
                c,
            ));
        }

        if functions.is_empty() {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "expected at least one `fn` declaration",
                l,
                c,
            ));
        }

        Ok(ParsedMultiUnit {
            packed_structs,
            wire_enums,
            functions,
        })
    }

    fn parse_fn_decl(
        &mut self,
        pre_clauses: Vec<PreClause>,
        contract_clauses: Vec<StructuredContractClause>,
    ) -> Result<ParsedFn, StructuredError> {
        let (fn_line, fn_col) = self.expect_kw("fn")?;
        let (fn_name, _, _) = self.expect_ident("function name")?;
        self.expect(&TokKind::LParen, "`(`")?;
        let mut params = Vec::new();
        let mut seen_params = BTreeSet::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RParen)) {
            let (pname, pl, pc) = self.expect_ident("parameter name")?;
            if !seen_params.insert(pname.clone()) {
                return Err(StructuredError::new(
                    E_STRUCTURED_SHADOWING,
                    format!("duplicate parameter `{pname}`"),
                    pl,
                    pc,
                ));
            }
            self.expect(&TokKind::Colon, "`:`")?;
            let pkind = self.parse_param_type()?;
            params.push(FnParam {
                name: pname,
                kind: pkind,
                line: pl,
            });
            if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokKind::RParen, "`)`")?;
        if params.is_empty() || params.len() > 6 {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("function `{fn_name}` must declare 1..=6 parameters"),
                fn_line,
                fn_col,
            ));
        }

        let mut declared_effects = Vec::new();
        if self.is_ident("uses") {
            self.bump();
            self.expect(&TokKind::LBrace, "`{` after `uses`")?;
            let mut seen_eff = BTreeSet::new();
            while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
                let (eff_name, el, ec) = self.expect_ident("effect name")?;
                let is_builtin_effect = matches!(
                    EffectCapKind::parse(&eff_name),
                    Ok(EffectCapKind::Clock
                        | EffectCapKind::Kv
                        | EffectCapKind::Net
                        | EffectCapKind::Blk
                        | EffectCapKind::Crypto
                        | EffectCapKind::Sip)
                );
                if !is_builtin_effect {
                    return Err(StructuredError::new(
                        E_STRUCTURED_INVALID_EFFECT,
                        format!(
                            "unknown effect `{eff_name}` in `uses` clause (allowed: Clock, Kv, Net, Blk, Crypto, Sip)"
                        ),
                        el,
                        ec,
                    ));
                }
                if !seen_eff.insert(eff_name.clone()) {
                    return Err(StructuredError::new(
                        E_STRUCTURED_INVALID_EFFECT,
                        format!("duplicate effect `{eff_name}` in `uses` clause"),
                        el,
                        ec,
                    ));
                }
                declared_effects.push(eff_name);
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokKind::RBrace, "`}` closing `uses` clause")?;
        }

        self.expect(&TokKind::Arrow, "`->` return type")?;
        let (ret_ty, rl, rc) = self.expect_ident("return type (`i64` or `u64`)")?;
        if ret_ty != "i64" && ret_ty != "u64" {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unsupported return type `{ret_ty}` (expected `i64` or `u64`)"),
                rl,
                rc,
            ));
        }

        let body = self.parse_block()?;
        Ok(ParsedFn {
            pre_clauses,
            contract_clauses,
            fn_name,
            params,
            declared_effects,
            body,
            line: fn_line,
            col: fn_col,
        })
    }

    fn parse_wire_enum(&mut self) -> Result<WireEnumDef, StructuredError> {
        let (eline, ecol) = self.expect_kw("enum")?;
        let (name, _, _) = self.expect_ident("enum name")?;
        self.expect(&TokKind::LBrace, "`{`")?;

        let mut variants = Vec::new();
        let mut seen_names = BTreeSet::new();
        let mut seen_discriminants = BTreeSet::new();

        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if variants.len() >= MAX_WIRE_ENUM_VARIANTS {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("wire enum `{name}` exceeds {MAX_WIRE_ENUM_VARIANTS} variants"),
                    eline,
                    ecol,
                ));
            }
            let (vname, vl, vc) = self.expect_ident("enum variant name")?;
            if !seen_names.insert(vname.clone()) {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("duplicate variant `{vname}` in enum `{name}`"),
                    vl,
                    vc,
                ));
            }
            self.expect(&TokKind::Eq, "`=` for explicit enum discriminant")?;
            let (disc, dl, dc) = self.parse_signed_i64_literal("i64 enum discriminant")?;
            if !seen_discriminants.insert(disc) {
                return Err(StructuredError::new(
                    E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT,
                    format!("duplicate discriminant `{disc}` on variant `{name}::{vname}`"),
                    dl,
                    dc,
                ));
            }
            variants.push(WireEnumVariant {
                name: vname,
                discriminant: disc,
            });
            if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokKind::RBrace, "`}` closing enum")?;
        if variants.is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("wire enum `{name}` must declare at least one variant"),
                eline,
                ecol,
            ));
        }
        Ok(WireEnumDef { name, variants })
    }

    fn parse_packed_struct(&mut self) -> Result<PackedStructDef, StructuredError> {
        self.expect(&TokKind::Hash, "`#`")?;
        self.expect(&TokKind::LBracket, "`[`")?;
        self.expect_kw("repr")?;
        self.expect(&TokKind::LParen, "`(`")?;
        self.expect_kw("packed")?;
        self.expect(&TokKind::RParen, "`)`")?;
        self.expect(&TokKind::RBracket, "`]`")?;
        let (sline, scol) = self.expect_kw("struct")?;
        let (name, _, _) = self.expect_ident("struct name")?;
        self.expect(&TokKind::LBrace, "`{`")?;

        let mut fields = Vec::new();
        let mut seen = BTreeSet::new();
        let mut offset = 0u64;
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if fields.len() >= MAX_PACKED_STRUCT_FIELDS {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("packed struct `{name}` exceeds {MAX_PACKED_STRUCT_FIELDS} fields"),
                    sline,
                    scol,
                ));
            }
            let (fname, fl, fc) = self.expect_ident("field name")?;
            if !seen.insert(fname.clone()) {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("duplicate field `{fname}` in struct `{name}`"),
                    fl,
                    fc,
                ));
            }
            self.expect(&TokKind::Colon, "`:`")?;
            let (ty_ident, tl, tc) = self.expect_ident("wire field type")?;
            let ty = WireFieldType::parse(&ty_ident).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!(
                        "unsupported packed wire type `{ty_ident}` (expected u8/u16be/u32be/u64be/u16le/u32le/u64le)"
                    ),
                    tl,
                    tc,
                )
            })?;
            fields.push(PackedStructField {
                name: fname,
                ty,
                offset,
            });
            offset = offset.checked_add(ty.byte_len()).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    "packed struct size overflow",
                    tl,
                    tc,
                )
            })?;
            if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokKind::RBrace, "`}`")?;
        if fields.is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("packed struct `{name}` must declare at least one field"),
                sline,
                scol,
            ));
        }
        Ok(PackedStructDef {
            name,
            fields,
            total_bytes: offset,
        })
    }

    fn parse_arg_ref(&mut self) -> Result<ArgRef, StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "unexpected EOF in `@pre` argument",
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Int(v) => {
                let idx = usize::try_from(v).map_err(|_| {
                    StructuredError::new(
                        E_STRUCTURED_PARSE,
                        "@pre arg index overflow",
                        tok.line,
                        tok.col,
                    )
                })?;
                Ok(ArgRef::Index(idx))
            }
            TokKind::Ident(s) => Ok(ArgRef::Name(s)),
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected parameter name or index in `@pre`, got `{other:?}`"),
                tok.line,
                tok.col,
            )),
        }
    }

    fn parse_balanced_or_line_clause(
        &mut self,
        start_line: usize,
        start_col: usize,
        directive: &str,
    ) -> Result<String, StructuredError> {
        let mut raw_tokens = Vec::new();
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
            let _ = self.bump();
            let mut paren_depth = 1usize;
            while paren_depth > 0 {
                let Some(tok) = self.bump() else {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("unterminated `@{directive}(...)` clause"),
                        start_line,
                        start_col,
                    ));
                };
                match tok.kind {
                    TokKind::LParen => {
                        paren_depth += 1;
                        raw_tokens.push(tok);
                    }
                    TokKind::RParen => {
                        paren_depth -= 1;
                        if paren_depth > 0 {
                            raw_tokens.push(tok);
                        }
                    }
                    _ => raw_tokens.push(tok),
                }
            }
        } else {
            while let Some(tok) = self.peek() {
                if tok.line != start_line {
                    break;
                }
                if let Some(t) = self.bump() {
                    raw_tokens.push(t);
                }
            }
        }
        let clause = render_contract_tokens(&raw_tokens);
        if clause.trim().is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("empty `@{directive}` contract clause"),
                start_line,
                start_col,
            ));
        }
        Ok(clause)
    }

    fn is_sw_pre_keyword(word: &str) -> bool {
        matches!(
            word,
            "readable_const"
                | "writable_const"
                | "readable_slice"
                | "writable_table"
                | "arg_bounds"
                | "arg_bound"
                | "has_world_token"
        )
    }

    fn parse_fn_annotation(
        &mut self,
        pre_clauses: &mut Vec<PreClause>,
        contract_clauses: &mut Vec<StructuredContractClause>,
    ) -> Result<(), StructuredError> {
        let at = self.expect(&TokKind::At, "`@`")?;
        let (dir, dl, dc) = self.expect_ident("`@pre`, `@post`, `@requires`, or `@ensures`")?;
        match dir.as_str() {
            "post" | "ensures" => {
                let clause = self.parse_balanced_or_line_clause(at.line, at.col, &dir)?;
                contract_clauses.push(StructuredContractClause {
                    kind: StructuredContractKind::Post,
                    clause,
                    src_line: at.line,
                    src_col: at.col,
                });
                Ok(())
            }
            "requires" | "req" => {
                let clause = self.parse_balanced_or_line_clause(at.line, at.col, &dir)?;
                contract_clauses.push(StructuredContractClause {
                    kind: StructuredContractKind::Pre,
                    clause,
                    src_line: at.line,
                    src_col: at.col,
                });
                Ok(())
            }
            "pre" => {
                let is_sw_clause = match (self.peek(), self.peek_n(1)) {
                    (Some(Token { kind: TokKind::Ident(w), line: _, col: _ }), _)
                        if Self::is_sw_pre_keyword(w) =>
                    {
                        true
                    }
                    (
                        Some(Token { kind: TokKind::LParen, line: _, col: _ }),
                        Some(Token { kind: TokKind::Ident(w), line: _, col: _ }),
                    ) if Self::is_sw_pre_keyword(w) => true,
                    _ => false,
                };
                if is_sw_clause {
                    pre_clauses.push(self.parse_pre_clause_body(at.line, at.col)?);
                } else {
                    let clause = self.parse_balanced_or_line_clause(at.line, at.col, "pre")?;
                    contract_clauses.push(StructuredContractClause {
                        kind: StructuredContractKind::Pre,
                        clause,
                        src_line: at.line,
                        src_col: at.col,
                    });
                }
                Ok(())
            }
            _ => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected `@pre`, `@post`, `@requires`, or `@ensures` before `fn`, got `@{dir}`"),
                dl,
                dc,
            )),
        }
    }

    fn parse_pre_clause_body(
        &mut self,
        at_line: usize,
        at_col: usize,
    ) -> Result<PreClause, StructuredError> {
        let outer_paren = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
            self.bump();
            true
        } else {
            false
        };
        let (kind, kl, kc) = self.expect_ident("`@pre` clause kind")?;
        let call_paren = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
            self.bump();
            true
        } else {
            false
        };
        let consume_sep = |p: &mut Self| {
            if matches!(p.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                p.bump();
            }
        };
        let clause = match kind.as_str() {
            "readable_const" => {
                let arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (bytes, _, _) = self.expect_int("byte length")?;
                PreClause::ReadableConst {
                    arg,
                    bytes,
                    line: at_line,
                    col: at_col,
                }
            }
            "writable_const" => {
                let arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (bytes, _, _) = self.expect_int("byte length")?;
                PreClause::WritableConst {
                    arg,
                    bytes,
                    line: at_line,
                    col: at_col,
                }
            }
            "readable_slice" => {
                let ptr_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let len_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (max_len, _, _) = self.expect_int("max slice length")?;
                PreClause::ReadableSlice {
                    ptr_arg,
                    len_arg,
                    max_len,
                    line: at_line,
                    col: at_col,
                }
            }
            "writable_table" => {
                let ptr_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let cap_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (stride, _, _) = self.expect_int("stride")?;
                consume_sep(self);
                let (max_cap, _, _) = self.expect_int("max capacity")?;
                PreClause::WritableTable {
                    ptr_arg,
                    cap_arg,
                    stride,
                    max_cap,
                    line: at_line,
                    col: at_col,
                }
            }
            "arg_bounds" | "arg_bound" => {
                let arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (lo, _, _) = self.expect_int("lower bound")?;
                consume_sep(self);
                let (hi, _, _) = self.expect_int("upper bound")?;
                PreClause::ArgBounds {
                    arg,
                    lo,
                    hi,
                    line: at_line,
                    col: at_col,
                }
            }
            "has_world_token" => {
                let (val_s, vl, vc) = self.expect_ident("`true` or `false`")?;
                let value = match val_s.as_str() {
                    "true" => true,
                    "false" => false,
                    _ => {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("expected `true` or `false`, got `{val_s}`"),
                            vl,
                            vc,
                        ));
                    }
                };
                PreClause::HasWorldToken {
                    value,
                    line: at_line,
                    col: at_col,
                }
            }
            _ => {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unsupported `@pre` clause `{kind}`"),
                    kl,
                    kc,
                ));
            }
        };
        if call_paren {
            self.expect(&TokKind::RParen, "`)` closing `@pre` arguments")?;
        }
        if outer_paren {
            self.expect(&TokKind::RParen, "`)` closing `@pre(...)`")?;
        }
        Ok(clause)
    }

    fn parse_param_type(&mut self) -> Result<ParamKind, StructuredError> {
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Amp)) {
            self.bump();
            let is_mut = if self.is_ident("mut") {
                self.bump();
                true
            } else {
                false
            };
            self.expect(&TokKind::LBracket, "`[` in slice type")?;
            let (elem, el, ec) = self.expect_ident("`u8`")?;
            if elem != "u8" {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!(
                        "only byte slices `&[u8]` / `&mut [u8]` are supported, got `&[{elem}]`"
                    ),
                    el,
                    ec,
                ));
            }
            self.expect(&TokKind::RBracket, "`]` in slice type")?;
            return Ok(if is_mut {
                ParamKind::BufMut
            } else {
                ParamKind::BufRo
            });
        }
        let (ty_name, tl, tc) = self.expect_ident("parameter type")?;
        match ty_name.as_str() {
            "u64" | "i64" | "usize" => Ok(ParamKind::Scalar),
            _ => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!(
                    "unsupported parameter type `{ty_name}` (expected `&[u8]`, `&mut [u8]`, `u64`, `i64`, or `usize`)"
                ),
                tl,
                tc,
            )),
        }
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, StructuredError> {
        let open = self.expect(&TokKind::LBrace, "`{`")?;
        self.enter_depth(open.line, open.col)?;
        let mut stmts = Vec::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if self.peek().is_none() {
                self.leave_depth();
                let (l, c) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF before closing `}`",
                    l,
                    c,
                ));
            }
            let stmt = match self.parse_stmt() {
                Ok(s) => s,
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
            };
            stmts.push(stmt);
        }
        self.expect(&TokKind::RBrace, "`}`")?;
        self.leave_depth();
        Ok(stmts)
    }

    fn parse_invariant_clauses(&mut self) -> Result<Vec<(String, usize)>, StructuredError> {
        let mut out = Vec::new();
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::At)) {
            let Some(at) = self.bump() else {
                break;
            };
            let (kw, kl, kc) = self.expect_ident("`invariant`")?;
            if kw != "invariant" && kw != "inv" {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("expected `@invariant(...)`, got `@{kw}`"),
                    kl,
                    kc,
                ));
            }
            self.expect(&TokKind::LParen, "`(` after `@invariant`")?;
            let mut paren_depth = 1usize;
            let mut parts = Vec::new();
            while paren_depth > 0 {
                let Some(tok) = self.bump() else {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        "unterminated `@invariant(...)` clause",
                        at.line,
                        at.col,
                    ));
                };
                match tok.kind {
                    TokKind::LParen => {
                        paren_depth += 1;
                        parts.push("(".to_string());
                    }
                    TokKind::RParen => {
                        paren_depth -= 1;
                        if paren_depth > 0 {
                            parts.push(")".to_string());
                        }
                    }
                    other => parts.push(render_tok(&other)),
                }
            }
            let clause = parts.join(" ");
            if clause.trim().is_empty() {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "empty `@invariant()` clause",
                    at.line,
                    at.col,
                ));
            }
            out.push((clause, at.line));
        }
        Ok(out)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let pending_invs = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::At)) {
            self.parse_invariant_clauses()?
        } else {
            Vec::new()
        };

        if !pending_invs.is_empty() && !self.is_ident("for") {
            let (_, line) = pending_invs[0];
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "`@invariant(...)` must immediately precede a `for` loop",
                line,
                1,
            ));
        }

        if self.is_ident("for") {
            return self.parse_for_stmt(pending_invs);
        }
        if self.is_ident("let") {
            return self.parse_let_stmt();
        }
        if self.is_ident("if") {
            return self.parse_if_stmt();
        }
        if self.is_ident("match") {
            return self.parse_match_stmt();
        }
        if self.is_ident("split_mut") || self.is_ident("par_split_mut") {
            return self.parse_split_stmt();
        }
        if self.is_ident("call") {
            let (l, c) = self.expect_kw("call")?;
            let (callee, _, _) = self.expect_ident("callee function name")?;
            let args = self.parse_call_args(l, c)?;
            self.expect(&TokKind::Semi, "`;` after `call` statement")?;
            return Ok(Stmt::CallDiscard {
                callee,
                args,
                line: l,
                col: c,
            });
        }
        if self.is_ident("return") {
            let (l, c) = self.expect_kw("return")?;
            let expr = self.parse_expr()?;
            self.expect(&TokKind::Semi, "`;` after `return`")?;
            return Ok(Stmt::Return {
                expr,
                line: l,
                col: c,
            });
        }
        if self.is_ident("break") {
            let (l, c) = self.expect_kw("break")?;
            self.expect(&TokKind::Semi, "`;` after `break`")?;
            return Ok(Stmt::Break {
                cond: None,
                line: l,
                col: c,
            });
        }
        if self.is_ident("break_if") {
            let (l, c) = self.expect_kw("break_if")?;
            self.expect(&TokKind::LParen, "`(` after `break_if`")?;
            let cond = self.parse_expr()?;
            self.expect(&TokKind::RParen, "`)` after `break_if` condition")?;
            self.expect(&TokKind::Semi, "`;` after `break_if(...)`")?;
            return Ok(Stmt::Break {
                cond: Some(cond),
                line: l,
                col: c,
            });
        }

        // Assignment, field store, buffer store, or call statement:
        // - `helper(a, b);`
        // - `buf.store_be_u32(off, val);`
        // - `hdr.field = val;`
        // - `buf[off] = val;`
        // - `x = expr;` / `x += expr;` / `x ^= expr;` / ...
        let (name, l, c) = self.expect_ident("statement")?;
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
            let args = self.parse_call_args(l, c)?;
            self.expect(&TokKind::Semi, "`;` after call statement")?;
            return Ok(Stmt::CallDiscard {
                callee: name,
                args,
                line: l,
                col: c,
            });
        }
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Dot)) {
            self.bump();
            let (member, ml, mc) = self.expect_ident("field or store method")?;
            if let Some(store_ty) = parse_buf_store_method(&member) {
                self.expect(&TokKind::LParen, "`(`")?;
                let offset = self.parse_expr()?;
                self.expect(&TokKind::Comma, "`,`")?;
                let val = self.parse_expr()?;
                self.expect(&TokKind::RParen, "`)`")?;
                self.expect(&TokKind::Semi, "`;`")?;
                return Ok(Stmt::BufStore {
                    buf: name,
                    ty: store_ty,
                    offset,
                    val,
                    line: l,
                    col: c,
                });
            }
            self.expect(&TokKind::Eq, "`=` for struct field write")?;
            let val = self.parse_expr()?;
            self.expect(&TokKind::Semi, "`;`")?;
            return Ok(Stmt::FieldWrite {
                view: name,
                field: member,
                val,
                line: ml,
                col: mc,
            });
        }

        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LBracket)) {
            self.bump();
            let offset = self.parse_expr()?;
            self.expect(&TokKind::RBracket, "`]`")?;
            self.expect(&TokKind::Eq, "`=`")?;
            let val = self.parse_expr()?;
            self.expect(&TokKind::Semi, "`;`")?;
            return Ok(Stmt::BufStore {
                buf: name,
                ty: WireFieldType::U8,
                offset,
                val,
                line: l,
                col: c,
            });
        }

        let op_tok = self.bump().ok_or_else(|| {
            StructuredError::new(E_STRUCTURED_PARSE, "expected assignment operator", l, c)
        })?;
        let rhs = self.parse_expr()?;
        self.expect(&TokKind::Semi, "`;` after assignment")?;
        let expr = match op_tok.kind {
            TokKind::Eq => rhs,
            TokKind::PlusEq => Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::MinusEq => Expr::Binary {
                op: BinOp::Sub,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::XorEq => Expr::Binary {
                op: BinOp::Bxor,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::OrEq => Expr::Binary {
                op: BinOp::Bor,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::AndEq => Expr::Binary {
                op: BinOp::Band,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            other => {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("expected assignment operator, got `{other:?}`"),
                    op_tok.line,
                    op_tok.col,
                ));
            }
        };
        Ok(Stmt::AssignScalar {
            name,
            expr,
            line: l,
            col: c,
        })
    }

    fn parse_let_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("let")?;
        let mutable = if self.is_ident("mut") {
            self.bump();
            true
        } else {
            false
        };
        let (name, _, _) = self.expect_ident("variable name")?;
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Colon)) {
            self.bump();
            let (ty_name, tl, tc) = self.expect_ident("local type annotation")?;
            if ty_name != "u64" && ty_name != "i64" && ty_name != "usize" {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unsupported local scalar type `{ty_name}`"),
                    tl,
                    tc,
                ));
            }
        }
        self.expect(&TokKind::Eq, "`=` in `let` binding")?;

        // Check for packed struct view constructor: `Frame::view(buf, off)` / `Frame::view_mut(buf, off)`.
        // Distinguish from enum variant expressions like `let tag = Tag::Ping;` by requiring `(`
        // after `Type::member`.
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Ident(_)))
            && matches!(self.peek_n(1).map(|t| &t.kind), Some(TokKind::ColonColon))
            && matches!(self.peek_n(2).map(|t| &t.kind), Some(TokKind::Ident(_)))
            && matches!(self.peek_n(3).map(|t| &t.kind), Some(TokKind::LParen))
        {
            let (struct_name, _, _) = self.expect_ident("struct name")?;
            self.expect(&TokKind::ColonColon, "`::`")?;
            let (ctor, cl, cc) = self.expect_ident("`view` or `view_mut`")?;
            let ctor_mut = match ctor.as_str() {
                "view" | "view_at" => false,
                "view_mut" | "view_mut_at" => true,
                _ => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("unknown struct view constructor `{struct_name}::{ctor}`"),
                        cl,
                        cc,
                    ));
                }
            };
            if ctor_mut && !mutable {
                return Err(StructuredError::new(
                    E_STRUCTURED_RO_WRITE,
                    format!(
                        "`{struct_name}::{ctor}` requires `let mut {name} = ...` mutable view binding"
                    ),
                    l,
                    c,
                ));
            }
            self.expect(&TokKind::LParen, "`(`")?;
            let (buf_name, _, _) = self.expect_ident("buffer parameter name")?;
            self.expect(&TokKind::Comma, "`,`")?;
            let offset = self.parse_expr()?;
            self.expect(&TokKind::RParen, "`)`")?;
            self.expect(&TokKind::Semi, "`;`")?;
            return Ok(Stmt::LetStructView {
                name,
                mutable: ctor_mut,
                struct_name,
                buf_name,
                offset,
                line: l,
                col: c,
            });
        }

        let init = self.parse_expr()?;
        self.expect(&TokKind::Semi, "`;` after `let` binding")?;
        Ok(Stmt::LetScalar {
            name,
            mutable,
            init,
            line: l,
            col: c,
        })
    }

    fn parse_call_args(&mut self, line: usize, col: usize) -> Result<Vec<Expr>, StructuredError> {
        self.expect(&TokKind::LParen, "`(`")?;
        self.enter_depth(line, col)?;
        let res = (|| -> Result<Vec<Expr>, StructuredError> {
            let mut args = Vec::new();
            while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RParen)) {
                let expr = self.parse_expr()?;
                args.push(expr);
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokKind::RParen, "`)`")?;
            Ok(args)
        })();
        self.leave_depth();
        res
    }

    fn parse_match_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("match")?;
        let scrutinee = self.parse_expr()?;
        let open = self.expect(&TokKind::LBrace, "`{` opening `match` arms")?;
        self.enter_depth(open.line, open.col)?;
        let mut arms = Vec::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if self.peek().is_none() {
                self.leave_depth();
                let (el, ec) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF inside `match` block",
                    el,
                    ec,
                ));
            }
            let arm_res = (|| -> Result<MatchArm, StructuredError> {
                let Some(tok) = self.peek().cloned() else {
                    let (el, ec) = self.eof_span();
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        "unexpected EOF in `match` arm pattern",
                        el,
                        ec,
                    ));
                };
                let (pattern, al, ac) = match &tok.kind {
                    TokKind::Ident(s) if s == "_" => {
                        self.bump();
                        (
                            MatchPattern::Wildcard {
                                line: tok.line,
                                col: tok.col,
                            },
                            tok.line,
                            tok.col,
                        )
                    }
                    TokKind::Ident(_) => {
                        let (enum_name, el, ec) = self.expect_ident("enum name")?;
                        self.expect(&TokKind::ColonColon, "`::` in enum match pattern")?;
                        let (variant_name, _, _) = self.expect_ident("enum variant name")?;
                        (
                            MatchPattern::EnumVariant {
                                enum_name,
                                variant_name,
                                line: el,
                                col: ec,
                            },
                            el,
                            ec,
                        )
                    }
                    TokKind::Int(_) | TokKind::Minus => {
                        let (val, il, ic) =
                            self.parse_signed_i64_literal("i64 match arm pattern")?;
                        (
                            MatchPattern::Int {
                                value: val,
                                line: il,
                                col: ic,
                            },
                            il,
                            ic,
                        )
                    }
                    other => {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!(
                                "expected `Enum::Variant`, integer literal, or `_` in `match` arm, got `{other:?}`"
                            ),
                            tok.line,
                            tok.col,
                        ));
                    }
                };
                self.expect(&TokKind::FatArrow, "`=>` in `match` arm")?;
                let body = self.parse_block()?;
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                    self.bump();
                }
                Ok(MatchArm {
                    pattern,
                    body,
                    line: al,
                    col: ac,
                })
            })();
            match arm_res {
                Ok(arm) => arms.push(arm),
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
            }
        }
        self.expect(&TokKind::RBrace, "`}` closing `match`")?;
        self.leave_depth();
        Ok(Stmt::Match {
            scrutinee,
            arms,
            line: l,
            col: c,
        })
    }

    fn parse_if_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("if")?;
        let cond = self.parse_expr()?;
        let then_body = self.parse_block()?;
        let else_body = if self.is_ident("else") {
            let else_tok = self.bump();
            if self.is_ident("if") {
                let (el, ec) = else_tok.map(|t| (t.line, t.col)).unwrap_or((l, c));
                self.enter_depth(el, ec)?;
                let nested = self.parse_if_stmt();
                self.leave_depth();
                vec![nested?]
            } else {
                self.parse_block()?
            }
        } else {
            Vec::new()
        };
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
            line: l,
            col: c,
        })
    }

    fn parse_for_stmt(
        &mut self,
        mut invariants: Vec<(String, usize)>,
    ) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("for")?;
        let (iter_var, _, _) = self.expect_ident("loop iterator variable")?;
        self.expect_kw("in")?;
        let (start_val, sl, sc) = self.expect_int("`0`")?;
        if start_val != 0 {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("`for` loop range must start at `0..`, got `{start_val}..`"),
                sl,
                sc,
            ));
        }
        self.expect(&TokKind::DotDot, "`..`")?;
        let bound_start = self.pos;
        let bound = self.parse_expr()?;
        let bound_text = self.tokens[bound_start..self.pos]
            .iter()
            .map(|t| render_tok(&t.kind))
            .collect::<Vec<_>>()
            .join(" ");
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::At)) {
            let inline_invs = self.parse_invariant_clauses()?;
            invariants.extend(inline_invs);
        }
        let body = self.parse_block()?;
        Ok(Stmt::For {
            iter_var,
            bound,
            bound_text,
            invariants,
            body,
            line: l,
            col: c,
        })
    }

    fn parse_split_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (kw, l, c) = self.expect_ident("`split_mut` or `par_split_mut`")?;
        let kind = match kw.as_str() {
            "split_mut" => SplitAnnotationKind::SplitMut,
            "par_split_mut" => SplitAnnotationKind::ParSplitMut,
            _ => {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unexpected split keyword `{kw}`"),
                    l,
                    c,
                ));
            }
        };
        self.expect(&TokKind::LParen, "`(`")?;
        let (parent_buf, _, _) = self.expect_ident("buffer to split")?;
        self.expect(&TokKind::Comma, "`,`")?;
        let (split_offset, _, _) = self.expect_int("static split byte offset")?;
        self.expect(&TokKind::RParen, "`)`")?;
        let open = self.expect(&TokKind::LBrace, "`{`")?;
        self.enter_depth(open.line, open.col)?;
        self.expect(&TokKind::Pipe, "`|` opening split bindings")?;
        let (left_name, _, _) = self.expect_ident("left sub-slice name")?;
        self.expect(&TokKind::Comma, "`,`")?;
        let (right_name, _, _) = self.expect_ident("right sub-slice name")?;
        self.expect(&TokKind::Pipe, "`|` closing split bindings")?;
        let mut body = Vec::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if self.peek().is_none() {
                self.leave_depth();
                let (el, ec) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF inside split block",
                    el,
                    ec,
                ));
            }
            match self.parse_stmt() {
                Ok(s) => body.push(s),
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
            }
        }
        self.expect(&TokKind::RBrace, "`}`")?;
        self.leave_depth();
        Ok(Stmt::Split {
            kind,
            parent_buf,
            split_offset,
            left_name,
            right_name,
            body,
            line: l,
            col: c,
        })
    }

    fn parse_expr(&mut self) -> Result<Expr, StructuredError> {
        self.parse_bitor()
    }

    fn parse_bitor(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Pipe)) {
            let Some(tok) = self.bump() else {
                break;
            };
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Binary {
                op: BinOp::Bor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: tok.line,
                col: tok.col,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Caret)) {
            let Some(tok) = self.bump() else {
                break;
            };
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary {
                op: BinOp::Bxor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: tok.line,
                col: tok.col,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Amp)) {
            let Some(tok) = self.bump() else {
                break;
            };
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::Band,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: tok.line,
                col: tok.col,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_shift()?;
        while let Some(tok) = self.peek() {
            let op = match tok.kind {
                TokKind::EqEq => BinOp::Eq,
                TokKind::Ne => BinOp::Ne,
                TokKind::Lt => BinOp::Ult,
                TokKind::Le => BinOp::Ule,
                TokKind::Gt => BinOp::Ugt,
                TokKind::Ge => BinOp::Uge,
                _ => break,
            };
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_add()?;
        while let Some(tok) = self.peek() {
            let op = match tok.kind {
                TokKind::Shl => BinOp::Shl,
                TokKind::Shr => BinOp::Shr,
                _ => break,
            };
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_mul()?;
        while let Some(tok) = self.peek() {
            let op = match tok.kind {
                TokKind::Plus => BinOp::Add,
                TokKind::Minus => BinOp::Sub,
                _ => break,
            };
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_unary()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Star)) {
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, StructuredError> {
        let Some(tok) = self.peek() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "unexpected EOF in expression",
                l,
                c,
            ));
        };
        let op = match tok.kind {
            TokKind::Bang => Some(UnaryOp::LogicalNot),
            TokKind::Tilde => Some(UnaryOp::BitNot),
            TokKind::Minus => Some(UnaryOp::Neg),
            _ => None,
        };
        if let Some(uop) = op {
            let Some(t) = self.bump() else {
                let (l, c) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF in unary expression",
                    l,
                    c,
                ));
            };
            self.enter_depth(t.line, t.col)?;
            let inner = self.parse_unary();
            self.leave_depth();
            return Ok(Expr::Unary {
                op: uop,
                expr: Box::new(inner?),
                line: t.line,
                col: t.col,
            });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<Expr, StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "unexpected EOF in primary expression",
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Int(v) => Ok(Expr::Int(v, tok.line, tok.col)),
            TokKind::LParen => {
                self.enter_depth(tok.line, tok.col)?;
                let inner = self.parse_expr();
                self.leave_depth();
                let inner = inner?;
                self.expect(&TokKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokKind::Ident(name) => {
                // Explicit function call expression: `call helper(a, b)`.
                if name == "call" {
                    let (callee, cl, cc) = self.expect_ident("callee function name")?;
                    let args = self.parse_call_args(cl, cc)?;
                    return Ok(Expr::Call {
                        callee,
                        args,
                        line: tok.line,
                        col: tok.col,
                    });
                }
                // Signed comparison intrinsics: `slt(a, b)`, `sle(a, b)`.
                if (name == "slt" || name == "sle")
                    && matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen))
                {
                    self.bump();
                    self.enter_depth(tok.line, tok.col)?;
                    let res = (|| -> Result<Expr, StructuredError> {
                        let lhs = self.parse_expr()?;
                        self.expect(&TokKind::Comma, "`,`")?;
                        let rhs = self.parse_expr()?;
                        self.expect(&TokKind::RParen, "`)`")?;
                        Ok(Expr::SignedCmp {
                            is_le: name == "sle",
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            line: tok.line,
                            col: tok.col,
                        })
                    })();
                    self.leave_depth();
                    return res;
                }
                // Direct helper function call expression: `helper(a, b)`.
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
                    let args = self.parse_call_args(tok.line, tok.col)?;
                    return Ok(Expr::Call {
                        callee: name,
                        args,
                        line: tok.line,
                        col: tok.col,
                    });
                }
                // Tagged wire enum variant constant: `Tag::Ping`.
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::ColonColon)) {
                    self.bump();
                    let (variant_name, _, _) = self.expect_ident("enum variant name")?;
                    return Ok(Expr::EnumVariant {
                        enum_name: name,
                        variant_name,
                        line: tok.line,
                        col: tok.col,
                    });
                }
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Dot)) {
                    self.bump();
                    let (member, ml, mc) = self.expect_ident("field or load method")?;
                    if let Some(load_ty) = parse_buf_load_method(&member) {
                        self.expect(&TokKind::LParen, "`(`")?;
                        self.enter_depth(ml, mc)?;
                        let res = (|| -> Result<Expr, StructuredError> {
                            let offset = self.parse_expr()?;
                            self.expect(&TokKind::RParen, "`)`")?;
                            Ok(Expr::BufLoad {
                                buf: name,
                                ty: load_ty,
                                offset: Box::new(offset),
                                line: ml,
                                col: mc,
                            })
                        })();
                        self.leave_depth();
                        return res;
                    }
                    return Ok(Expr::FieldRead {
                        view: name,
                        field: member,
                        line: ml,
                        col: mc,
                    });
                }
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LBracket)) {
                    self.bump();
                    self.enter_depth(tok.line, tok.col)?;
                    let res = (|| -> Result<Expr, StructuredError> {
                        let offset = self.parse_expr()?;
                        self.expect(&TokKind::RBracket, "`]`")?;
                        Ok(Expr::BufLoad {
                            buf: name,
                            ty: WireFieldType::U8,
                            offset: Box::new(offset),
                            line: tok.line,
                            col: tok.col,
                        })
                    })();
                    self.leave_depth();
                    return res;
                }
                Ok(Expr::Var(name, tok.line, tok.col))
            }
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected token `{other:?}` in expression"),
                tok.line,
                tok.col,
            )),
        }
    }
}

fn parse_buf_load_method(name: &str) -> Option<WireFieldType> {
    match name {
        "load_u8" => Some(WireFieldType::U8),
        "load_be_u16" => Some(WireFieldType::U16Be),
        "load_be_u32" => Some(WireFieldType::U32Be),
        "load_be_u64" => Some(WireFieldType::U64Be),
        "load_le_u16" | "load_u16" => Some(WireFieldType::U16Le),
        "load_le_u32" | "load_u32" => Some(WireFieldType::U32Le),
        "load_le_u64" | "load_u64" => Some(WireFieldType::U64Le),
        _ => None,
    }
}

fn parse_buf_store_method(name: &str) -> Option<WireFieldType> {
    match name {
        "store_u8" => Some(WireFieldType::U8),
        "store_be_u16" => Some(WireFieldType::U16Be),
        "store_be_u32" => Some(WireFieldType::U32Be),
        "store_be_u64" => Some(WireFieldType::U64Be),
        "store_le_u16" | "store_u16" => Some(WireFieldType::U16Le),
        "store_le_u32" | "store_u32" => Some(WireFieldType::U32Le),
        "store_le_u64" | "store_u64" => Some(WireFieldType::U64Le),
        _ => None,
    }
}

fn render_tok(kind: &TokKind) -> String {
    match kind {
        TokKind::Ident(s) => s.clone(),
        TokKind::Int(v) => v.to_string(),
        TokKind::At => "@".to_string(),
        TokKind::Hash => "#".to_string(),
        TokKind::LParen => "(".to_string(),
        TokKind::RParen => ")".to_string(),
        TokKind::LBrace => "{".to_string(),
        TokKind::RBrace => "}".to_string(),
        TokKind::LBracket => "[".to_string(),
        TokKind::RBracket => "]".to_string(),
        TokKind::Comma => ",".to_string(),
        TokKind::Colon => ":".to_string(),
        TokKind::ColonColon => "::".to_string(),
        TokKind::Semi => ";".to_string(),
        TokKind::Dot => ".".to_string(),
        TokKind::DotDot => "..".to_string(),
        TokKind::Arrow => "->".to_string(),
        TokKind::FatArrow => "=>".to_string(),
        TokKind::Plus => "+".to_string(),
        TokKind::Minus => "-".to_string(),
        TokKind::Star => "*".to_string(),
        TokKind::Amp => "&".to_string(),
        TokKind::Pipe => "|".to_string(),
        TokKind::Caret => "^".to_string(),
        TokKind::Bang => "!".to_string(),
        TokKind::Tilde => "~".to_string(),
        TokKind::Shl => "<<".to_string(),
        TokKind::Shr => ">>".to_string(),
        TokKind::Eq => "=".to_string(),
        TokKind::EqEq => "==".to_string(),
        TokKind::Ne => "!=".to_string(),
        TokKind::Lt => "<".to_string(),
        TokKind::Le => "<=".to_string(),
        TokKind::Gt => ">".to_string(),
        TokKind::Ge => ">=".to_string(),
        TokKind::PlusEq => "+=".to_string(),
        TokKind::MinusEq => "-=".to_string(),
        TokKind::XorEq => "^=".to_string(),
        TokKind::OrEq => "|=".to_string(),
        TokKind::AndEq => "&=".to_string(),
    }
}

fn render_contract_tokens(tokens: &[Token]) -> String {
    let mut parts = Vec::with_capacity(tokens.len());
    let mut i = 0usize;
    while i < tokens.len() {
        if i + 1 < tokens.len()
            && tokens[i].line == tokens[i + 1].line
            && tokens[i].col.saturating_add(1) == tokens[i + 1].col
        {
            match (&tokens[i].kind, &tokens[i + 1].kind) {
                (TokKind::Amp, TokKind::Amp) => {
                    parts.push("&&".to_string());
                    i += 2;
                    continue;
                }
                (TokKind::Pipe, TokKind::Pipe) => {
                    parts.push("||".to_string());
                    i += 2;
                    continue;
                }
                _ => {}
            }
        }
        parts.push(render_tok(&tokens[i].kind));
        i += 1;
    }
    parts.join(" ")
}

#[derive(Clone, Debug)]
struct CalleeLoweringInfo {
    params: Vec<FnParam>,
    param_required_bytes: Vec<Option<u64>>,
    import_id_hex: Blake3Hex,
    writes_memory: bool,
}

// ============================================================================
// Deterministic Lowerer -> Canonical StoreWorld `.nssa`
// ============================================================================

#[derive(Clone, Debug)]
enum ViewBaseOffset {
    Const(u64),
    Reg(String),
}

#[derive(Clone, Debug)]
struct ResolvedBuffer {
    base_reg: String,
    base_offset: u64,
    static_len: Option<u64>,
    parent_len: Option<u64>,
    parent_bufs: Vec<String>,
}

#[derive(Clone, Debug)]
enum VarBinding {
    Scalar {
        reg: String,
        mutable: bool,
    },
    Buffer {
        base_reg: String,
        base_offset: u64,
        static_len: Option<u64>,
        parent_len: Option<u64>,
        writable: bool,
        frozen: bool,
        parent_bufs: Vec<String>,
    },
    StructView {
        struct_name: String,
        base_reg: String,
        base_offset: ViewBaseOffset,
        static_buf_len: Option<u64>,
        writable: bool,
        parent_bufs: Vec<String>,
    },
}

struct Lowerer {
    structs: BTreeMap<String, PackedStructDef>,
    enums: BTreeMap<String, WireEnumDef>,
    callees: BTreeMap<String, CalleeLoweringInfo>,
    vars: BTreeMap<String, VarBinding>,
    defined: BTreeSet<String>,
    frozen_loop_vars: BTreeSet<String>,
    arg_upper_bounds: BTreeMap<String, u64>,
    loop_var_upper_bounds: BTreeMap<String, u64>,
    next_reg: usize,
    loop_depth: usize,
    next_loop_index: usize,
    lines: Vec<String>,
    spans: Vec<SourceSpan>,
    loop_invariants: Vec<StructuredLoopInvariant>,
    split_annotations: Vec<DisjointSplitAnnotation>,
}

impl Lowerer {
    fn new(
        packed_structs: &[PackedStructDef],
        wire_enums: &[WireEnumDef],
        callees: BTreeMap<String, CalleeLoweringInfo>,
    ) -> Self {
        let mut structs = BTreeMap::new();
        for def in packed_structs {
            structs.insert(def.name.clone(), def.clone());
        }
        let mut enums = BTreeMap::new();
        for def in wire_enums {
            enums.insert(def.name.clone(), def.clone());
        }
        Self {
            structs,
            enums,
            callees,
            vars: BTreeMap::new(),
            defined: BTreeSet::new(),
            frozen_loop_vars: BTreeSet::new(),
            arg_upper_bounds: BTreeMap::new(),
            loop_var_upper_bounds: BTreeMap::new(),
            next_reg: 0,
            loop_depth: 0,
            next_loop_index: 0,
            lines: Vec::new(),
            spans: Vec::new(),
            loop_invariants: Vec::new(),
            split_annotations: Vec::new(),
        }
    }

    fn alloc_reg(&mut self) -> String {
        let id = self.next_reg;
        self.next_reg += 1;
        format!("%v{id}")
    }

    fn emit(&mut self, indent: usize, text: String, src_line: usize, src_col: usize, kind: &str) {
        let pad = "  ".repeat(indent);
        self.lines.push(format!("{pad}{text}"));
        let nssa_line = self.lines.len();
        self.spans.push(SourceSpan {
            nssa_line,
            src_line,
            src_col,
            kind: kind.to_string(),
        });
    }

    fn resolve_arg_ref(
        params: &[FnParam],
        arg: &ArgRef,
        line: usize,
        col: usize,
    ) -> Result<usize, StructuredError> {
        match arg {
            ArgRef::Index(idx) => {
                if *idx >= params.len() || *idx >= 4 {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("@pre arg index {idx} out of range"),
                        line,
                        col,
                    ));
                }
                Ok(*idx)
            }
            ArgRef::Name(name) => params
                .iter()
                .position(|p| p.name == *name)
                .ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_UNINIT_VAR,
                        format!("@pre references unknown parameter `{name}`"),
                        line,
                        col,
                    )
                })
                .and_then(|idx| {
                    if idx >= 4 {
                        Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("@pre parameter `{name}` (index {idx}) exceeds StoreWorld arg cap 0..4"),
                            line,
                            col,
                        ))
                    } else {
                        Ok(idx)
                    }
                }),
        }
    }

    fn check_static_bounds(
        buf_name: &str,
        static_len: Option<u64>,
        off: u64,
        access_len: u64,
        line: usize,
        col: usize,
    ) -> Result<(), StructuredError> {
        if let Some(limit) = static_len {
            let end = off.checked_add(access_len).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!("offset overflow accessing `{buf_name}`"),
                    line,
                    col,
                )
            })?;
            if end > limit {
                return Err(StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!(
                        "static bounds check failed on `{buf_name}`: [{off}..{end}) exceeds extent {limit}"
                    ),
                    line,
                    col,
                ));
            }
        }
        Ok(())
    }

    fn lower_and_check_buffer_offset(
        &mut self,
        indent: usize,
        buf_name: &str,
        resolved: &ResolvedBuffer,
        expr: &Expr,
        access_width: u64,
        line: usize,
        col: usize,
    ) -> Result<(String, Option<u64>), StructuredError> {
        let base_offset = resolved.base_offset;
        let is_split_subslice = !resolved.parent_bufs.is_empty();

        if let Expr::Int(imm, l, c) = expr {
            let rel_end = imm.checked_add(access_width).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!("offset overflow accessing `{buf_name}`"),
                    *l,
                    *c,
                )
            })?;
            if let Some(limit) = resolved.static_len {
                if rel_end > limit {
                    return Err(StructuredError::new(
                        E_STRUCTURED_BOUNDS_OOB,
                        format!(
                            "static bounds check failed on `{buf_name}`: [{imm}..{rel_end}) exceeds extent {limit}"
                        ),
                        *l,
                        *c,
                    ));
                }
            }
            let abs_off = base_offset.checked_add(*imm).ok_or_else(|| {
                StructuredError::new(E_STRUCTURED_BOUNDS_OOB, "static offset overflow", *l, *c)
            })?;
            let abs_end = base_offset.checked_add(rel_end).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!("absolute offset overflow accessing `{buf_name}`"),
                    *l,
                    *c,
                )
            })?;
            if let Some(plen) = resolved.parent_len {
                if abs_end > plen {
                    return Err(StructuredError::new(
                        E_STRUCTURED_BOUNDS_OOB,
                        format!(
                            "absolute bounds check failed on `{buf_name}`: [{abs_off}..{abs_end}) exceeds parent extent {plen}"
                        ),
                        *l,
                        *c,
                    ));
                }
            }
            return Ok((abs_off.to_string(), Some(abs_off)));
        }

        if resolved.static_len.is_some() || is_split_subslice {
            let limit = resolved.static_len.ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!("split sub-slice `{buf_name}` lacks a static byte extent"),
                    line,
                    col,
                )
            })?;
            let (ol, oc) = expr.span();
            let Expr::Var(var_name, _, _) = expr else {
                return Err(StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!(
                        "dynamic non-induction offset expression is forbidden on bounded buffer/sub-slice `{buf_name}` (extent {limit})"
                    ),
                    ol,
                    oc,
                ));
            };
            let Some(&loop_bound) = self.loop_var_upper_bounds.get(var_name) else {
                return Err(StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!(
                        "dynamic offset `{var_name}` on bounded buffer/sub-slice `{buf_name}` (extent {limit}) is not a bounded loop induction variable"
                    ),
                    ol,
                    oc,
                ));
            };
            if access_width > limit {
                return Err(StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!(
                        "access width {access_width} exceeds bounded buffer/sub-slice `{buf_name}` extent {limit}"
                    ),
                    ol,
                    oc,
                ));
            }
            let slice_abs_end = base_offset.checked_add(limit).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!("sub-slice base + extent overflow on `{buf_name}`"),
                    ol,
                    oc,
                )
            })?;
            if let Some(plen) = resolved.parent_len {
                if slice_abs_end > plen {
                    return Err(StructuredError::new(
                        E_STRUCTURED_BOUNDS_OOB,
                        format!(
                            "sub-slice `{buf_name}` end {slice_abs_end} exceeds parent extent {plen}"
                        ),
                        ol,
                        oc,
                    ));
                }
            }
            if loop_bound > 0 {
                let max_idx = loop_bound - 1;
                let max_rel_end = max_idx.checked_add(access_width).ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_BOUNDS_OOB,
                        format!("loop offset overflow accessing `{buf_name}`"),
                        ol,
                        oc,
                    )
                })?;
                if max_rel_end > limit {
                    return Err(StructuredError::new(
                        E_STRUCTURED_BOUNDS_OOB,
                        format!(
                            "loop induction offset `{var_name}` (0..{loop_bound}) with access width {access_width} exceeds `{buf_name}` extent {limit}"
                        ),
                        ol,
                        oc,
                    ));
                }
                let max_abs_end = base_offset.checked_add(max_rel_end).ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_BOUNDS_OOB,
                        format!("loop absolute offset overflow accessing `{buf_name}`"),
                        ol,
                        oc,
                    )
                })?;
                if let Some(plen) = resolved.parent_len {
                    if max_abs_end > plen {
                        return Err(StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            format!(
                                "loop induction offset `{var_name}` absolute end {max_abs_end} exceeds parent extent {plen}"
                            ),
                            ol,
                            oc,
                        ));
                    }
                }
            }
        }

        let op = self.lower_operand(indent, expr)?;
        if base_offset == 0 {
            return Ok((op, None));
        }
        let (l, c) = expr.span();
        let sum_reg = self.alloc_reg();
        self.emit(
            indent,
            format!("{sum_reg} = i64.add {op}, {base_offset}"),
            l,
            c,
            "offset_add",
        );
        Ok((sum_reg, None))
    }

    fn check_ancestors_not_frozen(
        &self,
        view: &str,
        parent_bufs: &[String],
        line: usize,
        col: usize,
    ) -> Result<(), StructuredError> {
        for anc in parent_bufs {
            if let Some(VarBinding::Buffer {
                base_reg: _,
                base_offset: _,
                static_len: _,
                parent_len: _,
                writable: _,
                frozen,
                parent_bufs: _,
            }) = self.vars.get(anc)
            {
                if *frozen {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARENT_FROZEN,
                        format!(
                            "struct view `{view}` cannot access frozen ancestor buffer `{anc}` while split"
                        ),
                        line,
                        col,
                    ));
                }
            }
        }
        Ok(())
    }

    fn lookup_buffer(
        &self,
        name: &str,
        need_write: bool,
        line: usize,
        col: usize,
    ) -> Result<ResolvedBuffer, StructuredError> {
        match self.vars.get(name) {
            Some(VarBinding::Buffer {
                base_reg,
                base_offset,
                static_len,
                parent_len,
                writable,
                frozen,
                parent_bufs,
            }) => {
                if *frozen {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARENT_FROZEN,
                        format!(
                            "parent buffer `{name}` is frozen while split across disjoint sub-slices"
                        ),
                        line,
                        col,
                    ));
                }
                if need_write && !*writable {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RO_WRITE,
                        format!("cannot write through read-only buffer `{name}`"),
                        line,
                        col,
                    ));
                }
                Ok(ResolvedBuffer {
                    base_reg: base_reg.clone(),
                    base_offset: *base_offset,
                    static_len: *static_len,
                    parent_len: *parent_len,
                    parent_bufs: parent_bufs.clone(),
                })
            }
            Some(_) => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("`{name}` is not a buffer"),
                line,
                col,
            )),
            None => Err(StructuredError::new(
                E_STRUCTURED_UNINIT_VAR,
                format!("use of undeclared buffer `{name}`"),
                line,
                col,
            )),
        }
    }

    fn lower_operand(&mut self, indent: usize, expr: &Expr) -> Result<String, StructuredError> {
        match expr {
            Expr::Int(v, _, _) => Ok(v.to_string()),
            Expr::Var(name, l, c) => {
                if !self.defined.contains(name) {
                    return Err(StructuredError::new(
                        E_STRUCTURED_UNINIT_VAR,
                        format!("use of uninitialized variable `{name}`"),
                        *l,
                        *c,
                    ));
                }
                match self.vars.get(name) {
                    Some(VarBinding::Scalar { reg, mutable: _ }) => Ok(reg.clone()),
                    Some(_) => Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("`{name}` is not a scalar value"),
                        *l,
                        *c,
                    )),
                    None => Err(StructuredError::new(
                        E_STRUCTURED_UNINIT_VAR,
                        format!("use of undeclared variable `{name}`"),
                        *l,
                        *c,
                    )),
                }
            }
            _ => {
                let dst = self.alloc_reg();
                self.lower_expr_into(indent, expr, &dst)?;
                Ok(dst)
            }
        }
    }

    fn lower_expr_into(
        &mut self,
        indent: usize,
        expr: &Expr,
        dst: &str,
    ) -> Result<(), StructuredError> {
        match expr {
            Expr::Int(v, l, c) => {
                self.emit(indent, format!("{dst} = const {v}"), *l, *c, "const");
                Ok(())
            }
            Expr::Var(name, l, c) => {
                let src = self.lower_operand(indent, expr)?;
                if src != dst {
                    self.emit(indent, format!("{dst} = copy {src}"), *l, *c, "copy");
                }
                let _ = (name, l, c);
                Ok(())
            }
            Expr::FieldRead {
                view,
                field,
                line,
                col,
            } => {
                let (struct_name, base_reg, base_offset, static_buf_len, parent_bufs) =
                    match self.vars.get(view) {
                        Some(VarBinding::StructView {
                            struct_name,
                            base_reg,
                            base_offset,
                            static_buf_len,
                            writable: _,
                            parent_bufs,
                        }) => (
                            struct_name.clone(),
                            base_reg.clone(),
                            base_offset.clone(),
                            *static_buf_len,
                            parent_bufs.clone(),
                        ),
                        Some(_) => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_PARSE,
                                format!("`{view}` is not a packed struct view"),
                                *line,
                                *col,
                            ));
                        }
                        None => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_UNINIT_VAR,
                                format!("use of undeclared struct view `{view}`"),
                                *line,
                                *col,
                            ));
                        }
                    };
                self.check_ancestors_not_frozen(view, &parent_bufs, *line, *col)?;
                let def = self.structs.get(&struct_name).cloned().ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_UNKNOWN_STRUCT,
                        format!("unknown struct `{struct_name}`"),
                        *line,
                        *col,
                    )
                })?;
                let f = def.field(field).ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_UNKNOWN_FIELD,
                        format!("unknown field `{field}` on packed struct `{struct_name}`"),
                        *line,
                        *col,
                    )
                })?;
                let off_op = match base_offset {
                    ViewBaseOffset::Const(base_off) => {
                        let abs_off = base_off.checked_add(f.offset).ok_or_else(|| {
                            StructuredError::new(
                                E_STRUCTURED_BOUNDS_OOB,
                                "field offset overflow",
                                *line,
                                *col,
                            )
                        })?;
                        Self::check_static_bounds(
                            view,
                            static_buf_len,
                            abs_off,
                            f.ty.byte_len(),
                            *line,
                            *col,
                        )?;
                        abs_off.to_string()
                    }
                    ViewBaseOffset::Reg(base_r) => {
                        if f.offset == 0 {
                            base_r
                        } else {
                            let tmp = self.alloc_reg();
                            self.emit(
                                indent,
                                format!("{tmp} = i64.add {base_r}, {}", f.offset),
                                *line,
                                *col,
                                "field_offset",
                            );
                            tmp
                        }
                    }
                };
                self.emit(
                    indent,
                    format!("{dst} = {} {base_reg}, {off_op}", f.ty.nssa_load_op()),
                    *line,
                    *col,
                    "struct_field_load",
                );
                Ok(())
            }
            Expr::BufLoad {
                buf,
                ty,
                offset,
                line,
                col,
            } => {
                let resolved = self.lookup_buffer(buf, false, *line, *col)?;
                let (off_op, _) = self.lower_and_check_buffer_offset(
                    indent,
                    buf,
                    &resolved,
                    offset,
                    ty.byte_len(),
                    *line,
                    *col,
                )?;
                self.emit(
                    indent,
                    format!(
                        "{dst} = {} {}, {off_op}",
                        ty.nssa_load_op(),
                        resolved.base_reg
                    ),
                    *line,
                    *col,
                    "buf_load",
                );
                Ok(())
            }
            Expr::Unary {
                op,
                expr,
                line,
                col,
            } => {
                let inner = self.lower_operand(indent, expr)?;
                match op {
                    UnaryOp::LogicalNot => {
                        self.emit(
                            indent,
                            format!("{dst} = i64.eq {inner}, 0"),
                            *line,
                            *col,
                            "unary_not",
                        );
                    }
                    UnaryOp::BitNot => {
                        self.emit(
                            indent,
                            format!("{dst} = i64.xor {inner}, 18446744073709551615"),
                            *line,
                            *col,
                            "unary_bitnot",
                        );
                    }
                    UnaryOp::Neg => {
                        self.emit(
                            indent,
                            format!("{dst} = i64.sub 0, {inner}"),
                            *line,
                            *col,
                            "unary_neg",
                        );
                    }
                }
                Ok(())
            }
            Expr::Binary {
                op,
                lhs,
                rhs,
                line,
                col,
            } => {
                let l_op = self.lower_operand(indent, lhs)?;
                let r_op = self.lower_operand(indent, rhs)?;
                self.emit(
                    indent,
                    format!("{dst} = {} {l_op}, {r_op}", op.nssa_op()),
                    *line,
                    *col,
                    "binop",
                );
                Ok(())
            }
            Expr::SignedCmp {
                is_le,
                lhs,
                rhs,
                line,
                col,
            } => {
                let l_op = self.lower_operand(indent, lhs)?;
                let r_op = self.lower_operand(indent, rhs)?;
                let op_str = if *is_le { "i64.sle" } else { "i64.slt" };
                self.emit(
                    indent,
                    format!("{dst} = {op_str} {l_op}, {r_op}"),
                    *line,
                    *col,
                    "signed_cmp",
                );
                Ok(())
            }
            Expr::EnumVariant {
                enum_name,
                variant_name,
                line,
                col,
            } => {
                let disc = self.resolve_enum_variant(enum_name, variant_name, *line, *col)?;
                self.emit(
                    indent,
                    format!("{dst} = const {}", disc as u64),
                    *line,
                    *col,
                    "enum_variant",
                );
                Ok(())
            }
            Expr::Call {
                callee,
                args,
                line,
                col,
            } => self.lower_call_sw_into(indent, callee, args, dst, *line, *col),
        }
    }

    fn resolve_enum_variant(
        &self,
        enum_name: &str,
        variant_name: &str,
        line: usize,
        col: usize,
    ) -> Result<i64, StructuredError> {
        let def = self.enums.get(enum_name).ok_or_else(|| {
            StructuredError::new(
                E_STRUCTURED_UNKNOWN_ENUM,
                format!("unknown wire enum `{enum_name}`"),
                line,
                col,
            )
        })?;
        let variant = def.variant(variant_name).ok_or_else(|| {
            StructuredError::new(
                E_STRUCTURED_UNKNOWN_VARIANT,
                format!("unknown variant `{variant_name}` on enum `{enum_name}`"),
                line,
                col,
            )
        })?;
        Ok(variant.discriminant)
    }

    fn lower_call_sw_into(
        &mut self,
        indent: usize,
        callee: &str,
        args: &[Expr],
        dst: &str,
        line: usize,
        col: usize,
    ) -> Result<(), StructuredError> {
        let info = self.callees.get(callee).cloned().ok_or_else(|| {
            StructuredError::new(
                E_STRUCTURED_UNKNOWN_FUNCTION,
                format!("call to unknown helper function `{callee}`"),
                line,
                col,
            )
        })?;
        if args.len() != info.params.len() {
            return Err(StructuredError::new(
                E_STRUCTURED_ARITY_MISMATCH,
                format!(
                    "call to `{callee}` passes {} arguments, expected {}",
                    args.len(),
                    info.params.len()
                ),
                line,
                col,
            ));
        }
        if args.is_empty() || args.len() > 4 {
            return Err(StructuredError::new(
                E_STRUCTURED_ARITY_MISMATCH,
                format!(
                    "call_sw to `{callee}` passes {} args (StoreWorld ABI requires 1..=4)",
                    args.len()
                ),
                line,
                col,
            ));
        }
        let mut arg_ops = Vec::with_capacity(args.len());
        for (arg_idx, (arg_expr, param)) in args.iter().zip(info.params.iter()).enumerate() {
            match param.kind {
                ParamKind::Scalar => {
                    let op = self.lower_operand(indent, arg_expr)?;
                    arg_ops.push(op);
                }
                ParamKind::BufRo | ParamKind::BufMut => {
                    let need_write = param.kind == ParamKind::BufMut;
                    let (al, ac) = arg_expr.span();
                    let Expr::Var(buf_name, _, _) = arg_expr else {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!(
                                "argument for buffer parameter `{}` of `{callee}` must be a buffer identifier",
                                param.name
                            ),
                            al,
                            ac,
                        ));
                    };
                    let resolved = self.lookup_buffer(buf_name, need_write, al, ac)?;
                    if let Some(required_len) =
                        info.param_required_bytes.get(arg_idx).copied().flatten()
                    {
                        let avail_len = resolved.static_len.ok_or_else(|| {
                            StructuredError::new(
                                E_STRUCTURED_BOUNDS_OOB,
                                format!(
                                    "buffer `{buf_name}` lacks static extent required by callee `{callee}` parameter `{}` ({required_len} bytes)",
                                    param.name
                                ),
                                al,
                                ac,
                            )
                        })?;
                        if avail_len < required_len {
                            return Err(StructuredError::new(
                                E_STRUCTURED_BOUNDS_OOB,
                                format!(
                                    "buffer `{buf_name}` extent {avail_len} is smaller than callee `{callee}` parameter `{}` required extent {required_len}",
                                    param.name
                                ),
                                al,
                                ac,
                            ));
                        }
                        let abs_end =
                            resolved.base_offset.checked_add(required_len).ok_or_else(|| {
                                StructuredError::new(
                                    E_STRUCTURED_BOUNDS_OOB,
                                    format!(
                                        "buffer `{buf_name}` offset + callee `{callee}` required extent overflows"
                                    ),
                                    al,
                                    ac,
                                )
                            })?;
                        if let Some(plen) = resolved.parent_len {
                            if abs_end > plen {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_BOUNDS_OOB,
                                    format!(
                                        "buffer `{buf_name}` call extent [{}..{abs_end}) exceeds parent extent {plen}",
                                        resolved.base_offset
                                    ),
                                    al,
                                    ac,
                                ));
                            }
                        }
                    }
                    if resolved.base_offset == 0 {
                        arg_ops.push(resolved.base_reg);
                    } else {
                        let ptr_reg = self.alloc_reg();
                        self.emit(
                            indent,
                            format!(
                                "{ptr_reg} = i64.add {}, {}",
                                resolved.base_reg, resolved.base_offset
                            ),
                            al,
                            ac,
                            "call_buf_offset",
                        );
                        arg_ops.push(ptr_reg);
                    }
                }
            }
        }
        self.emit(
            indent,
            format!(
                "{dst} = call_sw @{callee}#{}({})",
                info.import_id_hex.as_str(),
                arg_ops.join(", ")
            ),
            line,
            col,
            "call_sw",
        );
        Ok(())
    }

    fn lower_match_chain(
        &mut self,
        scrut_reg: &str,
        concrete_arms: &[(u64, &[Stmt], usize, usize)],
        wildcard_arm: Option<&[Stmt]>,
        indent: usize,
        pre_defined: &BTreeSet<String>,
    ) -> Result<BTreeSet<String>, StructuredError> {
        let Some((disc, body, arm_line, arm_col)) = concrete_arms.first().copied() else {
            if let Some(w_body) = wildcard_arm {
                self.defined = pre_defined.clone();
                let _ = self.lower_block(w_body, indent, false)?;
                return Ok(self.defined.clone());
            }
            return Ok(pre_defined.clone());
        };
        let rest = &concrete_arms[1..];
        let cmp_reg = self.alloc_reg();
        self.emit(
            indent,
            format!("{cmp_reg} = i64.eq {scrut_reg}, {disc}"),
            arm_line,
            arm_col,
            "match_cmp",
        );
        self.emit(
            indent,
            format!("if {cmp_reg} {{"),
            arm_line,
            arm_col,
            "match_if",
        );
        self.defined = pre_defined.clone();
        let _ = self.lower_block(body, indent + 1, false)?;
        let then_def = self.defined.clone();
        if rest.is_empty() && wildcard_arm.is_none() {
            self.emit(indent, "}".to_string(), arm_line, arm_col, "match_end");
            Ok(pre_defined.clone())
        } else {
            self.emit(
                indent,
                "} else {".to_string(),
                arm_line,
                arm_col,
                "match_else",
            );
            let else_def =
                self.lower_match_chain(scrut_reg, rest, wildcard_arm, indent + 1, pre_defined)?;
            self.emit(indent, "}".to_string(), arm_line, arm_col, "match_end");
            Ok(then_def.intersection(&else_def).cloned().collect())
        }
    }

    fn lower_match_stmt(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        indent: usize,
        line: usize,
        col: usize,
    ) -> Result<(), StructuredError> {
        if arms.is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_NONEXHAUSTIVE_MATCH,
                "empty `match` statement is non-exhaustive",
                line,
                col,
            ));
        }

        let mut enum_target: Option<String> = None;
        let mut saw_int_arm = false;
        let mut seen_variants: BTreeSet<String> = BTreeSet::new();
        let mut seen_ints: BTreeSet<i64> = BTreeSet::new();
        let mut concrete_arms: Vec<(u64, &[Stmt], usize, usize)> = Vec::new();
        let mut wildcard_arm: Option<&[Stmt]> = None;

        for (idx, arm) in arms.iter().enumerate() {
            if wildcard_arm.is_some() {
                return Err(StructuredError::new(
                    E_STRUCTURED_DUPLICATE_MATCH_ARM,
                    "unreachable `match` arm after `_` wildcard fallback",
                    arm.line,
                    arm.col,
                ));
            }
            match &arm.pattern {
                MatchPattern::Wildcard { line: wl, col: wc } => {
                    if idx + 1 != arms.len() {
                        return Err(StructuredError::new(
                            E_STRUCTURED_DUPLICATE_MATCH_ARM,
                            "`_` wildcard arm must be the final arm of `match`",
                            *wl,
                            *wc,
                        ));
                    }
                    wildcard_arm = Some(&arm.body);
                }
                MatchPattern::EnumVariant {
                    enum_name,
                    variant_name,
                    line: pl,
                    col: pc,
                } => {
                    if saw_int_arm {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            "cannot mix enum variant patterns with integer literal patterns in `match`",
                            *pl,
                            *pc,
                        ));
                    }
                    match &enum_target {
                        Some(existing) if existing != enum_name => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_PARSE,
                                format!(
                                    "cannot mix variants of enum `{enum_name}` with `{existing}` in `match`"
                                ),
                                *pl,
                                *pc,
                            ));
                        }
                        None => enum_target = Some(enum_name.clone()),
                        Some(_) => {}
                    }
                    let disc = self.resolve_enum_variant(enum_name, variant_name, *pl, *pc)?;
                    if !seen_variants.insert(variant_name.clone()) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_DUPLICATE_MATCH_ARM,
                            format!("duplicate `match` arm `{enum_name}::{variant_name}`"),
                            *pl,
                            *pc,
                        ));
                    }
                    concrete_arms.push((disc as u64, &arm.body, arm.line, arm.col));
                }
                MatchPattern::Int {
                    value,
                    line: pl,
                    col: pc,
                } => {
                    if enum_target.is_some() {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            "cannot mix integer literal patterns with enum variant patterns in `match`",
                            *pl,
                            *pc,
                        ));
                    }
                    saw_int_arm = true;
                    if !seen_ints.insert(*value) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_DUPLICATE_MATCH_ARM,
                            format!("duplicate integer `match` arm `{value}`"),
                            *pl,
                            *pc,
                        ));
                    }
                    concrete_arms.push((*value as u64, &arm.body, arm.line, arm.col));
                }
            }
        }

        if let Some(ref ename) = enum_target {
            let def = self.enums.get(ename).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_UNKNOWN_ENUM,
                    format!("unknown wire enum `{ename}`"),
                    line,
                    col,
                )
            })?;
            let missing: Vec<&str> = def
                .variants
                .iter()
                .filter(|v| !seen_variants.contains(&v.name))
                .map(|v| v.name.as_str())
                .collect();
            if !missing.is_empty() {
                return Err(StructuredError::new(
                    E_STRUCTURED_NONEXHAUSTIVE_MATCH,
                    format!(
                        "non-exhaustive `match` on enum `{ename}`: missing variant(s) {}",
                        missing.join(", ")
                    ),
                    line,
                    col,
                ));
            }
            if wildcard_arm.is_none() {
                return Err(StructuredError::new(
                    E_STRUCTURED_NONEXHAUSTIVE_MATCH,
                    format!(
                        "non-exhaustive `match` on untyped wire/i64 scrutinee against enum `{ename}` requires explicit `_ => {{ ... }}` fallback"
                    ),
                    line,
                    col,
                ));
            }
        } else if wildcard_arm.is_none() {
            return Err(StructuredError::new(
                E_STRUCTURED_NONEXHAUSTIVE_MATCH,
                "non-exhaustive `match` on `i64` scrutinee requires explicit `_ => { ... }` fallback",
                line,
                col,
            ));
        }

        let scrut_reg = self.alloc_reg();
        self.lower_expr_into(indent, scrutinee, &scrut_reg)?;
        let pre_defined = self.defined.clone();
        let post_defined = self.lower_match_chain(
            &scrut_reg,
            &concrete_arms,
            wildcard_arm,
            indent,
            &pre_defined,
        )?;
        self.defined = post_defined;
        Ok(())
    }

    fn lower_block(
        &mut self,
        stmts: &[Stmt],
        indent: usize,
        is_top_level: bool,
    ) -> Result<bool, StructuredError> {
        let mut saw_return = false;
        let saved_keys: BTreeSet<String> = self.vars.keys().cloned().collect();

        for stmt in stmts {
            if saw_return {
                let (l, c) = stmt_span(stmt);
                return Err(StructuredError::new(
                    E_STRUCTURED_UNREACHABLE_AFTER_RETURN,
                    "unreachable statement after terminal `return`",
                    l,
                    c,
                ));
            }
            match stmt {
                Stmt::LetScalar {
                    name,
                    mutable,
                    init,
                    line,
                    col,
                } => {
                    if self.vars.contains_key(name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("variable shadowing of `{name}` is forbidden"),
                            *line,
                            *col,
                        ));
                    }
                    let reg = self.alloc_reg();
                    self.lower_expr_into(indent, init, &reg)?;
                    self.vars.insert(
                        name.clone(),
                        VarBinding::Scalar {
                            reg,
                            mutable: *mutable,
                        },
                    );
                    self.defined.insert(name.clone());
                }
                Stmt::LetStructView {
                    name,
                    mutable,
                    struct_name,
                    buf_name,
                    offset,
                    line,
                    col,
                } => {
                    if self.vars.contains_key(name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("variable shadowing of `{name}` is forbidden"),
                            *line,
                            *col,
                        ));
                    }
                    let def = self.structs.get(struct_name).cloned().ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_UNKNOWN_STRUCT,
                            format!("unknown packed struct `{struct_name}`"),
                            *line,
                            *col,
                        )
                    })?;
                    let resolved = self.lookup_buffer(buf_name, *mutable, *line, *col)?;
                    let mut parent_bufs = resolved.parent_bufs.clone();
                    parent_bufs.push(buf_name.clone());
                    let (off_op, static_off) = self.lower_and_check_buffer_offset(
                        indent,
                        buf_name,
                        &resolved,
                        offset,
                        def.total_bytes,
                        *line,
                        *col,
                    )?;
                    let view_offset = if let Some(abs_off) = static_off {
                        ViewBaseOffset::Const(abs_off)
                    } else {
                        ViewBaseOffset::Reg(off_op)
                    };
                    let static_buf_len = match resolved.static_len {
                        Some(l) => {
                            let end = l.checked_add(resolved.base_offset).ok_or_else(|| {
                                StructuredError::new(
                                    E_STRUCTURED_BOUNDS_OOB,
                                    format!(
                                        "buffer extent overflow creating view `{name}` on `{buf_name}`"
                                    ),
                                    *line,
                                    *col,
                                )
                            })?;
                            if let Some(plen) = resolved.parent_len {
                                if end > plen {
                                    return Err(StructuredError::new(
                                        E_STRUCTURED_BOUNDS_OOB,
                                        format!(
                                            "sub-slice extent {end} exceeds parent extent {plen} for `{buf_name}`"
                                        ),
                                        *line,
                                        *col,
                                    ));
                                }
                            }
                            Some(end)
                        }
                        None => None,
                    };
                    self.vars.insert(
                        name.clone(),
                        VarBinding::StructView {
                            struct_name: struct_name.clone(),
                            base_reg: resolved.base_reg,
                            base_offset: view_offset,
                            static_buf_len,
                            writable: *mutable,
                            parent_bufs,
                        },
                    );
                    self.defined.insert(name.clone());
                }
                Stmt::AssignScalar {
                    name,
                    expr,
                    line,
                    col,
                } => {
                    if self.frozen_loop_vars.contains(name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_LOOP_MUTATION,
                            format!("cannot mutate enclosing loop variable/bound `{name}`"),
                            *line,
                            *col,
                        ));
                    }
                    let reg = match self.vars.get(name) {
                        Some(VarBinding::Scalar { reg, mutable }) => {
                            if !*mutable {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_IMMUTABLE_ASSIGN,
                                    format!("cannot reassign immutable `let` binding `{name}`"),
                                    *line,
                                    *col,
                                ));
                            }
                            reg.clone()
                        }
                        Some(_) => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_PARSE,
                                format!("cannot assign scalar expression to non-scalar `{name}`"),
                                *line,
                                *col,
                            ));
                        }
                        None => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_UNINIT_VAR,
                                format!("assignment to undeclared variable `{name}`"),
                                *line,
                                *col,
                            ));
                        }
                    };
                    self.lower_expr_into(indent, expr, &reg)?;
                    self.defined.insert(name.clone());
                }
                Stmt::FieldWrite {
                    view,
                    field,
                    val,
                    line,
                    col,
                } => {
                    let (struct_name, base_reg, base_offset, static_buf_len, writable, parent_bufs) =
                        match self.vars.get(view) {
                            Some(VarBinding::StructView {
                                struct_name,
                                base_reg,
                                base_offset,
                                static_buf_len,
                                writable,
                                parent_bufs,
                            }) => (
                                struct_name.clone(),
                                base_reg.clone(),
                                base_offset.clone(),
                                *static_buf_len,
                                *writable,
                                parent_bufs.clone(),
                            ),
                            Some(_) => {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_PARSE,
                                    format!("`{view}` is not a packed struct view"),
                                    *line,
                                    *col,
                                ));
                            }
                            None => {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_UNINIT_VAR,
                                    format!("use of undeclared struct view `{view}`"),
                                    *line,
                                    *col,
                                ));
                            }
                        };
                    self.check_ancestors_not_frozen(view, &parent_bufs, *line, *col)?;
                    if !writable {
                        return Err(StructuredError::new(
                            E_STRUCTURED_RO_WRITE,
                            format!("cannot write field `{field}` on read-only view `{view}`"),
                            *line,
                            *col,
                        ));
                    }
                    let def = self.structs.get(&struct_name).cloned().ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_UNKNOWN_STRUCT,
                            format!("unknown struct `{struct_name}`"),
                            *line,
                            *col,
                        )
                    })?;
                    let f = def.field(field).ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_UNKNOWN_FIELD,
                            format!("unknown field `{field}` on packed struct `{struct_name}`"),
                            *line,
                            *col,
                        )
                    })?;
                    let off_op = match base_offset {
                        ViewBaseOffset::Const(base_off) => {
                            let abs_off = base_off.checked_add(f.offset).ok_or_else(|| {
                                StructuredError::new(
                                    E_STRUCTURED_BOUNDS_OOB,
                                    "field offset overflow",
                                    *line,
                                    *col,
                                )
                            })?;
                            Self::check_static_bounds(
                                view,
                                static_buf_len,
                                abs_off,
                                f.ty.byte_len(),
                                *line,
                                *col,
                            )?;
                            abs_off.to_string()
                        }
                        ViewBaseOffset::Reg(base_r) => {
                            if f.offset == 0 {
                                base_r
                            } else {
                                let tmp = self.alloc_reg();
                                self.emit(
                                    indent,
                                    format!("{tmp} = i64.add {base_r}, {}", f.offset),
                                    *line,
                                    *col,
                                    "field_offset",
                                );
                                tmp
                            }
                        }
                    };
                    let val_op = self.lower_operand(indent, val)?;
                    self.emit(
                        indent,
                        format!("{} {base_reg}, {off_op}, {val_op}", f.ty.nssa_store_op()),
                        *line,
                        *col,
                        "struct_field_store",
                    );
                }
                Stmt::BufStore {
                    buf,
                    ty,
                    offset,
                    val,
                    line,
                    col,
                } => {
                    let resolved = self.lookup_buffer(buf, true, *line, *col)?;
                    let (off_op, _) = self.lower_and_check_buffer_offset(
                        indent,
                        buf,
                        &resolved,
                        offset,
                        ty.byte_len(),
                        *line,
                        *col,
                    )?;
                    let val_op = self.lower_operand(indent, val)?;
                    self.emit(
                        indent,
                        format!(
                            "{} {}, {off_op}, {val_op}",
                            ty.nssa_store_op(),
                            resolved.base_reg
                        ),
                        *line,
                        *col,
                        "buf_store",
                    );
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    line,
                    col,
                } => {
                    let cond_op = self.lower_operand(indent, cond)?;
                    self.emit(indent, format!("if {cond_op} {{"), *line, *col, "if");
                    let pre_defined = self.defined.clone();
                    let _ = self.lower_block(then_body, indent + 1, false)?;
                    let then_defined = self.defined.clone();
                    if else_body.is_empty() {
                        self.emit(indent, "}".to_string(), *line, *col, "if_end");
                        self.defined = pre_defined;
                    } else {
                        self.emit(indent, "} else {".to_string(), *line, *col, "else");
                        self.defined = pre_defined;
                        let _ = self.lower_block(else_body, indent + 1, false)?;
                        let else_defined = self.defined.clone();
                        self.emit(indent, "}".to_string(), *line, *col, "if_end");
                        self.defined = then_defined.intersection(&else_defined).cloned().collect();
                    }
                }
                Stmt::Match {
                    scrutinee,
                    arms,
                    line,
                    col,
                } => {
                    self.lower_match_stmt(scrutinee, arms, indent, *line, *col)?;
                }
                Stmt::CallDiscard {
                    callee,
                    args,
                    line,
                    col,
                } => {
                    let discard_reg = self.alloc_reg();
                    self.lower_call_sw_into(indent, callee, args, &discard_reg, *line, *col)?;
                }
                Stmt::For {
                    iter_var,
                    bound,
                    bound_text,
                    invariants,
                    body,
                    line,
                    col,
                } => {
                    if self.vars.contains_key(iter_var) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("loop iterator `{iter_var}` shadows an existing binding"),
                            *line,
                            *col,
                        ));
                    }
                    let bound_op = self.lower_operand(indent, bound)?;
                    let loop_index = self.next_loop_index;
                    self.next_loop_index += 1;
                    for (clause, inv_line) in invariants {
                        self.emit(
                            indent,
                            format!("// @invariant({clause})"),
                            *inv_line,
                            1,
                            "loop_invariant",
                        );
                        self.loop_invariants.push(StructuredLoopInvariant {
                            loop_index,
                            iter_var: iter_var.clone(),
                            bound_expr: bound_text.clone(),
                            clause: clause.clone(),
                            src_line: *inv_line,
                        });
                    }
                    let iter_reg = self.alloc_reg();
                    self.emit(
                        indent,
                        format!("for {iter_reg} in 0..{bound_op} {{"),
                        *line,
                        *col,
                        "for",
                    );
                    let pre_defined = self.defined.clone();
                    let bound_var_opt = if let Expr::Var(ref bv, _, _) = bound {
                        Some(bv.clone())
                    } else {
                        None
                    };
                    let static_loop_bound = match bound {
                        Expr::Int(n, _, _) => Some(*n),
                        Expr::Var(bv, _, _) => self.arg_upper_bounds.get(bv).copied(),
                        _ => None,
                    };
                    self.vars.insert(
                        iter_var.clone(),
                        VarBinding::Scalar {
                            reg: iter_reg,
                            mutable: false,
                        },
                    );
                    self.defined.insert(iter_var.clone());
                    let inserted_loop_bound = if let Some(ub) = static_loop_bound {
                        self.loop_var_upper_bounds.insert(iter_var.clone(), ub);
                        true
                    } else {
                        false
                    };
                    let inserted_iter = self.frozen_loop_vars.insert(iter_var.clone());
                    let inserted_bound = bound_var_opt
                        .as_ref()
                        .map(|bv| self.frozen_loop_vars.insert(bv.clone()))
                        .unwrap_or(false);
                    self.loop_depth += 1;
                    let body_res = self.lower_block(body, indent + 1, false);
                    self.loop_depth = self.loop_depth.saturating_sub(1);
                    if inserted_loop_bound {
                        self.loop_var_upper_bounds.remove(iter_var);
                    }
                    if inserted_iter {
                        self.frozen_loop_vars.remove(iter_var);
                    }
                    if inserted_bound {
                        if let Some(bv) = bound_var_opt {
                            self.frozen_loop_vars.remove(&bv);
                        }
                    }
                    self.vars.remove(iter_var);
                    self.defined = pre_defined;
                    body_res?;
                    self.emit(indent, "}".to_string(), *line, *col, "for_end");
                }
                Stmt::Split {
                    kind,
                    parent_buf,
                    split_offset,
                    left_name,
                    right_name,
                    body,
                    line,
                    col,
                } => {
                    if left_name == right_name
                        || self.vars.contains_key(left_name)
                        || self.vars.contains_key(right_name)
                    {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("split bindings `|{left_name}, {right_name}|` shadow an existing binding"),
                            *line,
                            *col,
                        ));
                    }
                    let resolved = self.lookup_buffer(parent_buf, true, *line, *col)?;
                    let base_reg = resolved.base_reg;
                    let base_off = resolved.base_offset;
                    let mut child_parents = resolved.parent_bufs;
                    child_parents.push(parent_buf.clone());
                    let total_len = resolved.static_len.ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            format!(
                                "split on `{parent_buf}` requires a static `@pre writable_const` byte extent"
                            ),
                            *line,
                            *col,
                        )
                    })?;
                    let slice_end = base_off.checked_add(total_len).ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            "split parent extent overflow",
                            *line,
                            *col,
                        )
                    })?;
                    let root_parent_len = match resolved.parent_len {
                        Some(plen) => {
                            if slice_end > plen {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_BOUNDS_OOB,
                                    format!(
                                        "split slice end {slice_end} exceeds parent buffer extent {plen}"
                                    ),
                                    *line,
                                    *col,
                                ));
                            }
                            Some(plen)
                        }
                        None => Some(slice_end),
                    };
                    if *split_offset > total_len {
                        return Err(StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            format!(
                                "split offset {split_offset} exceeds `{parent_buf}` extent {total_len}"
                            ),
                            *line,
                            *col,
                        ));
                    }
                    let right_offset = base_off.checked_add(*split_offset).ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            "split right offset overflow",
                            *line,
                            *col,
                        )
                    })?;
                    let right_len = total_len - *split_offset;
                    let kind_label = match kind {
                        SplitAnnotationKind::SplitMut => "split_mut",
                        SplitAnnotationKind::ParSplitMut => "par_split_mut",
                    };
                    self.emit(
                        indent,
                        format!(
                            "// @{kind_label} {parent_buf} @ {split_offset} -> |{left_name}: [0..{split_offset}), {right_name}: [{split_offset}..{total_len})|"
                        ),
                        *line,
                        *col,
                        kind_label,
                    );
                    self.split_annotations.push(DisjointSplitAnnotation {
                        kind: *kind,
                        parent_buf: parent_buf.clone(),
                        split_offset: *split_offset,
                        left_name: left_name.clone(),
                        right_name: right_name.clone(),
                        left_offset: base_off,
                        left_len: *split_offset,
                        right_offset,
                        right_len,
                        src_line: *line,
                    });

                    // Freeze parent buffer for lexical duration of the split block.
                    if let Some(VarBinding::Buffer {
                        base_reg: _,
                        base_offset: _,
                        static_len: _,
                        parent_len: _,
                        writable: _,
                        frozen,
                        parent_bufs: _,
                    }) = self.vars.get_mut(parent_buf)
                    {
                        *frozen = true;
                    }
                    self.vars.insert(
                        left_name.clone(),
                        VarBinding::Buffer {
                            base_reg: base_reg.clone(),
                            base_offset: base_off,
                            static_len: Some(*split_offset),
                            parent_len: root_parent_len,
                            writable: true,
                            frozen: false,
                            parent_bufs: child_parents.clone(),
                        },
                    );
                    self.vars.insert(
                        right_name.clone(),
                        VarBinding::Buffer {
                            base_reg,
                            base_offset: right_offset,
                            static_len: Some(right_len),
                            parent_len: root_parent_len,
                            writable: true,
                            frozen: false,
                            parent_bufs: child_parents,
                        },
                    );
                    let res = self.lower_block(body, indent, false);
                    self.vars.remove(left_name);
                    self.vars.remove(right_name);
                    if let Some(VarBinding::Buffer {
                        base_reg: _,
                        base_offset: _,
                        static_len: _,
                        parent_len: _,
                        writable: _,
                        frozen,
                        parent_bufs: _,
                    }) = self.vars.get_mut(parent_buf)
                    {
                        *frozen = false;
                    }
                    res?;
                }
                Stmt::Break { cond, line, col } => {
                    if self.loop_depth == 0 {
                        return Err(StructuredError::new(
                            E_STRUCTURED_BREAK_OUTSIDE_LOOP,
                            "`break` / `break_if` is only permitted inside a `for` loop",
                            *line,
                            *col,
                        ));
                    }
                    let cond_op = match cond {
                        Some(expr) => self.lower_operand(indent, expr)?,
                        None => "1".to_string(),
                    };
                    self.emit(
                        indent,
                        format!("break_if {cond_op}"),
                        *line,
                        *col,
                        "break_if",
                    );
                }
                Stmt::Return { expr, line, col } => {
                    if !is_top_level {
                        return Err(StructuredError::new(
                            E_STRUCTURED_NONTERMINAL_RETURN,
                            "`return` is only permitted as the terminal top-level statement",
                            *line,
                            *col,
                        ));
                    }
                    let ret_op = self.lower_operand(indent, expr)?;
                    self.emit(indent, format!("ret {ret_op}"), *line, *col, "ret");
                    saw_return = true;
                }
            }
        }

        // Remove block-scoped locals on block exit so sibling blocks stay clean.
        if !is_top_level {
            let current_keys: Vec<String> = self.vars.keys().cloned().collect();
            for k in current_keys {
                if !saved_keys.contains(&k) {
                    self.vars.remove(&k);
                    self.defined.remove(&k);
                }
            }
        }
        Ok(saw_return)
    }
}

fn stmt_span(stmt: &Stmt) -> (usize, usize) {
    match stmt {
        Stmt::LetScalar {
            name: _,
            mutable: _,
            init: _,
            line,
            col,
        }
        | Stmt::LetStructView {
            name: _,
            mutable: _,
            struct_name: _,
            buf_name: _,
            offset: _,
            line,
            col,
        }
        | Stmt::AssignScalar {
            name: _,
            expr: _,
            line,
            col,
        }
        | Stmt::FieldWrite {
            view: _,
            field: _,
            val: _,
            line,
            col,
        }
        | Stmt::BufStore {
            buf: _,
            ty: _,
            offset: _,
            val: _,
            line,
            col,
        }
        | Stmt::If {
            cond: _,
            then_body: _,
            else_body: _,
            line,
            col,
        }
        | Stmt::Match {
            scrutinee: _,
            arms: _,
            line,
            col,
        }
        | Stmt::CallDiscard {
            callee: _,
            args: _,
            line,
            col,
        }
        | Stmt::For {
            iter_var: _,
            bound: _,
            bound_text: _,
            invariants: _,
            body: _,
            line,
            col,
        }
        | Stmt::Split {
            kind: _,
            parent_buf: _,
            split_offset: _,
            left_name: _,
            right_name: _,
            body: _,
            line,
            col,
        }
        | Stmt::Break { cond: _, line, col }
        | Stmt::Return { expr: _, line, col } => (*line, *col),
    }
}

struct LowerFnOptions<'a> {
    packed_structs: &'a [PackedStructDef],
    wire_enums: &'a [WireEnumDef],
    callees: &'a BTreeMap<String, CalleeLoweringInfo>,
    exact_imports: Option<&'a ExactImportCatalog>,
    structured_source_blake3: &'a Blake3Hex,
    auto_world_token_if_mut_call: bool,
    header_comment: Option<String>,
}

fn lower_parsed_fn(
    func: &ParsedFn,
    opts: &LowerFnOptions<'_>,
) -> Result<(LoweredStructuredProgram, StoreWorldSsaProgram), StructuredError> {
    let mut lowerer = Lowerer::new(opts.packed_structs, opts.wire_enums, opts.callees.clone());

    if let Some(ref comment) = opts.header_comment {
        lowerer.emit(0, comment.clone(), func.line, func.col, "par_worker_header");
    }

    // Resolve `@pre` clauses and record static buffer extents per parameter index.
    let mut readable_extents: BTreeMap<usize, u64> = BTreeMap::new();
    let mut writable_extents: BTreeMap<usize, u64> = BTreeMap::new();
    let mut writable_tables: BTreeSet<usize> = BTreeSet::new();
    let mut explicit_world_token = false;
    for pre in &func.pre_clauses {
        match pre {
            PreClause::ReadableConst {
                arg,
                bytes,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&func.params, arg, *line, *col)?;
                readable_extents.insert(idx, *bytes);
                lowerer.emit(
                    0,
                    format!("@pre readable_const {idx} {bytes}"),
                    *line,
                    *col,
                    "pre_readable_const",
                );
            }
            PreClause::WritableConst {
                arg,
                bytes,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&func.params, arg, *line, *col)?;
                writable_extents.insert(idx, *bytes);
                readable_extents.entry(idx).or_insert(*bytes);
                lowerer.emit(
                    0,
                    format!("@pre writable_const {idx} {bytes}"),
                    *line,
                    *col,
                    "pre_writable_const",
                );
            }
            PreClause::ReadableSlice {
                ptr_arg,
                len_arg,
                max_len,
                line,
                col,
            } => {
                let p = Lowerer::resolve_arg_ref(&func.params, ptr_arg, *line, *col)?;
                let l = Lowerer::resolve_arg_ref(&func.params, len_arg, *line, *col)?;
                lowerer.emit(
                    0,
                    format!("@pre readable_slice {p} {l} {max_len}"),
                    *line,
                    *col,
                    "pre_readable_slice",
                );
            }
            PreClause::WritableTable {
                ptr_arg,
                cap_arg,
                stride,
                max_cap,
                line,
                col,
            } => {
                let p = Lowerer::resolve_arg_ref(&func.params, ptr_arg, *line, *col)?;
                let c = Lowerer::resolve_arg_ref(&func.params, cap_arg, *line, *col)?;
                writable_tables.insert(p);
                lowerer.emit(
                    0,
                    format!("@pre writable_table {p} {c} {stride} {max_cap}"),
                    *line,
                    *col,
                    "pre_writable_table",
                );
            }
            PreClause::ArgBounds {
                arg,
                lo,
                hi,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&func.params, arg, *line, *col)?;
                if func.params[idx].kind == ParamKind::Scalar {
                    lowerer
                        .arg_upper_bounds
                        .entry(func.params[idx].name.clone())
                        .and_modify(|cur| *cur = (*cur).min(*hi))
                        .or_insert(*hi);
                }
                lowerer.emit(
                    0,
                    format!("@pre arg_bounds {idx} {lo} {hi}"),
                    *line,
                    *col,
                    "pre_arg_bounds",
                );
            }
            PreClause::HasWorldToken { value, line, col } => {
                explicit_world_token = true;
                lowerer.emit(
                    0,
                    format!("@pre has_world_token {value}"),
                    *line,
                    *col,
                    "pre_world_token",
                );
            }
        }
    }

    if opts.auto_world_token_if_mut_call
        && !explicit_world_token
        && (!writable_extents.is_empty() || !writable_tables.is_empty())
    {
        lowerer.emit(
            0,
            "@pre has_world_token true".to_string(),
            func.line,
            func.col,
            "pre_world_token",
        );
    }

    if !func.declared_effects.is_empty() {
        lowerer.emit(
            0,
            format!("// uses {{ {} }}", func.declared_effects.join(", ")),
            func.line,
            func.col,
            "uses_effects",
        );
    }

    // Bind parameters into scope and emit canonical `fn <name>(...) -> i64 {` header.
    let mut param_strs = Vec::with_capacity(func.params.len());
    let mut param_names = Vec::with_capacity(func.params.len());
    for (idx, p) in func.params.iter().enumerate() {
        param_names.push(p.name.clone());
        let reg = format!("%{}", p.name);
        match p.kind {
            ParamKind::BufRo => {
                let static_len = readable_extents.get(&idx).copied();
                param_strs.push(format!("buf.u8 {reg}"));
                lowerer.vars.insert(
                    p.name.clone(),
                    VarBinding::Buffer {
                        base_reg: reg,
                        base_offset: 0,
                        static_len,
                        parent_len: static_len,
                        writable: false,
                        frozen: false,
                        parent_bufs: Vec::new(),
                    },
                );
            }
            ParamKind::BufMut => {
                let static_len = writable_extents.get(&idx).copied();
                if static_len.is_none() && !writable_tables.contains(&idx) {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RO_WRITE,
                        format!(
                            "mutable buffer parameter `{}` requires an explicit writable `@pre` (`writable_const` or `writable_table`)",
                            p.name
                        ),
                        p.line,
                        1,
                    ));
                }
                param_strs.push(format!("buf.u8 {reg}"));
                lowerer.vars.insert(
                    p.name.clone(),
                    VarBinding::Buffer {
                        base_reg: reg,
                        base_offset: 0,
                        static_len,
                        parent_len: static_len,
                        writable: true,
                        frozen: false,
                        parent_bufs: Vec::new(),
                    },
                );
            }
            ParamKind::Scalar => {
                param_strs.push(format!("{reg}: i64"));
                lowerer.vars.insert(
                    p.name.clone(),
                    VarBinding::Scalar {
                        reg,
                        mutable: false,
                    },
                );
            }
        }
        lowerer.defined.insert(p.name.clone());
    }

    let first_param_line = func.params.first().map(|p| p.line).unwrap_or(func.line);
    lowerer.emit(
        0,
        format!("fn {}({}) -> i64 {{", func.fn_name, param_strs.join(", ")),
        first_param_line,
        1,
        "fn_header",
    );

    let saw_return = lowerer.lower_block(&func.body, 1, true)?;
    if !saw_return {
        return Err(StructuredError::new(
            E_STRUCTURED_MISSING_RETURN,
            format!(
                "function `{}` missing terminal `return <expr>;`",
                func.fn_name
            ),
            first_param_line,
            1,
        ));
    }
    lowerer.emit(0, "}".to_string(), first_param_line, 1, "fn_end");

    let nssa_source = format!("{}\n", lowerer.lines.join("\n"));

    // Mandatory round-trip parse + definite-assignment + type/slot verification via StoreWorld IR.
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_sw = match opts.exact_imports {
        Some(catalog) => parse_store_world_ssa_with_exact_imports(&nssa_source, &registry, catalog),
        None => parse_store_world_ssa(&nssa_source, &registry),
    }
    .map_err(|e| {
        StructuredError::new(
            E_STRUCTURED_NSSA_VERIFY,
            format!(
                "emitted .nssa failed StoreWorld verification ({}): {}",
                e.code, e.message
            ),
            func.line,
            func.col,
        )
    })?;
    let merkle_node = hash_store_world_as_merkle_v2(&parsed_sw).map_err(|e| {
        StructuredError::new(
            E_STRUCTURED_NSSA_VERIFY,
            format!(
                "emitted .nssa Merkle bridge failed ({}): {}",
                e.code, e.message
            ),
            func.line,
            func.col,
        )
    })?;
    let ssa_blake3 = Blake3Hex::parse(parsed_sw.ssa_blake3()).map_err(|e| {
        StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, func.line, func.col)
    })?;

    let lowered = LoweredStructuredProgram {
        fn_name: func.fn_name.clone(),
        param_names,
        nssa_source,
        ssa_blake3,
        merkle_blake3: merkle_node.merkle_blake3,
        structured_source_blake3: opts.structured_source_blake3.clone(),
        source_spans: lowerer.spans,
        packed_structs: opts.packed_structs.to_vec(),
        wire_enums: opts.wire_enums.to_vec(),
        declared_effects: func.declared_effects.clone(),
        contract_clauses: func.contract_clauses.clone(),
        loop_invariants: lowerer.loop_invariants,
        split_annotations: lowerer.split_annotations,
    };
    Ok((lowered, parsed_sw))
}

/// Parse, statically check, lower to canonical StoreWorld `.nssa`, and round-trip verify
/// through `parse_store_world_ssa` + `hash_store_world_as_merkle_v2`.
pub fn lower_structured_to_nssa(src: &str) -> Result<LoweredStructuredProgram, StructuredError> {
    let tokens = lex_structured(src)?;
    let mut parser = Parser::new(tokens);
    let unit = parser.parse_multi_unit(false)?;
    let func = &unit.functions[0];
    let structured_source_blake3 =
        Blake3Hex::parse(&blake3_domain(STRUCTURED_SOURCE_DOMAIN, src.as_bytes()))
            .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, 1, 1))?;
    let empty_callees = BTreeMap::new();
    let opts = LowerFnOptions {
        packed_structs: &unit.packed_structs,
        wire_enums: &unit.wire_enums,
        callees: &empty_callees,
        exact_imports: None,
        structured_source_blake3: &structured_source_blake3,
        auto_world_token_if_mut_call: false,
        header_comment: None,
    };
    let (lowered, _) = lower_parsed_fn(func, &opts)?;
    Ok(lowered)
}

// ============================================================================
// Multi-Function `.nsrc` Acyclic Compilation Units (`lower_structured_unit_to_nssa`)
// ============================================================================

fn collect_expr_calls(expr: &Expr, out: &mut Vec<(String, usize, usize)>) {
    match expr {
        Expr::Int(_, _, _)
        | Expr::Var(_, _, _)
        | Expr::FieldRead {
            view: _,
            field: _,
            line: _,
            col: _,
        }
        | Expr::EnumVariant {
            enum_name: _,
            variant_name: _,
            line: _,
            col: _,
        } => {}
        Expr::BufLoad {
            buf: _,
            ty: _,
            offset,
            line: _,
            col: _,
        } => collect_expr_calls(offset, out),
        Expr::Unary {
            op: _,
            expr: inner,
            line: _,
            col: _,
        } => collect_expr_calls(inner, out),
        Expr::Binary {
            op: _,
            lhs,
            rhs,
            line: _,
            col: _,
        }
        | Expr::SignedCmp {
            is_le: _,
            lhs,
            rhs,
            line: _,
            col: _,
        } => {
            collect_expr_calls(lhs, out);
            collect_expr_calls(rhs, out);
        }
        Expr::Call {
            callee,
            args,
            line,
            col,
        } => {
            for arg in args {
                collect_expr_calls(arg, out);
            }
            out.push((callee.clone(), *line, *col));
        }
    }
}

fn collect_stmt_calls(stmts: &[Stmt], out: &mut Vec<(String, usize, usize)>) {
    for stmt in stmts {
        match stmt {
            Stmt::LetScalar {
                name: _,
                mutable: _,
                init,
                line: _,
                col: _,
            } => collect_expr_calls(init, out),
            Stmt::LetStructView {
                name: _,
                mutable: _,
                struct_name: _,
                buf_name: _,
                offset,
                line: _,
                col: _,
            } => collect_expr_calls(offset, out),
            Stmt::AssignScalar {
                name: _,
                expr,
                line: _,
                col: _,
            } => collect_expr_calls(expr, out),
            Stmt::FieldWrite {
                view: _,
                field: _,
                val,
                line: _,
                col: _,
            } => collect_expr_calls(val, out),
            Stmt::BufStore {
                buf: _,
                ty: _,
                offset,
                val,
                line: _,
                col: _,
            } => {
                collect_expr_calls(offset, out);
                collect_expr_calls(val, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                line: _,
                col: _,
            } => {
                collect_expr_calls(cond, out);
                collect_stmt_calls(then_body, out);
                collect_stmt_calls(else_body, out);
            }
            Stmt::Match {
                scrutinee,
                arms,
                line: _,
                col: _,
            } => {
                collect_expr_calls(scrutinee, out);
                for arm in arms {
                    collect_stmt_calls(&arm.body, out);
                }
            }
            Stmt::For {
                iter_var: _,
                bound,
                bound_text: _,
                invariants: _,
                body,
                line: _,
                col: _,
            } => {
                collect_expr_calls(bound, out);
                collect_stmt_calls(body, out);
            }
            Stmt::Split {
                kind: _,
                parent_buf: _,
                split_offset: _,
                left_name: _,
                right_name: _,
                body,
                line: _,
                col: _,
            } => collect_stmt_calls(body, out),
            Stmt::CallDiscard {
                callee,
                args,
                line,
                col,
            } => {
                for arg in args {
                    collect_expr_calls(arg, out);
                }
                out.push((callee.clone(), *line, *col));
            }
            Stmt::Break {
                cond,
                line: _,
                col: _,
            } => {
                if let Some(c) = cond {
                    collect_expr_calls(c, out);
                }
            }
            Stmt::Return {
                expr,
                line: _,
                col: _,
            } => collect_expr_calls(expr, out),
        }
    }
}

fn topo_sort_unit_functions(
    functions: &[ParsedFn],
) -> Result<(Vec<usize>, usize), StructuredError> {
    let mut name_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, f) in functions.iter().enumerate() {
        name_to_idx.insert(f.fn_name.as_str(), i);
    }

    let mut edges: Vec<Vec<(usize, usize, usize)>> = vec![Vec::new(); functions.len()];
    let mut in_degree: Vec<usize> = vec![0; functions.len()];
    for (caller_idx, f) in functions.iter().enumerate() {
        let mut calls = Vec::new();
        collect_stmt_calls(&f.body, &mut calls);
        let mut seen_callees = BTreeSet::new();
        for (callee_name, line, col) in calls {
            let Some(&callee_idx) = name_to_idx.get(callee_name.as_str()) else {
                return Err(StructuredError::new(
                    E_STRUCTURED_UNKNOWN_FUNCTION,
                    format!("call to unknown helper function `{callee_name}`"),
                    line,
                    col,
                ));
            };
            if caller_idx == callee_idx {
                return Err(StructuredError::new(
                    E_STRUCTURED_RECURSION_FORBIDDEN,
                    format!(
                        "direct recursion in `{callee_name}` is forbidden in first-order Noble SSA"
                    ),
                    line,
                    col,
                ));
            }
            if seen_callees.insert(callee_idx) {
                edges[caller_idx].push((callee_idx, line, col));
                in_degree[callee_idx] = in_degree[callee_idx].saturating_add(1);
            }
        }
    }

    // 3-color DFS post-order emits callees strictly before callers and catches all cycles.
    let mut state: Vec<u8> = vec![0; functions.len()];
    let mut order: Vec<usize> = Vec::with_capacity(functions.len());

    fn dfs_visit(
        node: usize,
        functions: &[ParsedFn],
        edges: &[Vec<(usize, usize, usize)>],
        state: &mut [u8],
        order: &mut Vec<usize>,
    ) -> Result<(), StructuredError> {
        state[node] = 1;
        for &(callee_idx, line, col) in &edges[node] {
            match state[callee_idx] {
                0 => dfs_visit(callee_idx, functions, edges, state, order)?,
                1 => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RECURSION_FORBIDDEN,
                        format!(
                            "mutual recursion cycle involving `{}` -> `{}` is forbidden in first-order Noble SSA",
                            functions[node].fn_name, functions[callee_idx].fn_name
                        ),
                        line,
                        col,
                    ));
                }
                _ => {}
            }
        }
        state[node] = 2;
        order.push(node);
        Ok(())
    }

    for idx in 0..functions.len() {
        if state[idx] == 0 {
            dfs_visit(idx, functions, &edges, &mut state, &mut order)?;
        }
    }

    // Entrypoint: unique root with in-degree 0, or the last declared root in source order.
    let entrypoint_idx = (0..functions.len())
        .rev()
        .find(|&i| in_degree[i] == 0)
        .unwrap_or_else(|| functions.len().saturating_sub(1));

    Ok((order, entrypoint_idx))
}

fn build_unit_portable_contract(
    func: &ParsedFn,
    parsed_sw: &StoreWorldSsaProgram,
) -> Result<PortableSwContract, StructuredError> {
    let entry_pre = parsed_sw.entry_pre().clone();
    let mut param_kinds = Vec::with_capacity(func.params.len());
    for (idx, p) in func.params.iter().enumerate() {
        let kind = match p.kind {
            ParamKind::Scalar => ParamContractKind::Scalar,
            ParamKind::BufRo => {
                let byte_len = entry_pre
                    .readable_const
                    .iter()
                    .find(|&&(a, _)| a == idx)
                    .map(|&(_, n)| n)
                    .unwrap_or(0);
                ParamContractKind::ReadableBuffer { byte_len }
            }
            ParamKind::BufMut => {
                let byte_len = entry_pre
                    .writable_const
                    .iter()
                    .find(|&&(a, _)| a == idx)
                    .map(|&(_, n)| n)
                    .unwrap_or(0);
                ParamContractKind::WritableBuffer { byte_len }
            }
        };
        param_kinds.push(kind);
    }
    let spec_payload = format!(
        "{}:{}:{}",
        func.fn_name,
        func.params.len(),
        parsed_sw.ssa_blake3()
    );
    let spec_id = Blake3Hex::parse(&blake3_domain(
        STRUCTURED_UNIT_SPEC_DOMAIN,
        spec_payload.as_bytes(),
    ))
    .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, func.line, func.col))?;
    Ok(PortableSwContract {
        spec_id,
        contract_name: func.fn_name.clone(),
        arity: func.params.len(),
        param_kinds,
        entry_pre,
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
    })
}

/// Parse, verify acyclicity (rejecting recursion with `E_STRUCTURED_RECURSION_FORBIDDEN`),
/// topologically sort (callees before callers), and lower a multi-function `.nsrc` compilation
/// unit to canonical StoreWorld `.nssa` functions linked by exact `SwImportId` `call_sw` sites.
pub fn lower_structured_unit_to_nssa(src: &str) -> Result<LoweredStructuredUnit, StructuredError> {
    let tokens = lex_structured(src)?;
    let mut parser = Parser::new(tokens);
    let unit = parser.parse_multi_unit(true)?;
    let (topo_indices, entrypoint_idx) = topo_sort_unit_functions(&unit.functions)?;
    for (idx, func) in unit.functions.iter().enumerate() {
        if idx != entrypoint_idx && func.params.len() > 4 {
            return Err(StructuredError::new(
                E_STRUCTURED_ARITY_MISMATCH,
                format!(
                    "helper function `{}` declares {} parameters, exceeding StoreWorld `call_sw` ABI maximum of 4",
                    func.fn_name,
                    func.params.len()
                ),
                func.line,
                func.col,
            ));
        }
    }
    let structured_source_blake3 =
        Blake3Hex::parse(&blake3_domain(STRUCTURED_SOURCE_DOMAIN, src.as_bytes()))
            .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, 1, 1))?;

    let mut catalog = ExactImportCatalog::new();
    let mut callees: BTreeMap<String, CalleeLoweringInfo> = BTreeMap::new();
    let mut lowered_fns: Vec<LoweredStructuredProgram> = Vec::with_capacity(unit.functions.len());
    let mut topo_names: Vec<String> = Vec::with_capacity(unit.functions.len());
    let mut import_ids: BTreeMap<String, Blake3Hex> = BTreeMap::new();

    for idx in topo_indices {
        let func = &unit.functions[idx];
        let mut calls = Vec::new();
        collect_stmt_calls(&func.body, &mut calls);
        let calls_mut_callee = calls
            .iter()
            .any(|(name, _, _)| callees.get(name).is_some_and(|c| c.writes_memory));

        let opts = LowerFnOptions {
            packed_structs: &unit.packed_structs,
            wire_enums: &unit.wire_enums,
            callees: &callees,
            exact_imports: Some(&catalog),
            structured_source_blake3: &structured_source_blake3,
            auto_world_token_if_mut_call: calls_mut_callee,
            header_comment: None,
        };
        let (lowered, parsed_sw) = lower_parsed_fn(func, &opts)?;
        let writes_memory = !parsed_sw.entry_pre().writable_const.is_empty()
            || !parsed_sw.entry_pre().writable_tables.is_empty();

        if func.params.len() <= 4 {
            let entry_pre = parsed_sw.entry_pre();
            let param_required_bytes: Vec<Option<u64>> = func
                .params
                .iter()
                .enumerate()
                .map(|(p_idx, p)| match p.kind {
                    ParamKind::Scalar => None,
                    ParamKind::BufRo => entry_pre
                        .readable_const
                        .iter()
                        .filter(|&&(a, _)| a == p_idx)
                        .map(|&(_, n)| n)
                        .max(),
                    ParamKind::BufMut => entry_pre
                        .writable_const
                        .iter()
                        .chain(entry_pre.readable_const.iter())
                        .filter(|&&(a, _)| a == p_idx)
                        .map(|&(_, n)| n)
                        .max(),
                })
                .collect();
            let contract = build_unit_portable_contract(func, &parsed_sw)?;
            let owned_effects = OwnedEffectSet::default();
            let import_id = catalog
                .register(func.fn_name.clone(), &parsed_sw, contract, owned_effects)
                .map_err(|e| {
                    StructuredError::new(
                        E_STRUCTURED_NSSA_VERIFY,
                        format!(
                            "failed registering helper `{}` in ExactImportCatalog: {e}",
                            func.fn_name
                        ),
                        func.line,
                        func.col,
                    )
                })?;
            let import_id_hex = import_id.to_blake3_hex();
            import_ids.insert(func.fn_name.clone(), import_id_hex.clone());
            callees.insert(
                func.fn_name.clone(),
                CalleeLoweringInfo {
                    params: func.params.clone(),
                    param_required_bytes,
                    import_id_hex,
                    writes_memory,
                },
            );
        }

        topo_names.push(func.fn_name.clone());
        lowered_fns.push(lowered);
    }

    Ok(LoweredStructuredUnit {
        entrypoint: unit.functions[entrypoint_idx].fn_name.clone(),
        topological_order: topo_names,
        functions: lowered_fns,
        import_ids,
        import_catalog: catalog,
        packed_structs: unit.packed_structs,
        wire_enums: unit.wire_enums,
        structured_source_blake3,
    })
}

fn eval_unit_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    let sh = (b & 63) as u32;
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(sh),
        ScalarBinOp::Shr => a.wrapping_shr(sh),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn unit_mem_load(mem: &BTreeMap<u64, u8>, addr: u64, width: LoadWidth, is_be: bool) -> u64 {
    let n = width.byte_len();
    let mut v = 0u64;
    for i in 0..n {
        let byte = u64::from(mem.get(&addr.wrapping_add(i as u64)).copied().unwrap_or(0));
        if is_be {
            v = (v << 8) | byte;
        } else {
            v |= byte << usize::saturating_mul(8, i);
        }
    }
    v
}

fn unit_mem_store(
    mem: &mut BTreeMap<u64, u8>,
    addr: u64,
    width: StoreWidth,
    val: u64,
    is_be: bool,
) {
    let n = width.byte_len();
    for i in 0..n {
        let shift = if is_be {
            usize::saturating_mul(8, n.saturating_sub(1).saturating_sub(i))
        } else {
            usize::saturating_mul(8, i)
        };
        let byte = ((val >> shift) & 0xFF) as u8;
        mem.insert(addr.wrapping_add(i as u64), byte);
    }
}

fn eval_unit_stmt(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    mem: &mut BTreeMap<u64, u8>,
    imports_by_hex: &BTreeMap<String, StoreWorldSsaProgram>,
    depth: usize,
) -> Result<bool, StructuredError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(false),
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(false)
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(false)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = eval_unit_binop(*op, slots[*lhs], slots[*rhs]);
            Ok(false)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            slots[*dst] = unit_mem_load(mem, addr, *width, false);
            Ok(false)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            slots[*dst] = unit_mem_load(mem, addr, *width, true);
            Ok(false)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            unit_mem_store(mem, addr, *width, slots[*val], false);
            Ok(false)
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            unit_mem_store(mem, addr, *width, slots[*val], true);
            Ok(false)
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => Err(StructuredError::new(
            E_STRUCTURED_NSSA_VERIFY,
            "builtin `call` not supported in unit evaluator",
            1,
            1,
        )),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash,
            args,
        } => {
            if depth >= MAX_UNIT_EVAL_CALL_DEPTH {
                return Err(StructuredError::new(
                    E_STRUCTURED_RECURSION_FORBIDDEN,
                    format!("call_sw evaluation depth exceeded cap {MAX_UNIT_EVAL_CALL_DEPTH}"),
                    1,
                    1,
                ));
            }
            let callee = imports_by_hex.get(callee_hash.as_str()).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_UNKNOWN_FUNCTION,
                    format!("missing unit callee for SwImportId `{callee_hash}`"),
                    1,
                    1,
                )
            })?;
            let call_args: Vec<u64> = args.iter().map(|&s| slots[s]).collect();
            slots[*dst] = eval_unit_prog(callee, &call_args, mem, imports_by_hex, depth + 1)?;
            Ok(false)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_unit_stmt(then_body, slots, mem, imports_by_hex, depth)
            } else {
                eval_unit_stmt(else_body, slots, mem, imports_by_hex, depth)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let count = slots[*count_slot];
            if count > MAX_UNIT_EVAL_FOR_ITERS {
                return Err(StructuredError::new(
                    E_STRUCTURED_NSSA_VERIFY,
                    format!(
                        "for loop count {count} exceeds evaluator cap {MAX_UNIT_EVAL_FOR_ITERS}"
                    ),
                    1,
                    1,
                ));
            }
            slots[*iter_slot] = 0;
            for i in 0..count {
                if eval_unit_stmt(body, slots, mem, imports_by_hex, depth)? {
                    break;
                }
                slots[*iter_slot] = i.wrapping_add(1);
            }
            Ok(false)
        }
        StoreWorldStmt::BreakIf { cond_slot } => Ok(slots[*cond_slot] != 0),
        StoreWorldStmt::Pair(a, b) => {
            if eval_unit_stmt(a, slots, mem, imports_by_hex, depth)? {
                Ok(true)
            } else {
                eval_unit_stmt(b, slots, mem, imports_by_hex, depth)
            }
        }
    }
}

fn eval_unit_prog(
    prog: &StoreWorldSsaProgram,
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
    imports_by_hex: &BTreeMap<String, StoreWorldSsaProgram>,
    depth: usize,
) -> Result<u64, StructuredError> {
    if args.len() < prog.arity() || args.len() > 6 {
        return Err(StructuredError::new(
            E_STRUCTURED_ARITY_MISMATCH,
            format!(
                "unit evaluator received {} args for `{}` (arity {})",
                args.len(),
                prog.fn_name(),
                prog.arity()
            ),
            1,
            1,
        ));
    }
    let mut slots = vec![0u64; prog.num_slots()];
    slots[..prog.arity()].copy_from_slice(&args[..prog.arity()]);
    let broke = eval_unit_stmt(prog.body(), &mut slots, mem, imports_by_hex, depth)?;
    if broke {
        return Err(StructuredError::new(
            E_STRUCTURED_BREAK_OUTSIDE_LOOP,
            "break_if escaped top-level function body",
            1,
            1,
        ));
    }
    Ok(slots[prog.ret_slot()])
}

/// Deterministic pure-Rust reference evaluator for a lowered multi-function `.nsrc` unit,
/// resolving every `call_sw @helper#<SwImportId>` strictly from `unit.import_catalog()`.
pub fn eval_structured_unit_entrypoint(
    unit: &LoweredStructuredUnit,
    args: &[u64],
    mem: &mut BTreeMap<u64, u8>,
) -> Result<u64, StructuredError> {
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let mut imports_by_hex: BTreeMap<String, StoreWorldSsaProgram> = BTreeMap::new();
    let mut entry_prog: Option<StoreWorldSsaProgram> = None;
    for func in unit.functions() {
        let parsed = parse_store_world_ssa_with_exact_imports(
            func.nssa_source(),
            &registry,
            unit.import_catalog(),
        )
        .map_err(|e| {
            StructuredError::new(
                E_STRUCTURED_NSSA_VERIFY,
                format!("failed re-parsing unit function `{}`: {e}", func.fn_name()),
                1,
                1,
            )
        })?;
        if let Some(id_hex) = unit.import_id(func.fn_name()) {
            imports_by_hex.insert(id_hex.as_str().to_string(), parsed.clone());
        }
        if func.fn_name() == unit.entrypoint() {
            entry_prog = Some(parsed);
        }
    }
    let entry = entry_prog.ok_or_else(|| {
        StructuredError::new(
            E_STRUCTURED_UNKNOWN_FUNCTION,
            format!("unit entrypoint `{}` not found", unit.entrypoint()),
            1,
            1,
        )
    })?;
    eval_unit_prog(&entry, args, mem, &imports_by_hex, 0)
}

// ============================================================================
// Native `par_split_mut` Multi-Worker Lowering (`lower_par_split_mut_native_plan`)
// ============================================================================

fn collect_expr_free_idents(
    expr: &Expr,
    bound: &BTreeSet<String>,
    out: &mut Vec<(String, usize, usize)>,
) {
    match expr {
        Expr::Int(_, _, _)
        | Expr::EnumVariant {
            enum_name: _,
            variant_name: _,
            line: _,
            col: _,
        } => {}
        Expr::Var(name, l, c) => {
            if !bound.contains(name) {
                out.push((name.clone(), *l, *c));
            }
        }
        Expr::FieldRead {
            view,
            field: _,
            line,
            col,
        } => {
            if !bound.contains(view) {
                out.push((view.clone(), *line, *col));
            }
        }
        Expr::BufLoad {
            buf,
            ty: _,
            offset,
            line,
            col,
        } => {
            if !bound.contains(buf) {
                out.push((buf.clone(), *line, *col));
            }
            collect_expr_free_idents(offset, bound, out);
        }
        Expr::Unary {
            op: _,
            expr: inner,
            line: _,
            col: _,
        } => collect_expr_free_idents(inner, bound, out),
        Expr::Binary {
            op: _,
            lhs,
            rhs,
            line: _,
            col: _,
        }
        | Expr::SignedCmp {
            is_le: _,
            lhs,
            rhs,
            line: _,
            col: _,
        } => {
            collect_expr_free_idents(lhs, bound, out);
            collect_expr_free_idents(rhs, bound, out);
        }
        Expr::Call {
            callee: _,
            args,
            line: _,
            col: _,
        } => {
            for arg in args {
                collect_expr_free_idents(arg, bound, out);
            }
        }
    }
}

fn collect_block_free_idents_and_writes(
    stmts: &[Stmt],
    outer_bound: &BTreeSet<String>,
    reads: &mut Vec<(String, usize, usize)>,
    scalar_writes: &mut Vec<(String, usize, usize)>,
) {
    let mut block_bound = outer_bound.clone();
    let mut ignored_nested_locals = Vec::new();
    for s in stmts {
        collect_stmt_free_idents_and_writes(
            s,
            &block_bound,
            reads,
            scalar_writes,
            &mut ignored_nested_locals,
            false,
        );
        match s {
            Stmt::LetScalar {
                name,
                mutable: _,
                init: _,
                line: _,
                col: _,
            }
            | Stmt::LetStructView {
                name,
                mutable: _,
                struct_name: _,
                buf_name: _,
                offset: _,
                line: _,
                col: _,
            } => {
                block_bound.insert(name.clone());
            }
            Stmt::AssignScalar {
                name: _,
                expr: _,
                line: _,
                col: _,
            }
            | Stmt::FieldWrite {
                view: _,
                field: _,
                val: _,
                line: _,
                col: _,
            }
            | Stmt::BufStore {
                buf: _,
                ty: _,
                offset: _,
                val: _,
                line: _,
                col: _,
            }
            | Stmt::If {
                cond: _,
                then_body: _,
                else_body: _,
                line: _,
                col: _,
            }
            | Stmt::Match {
                scrutinee: _,
                arms: _,
                line: _,
                col: _,
            }
            | Stmt::For {
                iter_var: _,
                bound: _,
                bound_text: _,
                invariants: _,
                body: _,
                line: _,
                col: _,
            }
            | Stmt::Split {
                kind: _,
                parent_buf: _,
                split_offset: _,
                left_name: _,
                right_name: _,
                body: _,
                line: _,
                col: _,
            }
            | Stmt::CallDiscard {
                callee: _,
                args: _,
                line: _,
                col: _,
            }
            | Stmt::Break {
                cond: _,
                line: _,
                col: _,
            }
            | Stmt::Return {
                expr: _,
                line: _,
                col: _,
            } => {}
        }
    }
}

fn collect_stmt_free_idents_and_writes(
    stmt: &Stmt,
    bound: &BTreeSet<String>,
    reads: &mut Vec<(String, usize, usize)>,
    scalar_writes: &mut Vec<(String, usize, usize)>,
    top_level_locals: &mut Vec<String>,
    is_root: bool,
) {
    match stmt {
        Stmt::LetScalar {
            name,
            mutable: _,
            init,
            line: _,
            col: _,
        } => {
            collect_expr_free_idents(init, bound, reads);
            if is_root {
                top_level_locals.push(name.clone());
            }
        }
        Stmt::LetStructView {
            name,
            mutable: _,
            struct_name: _,
            buf_name,
            offset,
            line,
            col,
        } => {
            if !bound.contains(buf_name) {
                reads.push((buf_name.clone(), *line, *col));
            }
            collect_expr_free_idents(offset, bound, reads);
            if is_root {
                top_level_locals.push(name.clone());
            }
        }
        Stmt::AssignScalar {
            name,
            expr,
            line,
            col,
        } => {
            if !bound.contains(name) {
                scalar_writes.push((name.clone(), *line, *col));
            }
            collect_expr_free_idents(expr, bound, reads);
        }
        Stmt::FieldWrite {
            view,
            field: _,
            val,
            line,
            col,
        } => {
            if !bound.contains(view) {
                reads.push((view.clone(), *line, *col));
            }
            collect_expr_free_idents(val, bound, reads);
        }
        Stmt::BufStore {
            buf,
            ty: _,
            offset,
            val,
            line,
            col,
        } => {
            if !bound.contains(buf) {
                reads.push((buf.clone(), *line, *col));
            }
            collect_expr_free_idents(offset, bound, reads);
            collect_expr_free_idents(val, bound, reads);
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
            line: _,
            col: _,
        } => {
            collect_expr_free_idents(cond, bound, reads);
            collect_block_free_idents_and_writes(then_body, bound, reads, scalar_writes);
            collect_block_free_idents_and_writes(else_body, bound, reads, scalar_writes);
        }
        Stmt::Match {
            scrutinee,
            arms,
            line: _,
            col: _,
        } => {
            collect_expr_free_idents(scrutinee, bound, reads);
            for arm in arms {
                collect_block_free_idents_and_writes(&arm.body, bound, reads, scalar_writes);
            }
        }
        Stmt::For {
            iter_var,
            bound: loop_bound_expr,
            bound_text: _,
            invariants: _,
            body,
            line: _,
            col: _,
        } => {
            collect_expr_free_idents(loop_bound_expr, bound, reads);
            let mut inner_bound = bound.clone();
            inner_bound.insert(iter_var.clone());
            collect_block_free_idents_and_writes(body, &inner_bound, reads, scalar_writes);
        }
        Stmt::Split {
            kind: _,
            parent_buf,
            split_offset: _,
            left_name,
            right_name,
            body,
            line,
            col,
        } => {
            if !bound.contains(parent_buf) {
                reads.push((parent_buf.clone(), *line, *col));
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(left_name.clone());
            inner_bound.insert(right_name.clone());
            collect_block_free_idents_and_writes(body, &inner_bound, reads, scalar_writes);
        }
        Stmt::CallDiscard {
            callee: _,
            args,
            line: _,
            col: _,
        } => {
            for arg in args {
                collect_expr_free_idents(arg, bound, reads);
            }
        }
        Stmt::Break {
            cond,
            line: _,
            col: _,
        } => {
            if let Some(c) = cond {
                collect_expr_free_idents(c, bound, reads);
            }
        }
        Stmt::Return {
            expr,
            line: _,
            col: _,
        } => collect_expr_free_idents(expr, bound, reads),
    }
}

fn find_nested_par_split_span(stmts: &[Stmt]) -> Option<(usize, usize)> {
    for stmt in stmts {
        match stmt {
            Stmt::Split {
                kind: SplitAnnotationKind::ParSplitMut,
                parent_buf: _,
                split_offset: _,
                left_name: _,
                right_name: _,
                body: _,
                line,
                col,
            } => return Some((*line, *col)),
            Stmt::Split {
                kind: SplitAnnotationKind::SplitMut,
                parent_buf: _,
                split_offset: _,
                left_name: _,
                right_name: _,
                body,
                line: _,
                col: _,
            } => {
                if let Some(pos) = find_nested_par_split_span(body) {
                    return Some(pos);
                }
            }
            Stmt::If {
                cond: _,
                then_body,
                else_body,
                line: _,
                col: _,
            } => {
                if let Some(pos) = find_nested_par_split_span(then_body) {
                    return Some(pos);
                }
                if let Some(pos) = find_nested_par_split_span(else_body) {
                    return Some(pos);
                }
            }
            Stmt::Match {
                scrutinee: _,
                arms,
                line: _,
                col: _,
            } => {
                for arm in arms {
                    if let Some(pos) = find_nested_par_split_span(&arm.body) {
                        return Some(pos);
                    }
                }
            }
            Stmt::For {
                iter_var: _,
                bound: _,
                bound_text: _,
                invariants: _,
                body,
                line: _,
                col: _,
            } => {
                if let Some(pos) = find_nested_par_split_span(body) {
                    return Some(pos);
                }
            }
            Stmt::LetScalar {
                name: _,
                mutable: _,
                init: _,
                line: _,
                col: _,
            }
            | Stmt::LetStructView {
                name: _,
                mutable: _,
                struct_name: _,
                buf_name: _,
                offset: _,
                line: _,
                col: _,
            }
            | Stmt::AssignScalar {
                name: _,
                expr: _,
                line: _,
                col: _,
            }
            | Stmt::FieldWrite {
                view: _,
                field: _,
                val: _,
                line: _,
                col: _,
            }
            | Stmt::BufStore {
                buf: _,
                ty: _,
                offset: _,
                val: _,
                line: _,
                col: _,
            }
            | Stmt::CallDiscard {
                callee: _,
                args: _,
                line: _,
                col: _,
            }
            | Stmt::Break {
                cond: _,
                line: _,
                col: _,
            }
            | Stmt::Return {
                expr: _,
                line: _,
                col: _,
            } => {}
        }
    }
    None
}

fn extract_sole_top_level_par_split<'a>(
    func: &'a ParsedFn,
) -> Result<(&'a str, u64, &'a str, &'a str, &'a [Stmt], usize, usize), StructuredError> {
    let par_indices: Vec<usize> = func
        .body
        .iter()
        .enumerate()
        .filter_map(|(i, stmt)| match stmt {
            Stmt::Split {
                kind: SplitAnnotationKind::ParSplitMut,
                parent_buf: _,
                split_offset: _,
                left_name: _,
                right_name: _,
                body: _,
                line: _,
                col: _,
            } => Some(i),
            _ => None,
        })
        .collect();

    if par_indices.is_empty() {
        return Err(StructuredError::new(
            E_STRUCTURED_MISSING_PAR_SPLIT,
            format!(
                "function `{}` does not contain a top-level `par_split_mut` block",
                func.fn_name
            ),
            func.line,
            func.col,
        ));
    }
    if par_indices.len() > 1 {
        let (sl, sc) = stmt_span(&func.body[par_indices[1]]);
        return Err(StructuredError::new(
            E_STRUCTURED_PAR_BRANCH_ESCAPE,
            format!(
                "function `{}` contains multiple top-level `par_split_mut` blocks; native worker dispatch requires exactly one",
                func.fn_name
            ),
            sl,
            sc,
        ));
    }
    let par_idx = par_indices[0];
    if par_idx > 0 {
        let (sl, sc) = stmt_span(&func.body[0]);
        return Err(StructuredError::new(
            E_STRUCTURED_PAR_BRANCH_ESCAPE,
            format!(
                "function `{}` contains executable statement(s) before `par_split_mut`; native worker dispatch forbids dropping outer statements",
                func.fn_name
            ),
            sl,
            sc,
        ));
    }
    let trailing = func.body.get(1..).unwrap_or(&[]);
    if trailing.is_empty() {
        return Err(StructuredError::new(
            E_STRUCTURED_MISSING_RETURN,
            format!(
                "function `{}` missing terminal `return 0;` after `par_split_mut`",
                func.fn_name
            ),
            func.line,
            func.col,
        ));
    }
    let is_sole_zero_return = trailing.len() == 1
        && matches!(
            &trailing[0],
            Stmt::Return {
                expr: Expr::Int(0, _, _),
                line: _,
                col: _,
            }
        );
    if !is_sole_zero_return {
        let (sl, sc) = stmt_span(&trailing[0]);
        return Err(StructuredError::new(
            E_STRUCTURED_PAR_BRANCH_ESCAPE,
            format!(
                "function `{}` contains executable statement(s) or non-zero return after \
                 `par_split_mut`; native worker dispatch requires only terminal `return 0;`",
                func.fn_name
            ),
            sl,
            sc,
        ));
    }

    let Stmt::Split {
        kind: SplitAnnotationKind::ParSplitMut,
        parent_buf,
        split_offset,
        left_name,
        right_name,
        body,
        line,
        col,
    } = &func.body[0]
    else {
        return Err(StructuredError::new(
            E_STRUCTURED_MISSING_PAR_SPLIT,
            format!(
                "function `{}` does not contain a top-level `par_split_mut` block",
                func.fn_name
            ),
            func.line,
            func.col,
        ));
    };

    if let Some((nl, nc)) = find_nested_par_split_span(body) {
        return Err(StructuredError::new(
            E_STRUCTURED_PAR_BRANCH_ESCAPE,
            format!(
                "nested `par_split_mut` inside `{}` is not supported in native worker dispatch",
                func.fn_name
            ),
            nl,
            nc,
        ));
    }

    Ok((
        parent_buf.as_str(),
        *split_offset,
        left_name.as_str(),
        right_name.as_str(),
        body.as_slice(),
        *line,
        *col,
    ))
}

fn compute_par_native_plan_blake3(
    parent_buf: &str,
    total_len: u64,
    split_offset: u64,
    left_offset: u64,
    left_len: u64,
    right_offset: u64,
    right_len: u64,
    left_ssa: &Blake3Hex,
    right_ssa: &Blake3Hex,
    left_merkle: &Blake3Hex,
    right_merkle: &Blake3Hex,
    source_blake3: &Blake3Hex,
) -> Result<Blake3Hex, StructuredError> {
    let mut payload = Vec::with_capacity(256);
    payload.extend_from_slice(&(parent_buf.len() as u64).to_le_bytes());
    payload.extend_from_slice(parent_buf.as_bytes());
    payload.extend_from_slice(&total_len.to_le_bytes());
    payload.extend_from_slice(&split_offset.to_le_bytes());
    payload.extend_from_slice(&left_offset.to_le_bytes());
    payload.extend_from_slice(&left_len.to_le_bytes());
    payload.extend_from_slice(&right_offset.to_le_bytes());
    payload.extend_from_slice(&right_len.to_le_bytes());
    payload.extend_from_slice(left_ssa.as_str().as_bytes());
    payload.extend_from_slice(right_ssa.as_str().as_bytes());
    payload.extend_from_slice(left_merkle.as_str().as_bytes());
    payload.extend_from_slice(right_merkle.as_str().as_bytes());
    payload.extend_from_slice(source_blake3.as_str().as_bytes());
    payload.push(0); // execution_admitted = false
    payload.push(0); // admitted = false
    Blake3Hex::parse(&blake3_domain(PAR_SPLIT_NATIVE_PLAN_DOMAIN, &payload))
        .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, 1, 1))
}

/// Lower a structured `.nsrc` function containing `par_split_mut(buf, mid) { |left, right| ... }`
/// into a sealed [`ParSplitNativeDispatchPlan`] holding two strictly disjoint, independently
/// verified StoreWorld `.nssa` worker entrypoints (`left_worker_nssa`, `right_worker_nssa`) with
/// static non-overlapping `@pre writable_const` bounds and alpha-normalized BLAKE3 digests.
///
/// Fails closed on frozen-parent accesses (`E_STRUCTURED_PARENT_FROZEN`), cross-branch dataflow
/// (`E_STRUCTURED_PAR_BRANCH_ESCAPE`), and static out-of-bounds accesses (`E_STRUCTURED_BOUNDS_OOB`).
pub fn lower_par_split_mut_native_plan(
    src: &str,
) -> Result<ParSplitNativeDispatchPlan, StructuredError> {
    let tokens = lex_structured(src)?;
    let mut parser = Parser::new(tokens);
    let unit = parser.parse_multi_unit(false)?;
    let func = &unit.functions[0];
    let structured_source_blake3 =
        Blake3Hex::parse(&blake3_domain(STRUCTURED_SOURCE_DOMAIN, src.as_bytes()))
            .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, 1, 1))?;

    let (parent_buf, split_offset, left_name, right_name, split_body, split_line, split_col) =
        extract_sole_top_level_par_split(func)?;

    if left_name == right_name
        || left_name == parent_buf
        || right_name == parent_buf
        || func
            .params
            .iter()
            .any(|p| p.name == left_name || p.name == right_name)
    {
        return Err(StructuredError::new(
            E_STRUCTURED_SHADOWING,
            format!("par_split_mut bindings `|{left_name}, {right_name}|` shadow an existing parameter or parent buffer"),
            split_line,
            split_col,
        ));
    }

    let parent_idx = func
        .params
        .iter()
        .position(|p| p.name == parent_buf)
        .ok_or_else(|| {
            StructuredError::new(
                E_STRUCTURED_UNINIT_VAR,
                format!("par_split_mut references unknown buffer `{parent_buf}`"),
                split_line,
                split_col,
            )
        })?;
    if func.params[parent_idx].kind != ParamKind::BufMut {
        return Err(StructuredError::new(
            E_STRUCTURED_RO_WRITE,
            format!("par_split_mut requires `&mut [u8]` buffer `{parent_buf}`"),
            split_line,
            split_col,
        ));
    }

    let mut total_len_opt: Option<u64> = None;
    let mut scalar_arg_bounds: BTreeMap<String, (u64, u64, usize, usize)> = BTreeMap::new();
    for pre in &func.pre_clauses {
        match pre {
            PreClause::WritableConst {
                arg,
                bytes,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&func.params, arg, *line, *col)?;
                if idx == parent_idx {
                    total_len_opt = Some(*bytes);
                }
            }
            PreClause::ArgBounds {
                arg,
                lo,
                hi,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&func.params, arg, *line, *col)?;
                scalar_arg_bounds.insert(func.params[idx].name.clone(), (*lo, *hi, *line, *col));
            }
            _ => {}
        }
    }

    let total_len = total_len_opt.ok_or_else(|| {
        StructuredError::new(
            E_STRUCTURED_BOUNDS_OOB,
            format!(
                "par_split_mut on `{parent_buf}` requires `@pre writable_const({parent_buf}, N)`"
            ),
            split_line,
            split_col,
        )
    })?;
    if split_offset == 0 || split_offset >= total_len {
        return Err(StructuredError::new(
            E_STRUCTURED_BOUNDS_OOB,
            format!(
                "par_split_mut split offset {split_offset} must lie strictly inside 1..{total_len} for `{parent_buf}`"
            ),
            split_line,
            split_col,
        ));
    }

    let outer_scalar_params: Vec<FnParam> = func
        .params
        .iter()
        .filter(|p| p.kind == ParamKind::Scalar)
        .cloned()
        .collect();
    if 1 + outer_scalar_params.len() > 4 {
        return Err(StructuredError::new(
            E_STRUCTURED_ARITY_MISMATCH,
            format!(
                "par_split_mut worker requires {} parameters (1 slice + {} scalars), exceeding StoreWorld maximum of 4",
                1 + outer_scalar_params.len(),
                outer_scalar_params.len()
            ),
            split_line,
            split_col,
        ));
    }
    let outer_scalar_names: BTreeSet<String> =
        outer_scalar_params.iter().map(|p| p.name.clone()).collect();
    let other_buf_names: BTreeSet<String> = func
        .params
        .iter()
        .filter(|p| p.kind != ParamKind::Scalar && p.name != parent_buf)
        .map(|p| p.name.clone())
        .collect();

    let mut left_locals: BTreeSet<String> = BTreeSet::new();
    let mut right_locals: BTreeSet<String> = BTreeSet::new();
    let mut shared_pure_locals: BTreeSet<String> = BTreeSet::new();
    let mut left_stmts: Vec<Stmt> = Vec::new();
    let mut right_stmts: Vec<Stmt> = Vec::new();
    let empty_bound: BTreeSet<String> = BTreeSet::new();

    for stmt in split_body {
        let mut reads = Vec::new();
        let mut scalar_writes = Vec::new();
        let mut new_locals = Vec::new();
        collect_stmt_free_idents_and_writes(
            stmt,
            &empty_bound,
            &mut reads,
            &mut scalar_writes,
            &mut new_locals,
            true,
        );

        for (ident, l, c) in reads.iter().chain(scalar_writes.iter()) {
            if ident == parent_buf {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARENT_FROZEN,
                    format!("parent buffer `{parent_buf}` is frozen inside `par_split_mut`"),
                    *l,
                    *c,
                ));
            }
            if other_buf_names.contains(ident) {
                return Err(StructuredError::new(
                    E_STRUCTURED_PAR_BRANCH_ESCAPE,
                    format!(
                        "parallel worker cannot capture foreign buffer parameter `{ident}` outside `{parent_buf}`"
                    ),
                    *l,
                    *c,
                ));
            }
        }
        for (target, l, c) in &scalar_writes {
            if outer_scalar_names.contains(target) || shared_pure_locals.contains(target) {
                return Err(StructuredError::new(
                    E_STRUCTURED_PAR_BRANCH_ESCAPE,
                    format!("parallel worker cannot mutate shared outer scalar `{target}`"),
                    *l,
                    *c,
                ));
            }
        }

        let touches_left = reads
            .iter()
            .chain(scalar_writes.iter())
            .any(|(id, _, _)| id == left_name || left_locals.contains(id));
        let touches_right = reads
            .iter()
            .chain(scalar_writes.iter())
            .any(|(id, _, _)| id == right_name || right_locals.contains(id));

        if touches_left && touches_right {
            let (sl, sc) = stmt_span(stmt);
            return Err(StructuredError::new(
                E_STRUCTURED_PAR_BRANCH_ESCAPE,
                format!(
                    "statement couples disjoint parallel branches `{left_name}` and `{right_name}`"
                ),
                sl,
                sc,
            ));
        }

        if touches_left {
            left_stmts.push(stmt.clone());
            for loc in new_locals {
                left_locals.insert(loc);
            }
        } else if touches_right {
            right_stmts.push(stmt.clone());
            for loc in new_locals {
                right_locals.insert(loc);
            }
        } else if let Stmt::LetScalar {
            name,
            mutable: false,
            init: _,
            line: _,
            col: _,
        } = stmt
        {
            shared_pure_locals.insert(name.clone());
            left_stmts.push(stmt.clone());
            right_stmts.push(stmt.clone());
        } else {
            let (sl, sc) = stmt_span(stmt);
            return Err(StructuredError::new(
                E_STRUCTURED_PAR_BRANCH_ESCAPE,
                "statement inside `par_split_mut` must exclusively target either the left or right sub-slice",
                sl,
                sc,
            ));
        }
    }

    let left_offset = 0u64;
    let left_len = split_offset;
    let right_offset = split_offset;
    let right_len = total_len - split_offset;

    let build_worker_fn = |worker_fn_name: String,
                           slice_param_name: &str,
                           slice_len: u64,
                           mut body: Vec<Stmt>|
     -> ParsedFn {
        let mut params = Vec::with_capacity(1 + outer_scalar_params.len());
        params.push(FnParam {
            name: slice_param_name.to_string(),
            kind: ParamKind::BufMut,
            line: split_line,
        });
        params.extend(outer_scalar_params.iter().cloned());

        let mut pre_clauses = vec![PreClause::WritableConst {
            arg: ArgRef::Name(slice_param_name.to_string()),
            bytes: slice_len,
            line: split_line,
            col: split_col,
        }];
        for sp in &outer_scalar_params {
            if let Some(&(lo, hi, bl, bc)) = scalar_arg_bounds.get(&sp.name) {
                pre_clauses.push(PreClause::ArgBounds {
                    arg: ArgRef::Name(sp.name.clone()),
                    lo,
                    hi,
                    line: bl,
                    col: bc,
                });
            }
        }
        body.push(Stmt::Return {
            expr: Expr::Int(0, split_line, split_col),
            line: split_line,
            col: split_col,
        });
        ParsedFn {
            pre_clauses,
            contract_clauses: Vec::new(),
            fn_name: worker_fn_name,
            params,
            declared_effects: func.declared_effects.clone(),
            body,
            line: split_line,
            col: split_col,
        }
    };

    let left_worker_fn = format!("{}__par_left", func.fn_name);
    let right_worker_fn = format!("{}__par_right", func.fn_name);
    let left_parsed = build_worker_fn(left_worker_fn.clone(), left_name, left_len, left_stmts);
    let right_parsed = build_worker_fn(right_worker_fn.clone(), right_name, right_len, right_stmts);

    let empty_callees = BTreeMap::new();
    let left_opts = LowerFnOptions {
        packed_structs: &unit.packed_structs,
        wire_enums: &unit.wire_enums,
        callees: &empty_callees,
        exact_imports: None,
        structured_source_blake3: &structured_source_blake3,
        auto_world_token_if_mut_call: false,
        header_comment: Some(format!(
            "// @par_worker_partition worker=0 offset={left_offset} len={left_len} total={total_len}"
        )),
    };
    let (left_lowered, _) = lower_parsed_fn(&left_parsed, &left_opts)?;

    let right_opts = LowerFnOptions {
        packed_structs: &unit.packed_structs,
        wire_enums: &unit.wire_enums,
        callees: &empty_callees,
        exact_imports: None,
        structured_source_blake3: &structured_source_blake3,
        auto_world_token_if_mut_call: false,
        header_comment: Some(format!(
            "// @par_worker_partition worker=1 offset={right_offset} len={right_len} total={total_len}"
        )),
    };
    let (right_lowered, _) = lower_parsed_fn(&right_parsed, &right_opts)?;

    let plan_blake3 = compute_par_native_plan_blake3(
        parent_buf,
        total_len,
        split_offset,
        left_offset,
        left_len,
        right_offset,
        right_len,
        left_lowered.ssa_blake3(),
        right_lowered.ssa_blake3(),
        left_lowered.merkle_blake3(),
        right_lowered.merkle_blake3(),
        &structured_source_blake3,
    )?;

    Ok(ParSplitNativeDispatchPlan {
        fn_name: func.fn_name.clone(),
        parent_buf: parent_buf.to_string(),
        total_len,
        split_offset,
        left_name: left_name.to_string(),
        right_name: right_name.to_string(),
        left_offset,
        left_len,
        right_offset,
        right_len,
        captured_scalar_params: outer_scalar_params.into_iter().map(|p| p.name).collect(),
        left_worker_fn,
        right_worker_fn,
        left_worker_nssa: left_lowered.nssa_source().to_string(),
        right_worker_nssa: right_lowered.nssa_source().to_string(),
        left_ssa_blake3: left_lowered.ssa_blake3().clone(),
        right_ssa_blake3: right_lowered.ssa_blake3().clone(),
        left_merkle_blake3: left_lowered.merkle_blake3().clone(),
        right_merkle_blake3: right_lowered.merkle_blake3().clone(),
        plan_blake3,
        structured_source_blake3,
    })
}
