#![forbid(unsafe_code)]
//! Explicit lexical region split-borrows (`Free`/`Linear` universes + `split_mut`).
//!
//! Austral-inspired closed universe discipline (`Universe::Free` vs `Universe::Linear`)
//! paired with pure-borrow lexical region scoping (`borrow_ro`, `borrow_mut`, `split_mut`).
//! Zero lifetime inference, zero raw pointers stored in memory, zero `Command::new`.
//!
//! Every checked program yields a sealed [`CheckedLexicalBorrowProgram`] whose pairwise
//! [`DisjointRegionWitness`] and [`DisjointSliceObligation`] certificates can ONLY be
//! minted by this module after pre-wrap bounds checking and lexical-scope discharge.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use crate::ir::blake3_domain;

/// Canonical BLAKE3 domain tag for checked lexical-borrow certificates.
pub const LEXICAL_BORROW_DOMAIN: &str = "noble-lexical-borrow/v1";

/// Maximum accepted lexical-borrow source size in bytes (256 KiB).
pub const MAX_LEXICAL_SOURCE_BYTES: usize = 262_144;

/// Maximum permitted lexical block nesting depth.
pub const MAX_LEXICAL_DEPTH: usize = 64;

/// Maximum permitted function parameters.
pub const MAX_LEXICAL_PARAMS: usize = 64;

/// Maximum permitted total statements across a program.
pub const MAX_LEXICAL_STMTS: usize = 4_096;

/// Maximum permitted total bindings across a program.
pub const MAX_LEXICAL_BINDINGS: usize = 4_096;

/// Maximum permitted discharged pairwise disjointness obligations.
pub const MAX_LEXICAL_OBLIGATIONS: usize = 16_384;

/// Maximum permitted lowered region memory accesses.
pub const MAX_LEXICAL_ACCESSES: usize = 4_096;

/// Maximum permitted tokens in a single lexical-borrow source unit.
const MAX_LEXICAL_TOKENS: usize = 32_768;

/// Austral-style closed type universe (`Free` copyable scalars vs `Linear` regions/borrows).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Universe {
    Free,
    Linear,
}

impl Universe {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Free => 1,
            Self::Linear => 2,
        }
    }
}

/// Closed value/region type system for lexical split-borrows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BorrowType {
    ScalarU64,
    LinearRegion { cap_len: u64 },
    SharedSlice { parent_root: u32 },
    MutSlice { parent_root: u32 },
}

impl BorrowType {
    /// Returns `Universe::Free` for scalars and `Universe::Linear` for regions and active borrows.
    pub const fn universe(&self) -> Universe {
        match self {
            Self::ScalarU64 => Universe::Free,
            Self::LinearRegion { cap_len: _ } => Universe::Linear,
            Self::SharedSlice { parent_root: _ } => Universe::Linear,
            Self::MutSlice { parent_root: _ } => Universe::Linear,
        }
    }

    const fn canonical_tag(&self) -> u8 {
        match self {
            Self::ScalarU64 => 1,
            Self::LinearRegion { cap_len: _ } => 2,
            Self::SharedSlice { parent_root: _ } => 3,
            Self::MutSlice { parent_root: _ } => 4,
        }
    }
}

/// Named field inside a composite record type for viral linearity computation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RecordField {
    pub name: String,
    pub ty: BorrowType,
}

/// Computes the Austral viral universe of a record: `Linear` if ANY field is `Linear`.
pub fn record_universe(fields: &[RecordField]) -> Universe {
    for field in fields {
        match field.ty.universe() {
            Universe::Linear => return Universe::Linear,
            Universe::Free => {}
        }
    }
    Universe::Free
}

/// Memory access byte width for lowered `.nssa` loads and stores.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AccessWidth {
    U8,
    U16,
    U32,
    U64,
}

impl AccessWidth {
    pub const fn byte_len(self) -> u64 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }

    pub const fn nssa_suffix(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
        }
    }

    const fn canonical_tag(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 3,
            Self::U64 => 4,
        }
    }
}

/// Pure scalar binary operations over `Universe::Free` `u64` values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ScalarOp {
    Add,
    Sub,
    Xor,
    And,
    Or,
}

impl ScalarOp {
    const fn nssa_name(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Xor => "xor",
            Self::And => "and",
            Self::Or => "or",
        }
    }
}

/// Scalar operand (`Universe::Free` variable reference or 64-bit literal).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ScalarOperand {
    Var(String),
    Const(u64),
}

/// Function parameter declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LexicalBorrowParam {
    pub name: String,
    pub ty: BorrowType,
}

/// Structured statement AST for explicit lexical region split-borrows.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "stmt", rename_all = "snake_case")]
pub enum LexicalBorrowStmt {
    LetConst {
        dst: String,
        value: u64,
    },
    LetBinOp {
        dst: String,
        op: ScalarOp,
        lhs: ScalarOperand,
        rhs: ScalarOperand,
    },
    LetLoad {
        dst: String,
        region: String,
        offset: u64,
        width: AccessWidth,
    },
    Store {
        region: String,
        offset: u64,
        width: AccessWidth,
        value: ScalarOperand,
    },
    MoveLinear {
        dst: String,
        src: String,
    },
    Consume {
        region: String,
    },
    BorrowRo {
        parent: String,
        alias: String,
        body: Vec<LexicalBorrowStmt>,
    },
    BorrowMut {
        parent: String,
        alias: String,
        body: Vec<LexicalBorrowStmt>,
    },
    SplitMut {
        parent: String,
        mid: u64,
        left: String,
        right: String,
        body: Vec<LexicalBorrowStmt>,
    },
    SplitSubrangesMut {
        parent: String,
        left_offset: u64,
        left_len: u64,
        right_offset: u64,
        right_len: u64,
        left: String,
        right: String,
        body: Vec<LexicalBorrowStmt>,
    },
    Return {
        value: ScalarOperand,
    },
}

/// Top-level lexical-borrow function AST.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LexicalBorrowProgram {
    pub fn_name: String,
    pub params: Vec<LexicalBorrowParam>,
    pub body: Vec<LexicalBorrowStmt>,
}

/// Closed fail-closed error taxonomy for lexical borrow parsing and checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum LexicalBorrowErrorCode {
    MutAlias,
    WriteThroughRo,
    ParentFrozen,
    LinearLeak,
    LinearUseAfterMove,
    SplitOob,
    BorrowEscape,
    TrailingSource,
    AccessOob,
    TypeMismatch,
    UnknownIdent,
    DuplicateBinding,
    Syntax,
    LimitExceeded,
}

impl LexicalBorrowErrorCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MutAlias => "E_LB_MUT_ALIAS",
            Self::WriteThroughRo => "E_LB_WRITE_THROUGH_RO",
            Self::ParentFrozen => "E_LB_PARENT_FROZEN",
            Self::LinearLeak => "E_LB_LINEAR_LEAK",
            Self::LinearUseAfterMove => "E_LB_LINEAR_USE_AFTER_MOVE",
            Self::SplitOob => "E_LB_SPLIT_OOB",
            Self::BorrowEscape => "E_LB_BORROW_ESCAPE",
            Self::TrailingSource => "E_LB_TRAILING_SOURCE",
            Self::AccessOob => "E_LB_ACCESS_OOB",
            Self::TypeMismatch => "E_LB_TYPE_MISMATCH",
            Self::UnknownIdent => "E_LB_UNKNOWN_IDENT",
            Self::DuplicateBinding => "E_LB_DUPLICATE_BINDING",
            Self::Syntax => "E_LB_SYNTAX",
            Self::LimitExceeded => "E_LB_LIMIT_EXCEEDED",
        }
    }
}

/// Structured lexical-borrow error with exact machine-checkable error code.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LexicalBorrowError {
    pub code: LexicalBorrowErrorCode,
    pub message: String,
}

impl LexicalBorrowError {
    fn new(code: LexicalBorrowErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub const fn code_str(&self) -> &'static str {
        self.code.as_str()
    }
}

impl std::fmt::Display for LexicalBorrowError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code.as_str(), self.message)
    }
}

impl std::error::Error for LexicalBorrowError {}

/// Proof justification for why two active mutable sub-regions are strictly byte-disjoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DisjointReason {
    DistinctRoots,
    LeftBeforeRight,
    RightBeforeLeft,
    EmptySlice,
}

impl DisjointReason {
    const fn canonical_tag(self) -> u8 {
        match self {
            Self::DistinctRoots => 1,
            Self::LeftBeforeRight => 2,
            Self::RightBeforeLeft => 3,
            Self::EmptySlice => 4,
        }
    }
}

/// Sealed pairwise disjointness witness minted ONLY by the verified lexical-borrow checker.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::lexical_borrow::{DisjointReason, DisjointRegionWitness};
/// let _forged = DisjointRegionWitness {
///     left_slice_id: 1,
///     right_slice_id: 2,
///     left_name: String::from("a"),
///     right_name: String::from("b"),
///     left_root_id: 0,
///     right_root_id: 0,
///     left_offset: 0,
///     left_len: 16,
///     right_offset: 16,
///     right_len: 16,
///     reason: DisjointReason::LeftBeforeRight,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DisjointRegionWitness {
    left_slice_id: u32,
    right_slice_id: u32,
    left_name: String,
    right_name: String,
    left_root_id: u32,
    right_root_id: u32,
    left_offset: u64,
    left_len: u64,
    right_offset: u64,
    right_len: u64,
    reason: DisjointReason,
}

impl DisjointRegionWitness {
    pub const fn left_slice_id(&self) -> u32 {
        self.left_slice_id
    }

    pub const fn right_slice_id(&self) -> u32 {
        self.right_slice_id
    }

    pub fn left_name(&self) -> &str {
        &self.left_name
    }

    pub fn right_name(&self) -> &str {
        &self.right_name
    }

    pub const fn left_root_id(&self) -> u32 {
        self.left_root_id
    }

    pub const fn right_root_id(&self) -> u32 {
        self.right_root_id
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

    pub const fn reason(&self) -> DisjointReason {
        self.reason
    }
}

/// Auto-discharged pairwise `StoreWorld` disjoint-slice precondition obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DisjointSliceObligation {
    left_name: String,
    right_name: String,
    left_root_id: u32,
    right_root_id: u32,
    left_offset: u64,
    left_len: u64,
    right_offset: u64,
    right_len: u64,
    reason: DisjointReason,
    discharged: bool,
}

impl DisjointSliceObligation {
    pub fn left_name(&self) -> &str {
        &self.left_name
    }

    pub fn right_name(&self) -> &str {
        &self.right_name
    }

    pub const fn left_root_id(&self) -> u32 {
        self.left_root_id
    }

    pub const fn right_root_id(&self) -> u32 {
        self.right_root_id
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

    pub const fn reason(&self) -> DisjointReason {
        self.reason
    }

    pub const fn is_discharged(&self) -> bool {
        self.discharged
    }
}

/// Lowered region load/store access with statically pre-wrap checked bounds.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoweredRegionAccess {
    root_id: u32,
    region_name: String,
    slice_offset: u64,
    slice_len: u64,
    local_offset: u64,
    root_offset: u64,
    width: AccessWidth,
    is_write: bool,
    pre_wrap_bound_ok: bool,
}

impl LoweredRegionAccess {
    pub const fn root_id(&self) -> u32 {
        self.root_id
    }

    pub fn region_name(&self) -> &str {
        &self.region_name
    }

    pub const fn slice_offset(&self) -> u64 {
        self.slice_offset
    }

    pub const fn slice_len(&self) -> u64 {
        self.slice_len
    }

    pub const fn local_offset(&self) -> u64 {
        self.local_offset
    }

    pub const fn root_offset(&self) -> u64 {
        self.root_offset
    }

    pub const fn width(&self) -> AccessWidth {
        self.width
    }

    pub const fn is_write(&self) -> bool {
        self.is_write
    }

    pub const fn pre_wrap_bound_ok(&self) -> bool {
        self.pre_wrap_bound_ok
    }
}

/// Sealed checked & lowered lexical-borrow program certificate.
///
/// Always carries honest labels (`execution_admitted: false`, `admitted: false`) because
/// static lexical-borrow checking precedes triple-kernel machine-code admission.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::lexical_borrow::CheckedLexicalBorrowProgram;
/// let _forged = CheckedLexicalBorrowProgram {
///     fn_name: String::from("evil"),
///     params: Vec::new(),
///     obligations: Vec::new(),
///     disjoint_witnesses: Vec::new(),
///     lowered_accesses: Vec::new(),
///     lowered_nssa: String::new(),
///     digest_blake3: String::new(),
///     execution_admitted: true,
///     admitted: true,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckedLexicalBorrowProgram {
    fn_name: String,
    params: Vec<LexicalBorrowParam>,
    obligations: Vec<DisjointSliceObligation>,
    disjoint_witnesses: Vec<DisjointRegionWitness>,
    lowered_accesses: Vec<LoweredRegionAccess>,
    lowered_nssa: String,
    digest_blake3: String,
    execution_admitted: bool,
    admitted: bool,
}

impl CheckedLexicalBorrowProgram {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn params(&self) -> &[LexicalBorrowParam] {
        &self.params
    }

    pub fn obligations(&self) -> &[DisjointSliceObligation] {
        &self.obligations
    }

    pub fn disjoint_witnesses(&self) -> &[DisjointRegionWitness] {
        &self.disjoint_witnesses
    }

    pub fn lowered_accesses(&self) -> &[LoweredRegionAccess] {
        &self.lowered_accesses
    }

    pub fn lowered_nssa(&self) -> &str {
        &self.lowered_nssa
    }

    pub fn digest_blake3(&self) -> &str {
        &self.digest_blake3
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }
}

// ============================================================================
// Checker Internal State
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RegionStatus {
    Live,
    FrozenReadOnly { readers: u32 },
    FrozenExclusive,
    Moved,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RegionBinding {
    slice_id: u32,
    name: String,
    ty: BorrowType,
    root_id: u32,
    rel_offset: u64,
    len: u64,
    status: RegionStatus,
    scope_depth: usize,
}

impl RegionBinding {
    const fn is_active_mut_handle(&self) -> bool {
        match (self.ty, self.status) {
            (BorrowType::LinearRegion { cap_len: _ }, RegionStatus::Live) => true,
            (BorrowType::MutSlice { parent_root: _ }, RegionStatus::Live) => true,
            (BorrowType::ScalarU64, _) => false,
            (BorrowType::SharedSlice { parent_root: _ }, _) => false,
            (_, RegionStatus::FrozenReadOnly { readers: _ }) => false,
            (_, RegionStatus::FrozenExclusive) => false,
            (_, RegionStatus::Moved) => false,
        }
    }
}

struct CheckCtx {
    bindings: BTreeMap<String, RegionBinding>,
    exited_borrows: BTreeSet<String>,
    obligations: Vec<DisjointSliceObligation>,
    witnesses: Vec<DisjointRegionWitness>,
    accesses: Vec<LoweredRegionAccess>,
    nssa_lines: Vec<String>,
    next_root_id: u32,
    next_slice_id: u32,
    stmt_count: usize,
    saw_return: bool,
}

impl CheckCtx {
    fn new() -> Self {
        Self {
            bindings: BTreeMap::new(),
            exited_borrows: BTreeSet::new(),
            obligations: Vec::new(),
            witnesses: Vec::new(),
            accesses: Vec::new(),
            nssa_lines: Vec::new(),
            next_root_id: 0,
            next_slice_id: 0,
            stmt_count: 0,
            saw_return: false,
        }
    }

    fn alloc_root_id(&mut self) -> Result<u32, LexicalBorrowError> {
        let id = self.next_root_id;
        self.next_root_id = id.checked_add(1).ok_or_else(|| {
            LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                "root_id counter overflow",
            )
        })?;
        Ok(id)
    }

    fn alloc_slice_id(&mut self) -> Result<u32, LexicalBorrowError> {
        let id = self.next_slice_id;
        self.next_slice_id = id.checked_add(1).ok_or_else(|| {
            LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                "slice_id counter overflow",
            )
        })?;
        Ok(id)
    }

    fn bump_stmt_count(&mut self) -> Result<(), LexicalBorrowError> {
        let next = self.stmt_count.checked_add(1).ok_or_else(|| {
            LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                "statement count overflow",
            )
        })?;
        if next > MAX_LEXICAL_STMTS {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                format!("program exceeds MAX_LEXICAL_STMTS ({MAX_LEXICAL_STMTS})"),
            ));
        }
        self.stmt_count = next;
        Ok(())
    }

    fn insert_binding(&mut self, binding: RegionBinding) -> Result<(), LexicalBorrowError> {
        if !is_valid_ident(&binding.name) {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("invalid binding identifier `{}`", binding.name),
            ));
        }
        if self.bindings.len() >= MAX_LEXICAL_BINDINGS {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                format!("binding count exceeds MAX_LEXICAL_BINDINGS ({MAX_LEXICAL_BINDINGS})"),
            ));
        }
        if self.bindings.contains_key(&binding.name) {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::DuplicateBinding,
                format!("duplicate binding `{}`", binding.name),
            ));
        }
        let _prev = self.bindings.insert(binding.name.clone(), binding);
        Ok(())
    }

    fn lookup_binding(&self, name: &str) -> Result<&RegionBinding, LexicalBorrowError> {
        if !is_valid_ident(name) {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("invalid identifier `{name}`"),
            ));
        }
        if let Some(binding) = self.bindings.get(name) {
            return Ok(binding);
        }
        if self.exited_borrows.contains(name) {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::BorrowEscape,
                format!("borrowed slice `{name}` used outside its lexical region"),
            ));
        }
        Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::UnknownIdent,
            format!("unknown identifier `{name}`"),
        ))
    }

    fn record_exited_borrow(&mut self, name: String) -> Result<(), LexicalBorrowError> {
        if self.exited_borrows.len() >= MAX_LEXICAL_BINDINGS {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                "exited borrow tracking limit exceeded",
            ));
        }
        let _inserted = self.exited_borrows.insert(name);
        Ok(())
    }

    fn push_nssa_line(&mut self, line: String) -> Result<(), LexicalBorrowError> {
        let cap = MAX_LEXICAL_STMTS
            .checked_add(MAX_LEXICAL_OBLIGATIONS)
            .ok_or_else(|| {
                LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LimitExceeded,
                    "nssa output line cap overflow",
                )
            })?;
        if self.nssa_lines.len() >= cap {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                "lowered .nssa line limit exceeded",
            ));
        }
        self.nssa_lines.push(line);
        Ok(())
    }

    fn discharge_pair(
        &mut self,
        a: &RegionBinding,
        b: &RegionBinding,
    ) -> Result<(), LexicalBorrowError> {
        let reason = prove_disjoint_reason(a, b)?;
        if self.witnesses.len() >= MAX_LEXICAL_OBLIGATIONS
            || self.obligations.len() >= MAX_LEXICAL_OBLIGATIONS
        {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                format!("obligations exceed MAX_LEXICAL_OBLIGATIONS ({MAX_LEXICAL_OBLIGATIONS})"),
            ));
        }
        self.witnesses.push(DisjointRegionWitness {
            left_slice_id: a.slice_id,
            right_slice_id: b.slice_id,
            left_name: a.name.clone(),
            right_name: b.name.clone(),
            left_root_id: a.root_id,
            right_root_id: b.root_id,
            left_offset: a.rel_offset,
            left_len: a.len,
            right_offset: b.rel_offset,
            right_len: b.len,
            reason,
        });
        self.obligations.push(DisjointSliceObligation {
            left_name: a.name.clone(),
            right_name: b.name.clone(),
            left_root_id: a.root_id,
            right_root_id: b.root_id,
            left_offset: a.rel_offset,
            left_len: a.len,
            right_offset: b.rel_offset,
            right_len: b.len,
            reason,
            discharged: true,
        });
        self.push_nssa_line(format!(
            "  // pre.disjoint: {}[root#{} {}..{}] || {}[root#{} {}..{}]",
            a.name,
            a.root_id,
            a.rel_offset,
            a.rel_offset.checked_add(a.len).ok_or_else(|| {
                LexicalBorrowError::new(LexicalBorrowErrorCode::SplitOob, "slice end overflow")
            })?,
            b.name,
            b.root_id,
            b.rel_offset,
            b.rel_offset.checked_add(b.len).ok_or_else(|| {
                LexicalBorrowError::new(LexicalBorrowErrorCode::SplitOob, "slice end overflow")
            })?,
        ))
    }

    fn discharge_against_live_mut(
        &mut self,
        fresh: &RegionBinding,
    ) -> Result<(), LexicalBorrowError> {
        let mut peers: Vec<RegionBinding> = Vec::with_capacity(self.bindings.len());
        for existing in self.bindings.values() {
            if existing.slice_id != fresh.slice_id && existing.is_active_mut_handle() {
                peers.push(existing.clone());
            }
        }
        for peer in &peers {
            self.discharge_pair(peer, fresh)?;
        }
        Ok(())
    }
}

fn prove_disjoint_reason(
    a: &RegionBinding,
    b: &RegionBinding,
) -> Result<DisjointReason, LexicalBorrowError> {
    if a.root_id != b.root_id {
        return Ok(DisjointReason::DistinctRoots);
    }
    let a_end = a.rel_offset.checked_add(a.len).ok_or_else(|| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::SplitOob,
            format!("slice `{}` end offset overflows u64", a.name),
        )
    })?;
    let b_end = b.rel_offset.checked_add(b.len).ok_or_else(|| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::SplitOob,
            format!("slice `{}` end offset overflows u64", b.name),
        )
    })?;
    if a.len == 0 || b.len == 0 {
        return Ok(DisjointReason::EmptySlice);
    }
    if a_end <= b.rel_offset {
        return Ok(DisjointReason::LeftBeforeRight);
    }
    if b_end <= a.rel_offset {
        return Ok(DisjointReason::RightBeforeLeft);
    }
    Err(LexicalBorrowError::new(
        LexicalBorrowErrorCode::MutAlias,
        format!(
            "mutable slices `{}` ([{}..{})) and `{}` ([{}..{})) overlap on root#{}",
            a.name, a.rel_offset, a_end, b.name, b.rel_offset, b_end, a.root_id
        ),
    ))
}

fn check_scalar_operand(ctx: &CheckCtx, op: &ScalarOperand) -> Result<String, LexicalBorrowError> {
    match op {
        ScalarOperand::Const(v) => Ok(v.to_string()),
        ScalarOperand::Var(name) => {
            let binding = ctx.lookup_binding(name)?;
            match binding.ty {
                BorrowType::ScalarU64 => Ok(format!("%{name}")),
                BorrowType::SharedSlice { parent_root: _ }
                | BorrowType::MutSlice { parent_root: _ } => Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::BorrowEscape,
                    format!("borrowed slice `{name}` cannot be used as a scalar value"),
                )),
                BorrowType::LinearRegion { cap_len: _ } => Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::TypeMismatch,
                    format!("linear region `{name}` cannot be used as a Free u64 scalar"),
                )),
            }
        }
    }
}

fn check_region_readable(binding: &RegionBinding) -> Result<(), LexicalBorrowError> {
    match binding.ty {
        BorrowType::ScalarU64 => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::TypeMismatch,
                format!("scalar `{}` is not a memory region", binding.name),
            ));
        }
        BorrowType::LinearRegion { cap_len: _ }
        | BorrowType::SharedSlice { parent_root: _ }
        | BorrowType::MutSlice { parent_root: _ } => {}
    }
    match binding.status {
        RegionStatus::Live | RegionStatus::FrozenReadOnly { readers: _ } => Ok(()),
        RegionStatus::FrozenExclusive => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::ParentFrozen,
            format!(
                "parent region `{}` is frozen while exclusively borrowed",
                binding.name
            ),
        )),
        RegionStatus::Moved => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LinearUseAfterMove,
            format!(
                "linear region `{}` was already moved or consumed",
                binding.name
            ),
        )),
    }
}

fn check_region_writable(binding: &RegionBinding) -> Result<(), LexicalBorrowError> {
    match binding.ty {
        BorrowType::ScalarU64 => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::TypeMismatch,
                format!("scalar `{}` is not a writable region", binding.name),
            ));
        }
        BorrowType::SharedSlice { parent_root: _ } => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::WriteThroughRo,
                format!(
                    "cannot write through read-only SharedSlice `{}`",
                    binding.name
                ),
            ));
        }
        BorrowType::LinearRegion { cap_len: _ } | BorrowType::MutSlice { parent_root: _ } => {}
    }
    match binding.status {
        RegionStatus::Live => Ok(()),
        RegionStatus::FrozenReadOnly { readers: _ } => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::WriteThroughRo,
            format!(
                "cannot write to `{}` while read-only borrow is active",
                binding.name
            ),
        )),
        RegionStatus::FrozenExclusive => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::ParentFrozen,
            format!(
                "parent region `{}` is frozen while exclusively borrowed",
                binding.name
            ),
        )),
        RegionStatus::Moved => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LinearUseAfterMove,
            format!(
                "linear region `{}` was already moved or consumed",
                binding.name
            ),
        )),
    }
}

fn check_pre_wrap_access(
    binding: &RegionBinding,
    local_offset: u64,
    width: AccessWidth,
) -> Result<u64, LexicalBorrowError> {
    let end_local = local_offset.checked_add(width.byte_len()).ok_or_else(|| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::AccessOob,
            format!("access offset + width overflows u64 on `{}`", binding.name),
        )
    })?;
    if end_local > binding.len {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::AccessOob,
            format!(
                "access [{}..{}) exceeds slice `{}` length {}",
                local_offset, end_local, binding.name, binding.len
            ),
        ));
    }
    binding.rel_offset.checked_add(local_offset).ok_or_else(|| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::AccessOob,
            format!("root offset overflows u64 on `{}`", binding.name),
        )
    })
}

fn check_load_stmt(
    ctx: &mut CheckCtx,
    dst: &str,
    region: &str,
    offset: u64,
    width: AccessWidth,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    let binding = ctx.lookup_binding(region)?.clone();
    check_region_readable(&binding)?;
    let root_offset = check_pre_wrap_access(&binding, offset, width)?;
    if ctx.accesses.len() >= MAX_LEXICAL_ACCESSES {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            format!("memory accesses exceed MAX_LEXICAL_ACCESSES ({MAX_LEXICAL_ACCESSES})"),
        ));
    }
    ctx.accesses.push(LoweredRegionAccess {
        root_id: binding.root_id,
        region_name: binding.name.clone(),
        slice_offset: binding.rel_offset,
        slice_len: binding.len,
        local_offset: offset,
        root_offset,
        width,
        is_write: false,
        pre_wrap_bound_ok: true,
    });
    let slice_id = ctx.alloc_slice_id()?;
    ctx.insert_binding(RegionBinding {
        slice_id,
        name: dst.to_string(),
        ty: BorrowType::ScalarU64,
        root_id: 0,
        rel_offset: 0,
        len: 0,
        status: RegionStatus::Live,
        scope_depth: depth,
    })?;
    ctx.push_nssa_line(format!(
        "  %{dst} = buf.load.{} root#{}[{}] // slice={} [{}..{}) off={}",
        width.nssa_suffix(),
        binding.root_id,
        root_offset,
        binding.name,
        binding.rel_offset,
        binding.rel_offset.checked_add(binding.len).ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::AccessOob, "slice end overflow")
        })?,
        offset
    ))
}

fn check_store_stmt(
    ctx: &mut CheckCtx,
    region: &str,
    offset: u64,
    width: AccessWidth,
    value: &ScalarOperand,
) -> Result<(), LexicalBorrowError> {
    let val_rendered = check_scalar_operand(ctx, value)?;
    let binding = ctx.lookup_binding(region)?.clone();
    check_region_writable(&binding)?;
    let root_offset = check_pre_wrap_access(&binding, offset, width)?;
    if ctx.accesses.len() >= MAX_LEXICAL_ACCESSES {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            format!("memory accesses exceed MAX_LEXICAL_ACCESSES ({MAX_LEXICAL_ACCESSES})"),
        ));
    }
    ctx.accesses.push(LoweredRegionAccess {
        root_id: binding.root_id,
        region_name: binding.name.clone(),
        slice_offset: binding.rel_offset,
        slice_len: binding.len,
        local_offset: offset,
        root_offset,
        width,
        is_write: true,
        pre_wrap_bound_ok: true,
    });
    ctx.push_nssa_line(format!(
        "  buf.store.{} root#{}[{}], {val_rendered} // slice={} [{}..{}) off={}",
        width.nssa_suffix(),
        binding.root_id,
        root_offset,
        binding.name,
        binding.rel_offset,
        binding.rel_offset.checked_add(binding.len).ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::AccessOob, "slice end overflow")
        })?,
        offset
    ))
}

fn check_move_linear(
    ctx: &mut CheckCtx,
    dst: &str,
    src: &str,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    let binding = ctx.lookup_binding(src)?.clone();
    match binding.ty {
        BorrowType::LinearRegion { cap_len: _ } => {}
        BorrowType::SharedSlice { parent_root: _ } | BorrowType::MutSlice { parent_root: _ } => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::BorrowEscape,
                format!("borrowed slice `{src}` cannot be moved out of its lexical region"),
            ));
        }
        BorrowType::ScalarU64 => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::TypeMismatch,
                format!("scalar `{src}` is in Universe::Free and does not use linear move"),
            ));
        }
    }
    match binding.status {
        RegionStatus::Live => {}
        RegionStatus::Moved => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LinearUseAfterMove,
                format!("linear region `{src}` was already moved or consumed"),
            ));
        }
        RegionStatus::FrozenReadOnly { readers: _ } | RegionStatus::FrozenExclusive => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::ParentFrozen,
                format!("cannot move linear region `{src}` while borrowed"),
            ));
        }
    }
    if let Some(entry) = ctx.bindings.get_mut(src) {
        entry.status = RegionStatus::Moved;
    }
    let slice_id = ctx.alloc_slice_id()?;
    ctx.insert_binding(RegionBinding {
        slice_id,
        name: dst.to_string(),
        ty: binding.ty,
        root_id: binding.root_id,
        rel_offset: binding.rel_offset,
        len: binding.len,
        status: RegionStatus::Live,
        scope_depth: depth,
    })
}

fn check_consume(ctx: &mut CheckCtx, region: &str) -> Result<(), LexicalBorrowError> {
    let binding = ctx.lookup_binding(region)?.clone();
    match binding.ty {
        BorrowType::LinearRegion { cap_len: _ } => {}
        BorrowType::SharedSlice { parent_root: _ } | BorrowType::MutSlice { parent_root: _ } => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::BorrowEscape,
                format!("cannot consume borrowed slice `{region}`; only owned LinearRegion may be consumed"),
            ));
        }
        BorrowType::ScalarU64 => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::TypeMismatch,
                format!("scalar `{region}` is in Universe::Free and cannot be linearly consumed"),
            ));
        }
    }
    match binding.status {
        RegionStatus::Live => {
            if let Some(entry) = ctx.bindings.get_mut(region) {
                entry.status = RegionStatus::Moved;
            }
            ctx.push_nssa_line(format!(
                "  // linear.consume: {region} (root#{})",
                binding.root_id
            ))
        }
        RegionStatus::Moved => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LinearUseAfterMove,
            format!("linear region `{region}` was already moved or consumed"),
        )),
        RegionStatus::FrozenReadOnly { readers: _ } | RegionStatus::FrozenExclusive => {
            Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::ParentFrozen,
                format!("cannot consume linear region `{region}` while borrowed"),
            ))
        }
    }
}

fn check_borrow_ro(
    ctx: &mut CheckCtx,
    parent: &str,
    alias: &str,
    body: &[LexicalBorrowStmt],
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    if !is_valid_ident(alias) {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("invalid borrow_ro alias identifier `{alias}`"),
        ));
    }
    let next_depth = check_next_depth(depth)?;
    let parent_binding = ctx.lookup_binding(parent)?.clone();
    match parent_binding.ty {
        BorrowType::ScalarU64 => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::TypeMismatch,
                format!("cannot borrow scalar `{parent}` as SharedSlice"),
            ));
        }
        BorrowType::LinearRegion { cap_len: _ }
        | BorrowType::SharedSlice { parent_root: _ }
        | BorrowType::MutSlice { parent_root: _ } => {}
    }
    let prev_status = parent_binding.status;
    let new_status = match prev_status {
        RegionStatus::Live => RegionStatus::FrozenReadOnly { readers: 1 },
        RegionStatus::FrozenReadOnly { readers } => RegionStatus::FrozenReadOnly {
            readers: readers.checked_add(1).ok_or_else(|| {
                LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LimitExceeded,
                    "shared reader count overflow",
                )
            })?,
        },
        RegionStatus::FrozenExclusive => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::MutAlias,
                format!("cannot take shared borrow of `{parent}` while exclusively borrowed"),
            ));
        }
        RegionStatus::Moved => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LinearUseAfterMove,
                format!("linear region `{parent}` was already moved or consumed"),
            ));
        }
    };
    if let Some(entry) = ctx.bindings.get_mut(parent) {
        entry.status = new_status;
    }
    let slice_id = ctx.alloc_slice_id()?;
    let child = RegionBinding {
        slice_id,
        name: alias.to_string(),
        ty: BorrowType::SharedSlice {
            parent_root: parent_binding.root_id,
        },
        root_id: parent_binding.root_id,
        rel_offset: parent_binding.rel_offset,
        len: parent_binding.len,
        status: RegionStatus::Live,
        scope_depth: next_depth,
    };
    ctx.insert_binding(child)?;
    check_stmts(ctx, body, next_depth)?;
    exit_lexical_scope(ctx, next_depth)?;
    if let Some(entry) = ctx.bindings.get_mut(parent) {
        entry.status = prev_status;
    }
    Ok(())
}

fn validate_exclusive_borrow_parent(
    ctx: &CheckCtx,
    parent: &str,
) -> Result<RegionBinding, LexicalBorrowError> {
    let parent_binding = ctx.lookup_binding(parent)?.clone();
    match parent_binding.ty {
        BorrowType::ScalarU64 => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::TypeMismatch,
                format!("cannot mutably borrow scalar `{parent}`"),
            ));
        }
        BorrowType::SharedSlice { parent_root: _ } => {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::WriteThroughRo,
                format!("cannot mutably borrow read-only SharedSlice `{parent}`"),
            ));
        }
        BorrowType::LinearRegion { cap_len: _ } | BorrowType::MutSlice { parent_root: _ } => {}
    }
    match parent_binding.status {
        RegionStatus::Live => Ok(parent_binding),
        RegionStatus::FrozenReadOnly { readers: _ } | RegionStatus::FrozenExclusive => {
            Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::MutAlias,
                format!("cannot take overlapping mutable borrow of `{parent}`"),
            ))
        }
        RegionStatus::Moved => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LinearUseAfterMove,
            format!("linear region `{parent}` was already moved or consumed"),
        )),
    }
}

fn check_borrow_mut(
    ctx: &mut CheckCtx,
    parent: &str,
    alias: &str,
    body: &[LexicalBorrowStmt],
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    if !is_valid_ident(alias) {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("invalid borrow_mut alias identifier `{alias}`"),
        ));
    }
    let next_depth = check_next_depth(depth)?;
    let parent_binding = validate_exclusive_borrow_parent(ctx, parent)?;
    if let Some(entry) = ctx.bindings.get_mut(parent) {
        entry.status = RegionStatus::FrozenExclusive;
    }
    let slice_id = ctx.alloc_slice_id()?;
    let child = RegionBinding {
        slice_id,
        name: alias.to_string(),
        ty: BorrowType::MutSlice {
            parent_root: parent_binding.root_id,
        },
        root_id: parent_binding.root_id,
        rel_offset: parent_binding.rel_offset,
        len: parent_binding.len,
        status: RegionStatus::Live,
        scope_depth: next_depth,
    };
    ctx.discharge_against_live_mut(&child)?;
    ctx.insert_binding(child)?;
    check_stmts(ctx, body, next_depth)?;
    exit_lexical_scope(ctx, next_depth)?;
    if let Some(entry) = ctx.bindings.get_mut(parent) {
        entry.status = RegionStatus::Live;
    }
    Ok(())
}

struct SplitSubrangeSpec<'a> {
    parent: &'a str,
    left_offset: u64,
    left_len: u64,
    right_offset: u64,
    right_len: u64,
    left: &'a str,
    right: &'a str,
    body: &'a [LexicalBorrowStmt],
}

fn resolve_split_abs_offsets(
    parent_binding: &RegionBinding,
    spec: &SplitSubrangeSpec<'_>,
) -> Result<(u64, u64), LexicalBorrowError> {
    let left_end = spec.left_offset.checked_add(spec.left_len).ok_or_else(|| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::SplitOob,
            "left split range overflow",
        )
    })?;
    let right_end = spec
        .right_offset
        .checked_add(spec.right_len)
        .ok_or_else(|| {
            LexicalBorrowError::new(
                LexicalBorrowErrorCode::SplitOob,
                "right split range overflow",
            )
        })?;
    if left_end > parent_binding.len || right_end > parent_binding.len {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::SplitOob,
            format!(
                "split subranges [{}..{}) / [{}..{}) exceed `{}` length {}",
                spec.left_offset,
                left_end,
                spec.right_offset,
                right_end,
                spec.parent,
                parent_binding.len
            ),
        ));
    }
    let left_abs = parent_binding
        .rel_offset
        .checked_add(spec.left_offset)
        .ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::SplitOob, "left abs offset overflow")
        })?;
    let right_abs = parent_binding
        .rel_offset
        .checked_add(spec.right_offset)
        .ok_or_else(|| {
            LexicalBorrowError::new(
                LexicalBorrowErrorCode::SplitOob,
                "right abs offset overflow",
            )
        })?;
    Ok((left_abs, right_abs))
}

fn make_mut_subslice_binding(
    slice_id: u32,
    name: &str,
    root_id: u32,
    rel_offset: u64,
    len: u64,
    scope_depth: usize,
) -> RegionBinding {
    RegionBinding {
        slice_id,
        name: name.to_string(),
        ty: BorrowType::MutSlice {
            parent_root: root_id,
        },
        root_id,
        rel_offset,
        len,
        status: RegionStatus::Live,
        scope_depth,
    }
}

fn check_split_subranges_mut(
    ctx: &mut CheckCtx,
    spec: SplitSubrangeSpec<'_>,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    if !is_valid_ident(spec.left) || !is_valid_ident(spec.right) {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!(
                "invalid split_mut alias identifiers (`{}`, `{}`)",
                spec.left, spec.right
            ),
        ));
    }
    let next_depth = check_next_depth(depth)?;
    if spec.left == spec.right {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::DuplicateBinding,
            format!(
                "split_mut left and right aliases collide on `{}`",
                spec.left
            ),
        ));
    }
    let parent_binding = validate_exclusive_borrow_parent(ctx, spec.parent)?;
    let (left_abs, right_abs) = resolve_split_abs_offsets(&parent_binding, &spec)?;
    if let Some(entry) = ctx.bindings.get_mut(spec.parent) {
        entry.status = RegionStatus::FrozenExclusive;
    }
    let left_id = ctx.alloc_slice_id()?;
    let right_id = ctx.alloc_slice_id()?;
    let left_binding = make_mut_subslice_binding(
        left_id,
        spec.left,
        parent_binding.root_id,
        left_abs,
        spec.left_len,
        next_depth,
    );
    let right_binding = make_mut_subslice_binding(
        right_id,
        spec.right,
        parent_binding.root_id,
        right_abs,
        spec.right_len,
        next_depth,
    );
    ctx.discharge_pair(&left_binding, &right_binding)?;
    ctx.discharge_against_live_mut(&left_binding)?;
    ctx.discharge_against_live_mut(&right_binding)?;
    ctx.insert_binding(left_binding)?;
    ctx.insert_binding(right_binding)?;
    check_stmts(ctx, spec.body, next_depth)?;
    exit_lexical_scope(ctx, next_depth)?;
    if let Some(entry) = ctx.bindings.get_mut(spec.parent) {
        entry.status = RegionStatus::Live;
    }
    Ok(())
}

fn check_next_depth(depth: usize) -> Result<usize, LexicalBorrowError> {
    let next = depth.checked_add(1).ok_or_else(|| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            "lexical depth overflow",
        )
    })?;
    if next > MAX_LEXICAL_DEPTH {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            format!("lexical nesting exceeds MAX_LEXICAL_DEPTH ({MAX_LEXICAL_DEPTH})"),
        ));
    }
    Ok(next)
}

fn exit_lexical_scope(ctx: &mut CheckCtx, scope_depth: usize) -> Result<(), LexicalBorrowError> {
    let mut to_remove: Vec<(String, BorrowType, RegionStatus)> = Vec::new();
    for binding in ctx.bindings.values() {
        if binding.scope_depth == scope_depth {
            to_remove.push((binding.name.clone(), binding.ty, binding.status));
        }
    }
    for (name, ty, status) in to_remove {
        match (ty, status) {
            (BorrowType::LinearRegion { cap_len: _ }, RegionStatus::Live) => {
                return Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LinearLeak,
                    format!("linear region `{name}` leaked at lexical scope exit"),
                ));
            }
            (BorrowType::SharedSlice { parent_root: _ }, _)
            | (BorrowType::MutSlice { parent_root: _ }, _) => {
                ctx.record_exited_borrow(name.clone())?;
            }
            (BorrowType::ScalarU64, _) => {}
            (BorrowType::LinearRegion { cap_len: _ }, RegionStatus::Moved) => {}
            (
                BorrowType::LinearRegion { cap_len: _ },
                RegionStatus::FrozenReadOnly { readers: _ } | RegionStatus::FrozenExclusive,
            ) => {
                return Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::BorrowEscape,
                    format!("linear region `{name}` remained frozen at lexical scope exit"),
                ));
            }
        }
        let _removed = ctx.bindings.remove(&name);
    }
    Ok(())
}

fn check_stmts(
    ctx: &mut CheckCtx,
    stmts: &[LexicalBorrowStmt],
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    for stmt in stmts {
        if ctx.saw_return {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                "unreachable statement after top-level return",
            ));
        }
        ctx.bump_stmt_count()?;
        check_single_stmt(ctx, stmt, depth)?;
    }
    Ok(())
}

fn check_let_const_stmt(
    ctx: &mut CheckCtx,
    dst: &str,
    value: u64,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    let slice_id = ctx.alloc_slice_id()?;
    ctx.insert_binding(RegionBinding {
        slice_id,
        name: dst.to_string(),
        ty: BorrowType::ScalarU64,
        root_id: 0,
        rel_offset: 0,
        len: 0,
        status: RegionStatus::Live,
        scope_depth: depth,
    })?;
    ctx.push_nssa_line(format!("  %{dst} = const.u64 {value}"))
}

fn check_let_binop_stmt(
    ctx: &mut CheckCtx,
    dst: &str,
    op: ScalarOp,
    lhs: &ScalarOperand,
    rhs: &ScalarOperand,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    let l = check_scalar_operand(ctx, lhs)?;
    let r = check_scalar_operand(ctx, rhs)?;
    let slice_id = ctx.alloc_slice_id()?;
    ctx.insert_binding(RegionBinding {
        slice_id,
        name: dst.to_string(),
        ty: BorrowType::ScalarU64,
        root_id: 0,
        rel_offset: 0,
        len: 0,
        status: RegionStatus::Live,
        scope_depth: depth,
    })?;
    ctx.push_nssa_line(format!("  %{dst} = {}.u64 {l}, {r}", op.nssa_name()))
}

fn check_split_mut_stmt(
    ctx: &mut CheckCtx,
    parent: &str,
    mid: u64,
    left: &str,
    right: &str,
    body: &[LexicalBorrowStmt],
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    let parent_binding = validate_exclusive_borrow_parent(ctx, parent)?;
    if mid > parent_binding.len {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::SplitOob,
            format!(
                "split_mut midpoint {mid} exceeds region `{parent}` length {}",
                parent_binding.len
            ),
        ));
    }
    let right_len = parent_binding.len.checked_sub(mid).ok_or_else(|| {
        LexicalBorrowError::new(LexicalBorrowErrorCode::SplitOob, "right length underflow")
    })?;
    check_split_subranges_mut(
        ctx,
        SplitSubrangeSpec {
            parent,
            left_offset: 0,
            left_len: mid,
            right_offset: mid,
            right_len,
            left,
            right,
            body,
        },
        depth,
    )
}

fn check_return_stmt(
    ctx: &mut CheckCtx,
    value: &ScalarOperand,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    if depth != 0 {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::BorrowEscape,
            "cannot return from inside an active lexical borrow scope",
        ));
    }
    let rendered = check_scalar_operand(ctx, value)?;
    ctx.saw_return = true;
    ctx.push_nssa_line(format!("  ret {rendered}"))
}

fn check_single_stmt(
    ctx: &mut CheckCtx,
    stmt: &LexicalBorrowStmt,
    depth: usize,
) -> Result<(), LexicalBorrowError> {
    match stmt {
        LexicalBorrowStmt::LetConst { dst, value } => check_let_const_stmt(ctx, dst, *value, depth),
        LexicalBorrowStmt::LetBinOp { dst, op, lhs, rhs } => {
            check_let_binop_stmt(ctx, dst, *op, lhs, rhs, depth)
        }
        LexicalBorrowStmt::LetLoad {
            dst,
            region,
            offset,
            width,
        } => check_load_stmt(ctx, dst, region, *offset, *width, depth),
        LexicalBorrowStmt::Store {
            region,
            offset,
            width,
            value,
        } => check_store_stmt(ctx, region, *offset, *width, value),
        LexicalBorrowStmt::MoveLinear { dst, src } => check_move_linear(ctx, dst, src, depth),
        LexicalBorrowStmt::Consume { region } => check_consume(ctx, region),
        LexicalBorrowStmt::BorrowRo {
            parent,
            alias,
            body,
        } => check_borrow_ro(ctx, parent, alias, body, depth),
        LexicalBorrowStmt::BorrowMut {
            parent,
            alias,
            body,
        } => check_borrow_mut(ctx, parent, alias, body, depth),
        LexicalBorrowStmt::SplitMut {
            parent,
            mid,
            left,
            right,
            body,
        } => check_split_mut_stmt(ctx, parent, *mid, left, right, body, depth),
        LexicalBorrowStmt::SplitSubrangesMut {
            parent,
            left_offset,
            left_len,
            right_offset,
            right_len,
            left,
            right,
            body,
        } => check_split_subranges_mut(
            ctx,
            SplitSubrangeSpec {
                parent,
                left_offset: *left_offset,
                left_len: *left_len,
                right_offset: *right_offset,
                right_len: *right_len,
                left,
                right,
                body,
            },
            depth,
        ),
        LexicalBorrowStmt::Return { value } => check_return_stmt(ctx, value, depth),
    }
}

fn register_param(
    ctx: &mut CheckCtx,
    param: &LexicalBorrowParam,
) -> Result<(), LexicalBorrowError> {
    if !is_valid_ident(&param.name) {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("invalid parameter identifier `{}`", param.name),
        ));
    }
    match param.ty {
        BorrowType::ScalarU64 => {
            let slice_id = ctx.alloc_slice_id()?;
            ctx.insert_binding(RegionBinding {
                slice_id,
                name: param.name.clone(),
                ty: BorrowType::ScalarU64,
                root_id: 0,
                rel_offset: 0,
                len: 0,
                status: RegionStatus::Live,
                scope_depth: 0,
            })
        }
        BorrowType::LinearRegion { cap_len } => {
            let root_id = ctx.alloc_root_id()?;
            let slice_id = ctx.alloc_slice_id()?;
            ctx.push_nssa_line(format!(
                "  // pre.no_wrap: root#{root_id} ({}) len={cap_len}",
                param.name
            ))?;
            ctx.insert_binding(RegionBinding {
                slice_id,
                name: param.name.clone(),
                ty: BorrowType::LinearRegion { cap_len },
                root_id,
                rel_offset: 0,
                len: cap_len,
                status: RegionStatus::Live,
                scope_depth: 0,
            })
        }
        BorrowType::SharedSlice { parent_root: _ } | BorrowType::MutSlice { parent_root: _ } => {
            Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::BorrowEscape,
                format!(
                    "function parameter `{}` cannot be an unanchored borrow slice",
                    param.name
                ),
            ))
        }
    }
}

/// Checks a structured lexical-borrow AST and lowers it to a sealed certificate.
pub fn check_and_lower_program(
    prog: &LexicalBorrowProgram,
) -> Result<CheckedLexicalBorrowProgram, LexicalBorrowError> {
    if !is_valid_ident(&prog.fn_name) {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("invalid function identifier `{}`", prog.fn_name),
        ));
    }
    if prog.params.len() > MAX_LEXICAL_PARAMS {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            format!("parameter count exceeds MAX_LEXICAL_PARAMS ({MAX_LEXICAL_PARAMS})"),
        ));
    }
    let mut ctx = CheckCtx::new();
    ctx.push_nssa_line(format!("fn {}() -> u64 {{", prog.fn_name))?;
    for param in &prog.params {
        register_param(&mut ctx, param)?;
    }
    check_stmts(&mut ctx, &prog.body, 0)?;
    exit_lexical_scope(&mut ctx, 0)?;
    if !ctx.saw_return {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!(
                "function `{}` missing required top-level `ret` statement",
                prog.fn_name
            ),
        ));
    }
    ctx.push_nssa_line("}".to_string())?;
    let lowered_nssa = ctx.nssa_lines.join("\n");
    let digest_blake3 = compute_checked_program_digest(
        &prog.fn_name,
        &prog.params,
        &ctx.obligations,
        &ctx.witnesses,
        &ctx.accesses,
        &lowered_nssa,
    )?;
    Ok(CheckedLexicalBorrowProgram {
        fn_name: prog.fn_name.clone(),
        params: prog.params.clone(),
        obligations: ctx.obligations,
        disjoint_witnesses: ctx.witnesses,
        lowered_accesses: ctx.accesses,
        lowered_nssa,
        digest_blake3,
        execution_admitted: false,
        admitted: false,
    })
}

/// Parses, checks, and lowers canonical lexical-borrow source text end-to-end.
pub fn check_and_lower_source(
    src: &str,
) -> Result<CheckedLexicalBorrowProgram, LexicalBorrowError> {
    let prog = parse_lexical_borrow_program(src)?;
    check_and_lower_program(&prog)
}

// ============================================================================
// Canonical BLAKE3 Digest (Exhaustive Destructuring, ZERO `..` Wildcards)
// ============================================================================

fn push_len_prefixed_str(buf: &mut Vec<u8>, s: &str) -> Result<(), LexicalBorrowError> {
    let len = u64::try_from(s.len()).map_err(|_| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            "string length overflows u64",
        )
    })?;
    buf.extend_from_slice(&len.to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
    Ok(())
}

fn encode_borrow_type(buf: &mut Vec<u8>, ty: &BorrowType) {
    buf.push(ty.canonical_tag());
    buf.push(ty.universe().canonical_tag());
    match ty {
        BorrowType::ScalarU64 => {}
        BorrowType::LinearRegion { cap_len } => buf.extend_from_slice(&cap_len.to_le_bytes()),
        BorrowType::SharedSlice { parent_root } => {
            buf.extend_from_slice(&parent_root.to_le_bytes())
        }
        BorrowType::MutSlice { parent_root } => buf.extend_from_slice(&parent_root.to_le_bytes()),
    }
}

fn compute_checked_program_digest(
    fn_name: &str,
    params: &[LexicalBorrowParam],
    obligations: &[DisjointSliceObligation],
    witnesses: &[DisjointRegionWitness],
    accesses: &[LoweredRegionAccess],
    lowered_nssa: &str,
) -> Result<String, LexicalBorrowError> {
    let mut buf: Vec<u8> = Vec::with_capacity(1024);
    push_len_prefixed_str(&mut buf, fn_name)?;
    let param_len = u64::try_from(params.len()).map_err(|_| {
        LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "param len overflow")
    })?;
    buf.extend_from_slice(&param_len.to_le_bytes());
    for LexicalBorrowParam { name, ty } in params {
        push_len_prefixed_str(&mut buf, name)?;
        encode_borrow_type(&mut buf, ty);
    }
    encode_obligations(&mut buf, obligations)?;
    encode_witnesses(&mut buf, witnesses)?;
    encode_accesses(&mut buf, accesses)?;
    push_len_prefixed_str(&mut buf, lowered_nssa)?;
    buf.push(0); // execution_admitted = false
    buf.push(0); // admitted = false
    Ok(blake3_domain(LEXICAL_BORROW_DOMAIN, &buf))
}

fn encode_obligations(
    buf: &mut Vec<u8>,
    obligations: &[DisjointSliceObligation],
) -> Result<(), LexicalBorrowError> {
    let count = u64::try_from(obligations.len()).map_err(|_| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            "obligations len overflow",
        )
    })?;
    buf.extend_from_slice(&count.to_le_bytes());
    for DisjointSliceObligation {
        left_name,
        right_name,
        left_root_id,
        right_root_id,
        left_offset,
        left_len,
        right_offset,
        right_len,
        reason,
        discharged,
    } in obligations
    {
        push_len_prefixed_str(buf, left_name)?;
        push_len_prefixed_str(buf, right_name)?;
        buf.extend_from_slice(&left_root_id.to_le_bytes());
        buf.extend_from_slice(&right_root_id.to_le_bytes());
        buf.extend_from_slice(&left_offset.to_le_bytes());
        buf.extend_from_slice(&left_len.to_le_bytes());
        buf.extend_from_slice(&right_offset.to_le_bytes());
        buf.extend_from_slice(&right_len.to_le_bytes());
        buf.push(reason.canonical_tag());
        buf.push(u8::from(*discharged));
    }
    Ok(())
}

fn encode_witnesses(
    buf: &mut Vec<u8>,
    witnesses: &[DisjointRegionWitness],
) -> Result<(), LexicalBorrowError> {
    let count = u64::try_from(witnesses.len()).map_err(|_| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            "witnesses len overflow",
        )
    })?;
    buf.extend_from_slice(&count.to_le_bytes());
    for DisjointRegionWitness {
        left_slice_id,
        right_slice_id,
        left_name,
        right_name,
        left_root_id,
        right_root_id,
        left_offset,
        left_len,
        right_offset,
        right_len,
        reason,
    } in witnesses
    {
        buf.extend_from_slice(&left_slice_id.to_le_bytes());
        buf.extend_from_slice(&right_slice_id.to_le_bytes());
        push_len_prefixed_str(buf, left_name)?;
        push_len_prefixed_str(buf, right_name)?;
        buf.extend_from_slice(&left_root_id.to_le_bytes());
        buf.extend_from_slice(&right_root_id.to_le_bytes());
        buf.extend_from_slice(&left_offset.to_le_bytes());
        buf.extend_from_slice(&left_len.to_le_bytes());
        buf.extend_from_slice(&right_offset.to_le_bytes());
        buf.extend_from_slice(&right_len.to_le_bytes());
        buf.push(reason.canonical_tag());
    }
    Ok(())
}

fn encode_accesses(
    buf: &mut Vec<u8>,
    accesses: &[LoweredRegionAccess],
) -> Result<(), LexicalBorrowError> {
    let count = u64::try_from(accesses.len()).map_err(|_| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            "accesses len overflow",
        )
    })?;
    buf.extend_from_slice(&count.to_le_bytes());
    for LoweredRegionAccess {
        root_id,
        region_name,
        slice_offset,
        slice_len,
        local_offset,
        root_offset,
        width,
        is_write,
        pre_wrap_bound_ok,
    } in accesses
    {
        buf.extend_from_slice(&root_id.to_le_bytes());
        push_len_prefixed_str(buf, region_name)?;
        buf.extend_from_slice(&slice_offset.to_le_bytes());
        buf.extend_from_slice(&slice_len.to_le_bytes());
        buf.extend_from_slice(&local_offset.to_le_bytes());
        buf.extend_from_slice(&root_offset.to_le_bytes());
        buf.push(width.canonical_tag());
        buf.push(u8::from(*is_write));
        buf.push(u8::from(*pre_wrap_bound_ok));
    }
    Ok(())
}

// ============================================================================
// Whole-Input Exhausting Surface Parser
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Ident(String),
    Number(u64),
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semicolon,
    Equals,
    Pipe,
    Dot,
    Arrow,
}

fn is_valid_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn push_token(tokens: &mut Vec<Token>, tok: Token) -> Result<(), LexicalBorrowError> {
    if tokens.len() >= MAX_LEXICAL_TOKENS {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            format!("token count exceeds MAX_LEXICAL_TOKENS ({MAX_LEXICAL_TOKENS})"),
        ));
    }
    tokens.push(tok);
    Ok(())
}

fn tokenize_source(src: &str) -> Result<Vec<Token>, LexicalBorrowError> {
    if src.len() > MAX_LEXICAL_SOURCE_BYTES {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::LimitExceeded,
            format!("source exceeds MAX_LEXICAL_SOURCE_BYTES ({MAX_LEXICAL_SOURCE_BYTES})"),
        ));
    }
    let bytes = src.as_bytes();
    let mut i: usize = 0;
    let mut tokens = Vec::with_capacity(src.len().saturating_div(4).min(MAX_LEXICAL_TOKENS));
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i = i.checked_add(1).ok_or_else(|| {
                LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "lex idx overflow")
            })?;
            continue;
        }
        if b == b'/' && i.checked_add(1).and_then(|n| bytes.get(n)) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i = i.checked_add(1).ok_or_else(|| {
                    LexicalBorrowError::new(
                        LexicalBorrowErrorCode::LimitExceeded,
                        "lex idx overflow",
                    )
                })?;
            }
            continue;
        }
        if b == b'-' && i.checked_add(1).and_then(|n| bytes.get(n)) == Some(&b'>') {
            push_token(&mut tokens, Token::Arrow)?;
            i = i.checked_add(2).ok_or_else(|| {
                LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "lex idx overflow")
            })?;
            continue;
        }
        if let Some(tok) = single_char_token(b) {
            push_token(&mut tokens, tok)?;
            i = i.checked_add(1).ok_or_else(|| {
                LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "lex idx overflow")
            })?;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            i = lex_ident(src, bytes, i, &mut tokens)?;
            continue;
        }
        if b.is_ascii_digit() {
            i = lex_number(src, bytes, i, &mut tokens)?;
            continue;
        }
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("unexpected byte 0x{b:02x} at offset {i}"),
        ));
    }
    Ok(tokens)
}

fn single_char_token(b: u8) -> Option<Token> {
    match b {
        b'(' => Some(Token::LParen),
        b')' => Some(Token::RParen),
        b'{' => Some(Token::LBrace),
        b'}' => Some(Token::RBrace),
        b'[' => Some(Token::LBracket),
        b']' => Some(Token::RBracket),
        b',' => Some(Token::Comma),
        b':' => Some(Token::Colon),
        b';' => Some(Token::Semicolon),
        b'=' => Some(Token::Equals),
        b'|' => Some(Token::Pipe),
        b'.' => Some(Token::Dot),
        _ => None,
    }
}

fn lex_ident(
    src: &str,
    bytes: &[u8],
    start: usize,
    tokens: &mut Vec<Token>,
) -> Result<usize, LexicalBorrowError> {
    let mut end = start;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end = end.checked_add(1).ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "lex idx overflow")
        })?;
    }
    let slice = src.get(start..end).ok_or_else(|| {
        LexicalBorrowError::new(LexicalBorrowErrorCode::Syntax, "invalid UTF-8 identifier")
    })?;
    push_token(tokens, Token::Ident(slice.to_string()))?;
    Ok(end)
}

fn lex_number(
    src: &str,
    bytes: &[u8],
    start: usize,
    tokens: &mut Vec<Token>,
) -> Result<usize, LexicalBorrowError> {
    let mut end = start;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end = end.checked_add(1).ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "lex idx overflow")
        })?;
    }
    let slice = src.get(start..end).ok_or_else(|| {
        LexicalBorrowError::new(LexicalBorrowErrorCode::Syntax, "invalid number literal")
    })?;
    let val = slice.parse::<u64>().map_err(|_| {
        LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("integer literal `{slice}` out of u64 range"),
        )
    })?;
    push_token(tokens, Token::Number(val))?;
    Ok(end)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn next_tok(&mut self) -> Result<Token, LexicalBorrowError> {
        let tok = self.tokens.get(self.pos).cloned().ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::Syntax, "unexpected end of input")
        })?;
        self.pos = self.pos.checked_add(1).ok_or_else(|| {
            LexicalBorrowError::new(LexicalBorrowErrorCode::LimitExceeded, "parser pos overflow")
        })?;
        Ok(tok)
    }

    fn expect_tok(&mut self, expected: &Token) -> Result<(), LexicalBorrowError> {
        let got = self.next_tok()?;
        if &got != expected {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("expected {expected:?}, got {got:?}"),
            ));
        }
        Ok(())
    }

    fn expect_keyword(&mut self, kw: &str) -> Result<(), LexicalBorrowError> {
        match self.next_tok()? {
            Token::Ident(s) if s == kw => Ok(()),
            other => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("expected keyword `{kw}`, got {other:?}"),
            )),
        }
    }

    fn expect_ident(&mut self) -> Result<String, LexicalBorrowError> {
        match self.next_tok()? {
            Token::Ident(s) => Ok(s),
            other => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("expected identifier, got {other:?}"),
            )),
        }
    }

    fn expect_number(&mut self) -> Result<u64, LexicalBorrowError> {
        match self.next_tok()? {
            Token::Number(n) => Ok(n),
            other => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("expected u64 literal, got {other:?}"),
            )),
        }
    }

    fn parse_operand(&mut self) -> Result<ScalarOperand, LexicalBorrowError> {
        match self.next_tok()? {
            Token::Ident(s) => Ok(ScalarOperand::Var(s)),
            Token::Number(n) => Ok(ScalarOperand::Const(n)),
            other => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("expected scalar operand, got {other:?}"),
            )),
        }
    }

    fn parse_width(&mut self) -> Result<AccessWidth, LexicalBorrowError> {
        self.expect_tok(&Token::Dot)?;
        let w = self.expect_ident()?;
        match w.as_str() {
            "u8" => Ok(AccessWidth::U8),
            "u16" => Ok(AccessWidth::U16),
            "u32" => Ok(AccessWidth::U32),
            "u64" => Ok(AccessWidth::U64),
            _ => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("unsupported access width `.{w}`"),
            )),
        }
    }

    fn parse_params(&mut self) -> Result<Vec<LexicalBorrowParam>, LexicalBorrowError> {
        self.expect_tok(&Token::LParen)?;
        let mut params = Vec::new();
        while self.peek() != Some(&Token::RParen) {
            if params.len() >= MAX_LEXICAL_PARAMS {
                return Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LimitExceeded,
                    format!("parameter count exceeds MAX_LEXICAL_PARAMS ({MAX_LEXICAL_PARAMS})"),
                ));
            }
            let name = self.expect_ident()?;
            self.expect_tok(&Token::Colon)?;
            let ty_kw = self.expect_ident()?;
            let ty = match ty_kw.as_str() {
                "u64" => BorrowType::ScalarU64,
                "linear_region" => {
                    self.expect_tok(&Token::LParen)?;
                    let cap_len = self.expect_number()?;
                    self.expect_tok(&Token::RParen)?;
                    BorrowType::LinearRegion { cap_len }
                }
                _ => {
                    return Err(LexicalBorrowError::new(
                        LexicalBorrowErrorCode::Syntax,
                        format!("unsupported parameter type `{ty_kw}`"),
                    ));
                }
            };
            params.push(LexicalBorrowParam { name, ty });
            if self.peek() == Some(&Token::Comma) {
                let _comma = self.next_tok()?;
            } else {
                break;
            }
        }
        self.expect_tok(&Token::RParen)?;
        Ok(params)
    }

    fn parse_block(&mut self, depth: usize) -> Result<Vec<LexicalBorrowStmt>, LexicalBorrowError> {
        if depth > MAX_LEXICAL_DEPTH {
            return Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::LimitExceeded,
                format!("block nesting exceeds MAX_LEXICAL_DEPTH ({MAX_LEXICAL_DEPTH})"),
            ));
        }
        self.expect_tok(&Token::LBrace)?;
        let mut stmts = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            if stmts.len() >= MAX_LEXICAL_STMTS {
                return Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LimitExceeded,
                    format!("block exceeds MAX_LEXICAL_STMTS ({MAX_LEXICAL_STMTS})"),
                ));
            }
            stmts.push(self.parse_stmt(depth)?);
        }
        self.expect_tok(&Token::RBrace)?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self, depth: usize) -> Result<LexicalBorrowStmt, LexicalBorrowError> {
        let kw = self.expect_ident()?;
        match kw.as_str() {
            "let" => self.parse_let_stmt(),
            "store" => self.parse_store_stmt(),
            "consume" => {
                self.expect_tok(&Token::LParen)?;
                let region = self.expect_ident()?;
                self.expect_tok(&Token::RParen)?;
                self.expect_tok(&Token::Semicolon)?;
                Ok(LexicalBorrowStmt::Consume { region })
            }
            "borrow_ro" => self.parse_single_borrow_stmt(false, depth),
            "borrow_mut" => self.parse_single_borrow_stmt(true, depth),
            "split_mut" => self.parse_split_mut_stmt(depth),
            "split_subranges_mut" => self.parse_split_subranges_stmt(depth),
            "ret" => {
                let value = self.parse_operand()?;
                self.expect_tok(&Token::Semicolon)?;
                Ok(LexicalBorrowStmt::Return { value })
            }
            _ => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("unexpected statement keyword `{kw}`"),
            )),
        }
    }

    fn parse_let_stmt(&mut self) -> Result<LexicalBorrowStmt, LexicalBorrowError> {
        let dst = self.expect_ident()?;
        self.expect_tok(&Token::Equals)?;
        let op = self.expect_ident()?;
        match op.as_str() {
            "const" => {
                self.expect_tok(&Token::LParen)?;
                let value = self.expect_number()?;
                self.expect_tok(&Token::RParen)?;
                self.expect_tok(&Token::Semicolon)?;
                Ok(LexicalBorrowStmt::LetConst { dst, value })
            }
            "move" => {
                self.expect_tok(&Token::LParen)?;
                let src = self.expect_ident()?;
                self.expect_tok(&Token::RParen)?;
                self.expect_tok(&Token::Semicolon)?;
                Ok(LexicalBorrowStmt::MoveLinear { dst, src })
            }
            "load" => {
                let width = self.parse_width()?;
                let region = self.expect_ident()?;
                self.expect_tok(&Token::LBracket)?;
                let offset = self.expect_number()?;
                self.expect_tok(&Token::RBracket)?;
                self.expect_tok(&Token::Semicolon)?;
                Ok(LexicalBorrowStmt::LetLoad {
                    dst,
                    region,
                    offset,
                    width,
                })
            }
            "add" | "sub" | "xor" | "and" | "or" => {
                let scalar_op = parse_scalar_op(&op)?;
                self.expect_tok(&Token::LParen)?;
                let lhs = self.parse_operand()?;
                self.expect_tok(&Token::Comma)?;
                let rhs = self.parse_operand()?;
                self.expect_tok(&Token::RParen)?;
                self.expect_tok(&Token::Semicolon)?;
                Ok(LexicalBorrowStmt::LetBinOp {
                    dst,
                    op: scalar_op,
                    lhs,
                    rhs,
                })
            }
            _ => Err(LexicalBorrowError::new(
                LexicalBorrowErrorCode::Syntax,
                format!("unsupported let RHS `{op}`"),
            )),
        }
    }

    fn parse_store_stmt(&mut self) -> Result<LexicalBorrowStmt, LexicalBorrowError> {
        let width = self.parse_width()?;
        let region = self.expect_ident()?;
        self.expect_tok(&Token::LBracket)?;
        let offset = self.expect_number()?;
        self.expect_tok(&Token::RBracket)?;
        self.expect_tok(&Token::Equals)?;
        let value = self.parse_operand()?;
        self.expect_tok(&Token::Semicolon)?;
        Ok(LexicalBorrowStmt::Store {
            region,
            offset,
            width,
            value,
        })
    }

    fn parse_single_borrow_stmt(
        &mut self,
        is_mut: bool,
        depth: usize,
    ) -> Result<LexicalBorrowStmt, LexicalBorrowError> {
        let next_depth = check_next_depth(depth)?;
        self.expect_tok(&Token::LParen)?;
        let parent = self.expect_ident()?;
        self.expect_tok(&Token::RParen)?;
        self.expect_tok(&Token::LBrace)?;
        self.expect_tok(&Token::Pipe)?;
        let alias = self.expect_ident()?;
        self.expect_tok(&Token::Pipe)?;
        let mut body = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            if body.len() >= MAX_LEXICAL_STMTS {
                return Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LimitExceeded,
                    "borrow block exceeds MAX_LEXICAL_STMTS",
                ));
            }
            body.push(self.parse_stmt(next_depth)?);
        }
        self.expect_tok(&Token::RBrace)?;
        if is_mut {
            Ok(LexicalBorrowStmt::BorrowMut {
                parent,
                alias,
                body,
            })
        } else {
            Ok(LexicalBorrowStmt::BorrowRo {
                parent,
                alias,
                body,
            })
        }
    }

    fn parse_split_mut_stmt(
        &mut self,
        depth: usize,
    ) -> Result<LexicalBorrowStmt, LexicalBorrowError> {
        let next_depth = check_next_depth(depth)?;
        self.expect_tok(&Token::LParen)?;
        let parent = self.expect_ident()?;
        self.expect_tok(&Token::Comma)?;
        let mid = self.expect_number()?;
        self.expect_tok(&Token::RParen)?;
        let (left, right, body) = self.parse_two_binder_block(next_depth)?;
        Ok(LexicalBorrowStmt::SplitMut {
            parent,
            mid,
            left,
            right,
            body,
        })
    }

    fn parse_split_subranges_stmt(
        &mut self,
        depth: usize,
    ) -> Result<LexicalBorrowStmt, LexicalBorrowError> {
        let next_depth = check_next_depth(depth)?;
        self.expect_tok(&Token::LParen)?;
        let parent = self.expect_ident()?;
        self.expect_tok(&Token::Comma)?;
        let left_offset = self.expect_number()?;
        self.expect_tok(&Token::Comma)?;
        let left_len = self.expect_number()?;
        self.expect_tok(&Token::Comma)?;
        let right_offset = self.expect_number()?;
        self.expect_tok(&Token::Comma)?;
        let right_len = self.expect_number()?;
        self.expect_tok(&Token::RParen)?;
        let (left, right, body) = self.parse_two_binder_block(next_depth)?;
        Ok(LexicalBorrowStmt::SplitSubrangesMut {
            parent,
            left_offset,
            left_len,
            right_offset,
            right_len,
            left,
            right,
            body,
        })
    }

    fn parse_two_binder_block(
        &mut self,
        next_depth: usize,
    ) -> Result<(String, String, Vec<LexicalBorrowStmt>), LexicalBorrowError> {
        self.expect_tok(&Token::LBrace)?;
        self.expect_tok(&Token::Pipe)?;
        let left = self.expect_ident()?;
        self.expect_tok(&Token::Comma)?;
        let right = self.expect_ident()?;
        self.expect_tok(&Token::Pipe)?;
        let mut body = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            if body.len() >= MAX_LEXICAL_STMTS {
                return Err(LexicalBorrowError::new(
                    LexicalBorrowErrorCode::LimitExceeded,
                    "split block exceeds MAX_LEXICAL_STMTS",
                ));
            }
            body.push(self.parse_stmt(next_depth)?);
        }
        self.expect_tok(&Token::RBrace)?;
        Ok((left, right, body))
    }
}

fn parse_scalar_op(op: &str) -> Result<ScalarOp, LexicalBorrowError> {
    match op {
        "add" => Ok(ScalarOp::Add),
        "sub" => Ok(ScalarOp::Sub),
        "xor" => Ok(ScalarOp::Xor),
        "and" => Ok(ScalarOp::And),
        "or" => Ok(ScalarOp::Or),
        _ => Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::Syntax,
            format!("unsupported scalar op `{op}`"),
        )),
    }
}

/// Parses a complete lexical-borrow function unit with strict whole-input exhaustion.
pub fn parse_lexical_borrow_program(src: &str) -> Result<LexicalBorrowProgram, LexicalBorrowError> {
    let tokens = tokenize_source(src)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.expect_keyword("fn")?;
    let fn_name = parser.expect_ident()?;
    let params = parser.parse_params()?;
    parser.expect_tok(&Token::Arrow)?;
    parser.expect_keyword("u64")?;
    let body = parser.parse_block(0)?;
    if parser.pos < parser.tokens.len() {
        return Err(LexicalBorrowError::new(
            LexicalBorrowErrorCode::TrailingSource,
            format!(
                "unexpected trailing token {:?} after top-level function closing brace",
                parser.tokens.get(parser.pos)
            ),
        ));
    }
    Ok(LexicalBorrowProgram {
        fn_name,
        params,
        body,
    })
}
