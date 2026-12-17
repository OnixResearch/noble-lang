#![forbid(unsafe_code)]
//! Embedded `#![no_std]` + `alloc` Lean 4.35 export kernel typechecker (CIC).
//!
//! Independently typechecks every declaration transitively reachable from a target theorem
//! root inside an [`ExportDag`] with ZERO POSIX, ZERO `unsafe`, ZERO `#[allow(...)]`, and
//! ZERO unbounded native-stack recursion (explicit fuel, depth, declaration, and expression
//! allocation budgets via [`KernelCheckLimits`]).
//!
//! Enforces:
//! - Closed transitive declaration environment (no dangling references, no cyclic defs/thms,
//!   no `unsafe`/non-`safe` declarations).
//! - Permitted axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`
//!   (`E_KERNEL_FORBIDDEN_AXIOM`).
//! - Universe parameter well-scopedness and Lean 4 universe level arithmetic (`Zero`, `Succ`,
//!   `Max`, `IMax`, `Param` normalization & semantic equality).
//! - Dependent Type Theory (CIC) bi-directional type inference (`infer_type`), weak head normal
//!   form reduction (`whnf`: β, ζ, δ, ι-recursor + K-like reduction + structure η, `Quot.lift`/
//!   `Quot.ind`, `Proj`, built-in `Nat` literal arithmetic), and definitional equality
//!   (`is_def_eq` with `Prop` proof irrelevance, function η, structure η, and lazy δ-reduction).
//! - For every reachable `thm`: `T : Prop` (`Sort 0`), `v : V`, and `is_def_eq(V, T)`.
//! - For every reachable `def` / `opaque`: `T : Sort u`, `v : V`, and `is_def_eq(V, T)`.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::dag_scc_core::{
    is_valid_delta_str_segment, is_valid_struct_proj_target, validate_ind_block_membership,
    validate_quot_eq_single_ctor, IndBlockMemberDesc, IndBlockMemberKind,
};

use crate::binary_delta_export::{
    compute_base_closure_blake3, decode_binary_delta_export_with_limit, BinaryDeltaExport,
    DeltaDecl, DeltaDeclDetail, DeltaExpr, DeltaLevel, DeltaNameEntry, DeltaRecRule,
    E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL, E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_SHADOWS_BASE_DECL, E_DELTA_UNPINNED_NESTED_INDUCTIVE, MAX_DELTA_WIRE_BYTES,
};
use crate::option_b_dag::{
    decode_hex32_strict, is_canonical_decimal_nat, BinderInfo, ExportDag, ExportDecl,
    ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel, ExportLit, ExportRecRule,
    OptionBNoStdError, OptionBNoStdExprAst, QuotKind, ReducibilityHint,
    E_NOSTD_OPTB_STMT_MISMATCH, MAX_NOSTD_EXPR_DEPTH, NOSTD_PERMITTED_AXIOMS,
    NOSTD_PINNED_PERMITTED_AXIOM_PINS, OPTB_BASE_DECL_DIGEST_DOMAIN,
};

/// Denial code: reachable declaration references an unknown/undeclared constant.
pub const E_KERNEL_UNKNOWN_CONST: &str = "E_KERNEL_UNKNOWN_CONST";
/// Denial code: cyclic dependency detected among declarations (e.g. cyclic `def` or `thm`).
pub const E_KERNEL_CYCLIC_DECL: &str = "E_KERNEL_CYCLIC_DECL";
/// Denial code: transitively reachable forbidden axiom (outside `propext`/`Classical.choice`/`Quot.sound`).
pub const E_KERNEL_FORBIDDEN_AXIOM: &str = "E_KERNEL_FORBIDDEN_AXIOM";
/// Denial code: unbound or duplicate universe level parameter in declaration.
pub const E_KERNEL_UNBOUND_LEVEL_PARAM: &str = "E_KERNEL_UNBOUND_LEVEL_PARAM";
/// Denial code: universe level argument count disagrees with declaration `levelParams`.
pub const E_KERNEL_LEVEL_ARITY_MISMATCH: &str = "E_KERNEL_LEVEL_ARITY_MISMATCH";
/// Denial code: universe instantiation argument count disagrees with declaration `levelParams`.
pub const E_KERNEL_UNIVERSE_ARITY_MISMATCH: &str = "E_KERNEL_UNIVERSE_ARITY_MISMATCH";
/// Denial code: CIC type mismatch (`is_def_eq(inferred, expected) == false`).
pub const E_KERNEL_TYPE_MISMATCH: &str = "E_KERNEL_TYPE_MISMATCH";
/// Denial code: theorem type does not inhabit `Prop` (`Sort 0`).
pub const E_KERNEL_THEOREM_NOT_PROP: &str = "E_KERNEL_THEOREM_NOT_PROP";
/// Denial code: expression expected to be a type (`Sort u`) is not a sort.
pub const E_KERNEL_NOT_A_TYPE: &str = "E_KERNEL_NOT_A_TYPE";
/// Denial code: applied expression is not a function (`ForallE`).
pub const E_KERNEL_NOT_A_FUNCTION: &str = "E_KERNEL_NOT_A_FUNCTION";
/// Denial code: invalid structure projection.
pub const E_KERNEL_INVALID_PROJ: &str = "E_KERNEL_INVALID_PROJ";
/// Denial code: illegal elimination or projection from a `Prop` inductive/structure into a non-`Prop` type.
pub const E_KERNEL_ILLEGAL_PROP_ELIM: &str = "E_KERNEL_ILLEGAL_PROP_ELIM";
/// Denial code: non-canonical or malformed `natVal` literal (empty, non-digit, or leading zero).
pub const E_KERNEL_INVALID_NAT_LIT: &str = "E_KERNEL_INVALID_NAT_LIT";
/// Denial code: forged or malformed `Quot` declaration.
pub const E_KERNEL_INVALID_QUOT: &str = "E_KERNEL_INVALID_QUOT";
/// Denial code: malformed inductive (`Ind`) declaration.
pub const E_KERNEL_INVALID_IND: &str = "E_KERNEL_INVALID_IND";
/// Denial code: forged or malformed constructor (`Ctor`) declaration.
pub const E_KERNEL_INVALID_CTOR: &str = "E_KERNEL_INVALID_CTOR";
/// Denial code: forged or malformed recursor (`Rec`) declaration.
pub const E_KERNEL_INVALID_REC: &str = "E_KERNEL_INVALID_REC";
/// Denial code: dangling bound variable (`BVar`) escaped its binder.
pub const E_KERNEL_UNBOUND_BVAR: &str = "E_KERNEL_UNBOUND_BVAR";
/// Denial code: kernel step fuel exhausted (`KernelCheckLimits::max_steps`).
pub const E_KERNEL_FUEL_EXHAUSTED: &str = "E_KERNEL_FUEL_EXHAUSTED";
/// Denial code: kernel logical depth cap exceeded (`KernelCheckLimits::max_depth`).
pub const E_KERNEL_DEPTH_EXCEEDED: &str = "E_KERNEL_DEPTH_EXCEEDED";
/// Denial code: kernel expression/level allocation cap exceeded (`KernelCheckLimits::max_expr_nodes`).
pub const E_KERNEL_ALLOC_EXCEEDED: &str = "E_KERNEL_ALLOC_EXCEEDED";
/// Denial code: reachable declaration count cap exceeded (`KernelCheckLimits::max_decls`).
pub const E_KERNEL_DECL_LIMIT_EXCEEDED: &str = "E_KERNEL_DECL_LIMIT_EXCEEDED";

/// Compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digest for `Init.Prelude.Nat`.
const PINNED_LEAN435_NAT_DIGEST: [u8; 32] = [
    0x6d, 0x89, 0xb8, 0x85, 0xa6, 0xae, 0x3c, 0x9b, 0x7f, 0x63, 0x53, 0xf2, 0x6f, 0xfa, 0x67, 0xf6,
    0x0b, 0xdb, 0xa5, 0xa3, 0xca, 0xcd, 0x84, 0x0d, 0x24, 0x6e, 0xbf, 0xa4, 0x2b, 0x61, 0xda, 0x57,
];
/// Compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digest for `Init.Prelude.String`.
const PINNED_LEAN435_STRING_DIGEST: [u8; 32] = [
    0xff, 0x93, 0x9c, 0xd7, 0x49, 0xf3, 0x2c, 0x89, 0xe0, 0x78, 0xbb, 0xc8, 0x2d, 0x1a, 0x52, 0x5f,
    0x75, 0x56, 0x68, 0x57, 0x63, 0xc8, 0x27, 0x9a, 0x9c, 0xcf, 0xbf, 0x74, 0x06, 0x69, 0x5b, 0xa6,
];
const PINNED_LEAN435_NAT_ADD_DIGEST: [u8; 32] = [
    0x50, 0x89, 0x2b, 0xd3, 0x69, 0x44, 0x6b, 0xe7, 0xeb, 0xf6, 0x9b, 0x0b, 0xfa, 0x4f, 0x8c, 0xbc,
    0xab, 0xa5, 0x3f, 0x2c, 0xf0, 0xc9, 0x12, 0xf5, 0x45, 0x84, 0x38, 0x7d, 0x2d, 0x50, 0xc5, 0xbd,
];
const PINNED_LEAN435_NAT_SUB_DIGEST: [u8; 32] = [
    0x1f, 0xfe, 0xc8, 0x6f, 0x3e, 0x94, 0xab, 0xa1, 0xf4, 0x7d, 0x17, 0x7b, 0xff, 0xe2, 0xe6, 0x4e,
    0xf4, 0x7c, 0xc6, 0x91, 0xfc, 0xa3, 0x2e, 0x58, 0xb5, 0x94, 0x76, 0xb5, 0xcd, 0xa4, 0x1b, 0x66,
];
const PINNED_LEAN435_NAT_MUL_DIGEST: [u8; 32] = [
    0xba, 0x41, 0xd3, 0x1c, 0x81, 0x4c, 0x16, 0x77, 0x29, 0xd4, 0xa7, 0xfc, 0x06, 0xf9, 0x05, 0x29,
    0xaf, 0xab, 0x70, 0x07, 0x46, 0x28, 0x71, 0xe0, 0xb5, 0x4b, 0xa0, 0x77, 0x4e, 0x1d, 0xc0, 0x7d,
];
const PINNED_LEAN435_NAT_DIV_DIGEST: [u8; 32] = [
    0xb4, 0xa1, 0xd0, 0xfd, 0x5f, 0x38, 0xd4, 0xcc, 0x3d, 0x4c, 0x36, 0x6b, 0x2c, 0xa1, 0xa2, 0xd5,
    0x1c, 0xdf, 0x67, 0x96, 0x77, 0xe4, 0x91, 0x91, 0x18, 0x30, 0x8b, 0xf2, 0xbf, 0x23, 0x1a, 0xd6,
];
const PINNED_LEAN435_NAT_MOD_DIGEST: [u8; 32] = [
    0xf5, 0x40, 0xb1, 0x8d, 0x3b, 0xaa, 0xb7, 0xee, 0x3a, 0x06, 0x42, 0x48, 0x2d, 0x4d, 0xd7, 0x1a,
    0xf2, 0x0e, 0x30, 0xcc, 0x2b, 0x07, 0x29, 0x66, 0xde, 0x8d, 0xbd, 0x8d, 0xc8, 0x88, 0x38, 0x0e,
];
const PINNED_LEAN435_NAT_POW_DIGEST: [u8; 32] = [
    0x89, 0x41, 0xbf, 0xbc, 0x5d, 0x82, 0xb8, 0x8e, 0x81, 0xa6, 0x05, 0x9f, 0xf3, 0x17, 0xc9, 0xfd,
    0x3f, 0xeb, 0xe7, 0x02, 0x7b, 0x71, 0x41, 0xc2, 0x17, 0x8b, 0x96, 0xe3, 0x4e, 0x46, 0x17, 0x73,
];
const PINNED_LEAN435_NAT_BEQ_DIGEST: [u8; 32] = [
    0x49, 0xbc, 0x06, 0xa4, 0xca, 0x04, 0x8d, 0x8e, 0x8d, 0x52, 0x37, 0x43, 0x62, 0x25, 0x94, 0xa1,
    0x60, 0x27, 0xa1, 0x02, 0xf9, 0xbb, 0x8d, 0x8a, 0x88, 0x48, 0x3f, 0x02, 0x66, 0xa0, 0xd1, 0x3f,
];
const PINNED_LEAN435_NAT_BLE_DIGEST: [u8; 32] = [
    0x1a, 0x10, 0x54, 0xe9, 0x2e, 0x03, 0xa2, 0x7d, 0x85, 0x05, 0xf7, 0x09, 0x7b, 0xb2, 0xaf, 0x11,
    0x2b, 0x6a, 0x44, 0xc4, 0x5d, 0xe2, 0x96, 0x88, 0xd5, 0x56, 0x64, 0xbb, 0x66, 0xf6, 0x2d, 0x6c,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NatBuiltinOp {
    Add = 0,
    Sub = 1,
    Mul = 2,
    Div = 3,
    Mod = 4,
    Pow = 5,
    Beq = 6,
    Ble = 7,
}

impl NatBuiltinOp {
    const fn decl_name(self) -> &'static str {
        match self {
            Self::Add => "Nat.add",
            Self::Sub => "Nat.sub",
            Self::Mul => "Nat.mul",
            Self::Div => "Nat.div",
            Self::Mod => "Nat.mod",
            Self::Pow => "Nat.pow",
            Self::Beq => "Nat.beq",
            Self::Ble => "Nat.ble",
        }
    }

    const fn pinned_digest(self) -> [u8; 32] {
        match self {
            Self::Add => PINNED_LEAN435_NAT_ADD_DIGEST,
            Self::Sub => PINNED_LEAN435_NAT_SUB_DIGEST,
            Self::Mul => PINNED_LEAN435_NAT_MUL_DIGEST,
            Self::Div => PINNED_LEAN435_NAT_DIV_DIGEST,
            Self::Mod => PINNED_LEAN435_NAT_MOD_DIGEST,
            Self::Pow => PINNED_LEAN435_NAT_POW_DIGEST,
            Self::Beq => PINNED_LEAN435_NAT_BEQ_DIGEST,
            Self::Ble => PINNED_LEAN435_NAT_BLE_DIGEST,
        }
    }
}

type IndParamBinder = (u32, KExprId, KExprId);

/// Explicit resource budgets enforced inside the `#![no_std]` Lean 4.35 kernel checker
/// (zero OS `ulimit` dependency).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelCheckLimits {
    pub max_steps: u64,
    pub max_depth: usize,
    pub max_expr_nodes: usize,
    pub max_decls: usize,
}

impl KernelCheckLimits {
    /// Conservative bare-metal defaults suitable for embedded `#![no_std]` verification.
    pub const fn default_nostd() -> Self {
        Self {
            max_steps: 4_000_000,
            max_depth: 256,
            max_expr_nodes: 500_000,
            max_decls: 50_000,
        }
    }
}

/// Fail-closed error returned by [`check_export_dag_kernel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdKernelError {
    pub code: &'static str,
    pub message: String,
}

impl NoStdKernelError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for NoStdKernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Sealed `#![no_std]` CIC kernel verification report minted ONLY by [`check_export_dag_kernel`].
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdKernelReport {
    target_root: String,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    axioms_used: Vec<String>,
    steps_used: u64,
    expr_nodes_allocated: usize,
}

impl NoStdKernelReport {
    pub fn target_root(&self) -> &str {
        &self.target_root
    }

    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    pub fn axioms_used(&self) -> &[String] {
        &self.axioms_used
    }

    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }
}

// ============================================================================
// 1. Arena-Allocated Universe Levels & Expressions
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct KLevelId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KLevel {
    Zero,
    Succ(KLevelId),
    Max(KLevelId, KLevelId),
    IMax(KLevelId, KLevelId),
    Param(u32),
}

struct FrozenLevelArena {
    nodes: Vec<KLevel>,
    intern: BTreeMap<KLevel, KLevelId>,
}

struct KLevelArena<'base> {
    base: Option<&'base FrozenLevelArena>,
    nodes: Vec<KLevel>,
    intern: BTreeMap<KLevel, KLevelId>,
    max_nodes: usize,
}

impl<'base> KLevelArena<'base> {
    fn new(max_nodes: usize) -> Self {
        let mut arena = Self {
            base: None,
            nodes: Vec::with_capacity(64),
            intern: BTreeMap::new(),
            max_nodes,
        };
        arena.nodes.push(KLevel::Zero);
        arena.intern.insert(KLevel::Zero, KLevelId(0));
        arena
    }

    fn with_base(base: &'base FrozenLevelArena, max_delta_nodes: usize) -> Self {
        Self {
            base: Some(base),
            nodes: Vec::with_capacity(32),
            intern: BTreeMap::new(),
            max_nodes: max_delta_nodes,
        }
    }

    fn freeze(self) -> FrozenLevelArena {
        FrozenLevelArena {
            nodes: self.nodes,
            intern: self.intern,
        }
    }

    fn base_len(&self) -> usize {
        self.base.map_or(0, |b| b.nodes.len())
    }

    fn zero(&self) -> KLevelId {
        KLevelId(0)
    }

    fn get(&self, id: KLevelId) -> KLevel {
        let idx = id.0 as usize;
        if let Some(base) = self.base {
            if idx < base.nodes.len() {
                return base.nodes[idx];
            }
            return self.nodes[idx.saturating_sub(base.nodes.len())];
        }
        self.nodes[idx]
    }

    fn alloc(&mut self, lvl: KLevel) -> Result<KLevelId, NoStdKernelError> {
        if let Some(base) = self.base {
            if let Some(&id) = base.intern.get(&lvl) {
                return Ok(id);
            }
        }
        if let Some(&id) = self.intern.get(&lvl) {
            return Ok(id);
        }
        if self.nodes.len() >= self.max_nodes {
            return Err(NoStdKernelError::new(
                E_KERNEL_ALLOC_EXCEEDED,
                "universe level arena capacity exceeded",
            ));
        }
        let total = self.base_len().checked_add(self.nodes.len()).ok_or_else(|| {
            NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "universe level id overflow")
        })?;
        let id = u32::try_from(total).map_err(|_| {
            NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "universe level id overflow")
        })?;
        let kid = KLevelId(id);
        self.nodes.push(lvl);
        self.intern.insert(lvl, kid);
        Ok(kid)
    }

    fn succ(&mut self, a: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        self.alloc(KLevel::Succ(a))
    }

    fn to_offset(&self, mut id: KLevelId) -> (KLevelId, u32) {
        let mut off: u32 = 0;
        while let KLevel::Succ(inner) = self.get(id) {
            id = inner;
            off = off.saturating_add(1);
        }
        (id, off)
    }

    fn add_offset(&mut self, mut base: KLevelId, off: u32) -> Result<KLevelId, NoStdKernelError> {
        for _ in 0..off {
            base = self.succ(base)?;
        }
        Ok(base)
    }

    fn is_definitely_nonzero(&self, id: KLevelId, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        match self.get(id) {
            KLevel::Zero | KLevel::Param(_) => false,
            KLevel::Succ(_) => true,
            KLevel::Max(a, b) => {
                self.is_definitely_nonzero(a, depth.saturating_add(1))
                    || self.is_definitely_nonzero(b, depth.saturating_add(1))
            }
            KLevel::IMax(_, b) => self.is_definitely_nonzero(b, depth.saturating_add(1)),
        }
    }

    fn mk_max(&mut self, a: KLevelId, b: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        if a == b {
            return Ok(a);
        }
        if a == self.zero() {
            return Ok(b);
        }
        if b == self.zero() {
            return Ok(a);
        }
        let (ba, oa) = self.to_offset(a);
        let (bb, ob) = self.to_offset(b);
        if ba == bb {
            return Ok(if oa >= ob { a } else { b });
        }
        if ba == self.zero() && bb == self.zero() {
            return Ok(if oa >= ob { a } else { b });
        }
        if oa > 0 && ob > 0 {
            let common = oa.min(ob);
            let a_rem = self.add_offset(ba, oa.saturating_sub(common))?;
            let b_rem = self.add_offset(bb, ob.saturating_sub(common))?;
            let m = self.mk_max(a_rem, b_rem)?;
            return self.add_offset(m, common);
        }
        self.alloc(KLevel::Max(a, b))
    }

    fn mk_imax(&mut self, a: KLevelId, b: KLevelId) -> Result<KLevelId, NoStdKernelError> {
        if b == self.zero() {
            return Ok(self.zero());
        }
        if self.is_definitely_nonzero(b, 0) {
            return self.mk_max(a, b);
        }
        if a == self.zero() || a == b {
            return Ok(b);
        }
        self.alloc(KLevel::IMax(a, b))
    }

    fn subst_param(
        &mut self,
        id: KLevelId,
        param: u32,
        replacement: KLevelId,
        depth: usize,
    ) -> Result<KLevelId, NoStdKernelError> {
        if depth > 128 {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "universe level substitution depth exceeded",
            ));
        }
        match self.get(id) {
            KLevel::Zero => Ok(id),
            KLevel::Param(p) => Ok(if p == param { replacement } else { id }),
            KLevel::Succ(inner) => {
                let ni = self.subst_param(inner, param, replacement, depth.saturating_add(1))?;
                self.succ(ni)
            }
            KLevel::Max(a, b) => {
                let na = self.subst_param(a, param, replacement, depth.saturating_add(1))?;
                let nb = self.subst_param(b, param, replacement, depth.saturating_add(1))?;
                self.mk_max(na, nb)
            }
            KLevel::IMax(a, b) => {
                let na = self.subst_param(a, param, replacement, depth.saturating_add(1))?;
                let nb = self.subst_param(b, param, replacement, depth.saturating_add(1))?;
                self.mk_imax(na, nb)
            }
        }
    }

    fn find_imax_param(&self, id: KLevelId, depth: usize) -> Option<u32> {
        if depth > 64 {
            return None;
        }
        match self.get(id) {
            KLevel::Zero | KLevel::Param(_) => None,
            KLevel::Succ(a) => self.find_imax_param(a, depth.saturating_add(1)),
            KLevel::Max(a, b) => self
                .find_imax_param(a, depth.saturating_add(1))
                .or_else(|| self.find_imax_param(b, depth.saturating_add(1))),
            KLevel::IMax(a, b) => match self.get(b) {
                KLevel::Param(p) => Some(p),
                _ => self
                    .find_imax_param(b, depth.saturating_add(1))
                    .or_else(|| self.find_imax_param(a, depth.saturating_add(1))),
            },
        }
    }

    /// Exact Lean 4 semantic universe inequality `a <= b` (with IMax param case-splitting).
    fn is_leq(
        &mut self,
        a: KLevelId,
        b: KLevelId,
        balance: i64,
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        if depth > 96 {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "universe level comparison depth exceeded",
            ));
        }
        if a == b && balance >= 0 {
            return Ok(true);
        }
        if let Some(p) = self
            .find_imax_param(a, 0)
            .or_else(|| self.find_imax_param(b, 0))
        {
            let zero = self.zero();
            let a0 = self.subst_param(a, p, zero, 0)?;
            let b0 = self.subst_param(b, p, zero, 0)?;
            if !self.is_leq(a0, b0, balance, depth.saturating_add(1))? {
                return Ok(false);
            }
            let p_node = self.alloc(KLevel::Param(p))?;
            let sp = self.succ(p_node)?;
            let a1 = self.subst_param(a, p, sp, 0)?;
            let b1 = self.subst_param(b, p, sp, 0)?;
            return self.is_leq(a1, b1, balance, depth.saturating_add(1));
        }
        self.is_leq_no_imax(a, b, balance, depth)
    }

    fn is_leq_no_imax(
        &mut self,
        a: KLevelId,
        b: KLevelId,
        balance: i64,
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        if depth > 96 {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "universe level comparison depth exceeded",
            ));
        }
        let (ba, oa) = self.to_offset(a);
        let (bb, ob) = self.to_offset(b);
        let net = balance
            .saturating_add(ob as i64)
            .saturating_sub(oa as i64);
        if matches!(self.get(ba), KLevel::Zero) && net >= 0 {
            return Ok(true);
        }
        match (self.get(ba), self.get(bb)) {
            (KLevel::Max(a1, a2), _) => {
                Ok(self.is_leq_no_imax(a1, bb, net, depth.saturating_add(1))?
                    && self.is_leq_no_imax(a2, bb, net, depth.saturating_add(1))?)
            }
            (_, KLevel::Max(b1, b2)) => {
                Ok(self.is_leq_no_imax(ba, b1, net, depth.saturating_add(1))?
                    || self.is_leq_no_imax(ba, b2, net, depth.saturating_add(1))?)
            }
            (KLevel::Zero, _) => Ok(net >= 0),
            (KLevel::Param(p1), KLevel::Param(p2)) => Ok(p1 == p2 && net >= 0),
            (KLevel::IMax(a1, a2), _) => {
                // Non-param IMax fallback: conservative upper bound max(a1, a2) <= bb
                Ok(self.is_leq_no_imax(a1, bb, net, depth.saturating_add(1))?
                    && self.is_leq_no_imax(a2, bb, net, depth.saturating_add(1))?)
            }
            (_, KLevel::IMax(b1, b2)) => {
                Ok(self.is_leq_no_imax(ba, b2, net, depth.saturating_add(1))?
                    || (self.is_definitely_nonzero(b2, 0)
                        && self.is_leq_no_imax(ba, b1, net, depth.saturating_add(1))?))
            }
            (KLevel::Param(_), KLevel::Zero) => Ok(false),
            (KLevel::Succ(_), _) | (_, KLevel::Succ(_)) => Ok(false),
        }
    }

    fn is_eq(&mut self, a: KLevelId, b: KLevelId) -> Result<bool, NoStdKernelError> {
        if a == b {
            return Ok(true);
        }
        Ok(self.is_leq(a, b, 0, 0)? && self.is_leq(b, a, 0, 0)?)
    }

    fn is_zero(&mut self, a: KLevelId) -> Result<bool, NoStdKernelError> {
        let z = self.zero();
        self.is_eq(a, z)
    }

    fn inst_levels(
        &mut self,
        id: KLevelId,
        params: &[u32],
        args: &[KLevelId],
        depth: usize,
    ) -> Result<KLevelId, NoStdKernelError> {
        if params.len() != args.len() {
            return Err(NoStdKernelError::new(
                E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                format!(
                    "universe level instantiation arity mismatch: expected {} args, got {}",
                    params.len(),
                    args.len()
                ),
            ));
        }
        if params.is_empty() {
            return Ok(id);
        }
        if depth > 128 {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "universe instantiation depth exceeded",
            ));
        }
        match self.get(id) {
            KLevel::Zero => Ok(id),
            KLevel::Param(p) => {
                for (i, &lp) in params.iter().enumerate() {
                    if lp == p {
                        return args.get(i).copied().ok_or_else(|| {
                            NoStdKernelError::new(
                                E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                                "universe level argument index out of range",
                            )
                        });
                    }
                }
                Ok(id)
            }
            KLevel::Succ(inner) => {
                let ni = self.inst_levels(inner, params, args, depth.saturating_add(1))?;
                self.succ(ni)
            }
            KLevel::Max(a, b) => {
                let na = self.inst_levels(a, params, args, depth.saturating_add(1))?;
                let nb = self.inst_levels(b, params, args, depth.saturating_add(1))?;
                self.mk_max(na, nb)
            }
            KLevel::IMax(a, b) => {
                let na = self.inst_levels(a, params, args, depth.saturating_add(1))?;
                let nb = self.inst_levels(b, params, args, depth.saturating_add(1))?;
                self.mk_imax(na, nb)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct KExprId(u32);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KLiteral {
    Nat(String),
    Str(String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KExpr {
    BVar(u32),
    FVar(u32),
    Sort(KLevelId),
    Const {
        name: u32,
        us: Vec<KLevelId>,
    },
    App(KExprId, KExprId),
    Lam {
        name: u32,
        ty: KExprId,
        body: KExprId,
    },
    ForallE {
        name: u32,
        ty: KExprId,
        body: KExprId,
    },
    LetE {
        name: u32,
        ty: KExprId,
        val: KExprId,
        body: KExprId,
    },
    Lit(KLiteral),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: KExprId,
    },
}

struct KExprNode {
    expr: KExpr,
    loose_bvar_range: u32,
    has_fvar: bool,
}

struct FrozenExprArena {
    nodes: Vec<KExprNode>,
    intern: BTreeMap<KExpr, KExprId>,
}

struct KExprArena<'base> {
    base: Option<&'base FrozenExprArena>,
    nodes: Vec<KExprNode>,
    intern: BTreeMap<KExpr, KExprId>,
    max_nodes: usize,
}

impl<'base> KExprArena<'base> {
    fn new(max_nodes: usize) -> Self {
        Self {
            base: None,
            nodes: Vec::with_capacity(256),
            intern: BTreeMap::new(),
            max_nodes,
        }
    }

    fn with_base(base: &'base FrozenExprArena, max_delta_nodes: usize) -> Self {
        Self {
            base: Some(base),
            nodes: Vec::with_capacity(128),
            intern: BTreeMap::new(),
            max_nodes: max_delta_nodes,
        }
    }

    fn freeze(self) -> FrozenExprArena {
        FrozenExprArena {
            nodes: self.nodes,
            intern: self.intern,
        }
    }

    fn base_len(&self) -> usize {
        self.base.map_or(0, |b| b.nodes.len())
    }

    fn delta_len(&self) -> usize {
        self.nodes.len()
    }

    fn len(&self) -> usize {
        self.base_len().saturating_add(self.nodes.len())
    }

    fn node(&self, id: KExprId) -> &KExprNode {
        let idx = id.0 as usize;
        if let Some(base) = self.base {
            if idx < base.nodes.len() {
                return &base.nodes[idx];
            }
            return &self.nodes[idx.saturating_sub(base.nodes.len())];
        }
        &self.nodes[idx]
    }

    fn get(&self, id: KExprId) -> &KExpr {
        &self.node(id).expr
    }

    fn loose_bvar_range(&self, id: KExprId) -> u32 {
        self.node(id).loose_bvar_range
    }

    fn has_fvar(&self, id: KExprId) -> bool {
        self.node(id).has_fvar
    }

    fn alloc(&mut self, expr: KExpr) -> Result<KExprId, NoStdKernelError> {
        if let Some(base) = self.base {
            if let Some(&existing) = base.intern.get(&expr) {
                return Ok(existing);
            }
        }
        if let Some(&existing) = self.intern.get(&expr) {
            return Ok(existing);
        }
        if self.nodes.len() >= self.max_nodes {
            return Err(NoStdKernelError::new(
                E_KERNEL_ALLOC_EXCEEDED,
                format!(
                    "kernel expression arena exceeded limit ({})",
                    self.max_nodes
                ),
            ));
        }
        let (loose_bvar_range, has_fvar) = match &expr {
            KExpr::BVar(idx) => (idx.saturating_add(1), false),
            KExpr::FVar(_) => (0, true),
            KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => (0, false),
            KExpr::App(f, a) => (
                self.loose_bvar_range(*f).max(self.loose_bvar_range(*a)),
                self.has_fvar(*f) || self.has_fvar(*a),
            ),
            KExpr::Lam { name: _, ty, body } | KExpr::ForallE { name: _, ty, body } => (
                self.loose_bvar_range(*ty)
                    .max(self.loose_bvar_range(*body).saturating_sub(1)),
                self.has_fvar(*ty) || self.has_fvar(*body),
            ),
            KExpr::LetE {
                name: _,
                ty,
                val,
                body,
            } => (
                self.loose_bvar_range(*ty)
                    .max(self.loose_bvar_range(*val))
                    .max(self.loose_bvar_range(*body).saturating_sub(1)),
                self.has_fvar(*ty) || self.has_fvar(*val) || self.has_fvar(*body),
            ),
            KExpr::Proj {
                type_name: _,
                idx: _,
                struct_expr,
            } => (
                self.loose_bvar_range(*struct_expr),
                self.has_fvar(*struct_expr),
            ),
        };
        let total = self.base_len().checked_add(self.nodes.len()).ok_or_else(|| {
            NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "expression arena id overflow")
        })?;
        let id = u32::try_from(total).map_err(|_| {
            NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "expression arena id overflow")
        })?;
        let kid = KExprId(id);
        self.intern.insert(expr.clone(), kid);
        self.nodes.push(KExprNode {
            expr,
            loose_bvar_range,
            has_fvar,
        });
        Ok(kid)
    }

    fn mk_apps(&mut self, mut f: KExprId, args: &[KExprId]) -> Result<KExprId, NoStdKernelError> {
        for &a in args {
            f = self.alloc(KExpr::App(f, a))?;
        }
        Ok(f)
    }

    fn decompose_app(&self, mut e: KExprId) -> (KExprId, Vec<KExprId>) {
        let mut args = Vec::new();
        while let KExpr::App(f, a) = *self.get(e) {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }
}

// ============================================================================
// 2. Local Context & Big-Nat Decimal String Helpers
// ============================================================================

#[derive(Clone, Copy)]
struct LocalDecl {
    id: u32,
    ty: KExprId,
    val: Option<KExprId>,
}

fn dec_decimal_str(s: &str) -> Option<String> {
    if !is_canonical_decimal_nat(s) || s == "0" {
        return None;
    }
    let mut digits: Vec<u8> = s.bytes().collect();
    let mut i = digits.len();
    while i > 0 {
        i = i.saturating_sub(1);
        if digits[i] > b'0' {
            digits[i] = digits[i].saturating_sub(1);
            break;
        } else {
            digits[i] = b'9';
        }
    }
    let first_nz = digits.iter().position(|&b| b != b'0');
    match first_nz {
        Some(idx) => core::str::from_utf8(&digits[idx..]).ok().map(String::from),
        None => Some("0".to_string()),
    }
}

fn parse_nat_u128(s: &str) -> Option<u128> {
    if !is_canonical_decimal_nat(s) {
        return None;
    }
    s.parse::<u128>().ok()
}

// ============================================================================
// 2b. Layered Zero-Copy Kernel Environment Source (Full DAG vs Base + Delta)
// ============================================================================

/// High-bit tag separating delta-only canonical name IDs from base `ExportNameArena` IDs.
const DELTA_NAME_BIT: u32 = 1u32 << 31;

/// High-bit tag separating delta-only level/expr export IDs from base `ExportDag` IDs.
const DELTA_ID_BIT: u64 = 1u64 << 63;

/// Read-only view of names across either a full `ExportDag` or a layered `BaseEnvCheckpoint` +
/// `DeltaEnvOverlay` (zero cloning of base `ExportNameArena`).
#[derive(Clone, Copy)]
enum KernelNameView<'a> {
    FullDag(&'a ExportDag),
    DeltaOverlay {
        checkpoint: &'a BaseEnvCheckpoint,
        overlay: &'a DeltaEnvOverlay,
    },
}

impl<'a> KernelNameView<'a> {
    fn display(&self, name: u32) -> String {
        match *self {
            Self::FullDag(dag) => dag.names().display(name),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if (name & DELTA_NAME_BIT) != 0 {
                    overlay.display_delta_name(name)
                } else {
                    checkpoint.base_dag.names().display(name)
                }
            }
        }
    }

    fn matches_dotted_str(&self, name: u32, expected: &str) -> bool {
        match *self {
            Self::FullDag(dag) => dag.names().matches_dotted_str(name, expected),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if (name & DELTA_NAME_BIT) != 0 {
                    overlay.matches_delta_name(name, expected)
                } else {
                    checkpoint.base_dag.names().matches_dotted_str(name, expected)
                }
            }
        }
    }

    fn lookup_dotted(&self, dotted: &str) -> Option<u32> {
        match *self {
            Self::FullDag(dag) => dag.names().lookup_dotted(dotted),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => checkpoint
                .lookup_name_by_display(dotted)
                .or_else(|| overlay.delta_name_by_display.get(dotted).copied()),
        }
    }
}

/// Zero-copy layered environment read handle used by [`KernelChecker`].
#[derive(Clone, Copy)]
enum KernelEnvSource<'a> {
    FullDag(&'a ExportDag),
    DeltaOverlay {
        checkpoint: &'a BaseEnvCheckpoint,
        overlay: &'a DeltaEnvOverlay,
    },
}

impl<'a> KernelEnvSource<'a> {
    fn names(&self) -> KernelNameView<'a> {
        match *self {
            Self::FullDag(dag) => KernelNameView::FullDag(dag),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => KernelNameView::DeltaOverlay {
                checkpoint,
                overlay,
            },
        }
    }

    fn get_level(&self, id: u64) -> Option<ExportLevel> {
        match *self {
            Self::FullDag(dag) => dag.get_level(id),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if (id & DELTA_ID_BIT) != 0 {
                    let idx = usize::try_from(id & !DELTA_ID_BIT).ok()?;
                    overlay.levels.get(idx).copied()
                } else {
                    checkpoint.base_dag.get_level(id)
                }
            }
        }
    }

    fn get_expr(&self, id: u64) -> Option<&'a ExportExpr> {
        match *self {
            Self::FullDag(dag) => dag.get_expr(id),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if (id & DELTA_ID_BIT) != 0 {
                    let idx = usize::try_from(id & !DELTA_ID_BIT).ok()?;
                    overlay.exprs.get(idx)
                } else {
                    checkpoint.base_dag.get_expr(id)
                }
            }
        }
    }

    fn get_decl(&self, name: u32) -> Option<&'a ExportDecl> {
        match *self {
            Self::FullDag(dag) => dag.get_decl(name),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if let Some(d) = overlay.decls.get(&name) {
                    return Some(d);
                }
                if checkpoint.verified_base_decl_ids.contains(&name) {
                    return checkpoint.base_dag.get_decl(name);
                }
                None
            }
        }
    }

    fn is_pinned_lean435_nested_decl(&self, name: u32) -> bool {
        match *self {
            Self::FullDag(dag) => dag.is_pinned_lean435_nested_decl(name),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if overlay.decls.contains_key(&name) {
                    // Delta declarations may NEVER introduce a `num_nested != 0` inductive.
                    false
                } else if checkpoint.verified_base_decl_ids.contains(&name) {
                    checkpoint.base_dag.is_pinned_lean435_nested_decl(name)
                } else {
                    false
                }
            }
        }
    }

    fn inductive_siblings(&self, ty_name: u32) -> Option<&'a [u32]> {
        match *self {
            Self::FullDag(dag) => dag.inductive_siblings(ty_name),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if let Some(sibs) = overlay.inductive_siblings.get(&ty_name) {
                    return Some(sibs.as_slice());
                }
                if checkpoint.verified_base_decl_ids.contains(&ty_name) {
                    return checkpoint.base_dag.inductive_siblings(ty_name);
                }
                None
            }
        }
    }

    fn hash_name_into(&self, name: u32, hasher: &mut blake3::Hasher) {
        match *self {
            Self::FullDag(dag) => dag.names().hash_into(name, hasher),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if (name & DELTA_NAME_BIT) == 0 {
                    checkpoint.base_dag.names().hash_into(name, hasher);
                } else {
                    let disp = overlay.display_delta_name(name);
                    if disp.is_empty() {
                        hasher.update(&0u64.to_le_bytes());
                    } else {
                        let segs: Vec<&str> = disp.split('.').collect();
                        hasher.update(&(segs.len() as u64).to_le_bytes());
                        for seg in segs {
                            if let Some(num_str) = seg.strip_prefix('#') {
                                if is_canonical_decimal_nat(num_str) {
                                    if let Ok(val) = num_str.parse::<u64>() {
                                        hasher.update(&[2u8]);
                                        hasher.update(&val.to_le_bytes());
                                        continue;
                                    }
                                }
                            }
                            hasher.update(&[1u8]);
                            hasher.update(&(seg.len() as u64).to_le_bytes());
                            hasher.update(seg.as_bytes());
                        }
                    }
                }
            }
        }
    }

    fn cmp_names(&self, a: u32, b: u32) -> core::cmp::Ordering {
        if a == b {
            return core::cmp::Ordering::Equal;
        }
        match *self {
            Self::FullDag(dag) => dag.names().cmp_names(a, b),
            Self::DeltaOverlay {
                checkpoint,
                overlay: _,
            } => {
                if (a & DELTA_NAME_BIT) == 0 && (b & DELTA_NAME_BIT) == 0 {
                    return checkpoint.base_dag.names().cmp_names(a, b);
                }
                let da = self.names().display(a);
                let db = self.names().display(b);
                fn parse_segs(s: &str) -> Vec<(u8, &str, u64)> {
                    if s.is_empty() {
                        return Vec::new();
                    }
                    s.split('.')
                        .map(|seg| {
                            if let Some(num_str) = seg.strip_prefix('#') {
                                if is_canonical_decimal_nat(num_str) {
                                    if let Ok(v) = num_str.parse::<u64>() {
                                        return (2u8, "", v);
                                    }
                                }
                            }
                            (1u8, seg, 0u64)
                        })
                        .collect()
                }
                let sa = parse_segs(&da);
                let sb = parse_segs(&db);
                for (xa, xb) in sa.iter().zip(sb.iter()) {
                    let ord = match (xa.0, xb.0) {
                        (1, 1) => xa.1.cmp(xb.1),
                        (2, 2) => xa.2.cmp(&xb.2),
                        (1, 2) => core::cmp::Ordering::Less,
                        (2, 1) => core::cmp::Ordering::Greater,
                        _ => core::cmp::Ordering::Equal,
                    };
                    if ord != core::cmp::Ordering::Equal {
                        return ord;
                    }
                }
                sa.len().cmp(&sb.len())
            }
        }
    }

    fn compute_level_merkle_digest(
        &self,
        id: u64,
        memo: &mut BTreeMap<u64, [u8; 32]>,
        depth: usize,
    ) -> Result<[u8; 32], NoStdKernelError> {
        if depth > MAX_NOSTD_EXPR_DEPTH {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "universe level depth exceeded while computing Merkle digest",
            ));
        }
        if let Some(&d) = memo.get(&id) {
            return Ok(d);
        }
        let lvl = self.get_level(id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling universe level id 0x{id:x}"),
            )
        })?;
        let mut h = blake3::Hasher::new();
        match lvl {
            ExportLevel::Zero => {
                h.update(b"noble-pcc-optb-level/v1\0zero");
            }
            ExportLevel::Succ(a) => {
                let da = self.compute_level_merkle_digest(a, memo, depth.saturating_add(1))?;
                h.update(b"noble-pcc-optb-level/v1\0succ:");
                h.update(&da);
            }
            ExportLevel::Max(a, b) => {
                let da = self.compute_level_merkle_digest(a, memo, depth.saturating_add(1))?;
                let db = self.compute_level_merkle_digest(b, memo, depth.saturating_add(1))?;
                h.update(b"noble-pcc-optb-level/v1\0max:");
                h.update(&da);
                h.update(&db);
            }
            ExportLevel::IMax(a, b) => {
                let da = self.compute_level_merkle_digest(a, memo, depth.saturating_add(1))?;
                let db = self.compute_level_merkle_digest(b, memo, depth.saturating_add(1))?;
                h.update(b"noble-pcc-optb-level/v1\0imax:");
                h.update(&da);
                h.update(&db);
            }
            ExportLevel::Param(nm) => {
                h.update(b"noble-pcc-optb-level/v1\0param:");
                self.hash_name_into(nm, &mut h);
            }
        }
        let digest = *h.finalize().as_bytes();
        memo.insert(id, digest);
        Ok(digest)
    }

    fn compute_expr_merkle_digest(
        &self,
        id: u64,
        level_memo: &mut BTreeMap<u64, [u8; 32]>,
        expr_memo: &mut BTreeMap<u64, [u8; 32]>,
        depth: usize,
    ) -> Result<[u8; 32], NoStdKernelError> {
        if depth > MAX_NOSTD_EXPR_DEPTH {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "expression depth exceeded while computing Merkle digest",
            ));
        }
        match *self {
            Self::FullDag(dag) => {
                return dag
                    .expr_merkle_digest(id)
                    .map_err(|e| NoStdKernelError::new(e.code, e.message));
            }
            Self::DeltaOverlay {
                checkpoint,
                overlay: _,
            } if (id & DELTA_ID_BIT) == 0 => {
                return checkpoint
                    .base_dag
                    .expr_merkle_digest(id)
                    .map_err(|e| NoStdKernelError::new(e.code, e.message));
            }
            Self::DeltaOverlay {
                checkpoint: _,
                overlay: _,
            } => {}
        }
        if let Some(&d) = expr_memo.get(&id) {
            return Ok(d);
        }
        let expr = self.get_expr(id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling expression id 0x{id:x}"),
            )
        })?;
        let digest = match expr {
            ExportExpr::MData { inner } => {
                self.compute_expr_merkle_digest(*inner, level_memo, expr_memo, depth.saturating_add(1))?
            }
            ExportExpr::BVar(v) => {
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0bvar:");
                h.update(&v.to_le_bytes());
                *h.finalize().as_bytes()
            }
            ExportExpr::Sort(lid) => {
                let lh = self.compute_level_merkle_digest(*lid, level_memo, 0)?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0sort:");
                h.update(&lh);
                *h.finalize().as_bytes()
            }
            ExportExpr::Const { name, us } => {
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0const:");
                self.hash_name_into(*name, &mut h);
                h.update(&(us.len() as u64).to_le_bytes());
                for &u in us {
                    let ld = self.compute_level_merkle_digest(u, level_memo, 0)?;
                    h.update(&ld);
                }
                *h.finalize().as_bytes()
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                let fh = self.compute_expr_merkle_digest(
                    *fn_expr,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let ah = self.compute_expr_merkle_digest(
                    *arg_expr,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0app:");
                h.update(&fh);
                h.update(&ah);
                *h.finalize().as_bytes()
            }
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                let th = self.compute_expr_merkle_digest(
                    *ty,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let bh = self.compute_expr_merkle_digest(
                    *body,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0lam:");
                h.update(&th);
                h.update(&bh);
                *h.finalize().as_bytes()
            }
            ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                let th = self.compute_expr_merkle_digest(
                    *ty,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let bh = self.compute_expr_merkle_digest(
                    *body,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0forall:");
                h.update(&th);
                h.update(&bh);
                *h.finalize().as_bytes()
            }
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                let th = self.compute_expr_merkle_digest(
                    *ty,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let vh = self.compute_expr_merkle_digest(
                    *val,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let bh = self.compute_expr_merkle_digest(
                    *body,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0let:");
                h.update(&th);
                h.update(&vh);
                h.update(&bh);
                *h.finalize().as_bytes()
            }
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let sh = self.compute_expr_merkle_digest(
                    *struct_expr,
                    level_memo,
                    expr_memo,
                    depth.saturating_add(1),
                )?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0proj:");
                self.hash_name_into(*type_name, &mut h);
                h.update(&idx.to_le_bytes());
                h.update(&sh);
                *h.finalize().as_bytes()
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) => {
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0nat:");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
                *h.finalize().as_bytes()
            }
            ExportExpr::Lit(ExportLit::StrVal(s)) => {
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0str:");
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
                *h.finalize().as_bytes()
            }
        };
        expr_memo.insert(id, digest);
        Ok(digest)
    }

    fn collect_expr_const_deps(
        &self,
        root_id: u64,
        deps: &mut BTreeSet<u32>,
    ) -> Result<(), NoStdKernelError> {
        let mut stack: Vec<u64> = vec![root_id];
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        while let Some(mut id) = stack.pop() {
            for _ in 0..64 {
                if let Some(ExportExpr::MData { inner }) = self.get_expr(id) {
                    id = *inner;
                } else {
                    break;
                }
            }
            if !visited.insert(id) {
                continue;
            }
            let expr = self.get_expr(id).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("dangling expression reference id 0x{id:x}"),
                )
            })?;
            match expr {
                ExportExpr::Const { name, us: _ } => {
                    deps.insert(*name);
                }
                ExportExpr::App { fn_expr, arg_expr } => {
                    stack.push(*fn_expr);
                    stack.push(*arg_expr);
                }
                ExportExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                }
                | ExportExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    stack.push(*ty);
                    stack.push(*body);
                }
                ExportExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                } => {
                    stack.push(*ty);
                    stack.push(*val);
                    stack.push(*body);
                }
                ExportExpr::Proj {
                    type_name,
                    idx: _,
                    struct_expr,
                } => {
                    deps.insert(*type_name);
                    stack.push(*struct_expr);
                }
                ExportExpr::MData { inner } => {
                    stack.push(*inner);
                }
                ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_) => {}
            }
        }
        Ok(())
    }

    fn compute_transitive_decl_digest_inner(
        &self,
        name: u32,
        visiting: &mut BTreeSet<u32>,
        decl_memo: &mut BTreeMap<u32, [u8; 32]>,
        level_memo: &mut BTreeMap<u64, [u8; 32]>,
        expr_memo: &mut BTreeMap<u64, [u8; 32]>,
        decl_depth: usize,
    ) -> Result<([u8; 32], bool), NoStdKernelError> {
        if decl_depth > MAX_NOSTD_EXPR_DEPTH {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "declaration depth exceeded while computing transitive Merkle digest",
            ));
        }
        if visiting.contains(&name) {
            let mut cyc = blake3::Hasher::new();
            cyc.update(b"noble-pcc-optb-cycle/v1\0");
            self.hash_name_into(name, &mut cyc);
            return Ok((*cyc.finalize().as_bytes(), true));
        }
        if let Some(&cached) = decl_memo.get(&name) {
            return Ok((cached, false));
        }
        let decl = self.get_decl(name).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!(
                    "declaration `{}` absent from kernel environment",
                    self.names().display(name)
                ),
            )
        })?;
        let ExportDecl {
            name: _,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            detail: _,
        } = *decl;

        visiting.insert(name);

        let mut hasher = blake3::Hasher::new();
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_str().as_bytes());
        hasher.update(&[0u8]);
        self.hash_name_into(name, &mut hasher);
        hasher.update(&(level_params.len() as u64).to_le_bytes());
        for &lp in level_params {
            self.hash_name_into(lp, &mut hasher);
        }

        let mut deps = BTreeSet::new();
        let ty_hash = self.compute_expr_merkle_digest(type_expr, level_memo, expr_memo, 0)?;
        hasher.update(&ty_hash);
        self.collect_expr_const_deps(type_expr, &mut deps)?;
        match value_expr {
            Some(v) => {
                hasher.update(&[1u8]);
                hasher.update(&self.compute_expr_merkle_digest(v, level_memo, expr_memo, 0)?);
                self.collect_expr_const_deps(v, &mut deps)?;
            }
            None => {
                hasher.update(&[0u8]);
            }
        }

        if let Some(siblings) = self.inductive_siblings(name) {
            for &sib in siblings {
                if sib == name {
                    continue;
                }
                if let Some(sdecl) = self.get_decl(sib) {
                    let ExportDecl {
                        name: _,
                        kind: skind,
                        level_params: ref slps,
                        type_expr: s_ty,
                        value_expr: _,
                        detail: _,
                    } = *sdecl;
                    hasher.update(b"ind-sib:");
                    hasher.update(skind.as_str().as_bytes());
                    hasher.update(&[0u8]);
                    self.hash_name_into(sib, &mut hasher);
                    hasher.update(&(slps.len() as u64).to_le_bytes());
                    for &lp in slps {
                        self.hash_name_into(lp, &mut hasher);
                    }
                    hasher.update(&self.compute_expr_merkle_digest(
                        s_ty, level_memo, expr_memo, 0,
                    )?);
                    self.collect_expr_const_deps(s_ty, &mut deps)?;
                }
            }
            for &sib in siblings {
                deps.remove(&sib);
            }
        }

        let mut ordered_deps: Vec<u32> = deps.into_iter().collect();
        ordered_deps.sort_by(|&a, &b| self.cmp_names(a, b));
        let mut hit_cycle = false;
        hasher.update(&(ordered_deps.len() as u64).to_le_bytes());
        for dep in ordered_deps {
            if self.get_decl(dep).is_some() {
                let (dep_digest, dep_cyc) = self.compute_transitive_decl_digest_inner(
                    dep,
                    visiting,
                    decl_memo,
                    level_memo,
                    expr_memo,
                    decl_depth.saturating_add(1),
                )?;
                hit_cycle |= dep_cyc;
                hasher.update(b"dep:");
                self.hash_name_into(dep, &mut hasher);
                hasher.update(&dep_digest);
            } else {
                hasher.update(b"ext:");
                self.hash_name_into(dep, &mut hasher);
            }
        }

        visiting.remove(&name);
        let digest = *hasher.finalize().as_bytes();
        if !hit_cycle {
            decl_memo.insert(name, digest);
        }
        Ok((digest, hit_cycle))
    }

    /// Compute the bit-exact `OPTB_BASE_DECL_DIGEST_DOMAIN` transitive Merkle digest for `decl_id`
    /// across BOTH `FullDag` and layered `DeltaOverlay` environments.
    fn compute_transitive_decl_digest_by_id(
        &self,
        decl_id: u32,
    ) -> Result<[u8; 32], NoStdKernelError> {
        match *self {
            Self::FullDag(dag) => dag
                .compute_transitive_decl_digest(&dag.names().display(decl_id))
                .map_err(|e| NoStdKernelError::new(e.code, e.message)),
            Self::DeltaOverlay {
                checkpoint,
                overlay,
            } => {
                if !overlay.decls.contains_key(&decl_id)
                    && checkpoint.verified_base_decl_ids.contains(&decl_id)
                {
                    return checkpoint
                        .base_dag
                        .compute_transitive_decl_digest(
                            &checkpoint.base_dag.names().display(decl_id),
                        )
                        .map_err(|e| NoStdKernelError::new(e.code, e.message));
                }
                let mut visiting = BTreeSet::new();
                let mut decl_memo = BTreeMap::new();
                let mut level_memo = BTreeMap::new();
                let mut expr_memo = BTreeMap::new();
                let (digest, _) = self.compute_transitive_decl_digest_inner(
                    decl_id,
                    &mut visiting,
                    &mut decl_memo,
                    &mut level_memo,
                    &mut expr_memo,
                    0,
                )?;
                Ok(digest)
            }
        }
    }

    fn compute_transitive_decl_digest(&self, decl_name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let Some(id) = self.names().lookup_dotted(decl_name) else {
            return Err(OptionBNoStdError::new(
                crate::option_b_dag::E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("declaration `{decl_name}` absent from kernel environment"),
            ));
        };
        self.compute_transitive_decl_digest_by_id(id)
            .map_err(|e| OptionBNoStdError::new(e.code, e.message))
    }
}

/// Decoded delta overlay layered on top of an immutable [`BaseEnvCheckpoint`] during replay.
struct DeltaEnvOverlay {
    delta_names: Vec<String>,
    delta_name_by_display: BTreeMap<String, u32>,
    levels: Vec<ExportLevel>,
    exprs: Vec<ExportExpr>,
    decls: BTreeMap<u32, ExportDecl>,
    decl_order: Vec<u32>,
    inductive_siblings: BTreeMap<u32, Vec<u32>>,
}

impl DeltaEnvOverlay {
    fn display_delta_name(&self, id: u32) -> String {
        let local = (id & !DELTA_NAME_BIT) as usize;
        self.delta_names
            .get(local)
            .cloned()
            .unwrap_or_else(String::new)
    }

    fn matches_delta_name(&self, id: u32, expected: &str) -> bool {
        let local = (id & !DELTA_NAME_BIT) as usize;
        self.delta_names
            .get(local)
            .is_some_and(|s| s.as_str() == expected)
    }
}

// ============================================================================
// 3. Embedded CIC Typechecker Engine
// ============================================================================

struct KernelChecker<'a> {
    dag: KernelEnvSource<'a>,
    limits: KernelCheckLimits,
    steps: u64,
    levels: KLevelArena<'a>,
    exprs: KExprArena<'a>,
    base_export_level_map: Option<&'a BTreeMap<u64, KLevelId>>,
    base_export_expr_map: Option<&'a BTreeMap<u64, KExprId>>,
    export_level_map: BTreeMap<u64, KLevelId>,
    export_expr_map: BTreeMap<u64, KExprId>,
    lctx: Vec<LocalDecl>,
    next_fvar: u32,
    base_checked_type_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    base_inferred_type_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    base_closed_whnf_cache: Option<&'a BTreeMap<KExprId, KExprId>>,
    checked_type_cache: BTreeMap<KExprId, KExprId>,
    inferred_type_cache: BTreeMap<KExprId, KExprId>,
    closed_whnf_cache: BTreeMap<KExprId, KExprId>,
    // Cached prelude name IDs (if present in DAG)
    nm_nat: Option<u32>,
    nm_nat_zero: Option<u32>,
    nm_nat_succ: Option<u32>,
    nm_string: Option<u32>,
    nm_bool_true: Option<u32>,
    nm_bool_false: Option<u32>,
    // Lazy cryptographic pin verification cache for Lean 4.35 Init.Nat.* and Init.Prelude.String
    nat_pin_ok: Option<bool>,
    string_pin_ok: Option<bool>,
    nat_op_pin_ok: [Option<bool>; 8],
}

impl<'a> KernelChecker<'a> {
    fn new(dag: &'a ExportDag, limits: KernelCheckLimits) -> Self {
        let env = KernelEnvSource::FullDag(dag);
        let names = env.names();
        Self {
            dag: env,
            limits,
            steps: 0,
            levels: KLevelArena::new(limits.max_expr_nodes),
            exprs: KExprArena::new(limits.max_expr_nodes),
            base_export_level_map: None,
            base_export_expr_map: None,
            export_level_map: BTreeMap::new(),
            export_expr_map: BTreeMap::new(),
            lctx: Vec::with_capacity(64),
            next_fvar: 1,
            base_checked_type_cache: None,
            base_inferred_type_cache: None,
            base_closed_whnf_cache: None,
            checked_type_cache: BTreeMap::new(),
            inferred_type_cache: BTreeMap::new(),
            closed_whnf_cache: BTreeMap::new(),
            nm_nat: names.lookup_dotted("Nat"),
            nm_nat_zero: names.lookup_dotted("Nat.zero"),
            nm_nat_succ: names.lookup_dotted("Nat.succ"),
            nm_string: names.lookup_dotted("String"),
            nm_bool_true: names.lookup_dotted("Bool.true"),
            nm_bool_false: names.lookup_dotted("Bool.false"),
            nat_pin_ok: None,
            string_pin_ok: None,
            nat_op_pin_ok: [None; 8],
        }
    }

    fn new_with_delta(
        checkpoint: &'a BaseEnvCheckpoint,
        overlay: &'a DeltaEnvOverlay,
        limits: KernelCheckLimits,
    ) -> Self {
        let env = KernelEnvSource::DeltaOverlay {
            checkpoint,
            overlay,
        };
        let names = env.names();
        let mut nat_op_pin_ok = [None; 8];
        for (slot, &val) in checkpoint.nat_op_pin_ok.iter().enumerate() {
            if val {
                nat_op_pin_ok[slot] = Some(true);
            }
        }
        Self {
            dag: env,
            limits,
            steps: 0,
            levels: KLevelArena::with_base(&checkpoint.levels, limits.max_expr_nodes),
            exprs: KExprArena::with_base(&checkpoint.exprs, limits.max_expr_nodes),
            base_export_level_map: Some(&checkpoint.export_level_map),
            base_export_expr_map: Some(&checkpoint.export_expr_map),
            export_level_map: BTreeMap::new(),
            export_expr_map: BTreeMap::new(),
            lctx: Vec::with_capacity(64),
            next_fvar: 1,
            base_checked_type_cache: Some(&checkpoint.checked_type_cache),
            base_inferred_type_cache: Some(&checkpoint.inferred_type_cache),
            base_closed_whnf_cache: Some(&checkpoint.closed_whnf_cache),
            checked_type_cache: BTreeMap::new(),
            inferred_type_cache: BTreeMap::new(),
            closed_whnf_cache: BTreeMap::new(),
            nm_nat: names.lookup_dotted("Nat"),
            nm_nat_zero: names.lookup_dotted("Nat.zero"),
            nm_nat_succ: names.lookup_dotted("Nat.succ"),
            nm_string: names.lookup_dotted("String"),
            nm_bool_true: names.lookup_dotted("Bool.true"),
            nm_bool_false: names.lookup_dotted("Bool.false"),
            // Reuse pre-verified O(1) pin when present in base; otherwise lazily verify against
            // pinned Lean 4.35 Merkle digest so forged delta `Nat`/`String` always fails closed!
            nat_pin_ok: if checkpoint.nat_pin_ok {
                Some(true)
            } else {
                None
            },
            string_pin_ok: if checkpoint.string_pin_ok {
                Some(true)
            } else {
                None
            },
            nat_op_pin_ok,
        }
    }

    fn axiom_denial_code(&self) -> &'static str {
        match self.dag {
            KernelEnvSource::FullDag(_) => E_KERNEL_FORBIDDEN_AXIOM,
            KernelEnvSource::DeltaOverlay {
                checkpoint: _,
                overlay: _,
            } => E_DELTA_FORBIDDEN_AXIOM,
        }
    }

    fn is_pinned_lean435_nat(&mut self) -> bool {
        if let Some(cached) = self.nat_pin_ok {
            return cached;
        }
        let structural_ok = self.nm_nat.is_some_and(|nat_nm| {
            self.dag.get_decl(nat_nm).is_some_and(|decl| {
                decl.level_params.is_empty()
                    && matches!(
                        &decl.detail,
                        ExportDeclDetail::Ind {
                            num_params: 0,
                            num_indices: 0,
                            all: _,
                            ctors,
                            is_rec: true,
                            is_reflexive: false,
                            num_nested: 0,
                        } if ctors.len() == 2
                    )
            })
        });
        let verified = structural_ok
            && self
                .dag
                .compute_transitive_decl_digest("Nat")
                .is_ok_and(|d| d == PINNED_LEAN435_NAT_DIGEST);
        self.nat_pin_ok = Some(verified);
        verified
    }

    fn is_pinned_lean435_string(&mut self) -> bool {
        if let Some(cached) = self.string_pin_ok {
            return cached;
        }
        let structural_ok = self.nm_string.is_some_and(|str_nm| {
            self.dag.get_decl(str_nm).is_some_and(|decl| {
                decl.level_params.is_empty()
                    && matches!(
                        &decl.detail,
                        ExportDeclDetail::Ind {
                            num_params: 0,
                            num_indices: 0,
                            all: _,
                            ctors,
                            is_rec: false,
                            is_reflexive: false,
                            num_nested: 0,
                        } if ctors.len() == 1
                    )
            })
        });
        let verified = structural_ok
            && self
                .dag
                .compute_transitive_decl_digest("String")
                .is_ok_and(|d| d == PINNED_LEAN435_STRING_DIGEST);
        self.string_pin_ok = Some(verified);
        verified
    }

    fn is_pinned_lean435_nat_op(&mut self, op: NatBuiltinOp) -> bool {
        if !self.is_pinned_lean435_nat() {
            return false;
        }
        let slot = op as usize;
        if let Some(cached) = self.nat_op_pin_ok[slot] {
            return cached;
        }
        let verified = self
            .dag
            .compute_transitive_decl_digest(op.decl_name())
            .is_ok_and(|d| d == op.pinned_digest());
        self.nat_op_pin_ok[slot] = Some(verified);
        verified
    }

    #[inline]
    fn consume_step(&mut self) -> Result<(), NoStdKernelError> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.limits.max_steps {
            return Err(NoStdKernelError::new(
                E_KERNEL_FUEL_EXHAUSTED,
                format!("kernel step fuel exhausted ({})", self.limits.max_steps),
            ));
        }
        Ok(())
    }

    #[inline]
    fn check_depth(&self, depth: usize) -> Result<(), NoStdKernelError> {
        if depth > self.limits.max_depth {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                format!("kernel logical depth exceeded ({})", self.limits.max_depth),
            ));
        }
        Ok(())
    }

    fn import_level(
        &mut self,
        export_id: u64,
        allowed_params: Option<&BTreeSet<u32>>,
        depth: usize,
    ) -> Result<KLevelId, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if allowed_params.is_none() {
            if (export_id & DELTA_ID_BIT) == 0 {
                if let Some(&kid) = self
                    .base_export_level_map
                    .and_then(|m| m.get(&export_id))
                {
                    return Ok(kid);
                }
            }
            if let Some(&kid) = self.export_level_map.get(&export_id) {
                return Ok(kid);
            }
        }
        let raw = self.dag.get_level(export_id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling universe level export id {export_id}"),
            )
        })?;
        let kid = match raw {
            ExportLevel::Zero => self.levels.zero(),
            ExportLevel::Succ(a) => {
                let ka = self.import_level(a, allowed_params, depth.saturating_add(1))?;
                self.levels.succ(ka)?
            }
            ExportLevel::Max(a, b) => {
                let ka = self.import_level(a, allowed_params, depth.saturating_add(1))?;
                let kb = self.import_level(b, allowed_params, depth.saturating_add(1))?;
                self.levels.mk_max(ka, kb)?
            }
            ExportLevel::IMax(a, b) => {
                let ka = self.import_level(a, allowed_params, depth.saturating_add(1))?;
                let kb = self.import_level(b, allowed_params, depth.saturating_add(1))?;
                self.levels.mk_imax(ka, kb)?
            }
            ExportLevel::Param(nm) => {
                if let Some(allowed) = allowed_params {
                    if !allowed.contains(&nm) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_UNBOUND_LEVEL_PARAM,
                            format!(
                                "unbound universe level parameter `{}`",
                                self.dag.names().display(nm)
                            ),
                        ));
                    }
                }
                self.levels.alloc(KLevel::Param(nm))?
            }
        };
        if allowed_params.is_none() {
            self.export_level_map.insert(export_id, kid);
        }
        Ok(kid)
    }

    fn validate_expr_level_params(
        &mut self,
        root_id: u64,
        allowed: &BTreeSet<u32>,
    ) -> Result<(), NoStdKernelError> {
        let mut stack: Vec<u64> = vec![root_id];
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            self.consume_step()?;
            let expr = self.dag.get_expr(id).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("dangling expression export id {id}"),
                )
            })?;
            match expr {
                ExportExpr::Sort(lid) => {
                    let _ = self.import_level(*lid, Some(allowed), 0)?;
                }
                ExportExpr::Const { name: _, us } => {
                    for &u in us {
                        let _ = self.import_level(u, Some(allowed), 0)?;
                    }
                }
                ExportExpr::App { fn_expr, arg_expr } => {
                    stack.push(*fn_expr);
                    stack.push(*arg_expr);
                }
                ExportExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                }
                | ExportExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    stack.push(*ty);
                    stack.push(*body);
                }
                ExportExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                } => {
                    stack.push(*ty);
                    stack.push(*val);
                    stack.push(*body);
                }
                ExportExpr::Proj {
                    type_name: _,
                    idx: _,
                    struct_expr,
                } => {
                    stack.push(*struct_expr);
                }
                ExportExpr::MData { inner } => {
                    stack.push(*inner);
                }
                ExportExpr::Lit(ExportLit::NatVal(s)) => {
                    if !is_canonical_decimal_nat(s) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_NAT_LIT,
                            format!("non-canonical or invalid natVal literal `{s}`"),
                        ));
                    }
                }
                ExportExpr::BVar(_) | ExportExpr::Lit(ExportLit::StrVal(_)) => {}
            }
        }
        Ok(())
    }

    fn import_expr(&mut self, export_id: u64, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if (export_id & DELTA_ID_BIT) == 0 {
            if let Some(&kid) = self
                .base_export_expr_map
                .and_then(|m| m.get(&export_id))
            {
                return Ok(kid);
            }
        }
        if let Some(&kid) = self.export_expr_map.get(&export_id) {
            return Ok(kid);
        }
        let expr = self.dag.get_expr(export_id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling expression export id {export_id}"),
            )
        })?;
        let kid = match expr {
            ExportExpr::MData { inner } => self.import_expr(*inner, depth.saturating_add(1))?,
            ExportExpr::BVar(idx) => {
                let idx32 = u32::try_from(*idx).map_err(|_| {
                    NoStdKernelError::new(E_KERNEL_UNBOUND_BVAR, "BVar index exceeds u32")
                })?;
                self.exprs.alloc(KExpr::BVar(idx32))?
            }
            ExportExpr::Sort(lid) => {
                let kl = self.import_level(*lid, None, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::Sort(kl))?
            }
            ExportExpr::Const { name, us } => {
                let mut kus = Vec::with_capacity(us.len());
                for &u in us {
                    kus.push(self.import_level(u, None, depth.saturating_add(1))?);
                }
                self.exprs.alloc(KExpr::Const {
                    name: *name,
                    us: kus,
                })?
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                let kf = self.import_expr(*fn_expr, depth.saturating_add(1))?;
                let ka = self.import_expr(*arg_expr, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::App(kf, ka))?
            }
            ExportExpr::Lam {
                binder_name,
                binder_info: _,
                ty,
                body,
            } => {
                let kt = self.import_expr(*ty, depth.saturating_add(1))?;
                let kb = self.import_expr(*body, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::Lam {
                    name: *binder_name,
                    ty: kt,
                    body: kb,
                })?
            }
            ExportExpr::ForallE {
                binder_name,
                binder_info: _,
                ty,
                body,
            } => {
                let kt = self.import_expr(*ty, depth.saturating_add(1))?;
                let kb = self.import_expr(*body, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::ForallE {
                    name: *binder_name,
                    ty: kt,
                    body: kb,
                })?
            }
            ExportExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep: _,
            } => {
                let kt = self.import_expr(*ty, depth.saturating_add(1))?;
                let kv = self.import_expr(*val, depth.saturating_add(1))?;
                let kb = self.import_expr(*body, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::LetE {
                    name: *decl_name,
                    ty: kt,
                    val: kv,
                    body: kb,
                })?
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) => {
                if !is_canonical_decimal_nat(s) {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_NAT_LIT,
                        format!("non-canonical or invalid natVal literal `{s}`"),
                    ));
                }
                self.exprs.alloc(KExpr::Lit(KLiteral::Nat(s.clone())))?
            }
            ExportExpr::Lit(ExportLit::StrVal(s)) => {
                self.exprs.alloc(KExpr::Lit(KLiteral::Str(s.clone())))?
            }
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let ks = self.import_expr(*struct_expr, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::Proj {
                    type_name: *type_name,
                    idx: *idx,
                    struct_expr: ks,
                })?
            }
        };
        self.export_expr_map.insert(export_id, kid);
        Ok(kid)
    }

    // ========================================================================
    // Substitution, Abstraction & Universe Instantiation
    // ========================================================================

    /// Instantiate `BVar(offset + i)` with `subst[i]` (where `subst` are closed w.r.t. bvars).
    fn instantiate_rev(
        &mut self,
        e: KExprId,
        subst: &[KExprId],
        offset: u32,
        depth: usize,
    ) -> Result<KExprId, NoStdKernelError> {
        if subst.is_empty() || self.exprs.loose_bvar_range(e) <= offset {
            return Ok(e);
        }
        self.check_depth(depth)?;
        self.consume_step()?;
        let n = subst.len() as u32;
        match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => {
                if idx >= offset && idx < offset.saturating_add(n) {
                    let sub_idx = (idx.saturating_sub(offset)) as usize;
                    // subst[0] corresponds to the outermost binder in a reverse-ordered slice,
                    // OR we pass subst where subst[len - 1] is BVar(0):
                    Ok(subst[subst.len().saturating_sub(1).saturating_sub(sub_idx)])
                } else if idx >= offset.saturating_add(n) {
                    self.exprs.alloc(KExpr::BVar(idx.saturating_sub(n)))
                } else {
                    Ok(e)
                }
            }
            KExpr::App(f, a) => {
                let nf = self.instantiate_rev(f, subst, offset, depth.saturating_add(1))?;
                let na = self.instantiate_rev(a, subst, offset, depth.saturating_add(1))?;
                if nf == f && na == a {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::App(nf, na))
                }
            }
            KExpr::Lam { name, ty, body } => {
                let nt = self.instantiate_rev(ty, subst, offset, depth.saturating_add(1))?;
                let nb = self.instantiate_rev(
                    body,
                    subst,
                    offset.saturating_add(1),
                    depth.saturating_add(1),
                )?;
                if nt == ty && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Lam {
                        name,
                        ty: nt,
                        body: nb,
                    })
                }
            }
            KExpr::ForallE { name, ty, body } => {
                let nt = self.instantiate_rev(ty, subst, offset, depth.saturating_add(1))?;
                let nb = self.instantiate_rev(
                    body,
                    subst,
                    offset.saturating_add(1),
                    depth.saturating_add(1),
                )?;
                if nt == ty && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::ForallE {
                        name,
                        ty: nt,
                        body: nb,
                    })
                }
            }
            KExpr::LetE {
                name,
                ty,
                val,
                body,
            } => {
                let nt = self.instantiate_rev(ty, subst, offset, depth.saturating_add(1))?;
                let nv = self.instantiate_rev(val, subst, offset, depth.saturating_add(1))?;
                let nb = self.instantiate_rev(
                    body,
                    subst,
                    offset.saturating_add(1),
                    depth.saturating_add(1),
                )?;
                if nt == ty && nv == val && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::LetE {
                        name,
                        ty: nt,
                        val: nv,
                        body: nb,
                    })
                }
            }
            KExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let ns = self.instantiate_rev(struct_expr, subst, offset, depth.saturating_add(1))?;
                if ns == struct_expr {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Proj {
                        type_name,
                        idx,
                        struct_expr: ns,
                    })
                }
            }
            KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => {
                Ok(e)
            }
        }
    }

    fn instantiate1(&mut self, e: KExprId, val: KExprId) -> Result<KExprId, NoStdKernelError> {
        self.instantiate_rev(e, &[val], 0, 0)
    }

    /// Replace `FVar(fvar_id)` with `BVar(offset)` (and shift loose `BVar(i >= offset)` up by 1).
    fn abstract_fvar(
        &mut self,
        e: KExprId,
        fvar_id: u32,
        offset: u32,
        depth: usize,
    ) -> Result<KExprId, NoStdKernelError> {
        if !self.exprs.has_fvar(e) && self.exprs.loose_bvar_range(e) <= offset {
            return Ok(e);
        }
        self.check_depth(depth)?;
        self.consume_step()?;
        match self.exprs.get(e).clone() {
            KExpr::FVar(id) => {
                if id == fvar_id {
                    self.exprs.alloc(KExpr::BVar(offset))
                } else {
                    Ok(e)
                }
            }
            KExpr::BVar(idx) => {
                if idx >= offset {
                    self.exprs.alloc(KExpr::BVar(idx.saturating_add(1)))
                } else {
                    Ok(e)
                }
            }
            KExpr::App(f, a) => {
                let nf = self.abstract_fvar(f, fvar_id, offset, depth.saturating_add(1))?;
                let na = self.abstract_fvar(a, fvar_id, offset, depth.saturating_add(1))?;
                if nf == f && na == a {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::App(nf, na))
                }
            }
            KExpr::Lam { name, ty, body } => {
                let nt = self.abstract_fvar(ty, fvar_id, offset, depth.saturating_add(1))?;
                let nb = self.abstract_fvar(
                    body,
                    fvar_id,
                    offset.saturating_add(1),
                    depth.saturating_add(1),
                )?;
                if nt == ty && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Lam {
                        name,
                        ty: nt,
                        body: nb,
                    })
                }
            }
            KExpr::ForallE { name, ty, body } => {
                let nt = self.abstract_fvar(ty, fvar_id, offset, depth.saturating_add(1))?;
                let nb = self.abstract_fvar(
                    body,
                    fvar_id,
                    offset.saturating_add(1),
                    depth.saturating_add(1),
                )?;
                if nt == ty && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::ForallE {
                        name,
                        ty: nt,
                        body: nb,
                    })
                }
            }
            KExpr::LetE {
                name,
                ty,
                val,
                body,
            } => {
                let nt = self.abstract_fvar(ty, fvar_id, offset, depth.saturating_add(1))?;
                let nv = self.abstract_fvar(val, fvar_id, offset, depth.saturating_add(1))?;
                let nb = self.abstract_fvar(
                    body,
                    fvar_id,
                    offset.saturating_add(1),
                    depth.saturating_add(1),
                )?;
                if nt == ty && nv == val && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::LetE {
                        name,
                        ty: nt,
                        val: nv,
                        body: nb,
                    })
                }
            }
            KExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let ns =
                    self.abstract_fvar(struct_expr, fvar_id, offset, depth.saturating_add(1))?;
                if ns == struct_expr {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Proj {
                        type_name,
                        idx,
                        struct_expr: ns,
                    })
                }
            }
            KExpr::Sort(_) | KExpr::Const { name: _, us: _ } | KExpr::Lit(_) => Ok(e),
        }
    }

    fn inst_expr_levels(
        &mut self,
        e: KExprId,
        params: &[u32],
        args: &[KLevelId],
        depth: usize,
    ) -> Result<KExprId, NoStdKernelError> {
        if params.len() != args.len() {
            return Err(NoStdKernelError::new(
                E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                format!(
                    "universe expression instantiation arity mismatch: expected {} args, got {}",
                    params.len(),
                    args.len()
                ),
            ));
        }
        if params.is_empty() {
            return Ok(e);
        }
        self.check_depth(depth)?;
        self.consume_step()?;
        match self.exprs.get(e).clone() {
            KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Lit(_) => Ok(e),
            KExpr::Sort(l) => {
                let nl = self.levels.inst_levels(l, params, args, 0)?;
                if nl == l {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Sort(nl))
                }
            }
            KExpr::Const { name, us } => {
                let mut changed = false;
                let mut nus = Vec::with_capacity(us.len());
                for u in us {
                    let nu = self.levels.inst_levels(u, params, args, 0)?;
                    if nu != u {
                        changed = true;
                    }
                    nus.push(nu);
                }
                if !changed {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Const { name, us: nus })
                }
            }
            KExpr::App(f, a) => {
                let nf = self.inst_expr_levels(f, params, args, depth.saturating_add(1))?;
                let na = self.inst_expr_levels(a, params, args, depth.saturating_add(1))?;
                if nf == f && na == a {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::App(nf, na))
                }
            }
            KExpr::Lam { name, ty, body } => {
                let nt = self.inst_expr_levels(ty, params, args, depth.saturating_add(1))?;
                let nb = self.inst_expr_levels(body, params, args, depth.saturating_add(1))?;
                if nt == ty && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Lam {
                        name,
                        ty: nt,
                        body: nb,
                    })
                }
            }
            KExpr::ForallE { name, ty, body } => {
                let nt = self.inst_expr_levels(ty, params, args, depth.saturating_add(1))?;
                let nb = self.inst_expr_levels(body, params, args, depth.saturating_add(1))?;
                if nt == ty && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::ForallE {
                        name,
                        ty: nt,
                        body: nb,
                    })
                }
            }
            KExpr::LetE {
                name,
                ty,
                val,
                body,
            } => {
                let nt = self.inst_expr_levels(ty, params, args, depth.saturating_add(1))?;
                let nv = self.inst_expr_levels(val, params, args, depth.saturating_add(1))?;
                let nb = self.inst_expr_levels(body, params, args, depth.saturating_add(1))?;
                if nt == ty && nv == val && nb == body {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::LetE {
                        name,
                        ty: nt,
                        val: nv,
                        body: nb,
                    })
                }
            }
            KExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let ns =
                    self.inst_expr_levels(struct_expr, params, args, depth.saturating_add(1))?;
                if ns == struct_expr {
                    Ok(e)
                } else {
                    self.exprs.alloc(KExpr::Proj {
                        type_name,
                        idx,
                        struct_expr: ns,
                    })
                }
            }
        }
    }

    fn push_local(&mut self, ty: KExprId, val: Option<KExprId>) -> Result<(u32, KExprId), NoStdKernelError> {
        let id = self.next_fvar;
        self.next_fvar = self.next_fvar.checked_add(1).ok_or_else(|| {
            NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "local FVar counter overflow")
        })?;
        self.lctx.push(LocalDecl { id, ty, val });
        let fvar_expr = self.exprs.alloc(KExpr::FVar(id))?;
        Ok((id, fvar_expr))
    }

    fn lookup_local(&self, id: u32) -> Option<LocalDecl> {
        self.lctx.iter().rev().find(|d| d.id == id).copied()
    }

    // ========================================================================
    // Weak Head Normal Form (`whnf_core` & full `whnf`)
    // ========================================================================

    fn eval_nat_u128(&mut self, e: KExprId, depth: usize) -> Result<Option<u128>, NoStdKernelError> {
        let w = self.whnf(e, depth.saturating_add(1))?;
        match self.exprs.get(w).clone() {
            KExpr::Lit(KLiteral::Nat(s)) => Ok(parse_nat_u128(&s)),
            KExpr::Const { name, us } if us.is_empty() && Some(name) == self.nm_nat_zero => {
                Ok(Some(0))
            }
            KExpr::App(f, a) => {
                if let KExpr::Const { name, us } = self.exprs.get(f) {
                    if us.is_empty() && Some(*name) == self.nm_nat_succ {
                        if let Some(n) = self.eval_nat_u128(a, depth.saturating_add(1))? {
                            return Ok(n.checked_add(1));
                        }
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn try_reduce_nat_builtin(
        &mut self,
        name: u32,
        args: &[KExprId],
        depth: usize,
    ) -> Result<Option<KExprId>, NoStdKernelError> {
        if args.len() != 2 {
            return Ok(None);
        }
        let op = {
            let names = self.dag.names();
            if names.matches_dotted_str(name, "Nat.add") {
                NatBuiltinOp::Add
            } else if names.matches_dotted_str(name, "Nat.sub") {
                NatBuiltinOp::Sub
            } else if names.matches_dotted_str(name, "Nat.mul") {
                NatBuiltinOp::Mul
            } else if names.matches_dotted_str(name, "Nat.div") {
                NatBuiltinOp::Div
            } else if names.matches_dotted_str(name, "Nat.mod") {
                NatBuiltinOp::Mod
            } else if names.matches_dotted_str(name, "Nat.pow") {
                NatBuiltinOp::Pow
            } else if names.matches_dotted_str(name, "Nat.beq") {
                NatBuiltinOp::Beq
            } else if names.matches_dotted_str(name, "Nat.ble") {
                NatBuiltinOp::Ble
            } else {
                return Ok(None);
            }
        };
        // Cryptographically gate fast-path Nat.* reduction on BOTH `Nat` AND `Nat.<op>`
        // matching the compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digests.
        // Any shadowed or non-standard `Nat.*` falls strictly through to true CIC delta/iota reduction.
        if !self.is_pinned_lean435_nat_op(op) {
            return Ok(None);
        }
        let Some(a) = self.eval_nat_u128(args[0], depth.saturating_add(1))? else {
            return Ok(None);
        };
        let Some(b) = self.eval_nat_u128(args[1], depth.saturating_add(1))? else {
            return Ok(None);
        };
        match op {
            NatBuiltinOp::Beq => {
                let res_nm = if a == b {
                    self.nm_bool_true
                } else {
                    self.nm_bool_false
                };
                if let Some(bn) = res_nm {
                    return Ok(Some(self.exprs.alloc(KExpr::Const {
                        name: bn,
                        us: Vec::new(),
                    })?));
                }
                Ok(None)
            }
            NatBuiltinOp::Ble => {
                let res_nm = if a <= b {
                    self.nm_bool_true
                } else {
                    self.nm_bool_false
                };
                if let Some(bn) = res_nm {
                    return Ok(Some(self.exprs.alloc(KExpr::Const {
                        name: bn,
                        us: Vec::new(),
                    })?));
                }
                Ok(None)
            }
            NatBuiltinOp::Add
            | NatBuiltinOp::Sub
            | NatBuiltinOp::Mul
            | NatBuiltinOp::Div
            | NatBuiltinOp::Mod
            | NatBuiltinOp::Pow => {
                let val_opt = match op {
                    NatBuiltinOp::Add => a.checked_add(b),
                    NatBuiltinOp::Sub => Some(a.saturating_sub(b)),
                    NatBuiltinOp::Mul => a.checked_mul(b),
                    NatBuiltinOp::Div => Some(a.checked_div(b).unwrap_or(0)),
                    NatBuiltinOp::Mod => Some(a.checked_rem(b).unwrap_or(a)),
                    NatBuiltinOp::Pow => u32::try_from(b).ok().and_then(|exp| a.checked_pow(exp)),
                    NatBuiltinOp::Beq | NatBuiltinOp::Ble => None,
                };
                if let Some(v) = val_opt {
                    return Ok(Some(
                        self.exprs.alloc(KExpr::Lit(KLiteral::Nat(v.to_string())))?,
                    ));
                }
                Ok(None)
            }
        }
    }

    fn expand_nat_lit_step(&mut self, e: KExprId) -> Result<Option<KExprId>, NoStdKernelError> {
        let KExpr::Lit(KLiteral::Nat(s)) = self.exprs.get(e).clone() else {
            return Ok(None);
        };
        if !is_canonical_decimal_nat(&s) {
            return Err(NoStdKernelError::new(
                E_KERNEL_INVALID_NAT_LIT,
                format!("non-canonical or invalid natVal literal `{s}`"),
            ));
        }
        if !self.is_pinned_lean435_nat() {
            return Ok(None);
        }
        if s == "0" {
            let Some(z) = self.nm_nat_zero else {
                return Ok(None);
            };
            return Ok(Some(self.exprs.alloc(KExpr::Const {
                name: z,
                us: Vec::new(),
            })?));
        }
        let Some(succ) = self.nm_nat_succ else {
            return Ok(None);
        };
        let Some(prev) = dec_decimal_str(&s) else {
            return Ok(None);
        };
        let succ_c = self.exprs.alloc(KExpr::Const {
            name: succ,
            us: Vec::new(),
        })?;
        let prev_e = self.exprs.alloc(KExpr::Lit(KLiteral::Nat(prev)))?;
        Ok(Some(self.exprs.alloc(KExpr::App(succ_c, prev_e))?))
    }

    fn expand_structure_to_ctor(
        &mut self,
        ind_name: u32,
        major: KExprId,
        depth: usize,
    ) -> Result<Option<KExprId>, NoStdKernelError> {
        let Some(ind_decl) = self.dag.get_decl(ind_name) else {
            return Ok(None);
        };
        let ExportDeclDetail::Ind {
            num_params,
            num_indices,
            ref all,
            ref ctors,
            is_rec,
            is_reflexive: _,
            num_nested,
        } = ind_decl.detail
        else {
            return Ok(None);
        };
        if !is_valid_struct_proj_target(is_rec, num_indices, ctors.len(), all.len(), num_nested) {
            return Ok(None);
        }
        let ctor_name = ctors[0];
        let Some(ctor_decl) = self.dag.get_decl(ctor_name) else {
            return Ok(None);
        };
        let ExportDeclDetail::Ctor {
            induct: _,
            cidx: _,
            num_params: _,
            num_fields,
        } = ctor_decl.detail
        else {
            return Ok(None);
        };
        let major_ty = self.infer_type_core(major, false, depth.saturating_add(1))?;
        let major_ty_whnf = self.whnf(major_ty, depth.saturating_add(1))?;
        // Never project data out of a Prop inductive
        let sort_ty = self.infer_type_core(major_ty_whnf, false, depth.saturating_add(1))?;
        let sort_whnf = self.whnf(sort_ty, depth.saturating_add(1))?;
        if let KExpr::Sort(u) = *self.exprs.get(sort_whnf) {
            if self.levels.is_zero(u)? {
                return Ok(None);
            }
        }
        let (ty_head, ty_args) = self.exprs.decompose_app(major_ty_whnf);
        let KExpr::Const {
            name: ty_ind,
            us: ty_us,
        } = self.exprs.get(ty_head).clone()
        else {
            return Ok(None);
        };
        if ty_ind != ind_name || (ty_args.len() as u64) != num_params {
            return Ok(None);
        }
        let mut res = self.exprs.alloc(KExpr::Const {
            name: ctor_name,
            us: ty_us,
        })?;
        res = self.exprs.mk_apps(res, &ty_args)?;
        for idx in 0..num_fields {
            let proj = self.exprs.alloc(KExpr::Proj {
                type_name: ind_name,
                idx,
                struct_expr: major,
            })?;
            res = self.exprs.alloc(KExpr::App(res, proj))?;
        }
        Ok(Some(res))
    }

    fn try_reduce_rec(
        &mut self,
        rec_decl: &'a ExportDecl,
        rec_us: &[KLevelId],
        args: &[KExprId],
        depth: usize,
    ) -> Result<Option<KExprId>, NoStdKernelError> {
        let ExportDeclDetail::Rec {
            ref all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            ref rules,
            k,
        } = rec_decl.detail
        else {
            return Ok(None);
        };
        if rec_us.len() != rec_decl.level_params.len() {
            return Err(NoStdKernelError::new(
                E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                format!(
                    "recursor `{}` expects {} universe args, got {}",
                    self.dag.names().display(rec_decl.name),
                    rec_decl.level_params.len(),
                    rec_us.len()
                ),
            ));
        }
        let major_idx_u64 = num_params
            .saturating_add(num_motives)
            .saturating_add(num_minors)
            .saturating_add(num_indices);
        let Ok(major_idx) = usize::try_from(major_idx_u64) else {
            return Ok(None);
        };
        if args.len() <= major_idx {
            return Ok(None);
        }
        let pm_end = num_params
            .saturating_add(num_motives)
            .saturating_add(num_minors) as usize;
        let major_raw = args[major_idx];

        // K-like reduction (e.g. Eq.rec) when major is any proof of `I params indices`
        if k && rules.len() == 1 && rules[0].nfields == 0 && all.len() == 1 {
            let major_ty = self.infer_type_core(major_raw, false, depth.saturating_add(1))?;
            let major_ty_whnf = self.whnf(major_ty, depth.saturating_add(1))?;
            let (ty_head, _) = self.exprs.decompose_app(major_ty_whnf);
            if let KExpr::Const {
                name: ind_name,
                us: ind_us,
            } = self.exprs.get(ty_head).clone()
            {
                let ctor_ok = ind_name == all[0]
                    && self
                        .dag
                        .get_decl(rules[0].ctor)
                        .is_some_and(|cd| cd.level_params.len() == ind_us.len());
                if ctor_ok {
                    let ctor_c = self.exprs.alloc(KExpr::Const {
                        name: rules[0].ctor,
                        us: ind_us,
                    })?;
                    let ctor_app = self.exprs.mk_apps(ctor_c, &args[..num_params as usize])?;
                    let ctor_ty =
                        self.infer_type_core(ctor_app, false, depth.saturating_add(1))?;
                    if self.is_def_eq_core(ctor_ty, major_ty_whnf, depth.saturating_add(1))? {
                        let rhs_raw = self.import_expr(rules[0].rhs, depth.saturating_add(1))?;
                        let rhs_inst = self.inst_expr_levels(
                            rhs_raw,
                            &rec_decl.level_params,
                            rec_us,
                            depth.saturating_add(1),
                        )?;
                        let mut out = self.exprs.mk_apps(rhs_inst, &args[..pm_end])?;
                        out = self
                            .exprs
                            .mk_apps(out, &args[major_idx.saturating_add(1)..])?;
                        return Ok(Some(out));
                    }
                }
            }
        }

        let mut major = self.whnf(major_raw, depth.saturating_add(1))?;
        if let Some(expanded) = self.expand_nat_lit_step(major)? {
            major = expanded;
        }
        let (mut m_head, mut m_args) = self.exprs.decompose_app(major);
        let is_ctor = matches!(
            self.exprs.get(m_head),
            KExpr::Const { name, us: _ } if rules.iter().any(|r| r.ctor == *name)
        );
        if !is_ctor && all.len() == 1 {
            if let Some(eta_ctor) =
                self.expand_structure_to_ctor(all[0], major, depth.saturating_add(1))?
            {
                (m_head, m_args) = self.exprs.decompose_app(eta_ctor);
            }
        }

        let KExpr::Const {
            name: ctor_name,
            us: _,
        } = *self.exprs.get(m_head)
        else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| r.ctor == ctor_name) else {
            return Ok(None);
        };
        let expected_m_args = num_params.saturating_add(rule.nfields) as usize;
        if m_args.len() != expected_m_args {
            return Ok(None);
        }
        let rhs_raw = self.import_expr(rule.rhs, depth.saturating_add(1))?;
        let rhs_inst = self.inst_expr_levels(
            rhs_raw,
            &rec_decl.level_params,
            rec_us,
            depth.saturating_add(1),
        )?;
        let mut out = self.exprs.mk_apps(rhs_inst, &args[..pm_end])?;
        out = self
            .exprs
            .mk_apps(out, &m_args[num_params as usize..expected_m_args])?;
        out = self
            .exprs
            .mk_apps(out, &args[major_idx.saturating_add(1)..])?;
        Ok(Some(out))
    }

    fn try_reduce_quot(
        &mut self,
        qkind: QuotKind,
        args: &[KExprId],
        depth: usize,
    ) -> Result<Option<KExprId>, NoStdKernelError> {
        let (f_idx, major_idx) = match qkind {
            QuotKind::Lift => (3usize, 5usize),
            QuotKind::Ind => (3usize, 4usize),
            QuotKind::Type | QuotKind::Ctor => return Ok(None),
        };
        if args.len() <= major_idx {
            return Ok(None);
        }
        let major = self.whnf(args[major_idx], depth.saturating_add(1))?;
        let (m_head, m_args) = self.exprs.decompose_app(major);
        if let KExpr::Const { name, us: _ } = *self.exprs.get(m_head) {
            if let Some(ExportDecl {
                name: _,
                kind: _,
                level_params: _,
                type_expr: _,
                value_expr: _,
                detail:
                    ExportDeclDetail::Quot {
                        quot_kind: QuotKind::Ctor,
                    },
            }) = self.dag.get_decl(name)
            {
                if m_args.len() == 3 {
                    let mut out = self.exprs.alloc(KExpr::App(args[f_idx], m_args[2]))?;
                    out = self
                        .exprs
                        .mk_apps(out, &args[major_idx.saturating_add(1)..])?;
                    return Ok(Some(out));
                }
            }
        }
        Ok(None)
    }

    fn try_reduce_proj(
        &mut self,
        type_name: u32,
        idx: u64,
        struct_expr: KExprId,
        depth: usize,
    ) -> Result<Option<KExprId>, NoStdKernelError> {
        let s = self.whnf(struct_expr, depth.saturating_add(1))?;
        let (head, args) = self.exprs.decompose_app(s);
        let KExpr::Const {
            name: ctor_name,
            us: _,
        } = *self.exprs.get(head)
        else {
            return Ok(None);
        };
        let Some(ctor_decl) = self.dag.get_decl(ctor_name) else {
            return Ok(None);
        };
        let ExportDeclDetail::Ctor {
            induct,
            cidx: _,
            num_params,
            num_fields,
        } = ctor_decl.detail
        else {
            return Ok(None);
        };
        if induct != type_name || idx >= num_fields {
            return Ok(None);
        }
        let field_pos = num_params.saturating_add(idx) as usize;
        if field_pos < args.len() {
            Ok(Some(args[field_pos]))
        } else {
            Ok(None)
        }
    }

    /// Core WHNF reduction (β, ζ, ι, Quot, Proj, Nat builtins) WITHOUT top-level δ-unfolding.
    fn whnf_core(&mut self, mut e: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        loop {
            self.consume_step()?;
            match self.exprs.get(e).clone() {
                KExpr::BVar(_)
                | KExpr::Sort(_)
                | KExpr::Lam {
                    name: _,
                    ty: _,
                    body: _,
                }
                | KExpr::ForallE {
                    name: _,
                    ty: _,
                    body: _,
                }
                | KExpr::Lit(_)
                | KExpr::Const { name: _, us: _ } => return Ok(e),
                KExpr::FVar(id) => {
                    if let Some(LocalDecl {
                        id: _,
                        ty: _,
                        val: Some(v),
                    }) = self.lookup_local(id)
                    {
                        e = v;
                        continue;
                    }
                    return Ok(e);
                }
                KExpr::LetE {
                    name: _,
                    ty: _,
                    val,
                    body,
                } => {
                    e = self.instantiate1(body, val)?;
                    continue;
                }
                KExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => {
                    if let Some(reduced) =
                        self.try_reduce_proj(type_name, idx, struct_expr, depth.saturating_add(1))?
                    {
                        e = reduced;
                        continue;
                    }
                    return Ok(e);
                }
                KExpr::App(_, _) => {
                    let (head, args) = self.exprs.decompose_app(e);
                    let head_w = self.whnf_core(head, depth.saturating_add(1))?;
                    if let KExpr::Lam {
                        name: _,
                        ty: _,
                        body: _,
                    } = self.exprs.get(head_w)
                    {
                        let mut cur = head_w;
                        let mut applied = 0usize;
                        while applied < args.len() {
                            if let KExpr::Lam {
                                name: _,
                                ty: _,
                                body,
                            } = *self.exprs.get(cur)
                            {
                                cur = body;
                                applied = applied.saturating_add(1);
                            } else {
                                break;
                            }
                        }
                        let inst = self.instantiate_rev(
                            cur,
                            &args[..applied],
                            0,
                            depth.saturating_add(1),
                        )?;
                        e = self.exprs.mk_apps(inst, &args[applied..])?;
                        continue;
                    }
                    if let KExpr::Const { name, us } = self.exprs.get(head_w).clone() {
                        if let Some(decl) = self.dag.get_decl(name) {
                            match &decl.detail {
                                ExportDeclDetail::Rec {
                                    all: _,
                                    num_params: _,
                                    num_indices: _,
                                    num_motives: _,
                                    num_minors: _,
                                    rules: _,
                                    k: _,
                                } => {
                                    if let Some(reduced) = self.try_reduce_rec(
                                        decl,
                                        &us,
                                        &args,
                                        depth.saturating_add(1),
                                    )? {
                                        e = reduced;
                                        continue;
                                    }
                                }
                                ExportDeclDetail::Quot { quot_kind } => {
                                    if let Some(reduced) = self.try_reduce_quot(
                                        *quot_kind,
                                        &args,
                                        depth.saturating_add(1),
                                    )? {
                                        e = reduced;
                                        continue;
                                    }
                                }
                                ExportDeclDetail::Def { hints: _ } => {
                                    if us.is_empty() {
                                        if let Some(nat_res) = self.try_reduce_nat_builtin(
                                            name,
                                            &args,
                                            depth.saturating_add(1),
                                        )? {
                                            e = nat_res;
                                            continue;
                                        }
                                    }
                                }
                                ExportDeclDetail::Axiom
                                | ExportDeclDetail::Thm
                                | ExportDeclDetail::Opaque
                                | ExportDeclDetail::Ind {
                                    num_params: _,
                                    num_indices: _,
                                    all: _,
                                    ctors: _,
                                    is_rec: _,
                                    is_reflexive: _,
                                    num_nested: _,
                                }
                                | ExportDeclDetail::Ctor {
                                    induct: _,
                                    cidx: _,
                                    num_params: _,
                                    num_fields: _,
                                } => {}
                            }
                        }
                    }
                    if head_w != head {
                        return self.exprs.mk_apps(head_w, &args);
                    }
                    return Ok(e);
                }
            }
        }
    }

    fn try_unfold_def(
        &mut self,
        e: KExprId,
        depth: usize,
    ) -> Result<Option<KExprId>, NoStdKernelError> {
        let (head, args) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us } = self.exprs.get(head).clone() else {
            return Ok(None);
        };
        let Some(decl) = self.dag.get_decl(name) else {
            return Ok(None);
        };
        if decl.kind != ExportDeclKind::Def {
            return Ok(None);
        }
        if us.len() != decl.level_params.len() {
            return Err(NoStdKernelError::new(
                E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                format!(
                    "def `{}` expects {} universe args, got {}",
                    self.dag.names().display(name),
                    decl.level_params.len(),
                    us.len()
                ),
            ));
        }
        let Some(val_export_id) = decl.value_expr else {
            return Ok(None);
        };
        let val_k = self.import_expr(val_export_id, depth.saturating_add(1))?;
        let val_inst = self.inst_expr_levels(
            val_k,
            &decl.level_params,
            &us,
            depth.saturating_add(1),
        )?;
        Ok(Some(self.exprs.mk_apps(val_inst, &args)?))
    }

    /// Full WHNF reduction including δ-unfolding of `Def`s (with closed-term memoization).
    fn whnf(&mut self, orig: KExprId, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        let cacheable = !self.exprs.has_fvar(orig) && self.exprs.loose_bvar_range(orig) == 0;
        if cacheable {
            if let Some(&cached) = self
                .closed_whnf_cache
                .get(&orig)
                .or_else(|| self.base_closed_whnf_cache.and_then(|m| m.get(&orig)))
            {
                return Ok(cached);
            }
        }
        let mut e = orig;
        loop {
            e = self.whnf_core(e, depth.saturating_add(1))?;
            if let Some(unfolded) = self.try_unfold_def(e, depth.saturating_add(1))? {
                e = unfolded;
                continue;
            }
            break;
        }
        if cacheable {
            self.closed_whnf_cache.insert(orig, e);
        }
        Ok(e)
    }

    // ========================================================================
    // Bi-Directional Type Inference (`infer_type_core`)
    // ========================================================================

    fn ensure_sort(&mut self, ty: KExprId, depth: usize) -> Result<KLevelId, NoStdKernelError> {
        let s = self.infer_type_core(ty, true, depth.saturating_add(1))?;
        let sw = self.whnf(s, depth.saturating_add(1))?;
        match *self.exprs.get(sw) {
            KExpr::Sort(u) => Ok(u),
            _ => Err(NoStdKernelError::new(
                E_KERNEL_NOT_A_TYPE,
                "expression expected to be a type (Sort u)",
            )),
        }
    }

    fn is_prop_type(&mut self, ty: KExprId, depth: usize) -> Result<bool, NoStdKernelError> {
        let sort_ty = self.infer_type_core(ty, false, depth.saturating_add(1))?;
        let sw = self.whnf(sort_ty, depth.saturating_add(1))?;
        match *self.exprs.get(sw) {
            KExpr::Sort(u) => self.levels.is_zero(u),
            _ => Ok(false),
        }
    }

    fn infer_type_core(
        &mut self,
        e: KExprId,
        check: bool,
        depth: usize,
    ) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;

        let cacheable = !self.exprs.has_fvar(e) && self.exprs.loose_bvar_range(e) == 0;
        if cacheable {
            if check {
                if let Some(&cached) = self
                    .checked_type_cache
                    .get(&e)
                    .or_else(|| self.base_checked_type_cache.and_then(|m| m.get(&e)))
                {
                    return Ok(cached);
                }
            } else if let Some(&cached) = self
                .inferred_type_cache
                .get(&e)
                .or_else(|| self.base_inferred_type_cache.and_then(|m| m.get(&e)))
            {
                return Ok(cached);
            }
        }

        let result = match self.exprs.get(e).clone() {
            KExpr::BVar(idx) => {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNBOUND_BVAR,
                    format!("unbound BVar({idx}) encountered during type inference"),
                ));
            }
            KExpr::FVar(id) => {
                let ld = self.lookup_local(id).ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNBOUND_BVAR,
                        format!("unknown local FVar({id})"),
                    )
                })?;
                ld.ty
            }
            KExpr::Sort(u) => {
                let su = self.levels.succ(u)?;
                self.exprs.alloc(KExpr::Sort(su))?
            }
            KExpr::Lit(KLiteral::Nat(s)) => {
                if !is_canonical_decimal_nat(&s) {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_NAT_LIT,
                        format!("non-canonical or invalid natVal literal `{s}`"),
                    ));
                }
                let nat_nm = self.nm_nat.ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        "Nat literal used without `Nat` declaration in export DAG",
                    )
                })?;
                if self.dag.get_decl(nat_nm).is_none() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        "`Nat` declaration absent from export DAG",
                    ));
                }
                if !self.is_pinned_lean435_nat() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_IND,
                        "Nat literal typing requires pinned Lean 4.35 `Nat` inductive (Type 0 with Nat.zero/Nat.succ)",
                    ));
                }
                self.exprs.alloc(KExpr::Const {
                    name: nat_nm,
                    us: Vec::new(),
                })?
            }
            KExpr::Lit(KLiteral::Str(_)) => {
                let str_nm = self.nm_string.ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        "String literal used without `String` declaration in export DAG",
                    )
                })?;
                if self.dag.get_decl(str_nm).is_none() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        "`String` declaration absent from export DAG",
                    ));
                }
                if !self.is_pinned_lean435_string() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_IND,
                        "String literal typing requires pinned Lean 4.35 `String` inductive (Type 0)",
                    ));
                }
                self.exprs.alloc(KExpr::Const {
                    name: str_nm,
                    us: Vec::new(),
                })?
            }
            KExpr::Const { name, us } => {
                let decl = self.dag.get_decl(name).ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        format!(
                            "reference to undeclared constant `{}`",
                            self.dag.names().display(name)
                        ),
                    )
                })?;
                if us.len() != decl.level_params.len() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_LEVEL_ARITY_MISMATCH,
                        format!(
                            "constant `{}` expects {} universe args, got {}",
                            self.dag.names().display(name),
                            decl.level_params.len(),
                            us.len()
                        ),
                    ));
                }
                let ty_k = self.import_expr(decl.type_expr, depth.saturating_add(1))?;
                self.inst_expr_levels(ty_k, &decl.level_params, &us, depth.saturating_add(1))?
            }
            KExpr::App(f, a) => {
                let f_ty = self.infer_type_core(f, check, depth.saturating_add(1))?;
                let f_ty_whnf = self.whnf(f_ty, depth.saturating_add(1))?;
                let KExpr::ForallE {
                    name: _,
                    ty: dom,
                    body: cod,
                } = *self.exprs.get(f_ty_whnf)
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_NOT_A_FUNCTION,
                        "application head does not have a function (ForallE) type",
                    ));
                };
                if check {
                    let a_ty = self.infer_type_core(a, true, depth.saturating_add(1))?;
                    if !self.is_def_eq_core(a_ty, dom, depth.saturating_add(1))? {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_TYPE_MISMATCH,
                            format!(
                                "application argument type ({:?}) does not match function domain ({:?})",
                                self.exprs.get(a_ty),
                                self.exprs.get(dom),
                            ),
                        ));
                    }
                }
                self.instantiate1(cod, a)?
            }
            KExpr::Lam { name, ty, body } => {
                if check {
                    let _ = self.ensure_sort(ty, depth.saturating_add(1))?;
                }
                let (fv_id, fv_expr) = self.push_local(ty, None)?;
                let opened = self.instantiate1(body, fv_expr)?;
                let body_ty_res = self.infer_type_core(opened, check, depth.saturating_add(1));
                self.lctx.pop();
                let body_ty = body_ty_res?;
                let abs_body_ty = self.abstract_fvar(body_ty, fv_id, 0, depth.saturating_add(1))?;
                self.exprs.alloc(KExpr::ForallE {
                    name,
                    ty,
                    body: abs_body_ty,
                })?
            }
            KExpr::ForallE { name: _, ty, body } => {
                let u_ty = self.infer_type_core(ty, check, depth.saturating_add(1))?;
                let u_whnf = self.whnf(u_ty, depth.saturating_add(1))?;
                let KExpr::Sort(u) = *self.exprs.get(u_whnf) else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_NOT_A_TYPE,
                        "ForallE domain is not a Sort",
                    ));
                };
                let (_, fv_expr) = self.push_local(ty, None)?;
                let opened = self.instantiate1(body, fv_expr)?;
                let v_res = self.infer_type_core(opened, check, depth.saturating_add(1));
                self.lctx.pop();
                let v_ty = v_res?;
                let v_whnf = self.whnf(v_ty, depth.saturating_add(1))?;
                let KExpr::Sort(v) = *self.exprs.get(v_whnf) else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_NOT_A_TYPE,
                        "ForallE codomain is not a Sort",
                    ));
                };
                let im = self.levels.mk_imax(u, v)?;
                self.exprs.alloc(KExpr::Sort(im))?
            }
            KExpr::LetE {
                name: _,
                ty,
                val,
                body,
            } => {
                if check {
                    let _ = self.ensure_sort(ty, depth.saturating_add(1))?;
                    let val_ty = self.infer_type_core(val, true, depth.saturating_add(1))?;
                    if !self.is_def_eq_core(val_ty, ty, depth.saturating_add(1))? {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_TYPE_MISMATCH,
                            "LetE value type disagrees with declared type",
                        ));
                    }
                }
                let (fv_id, fv_expr) = self.push_local(ty, Some(val))?;
                let opened = self.instantiate1(body, fv_expr)?;
                let body_ty_res = self.infer_type_core(opened, check, depth.saturating_add(1));
                self.lctx.pop();
                let body_ty = body_ty_res?;
                let abs = self.abstract_fvar(body_ty, fv_id, 0, depth.saturating_add(1))?;
                self.instantiate1(abs, val)?
            }
            KExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let s_ty = self.infer_type_core(struct_expr, check, depth.saturating_add(1))?;
                let s_ty_whnf = self.whnf(s_ty, depth.saturating_add(1))?;
                let (head, ty_args) = self.exprs.decompose_app(s_ty_whnf);
                let KExpr::Const {
                    name: ind_name,
                    us: ind_us,
                } = self.exprs.get(head).clone()
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "Proj target does not have an inductive type",
                    ));
                };
                if ind_name != type_name {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        format!(
                            "Proj typeName `{}` disagrees with struct type `{}`",
                            self.dag.names().display(type_name),
                            self.dag.names().display(ind_name)
                        ),
                    ));
                }
                let ind_decl = self.dag.get_decl(ind_name).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_PROJ, "Proj inductive missing")
                })?;
                let ExportDeclDetail::Ind {
                    num_params,
                    num_indices,
                    ref all,
                    ref ctors,
                    is_rec,
                    is_reflexive: _,
                    num_nested,
                } = ind_decl.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "Proj typeName is not an inductive type",
                    ));
                };
                if !is_valid_struct_proj_target(is_rec, num_indices, ctors.len(), all.len(), num_nested)
                    || (ty_args.len() as u64) != num_params
                {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "Proj requires a non-recursive, non-mutual, non-nested 1-constructor non-indexed structure",
                    ));
                }
                let ctor_decl = self.dag.get_decl(ctors[0]).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_PROJ, "Proj constructor missing")
                })?;
                let ExportDeclDetail::Ctor {
                    induct: _,
                    cidx: _,
                    num_params: _,
                    num_fields,
                } = ctor_decl.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "Proj constructor has wrong decl kind",
                    ));
                };
                if idx >= num_fields {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        format!("Proj index {idx} out of range (num_fields={num_fields})"),
                    ));
                }
                if ind_us.len() != ctor_decl.level_params.len() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_UNIVERSE_ARITY_MISMATCH,
                        format!(
                            "Proj constructor `{}` expects {} universe args, got {}",
                            self.dag.names().display(ctor_decl.name),
                            ctor_decl.level_params.len(),
                            ind_us.len()
                        ),
                    ));
                }
                let ctor_ty_raw = self.import_expr(ctor_decl.type_expr, depth.saturating_add(1))?;
                let mut cur_ty = self.inst_expr_levels(
                    ctor_ty_raw,
                    &ctor_decl.level_params,
                    &ind_us,
                    depth.saturating_add(1),
                )?;
                for &parg in &ty_args {
                    cur_ty = self.whnf(cur_ty, depth.saturating_add(1))?;
                    let KExpr::ForallE {
                        name: _,
                        ty: _,
                        body,
                    } = *self.exprs.get(cur_ty)
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_PROJ,
                            "malformed structure constructor parameter telescope",
                        ));
                    };
                    cur_ty = self.instantiate1(body, parg)?;
                }
                let struct_is_prop = self.is_prop_type(s_ty_whnf, depth.saturating_add(1))?;
                for prev_i in 0..idx {
                    cur_ty = self.whnf(cur_ty, depth.saturating_add(1))?;
                    let KExpr::ForallE {
                        name: _,
                        ty: prev_ty,
                        body,
                    } = *self.exprs.get(cur_ty)
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_PROJ,
                            "malformed structure constructor field telescope",
                        ));
                    };
                    if struct_is_prop && !self.is_prop_type(prev_ty, depth.saturating_add(1))? {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_ILLEGAL_PROP_ELIM,
                            format!(
                                "illegal projection from Prop structure `{}` across non-Prop prior field {prev_i}",
                                self.dag.names().display(type_name)
                            ),
                        ));
                    }
                    let prev_proj = self.exprs.alloc(KExpr::Proj {
                        type_name,
                        idx: prev_i,
                        struct_expr,
                    })?;
                    cur_ty = self.instantiate1(body, prev_proj)?;
                }
                cur_ty = self.whnf(cur_ty, depth.saturating_add(1))?;
                let KExpr::ForallE {
                    name: _,
                    ty: field_ty,
                    body: _,
                } = *self.exprs.get(cur_ty)
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "malformed structure field type",
                    ));
                };
                if struct_is_prop && !self.is_prop_type(field_ty, depth.saturating_add(1))? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_ILLEGAL_PROP_ELIM,
                        format!(
                            "illegal projection of non-Prop field {idx} from Prop structure `{}`",
                            self.dag.names().display(type_name)
                        ),
                    ));
                }
                field_ty
            }
        };

        if cacheable {
            self.inferred_type_cache.insert(e, result);
            if check {
                self.checked_type_cache.insert(e, result);
            }
        }
        Ok(result)
    }

    // ========================================================================
    // Definitional Equality (`is_def_eq_core`)
    // ========================================================================

    fn level_list_eq(
        &mut self,
        us1: &[KLevelId],
        us2: &[KLevelId],
    ) -> Result<bool, NoStdKernelError> {
        if us1.len() != us2.len() {
            return Ok(false);
        }
        for (&u1, &u2) in us1.iter().zip(us2.iter()) {
            if !self.levels.is_eq(u1, u2)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn def_unfold_rank(&self, e: KExprId) -> Option<(u8, u32)> {
        let (head, _) = self.exprs.decompose_app(e);
        let KExpr::Const { name, us: _ } = *self.exprs.get(head) else {
            return None;
        };
        let decl = self.dag.get_decl(name)?;
        match decl.detail {
            ExportDeclDetail::Def { hints } => Some(match hints {
                ReducibilityHint::Abbrev => (2, u32::MAX),
                ReducibilityHint::Regular(h) => (1, h),
                ReducibilityHint::Opaque => (0, 0),
            }),
            _ => None,
        }
    }

    fn is_def_eq_args(
        &mut self,
        a1: &[KExprId],
        a2: &[KExprId],
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        if a1.len() != a2.len() {
            return Ok(false);
        }
        for (&x, &y) in a1.iter().zip(a2.iter()) {
            if !self.is_def_eq_core(x, y, depth.saturating_add(1))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn try_proof_irrel(
        &mut self,
        t: KExprId,
        s: KExprId,
        depth: usize,
    ) -> Result<Option<bool>, NoStdKernelError> {
        if matches!(
            self.exprs.get(t),
            KExpr::Sort(_)
                | KExpr::ForallE {
                    name: _,
                    ty: _,
                    body: _,
                }
        ) || matches!(
            self.exprs.get(s),
            KExpr::Sort(_)
                | KExpr::ForallE {
                    name: _,
                    ty: _,
                    body: _,
                }
        ) {
            return Ok(None);
        }
        let t_ty = self.infer_type_core(t, false, depth.saturating_add(1))?;
        if self.is_prop_type(t_ty, depth.saturating_add(1))? {
            let s_ty = self.infer_type_core(s, false, depth.saturating_add(1))?;
            return Ok(Some(self.is_def_eq_core(
                t_ty,
                s_ty,
                depth.saturating_add(1),
            )?));
        }
        Ok(None)
    }

    fn try_eta_struct(
        &mut self,
        ctor_side: KExprId,
        other_side: KExprId,
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        let (head, args) = self.exprs.decompose_app(ctor_side);
        let KExpr::Const {
            name: ctor_name,
            us: _,
        } = *self.exprs.get(head)
        else {
            return Ok(false);
        };
        let Some(ctor_decl) = self.dag.get_decl(ctor_name) else {
            return Ok(false);
        };
        let ExportDeclDetail::Ctor {
            induct,
            cidx: _,
            num_params,
            num_fields,
        } = ctor_decl.detail
        else {
            return Ok(false);
        };
        let Some(ind_decl) = self.dag.get_decl(induct) else {
            return Ok(false);
        };
        let ExportDeclDetail::Ind {
            num_params: _,
            num_indices,
            ref all,
            ref ctors,
            is_rec,
            is_reflexive: _,
            num_nested,
        } = ind_decl.detail
        else {
            return Ok(false);
        };
        if !is_valid_struct_proj_target(is_rec, num_indices, ctors.len(), all.len(), num_nested)
            || (args.len() as u64) != num_params.saturating_add(num_fields)
        {
            return Ok(false);
        }
        let ty1 = self.infer_type_core(ctor_side, false, depth.saturating_add(1))?;
        let ty2 = self.infer_type_core(other_side, false, depth.saturating_add(1))?;
        if !self.is_def_eq_core(ty1, ty2, depth.saturating_add(1))? {
            return Ok(false);
        }
        for i in 0..num_fields {
            let proj = self.exprs.alloc(KExpr::Proj {
                type_name: induct,
                idx: i,
                struct_expr: other_side,
            })?;
            let field_val = args[num_params.saturating_add(i) as usize];
            if !self.is_def_eq_core(field_val, proj, depth.saturating_add(1))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_def_eq_core(
        &mut self,
        t_in: KExprId,
        s_in: KExprId,
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if t_in == s_in {
            return Ok(true);
        }
        if let Some(irrel) = self.try_proof_irrel(t_in, s_in, depth.saturating_add(1))? {
            return Ok(irrel);
        }

        let mut t = self.whnf_core(t_in, depth.saturating_add(1))?;
        let mut s = self.whnf_core(s_in, depth.saturating_add(1))?;

        loop {
            self.consume_step()?;
            if t == s {
                return Ok(true);
            }
            if let Some(irrel) = self.try_proof_irrel(t, s, depth.saturating_add(1))? {
                return Ok(irrel);
            }

            // Structural & binder / eta / literal checks
            match (self.exprs.get(t).clone(), self.exprs.get(s).clone()) {
                (KExpr::Sort(u1), KExpr::Sort(u2)) => return self.levels.is_eq(u1, u2),
                (KExpr::Lit(l1), KExpr::Lit(l2)) => return Ok(l1 == l2),
                (KExpr::Lit(KLiteral::Nat(_)), _) => {
                    if let Some(et) = self.expand_nat_lit_step(t)? {
                        t = et;
                        continue;
                    }
                }
                (_, KExpr::Lit(KLiteral::Nat(_))) => {
                    if let Some(es) = self.expand_nat_lit_step(s)? {
                        s = es;
                        continue;
                    }
                }
                (
                    KExpr::Lam {
                        name: _,
                        ty: ty1,
                        body: b1,
                    },
                    KExpr::Lam {
                        name: _,
                        ty: ty2,
                        body: b2,
                    },
                ) => {
                    if !self.is_def_eq_core(ty1, ty2, depth.saturating_add(1))? {
                        return Ok(false);
                    }
                    let (_, fv) = self.push_local(ty1, None)?;
                    let ob1 = self.instantiate1(b1, fv)?;
                    let ob2 = self.instantiate1(b2, fv)?;
                    let res = self.is_def_eq_core(ob1, ob2, depth.saturating_add(1));
                    self.lctx.pop();
                    return res;
                }
                (
                    KExpr::ForallE {
                        name: _,
                        ty: ty1,
                        body: b1,
                    },
                    KExpr::ForallE {
                        name: _,
                        ty: ty2,
                        body: b2,
                    },
                ) => {
                    if !self.is_def_eq_core(ty1, ty2, depth.saturating_add(1))? {
                        return Ok(false);
                    }
                    let (_, fv) = self.push_local(ty1, None)?;
                    let ob1 = self.instantiate1(b1, fv)?;
                    let ob2 = self.instantiate1(b2, fv)?;
                    let res = self.is_def_eq_core(ob1, ob2, depth.saturating_add(1));
                    self.lctx.pop();
                    return res;
                }
                // Function eta-conversion (guarded on non-Lam actually having a ForallE type)
                (
                    KExpr::Lam {
                        name: _,
                        ty,
                        body,
                    },
                    _,
                ) => {
                    let s_ty = self.infer_type_core(s, false, depth.saturating_add(1))?;
                    let s_ty_w = self.whnf(s_ty, depth.saturating_add(1))?;
                    let KExpr::ForallE {
                        name: _,
                        ty: s_dom,
                        body: _,
                    } = *self.exprs.get(s_ty_w)
                    else {
                        return Ok(false);
                    };
                    if !self.is_def_eq_core(ty, s_dom, depth.saturating_add(1))? {
                        return Ok(false);
                    }
                    let (_, fv) = self.push_local(ty, None)?;
                    let ob = self.instantiate1(body, fv)?;
                    let s_app = self.exprs.alloc(KExpr::App(s, fv))?;
                    let res = self.is_def_eq_core(ob, s_app, depth.saturating_add(1));
                    self.lctx.pop();
                    return res;
                }
                (
                    _,
                    KExpr::Lam {
                        name: _,
                        ty,
                        body,
                    },
                ) => {
                    let t_ty = self.infer_type_core(t, false, depth.saturating_add(1))?;
                    let t_ty_w = self.whnf(t_ty, depth.saturating_add(1))?;
                    let KExpr::ForallE {
                        name: _,
                        ty: t_dom,
                        body: _,
                    } = *self.exprs.get(t_ty_w)
                    else {
                        return Ok(false);
                    };
                    if !self.is_def_eq_core(t_dom, ty, depth.saturating_add(1))? {
                        return Ok(false);
                    }
                    let (_, fv) = self.push_local(ty, None)?;
                    let ob = self.instantiate1(body, fv)?;
                    let t_app = self.exprs.alloc(KExpr::App(t, fv))?;
                    let res = self.is_def_eq_core(t_app, ob, depth.saturating_add(1));
                    self.lctx.pop();
                    return res;
                }
                _ => {}
            }

            // Lazy delta reduction: try matching identical heads before unfolding
            let (th, targs) = self.exprs.decompose_app(t);
            let (sh, sargs) = self.exprs.decompose_app(s);
            if targs.len() == sargs.len() {
                if let (
                    KExpr::Const { name: n1, us: u1 },
                    KExpr::Const { name: n2, us: u2 },
                ) = (self.exprs.get(th).clone(), self.exprs.get(sh).clone())
                {
                    if n1 == n2
                        && self.level_list_eq(&u1, &u2)?
                        && self.is_def_eq_args(&targs, &sargs, depth.saturating_add(1))?
                    {
                        return Ok(true);
                    }
                }
            }

            // Unfold Def with higher reducibility priority
            match (self.def_unfold_rank(t), self.def_unfold_rank(s)) {
                (Some(rt), Some(rs)) => {
                    if rt >= rs {
                        if let Some(ut) = self.try_unfold_def(t, depth.saturating_add(1))? {
                            t = self.whnf_core(ut, depth.saturating_add(1))?;
                            continue;
                        }
                    } else if let Some(us_e) = self.try_unfold_def(s, depth.saturating_add(1))? {
                        s = self.whnf_core(us_e, depth.saturating_add(1))?;
                        continue;
                    }
                }
                (Some(_), None) => {
                    if let Some(ut) = self.try_unfold_def(t, depth.saturating_add(1))? {
                        t = self.whnf_core(ut, depth.saturating_add(1))?;
                        continue;
                    }
                }
                (None, Some(_)) => {
                    if let Some(us_e) = self.try_unfold_def(s, depth.saturating_add(1))? {
                        s = self.whnf_core(us_e, depth.saturating_add(1))?;
                        continue;
                    }
                }
                (None, None) => break,
            }
            break;
        }

        // Check if full WHNF makes any further progress (e.g. blocked Rec/Proj)
        let tw = self.whnf(t, depth.saturating_add(1))?;
        let sw = self.whnf(s, depth.saturating_add(1))?;
        if tw != t || sw != s {
            return self.is_def_eq_core(tw, sw, depth.saturating_add(1));
        }

        // Neutral structural equality (FVar, Const+args, Proj)
        let (th, targs) = self.exprs.decompose_app(t);
        let (sh, sargs) = self.exprs.decompose_app(s);
        if targs.len() == sargs.len() {
            let heads_eq = match (self.exprs.get(th).clone(), self.exprs.get(sh).clone()) {
                (KExpr::FVar(a), KExpr::FVar(b)) => a == b,
                (KExpr::BVar(a), KExpr::BVar(b)) => a == b,
                (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => {
                    n1 == n2 && self.level_list_eq(&u1, &u2)?
                }
                (
                    KExpr::Proj {
                        type_name: tn1,
                        idx: i1,
                        struct_expr: e1,
                    },
                    KExpr::Proj {
                        type_name: tn2,
                        idx: i2,
                        struct_expr: e2,
                    },
                ) => {
                    tn1 == tn2
                        && i1 == i2
                        && self.is_def_eq_core(e1, e2, depth.saturating_add(1))?
                }
                _ => false,
            };
            if heads_eq && self.is_def_eq_args(&targs, &sargs, depth.saturating_add(1))? {
                return Ok(true);
            }
        }

        // Structure eta-conversion
        if self.try_eta_struct(t, s, depth.saturating_add(1))? {
            return Ok(true);
        }
        if self.try_eta_struct(s, t, depth.saturating_add(1))? {
            return Ok(true);
        }

        Ok(false)
    }

    // ========================================================================
    // Declaration Checking (Quot, Ind, Ctor, Rec & Standard CIC Decls)
    // ========================================================================

    fn with_saved_lctx<T, F>(&mut self, f: F) -> Result<T, NoStdKernelError>
    where
        F: FnOnce(&mut Self) -> Result<T, NoStdKernelError>,
    {
        let saved = self.lctx.len();
        let res = f(self);
        self.lctx.truncate(saved);
        res
    }

    fn expr_alpha_eq(
        &mut self,
        a: KExprId,
        b: KExprId,
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if a == b {
            return Ok(true);
        }
        match (self.exprs.get(a).clone(), self.exprs.get(b).clone()) {
            (KExpr::BVar(i1), KExpr::BVar(i2)) => Ok(i1 == i2),
            (KExpr::FVar(i1), KExpr::FVar(i2)) => Ok(i1 == i2),
            (KExpr::Sort(u1), KExpr::Sort(u2)) => self.levels.is_eq(u1, u2),
            (KExpr::Const { name: n1, us: u1 }, KExpr::Const { name: n2, us: u2 }) => {
                Ok(n1 == n2 && self.level_list_eq(&u1, &u2)?)
            }
            (KExpr::App(f1, a1), KExpr::App(f2, a2)) => {
                Ok(self.expr_alpha_eq(f1, f2, depth.saturating_add(1))?
                    && self.expr_alpha_eq(a1, a2, depth.saturating_add(1))?)
            }
            (
                KExpr::Lam {
                    name: _,
                    ty: t1,
                    body: b1,
                },
                KExpr::Lam {
                    name: _,
                    ty: t2,
                    body: b2,
                },
            )
            | (
                KExpr::ForallE {
                    name: _,
                    ty: t1,
                    body: b1,
                },
                KExpr::ForallE {
                    name: _,
                    ty: t2,
                    body: b2,
                },
            ) => Ok(self.expr_alpha_eq(t1, t2, depth.saturating_add(1))?
                && self.expr_alpha_eq(b1, b2, depth.saturating_add(1))?),
            (
                KExpr::LetE {
                    name: _,
                    ty: t1,
                    val: v1,
                    body: b1,
                },
                KExpr::LetE {
                    name: _,
                    ty: t2,
                    val: v2,
                    body: b2,
                },
            ) => Ok(self.expr_alpha_eq(t1, t2, depth.saturating_add(1))?
                && self.expr_alpha_eq(v1, v2, depth.saturating_add(1))?
                && self.expr_alpha_eq(b1, b2, depth.saturating_add(1))?),
            (KExpr::Lit(l1), KExpr::Lit(l2)) => Ok(l1 == l2),
            (
                KExpr::Proj {
                    type_name: tn1,
                    idx: i1,
                    struct_expr: s1,
                },
                KExpr::Proj {
                    type_name: tn2,
                    idx: i2,
                    struct_expr: s2,
                },
            ) => Ok(tn1 == tn2
                && i1 == i2
                && self.expr_alpha_eq(s1, s2, depth.saturating_add(1))?),
            _ => Ok(false),
        }
    }

    fn expr_mentions_any(
        &self,
        e: KExprId,
        targets: &BTreeSet<u32>,
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?;
        match self.exprs.get(e) {
            KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Lit(_) => Ok(false),
            KExpr::Const { name, us: _ } => Ok(targets.contains(name)),
            KExpr::App(f, a) => {
                Ok(self.expr_mentions_any(*f, targets, depth.saturating_add(1))?
                    || self.expr_mentions_any(*a, targets, depth.saturating_add(1))?)
            }
            KExpr::Lam { name: _, ty, body } | KExpr::ForallE { name: _, ty, body } => {
                Ok(self.expr_mentions_any(*ty, targets, depth.saturating_add(1))?
                    || self.expr_mentions_any(*body, targets, depth.saturating_add(1))?)
            }
            KExpr::LetE {
                name: _,
                ty,
                val,
                body,
            } => Ok(self.expr_mentions_any(*ty, targets, depth.saturating_add(1))?
                || self.expr_mentions_any(*val, targets, depth.saturating_add(1))?
                || self.expr_mentions_any(*body, targets, depth.saturating_add(1))?),
            KExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => Ok(targets.contains(type_name)
                || self.expr_mentions_any(*struct_expr, targets, depth.saturating_add(1))?),
        }
    }

    fn expr_mentions_any_or_block_rec(
        &self,
        e: KExprId,
        targets: &BTreeSet<u32>,
        ind_all: &[u32],
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?;
        match self.exprs.get(e) {
            KExpr::BVar(_) | KExpr::FVar(_) | KExpr::Sort(_) | KExpr::Lit(_) => Ok(false),
            KExpr::Const { name, us: _ } => {
                if targets.contains(name) {
                    return Ok(true);
                }
                if let Some(d) = self.dag.get_decl(*name) {
                    if let ExportDeclDetail::Rec {
                        all: ref r_all,
                        num_params: _,
                        num_indices: _,
                        num_motives: _,
                        num_minors: _,
                        rules: _,
                        k: _,
                    } = d.detail
                    {
                        if r_all.iter().any(|r| ind_all.contains(r)) {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
            KExpr::App(f, a) => Ok(self.expr_mentions_any_or_block_rec(
                *f,
                targets,
                ind_all,
                depth.saturating_add(1),
            )? || self.expr_mentions_any_or_block_rec(
                *a,
                targets,
                ind_all,
                depth.saturating_add(1),
            )?),
            KExpr::Lam { name: _, ty, body } | KExpr::ForallE { name: _, ty, body } => {
                Ok(self.expr_mentions_any_or_block_rec(
                    *ty,
                    targets,
                    ind_all,
                    depth.saturating_add(1),
                )? || self.expr_mentions_any_or_block_rec(
                    *body,
                    targets,
                    ind_all,
                    depth.saturating_add(1),
                )?)
            }
            KExpr::LetE {
                name: _,
                ty,
                val,
                body,
            } => Ok(self.expr_mentions_any_or_block_rec(
                *ty,
                targets,
                ind_all,
                depth.saturating_add(1),
            )? || self.expr_mentions_any_or_block_rec(
                *val,
                targets,
                ind_all,
                depth.saturating_add(1),
            )? || self.expr_mentions_any_or_block_rec(
                *body,
                targets,
                ind_all,
                depth.saturating_add(1),
            )?),
            KExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => Ok(targets.contains(type_name)
                || self.expr_mentions_any_or_block_rec(
                    *struct_expr,
                    targets,
                    ind_all,
                    depth.saturating_add(1),
                )?),
        }
    }

    fn mk_forall_binders(
        &mut self,
        binders: &[(u32, KExprId, KExprId)],
        mut body: KExprId,
    ) -> Result<KExprId, NoStdKernelError> {
        for &(fv_id, _, dom_ty) in binders.iter().rev() {
            let abs = self.abstract_fvar(body, fv_id, 0, 0)?;
            body = self.exprs.alloc(KExpr::ForallE {
                name: 0,
                ty: dom_ty,
                body: abs,
            })?;
        }
        Ok(body)
    }

    fn mk_lam_binders(
        &mut self,
        binders: &[(u32, KExprId, KExprId)],
        mut body: KExprId,
    ) -> Result<KExprId, NoStdKernelError> {
        for &(fv_id, _, dom_ty) in binders.iter().rev() {
            let abs = self.abstract_fvar(body, fv_id, 0, 0)?;
            body = self.exprs.alloc(KExpr::Lam {
                name: 0,
                ty: dom_ty,
                body: abs,
            })?;
        }
        Ok(body)
    }

    fn check_quot_decl(
        &mut self,
        decl: &ExportDecl,
        quot_kind: QuotKind,
        ty_k: KExprId,
    ) -> Result<(), NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_QUOT, msg);
        if decl.value_expr.is_some() {
            return Err(inv(format!(
                "quot declaration `{}` unexpectedly carries a value expression",
                self.dag.names().display(decl.name)
            )));
        }
        let (expected_name, expected_lps) = match quot_kind {
            QuotKind::Type => ("Quot", 1usize),
            QuotKind::Ctor => ("Quot.mk", 1usize),
            QuotKind::Lift => ("Quot.lift", 2usize),
            QuotKind::Ind => ("Quot.ind", 1usize),
        };
        if !self.dag.names().matches_dotted_str(decl.name, expected_name)
            || decl.level_params.len() != expected_lps
        {
            return Err(inv(format!(
                "forged or non-standard quot declaration `{}` (kind={quot_kind:?}, expected `{expected_name}` with {expected_lps} levelParams, got {})",
                self.dag.names().display(decl.name),
                decl.level_params.len()
            )));
        }
        let _ = self.ensure_sort(ty_k, 0)?;

        let zero_lvl = self.levels.zero();
        let prop = self.exprs.alloc(KExpr::Sort(zero_lvl))?;
        let u_lvl = self.levels.alloc(KLevel::Param(decl.level_params[0]))?;
        let sort_u = self.exprs.alloc(KExpr::Sort(u_lvl))?;
        let b0 = self.exprs.alloc(KExpr::BVar(0))?;
        let b1 = self.exprs.alloc(KExpr::BVar(1))?;
        let b2 = self.exprs.alloc(KExpr::BVar(2))?;
        let b3 = self.exprs.alloc(KExpr::BVar(3))?;
        let b4 = self.exprs.alloc(KExpr::BVar(4))?;

        // r : α → α → Prop  (at depth 1 under α : Sort u)
        let r_inner = self.exprs.alloc(KExpr::ForallE {
            name: 0,
            ty: b1,
            body: prop,
        })?;
        let r_ty = self.exprs.alloc(KExpr::ForallE {
            name: 0,
            ty: b0,
            body: r_inner,
        })?;

        let require_quot_type = |checker: &Self| -> Result<u32, NoStdKernelError> {
            let qnm = checker.dag.names().lookup_dotted("Quot").ok_or_else(|| {
                NoStdKernelError::new(E_KERNEL_INVALID_QUOT, "`Quot` declaration missing from DAG")
            })?;
            let qdecl = checker.dag.get_decl(qnm).ok_or_else(|| {
                NoStdKernelError::new(E_KERNEL_INVALID_QUOT, "`Quot` declaration missing from DAG")
            })?;
            if !matches!(
                qdecl.detail,
                ExportDeclDetail::Quot {
                    quot_kind: QuotKind::Type
                }
            ) {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_QUOT,
                    "`Quot` is not a QuotKind::Type declaration",
                ));
            }
            Ok(qnm)
        };

        let expected_ty = match quot_kind {
            QuotKind::Type => {
                // ∀ (α : Sort u) (r : α → α → Prop), Sort u
                let body = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: r_ty,
                    body: sort_u,
                })?;
                self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: sort_u,
                    body,
                })?
            }
            QuotKind::Ctor => {
                // ∀ (α : Sort u) (r : α → α → Prop) (a : α), Quot.{u} α r
                let quot_nm = require_quot_type(self)?;
                let quot_c = self.exprs.alloc(KExpr::Const {
                    name: quot_nm,
                    us: vec![u_lvl],
                })?;
                let ret = self.exprs.mk_apps(quot_c, &[b2, b1])?;
                let body2 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: b1,
                    body: ret,
                })?;
                let body1 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: r_ty,
                    body: body2,
                })?;
                self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: sort_u,
                    body: body1,
                })?
            }
            QuotKind::Lift => {
                // ∀ {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β),
                //   (∀ a b, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β
                let quot_nm = require_quot_type(self)?;
                let eq_nm = self.dag.names().lookup_dotted("Eq").ok_or_else(|| {
                    inv("`Eq` declaration missing from DAG for `Quot.lift`".to_string())
                })?;
                let eq_decl = self.dag.get_decl(eq_nm).ok_or_else(|| {
                    inv("`Eq` declaration missing from DAG for `Quot.lift`".to_string())
                })?;
                let ExportDeclDetail::Ind {
                    num_params: eq_np,
                    num_indices: eq_ni,
                    all: ref eq_all,
                    ctors: ref eq_ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: eq_nested,
                } = eq_decl.detail
                else {
                    return Err(inv("`Eq` in `Quot.lift` is not an inductive type".to_string()));
                };
                let eq_refl_nm = validate_quot_eq_single_ctor(eq_ctors).map_err(|_| {
                    inv("`Eq` in `Quot.lift` must have exactly 1 constructor".to_string())
                })?;
                let eq_refl_ok = self.dag.names().matches_dotted_str(eq_refl_nm, "Eq.refl")
                    && self.dag.get_decl(eq_refl_nm).is_some_and(|cd| {
                        matches!(
                            cd.detail,
                            ExportDeclDetail::Ctor {
                                induct,
                                cidx: 0,
                                num_params: 2,
                                num_fields: 0,
                            } if induct == eq_nm
                        )
                    });
                if eq_np != 2
                    || eq_ni != 1
                    || eq_all.len() != 1
                    || eq_nested != 0
                    || !eq_refl_ok
                {
                    return Err(inv(
                        "`Eq` in `Quot.lift` does not match canonical Lean 4 `Eq` inductive"
                            .to_string(),
                    ));
                }
                let v_lvl = self.levels.alloc(KLevel::Param(decl.level_params[1]))?;
                let sort_v = self.exprs.alloc(KExpr::Sort(v_lvl))?;
                let quot_c = self.exprs.alloc(KExpr::Const {
                    name: quot_nm,
                    us: vec![u_lvl],
                })?;
                let eq_c = self.exprs.alloc(KExpr::Const {
                    name: eq_nm,
                    us: vec![v_lvl],
                })?;

                // f : α → β  (depth 3: α=#2, r=#1, β=#0; under a:α: β=#1)
                let f_ty = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: b2,
                    body: b1,
                })?;
                // h : ∀ (a : #3) (b : #4) (_ : #4 #1 #0), Eq.{v} #4 (#3 #2) (#3 #1)
                let r_ab = self.exprs.mk_apps(b4, &[b1, b0])?;
                let fa = self.exprs.alloc(KExpr::App(b3, b2))?;
                let fb = self.exprs.alloc(KExpr::App(b3, b1))?;
                let eq_fa_fb = self.exprs.mk_apps(eq_c, &[b4, fa, fb])?;
                let h_body2 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: r_ab,
                    body: eq_fa_fb,
                })?;
                let h_body1 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: b4,
                    body: h_body2,
                })?;
                let h_ty = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: b3,
                    body: h_body1,
                })?;
                // q : Quot.{u} #4 #3 -> #3
                let q_ty = self.exprs.mk_apps(quot_c, &[b4, b3])?;
                let t5 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: q_ty,
                    body: b3,
                })?;
                let t4 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: h_ty,
                    body: t5,
                })?;
                let t3 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: f_ty,
                    body: t4,
                })?;
                let t2 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: sort_v,
                    body: t3,
                })?;
                let t1 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: r_ty,
                    body: t2,
                })?;
                self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: sort_u,
                    body: t1,
                })?
            }
            QuotKind::Ind => {
                // ∀ {α : Sort u} {r : α → α → Prop} {β : Quot.{u} α r → Prop},
                //   (∀ a, β (Quot.mk.{u} α r a)) → ∀ q, β q
                let quot_nm = require_quot_type(self)?;
                let qmk_nm = self.dag.names().lookup_dotted("Quot.mk").ok_or_else(|| {
                    inv("`Quot.mk` declaration missing from DAG for `Quot.ind`".to_string())
                })?;
                let qmk_decl = self.dag.get_decl(qmk_nm).ok_or_else(|| {
                    inv("`Quot.mk` declaration missing from DAG for `Quot.ind`".to_string())
                })?;
                if !matches!(
                    qmk_decl.detail,
                    ExportDeclDetail::Quot {
                        quot_kind: QuotKind::Ctor
                    }
                ) {
                    return Err(inv(
                        "`Quot.mk` is not a QuotKind::Ctor declaration".to_string(),
                    ));
                }
                let quot_c = self.exprs.alloc(KExpr::Const {
                    name: quot_nm,
                    us: vec![u_lvl],
                })?;
                let qmk_c = self.exprs.alloc(KExpr::Const {
                    name: qmk_nm,
                    us: vec![u_lvl],
                })?;
                // β : Quot.{u} #1 #0 → Prop
                let q_10 = self.exprs.mk_apps(quot_c, &[b1, b0])?;
                let beta_ty = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: q_10,
                    body: prop,
                })?;
                // mk : ∀ (a : #2), #1 (Quot.mk.{u} #3 #2 #0)
                let qmk_app = self.exprs.mk_apps(qmk_c, &[b3, b2, b0])?;
                let beta_qmk = self.exprs.alloc(KExpr::App(b1, qmk_app))?;
                let mk_ty = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: b2,
                    body: beta_qmk,
                })?;
                // q : Quot.{u} #3 #2 -> #2 #0
                let q_32 = self.exprs.mk_apps(quot_c, &[b3, b2])?;
                let beta_q = self.exprs.alloc(KExpr::App(b2, b0))?;
                let t4 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: q_32,
                    body: beta_q,
                })?;
                let t3 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: mk_ty,
                    body: t4,
                })?;
                let t2 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: beta_ty,
                    body: t3,
                })?;
                let t1 = self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: r_ty,
                    body: t2,
                })?;
                self.exprs.alloc(KExpr::ForallE {
                    name: 0,
                    ty: sort_u,
                    body: t1,
                })?
            }
        };

        if !self.expr_alpha_eq(ty_k, expected_ty, 0)? {
            return Err(inv(format!(
                "quot declaration `{}` type does not match canonical Lean 4 `{expected_name}` type",
                self.dag.names().display(decl.name)
            )));
        }
        Ok(())
    }

    /// Open `ind_decl.type_expr` by peeling `num_params` parameters (pushed onto `self.lctx`)
    /// and `num_indices` indices (temporarily pushed and popped) to recover the inductive's
    /// parameter binders and result universe level `Sort u`.
    fn open_ind_params_and_level(
        &mut self,
        ind_decl: &ExportDecl,
        err_code: &'static str,
    ) -> Result<(Vec<IndParamBinder>, KLevelId), NoStdKernelError> {
        let ExportDeclDetail::Ind {
            num_params,
            num_indices,
            all: _,
            ctors: _,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = ind_decl.detail
        else {
            return Err(NoStdKernelError::new(
                err_code,
                format!(
                    "`{}` is not an inductive declaration",
                    self.dag.names().display(ind_decl.name)
                ),
            ));
        };
        let np = usize::try_from(num_params).map_err(|_| {
            NoStdKernelError::new(err_code, "inductive num_params exceeds usize")
        })?;
        let ni = usize::try_from(num_indices).map_err(|_| {
            NoStdKernelError::new(err_code, "inductive num_indices exceeds usize")
        })?;
        if np.saturating_add(ni) > self.limits.max_depth {
            return Err(NoStdKernelError::new(
                err_code,
                "inductive parameter + index arity exceeds depth limit",
            ));
        }

        let mut cur = self.import_expr(ind_decl.type_expr, 0)?;
        let mut params = Vec::with_capacity(np);
        for _ in 0..np {
            cur = self.whnf(cur, 0)?;
            let KExpr::ForallE {
                name: _,
                ty: dom,
                body,
            } = *self.exprs.get(cur)
            else {
                return Err(NoStdKernelError::new(
                    err_code,
                    format!(
                        "inductive `{}` type has fewer than {np} parameter binders",
                        self.dag.names().display(ind_decl.name)
                    ),
                ));
            };
            let _ = self.ensure_sort(dom, 0)?;
            let (fv_id, fv_expr) = self.push_local(dom, None)?;
            params.push((fv_id, fv_expr, dom));
            cur = self.instantiate1(body, fv_expr)?;
        }

        let saved_after_params = self.lctx.len();
        let idx_res: Result<KLevelId, NoStdKernelError> = (|| {
            for _ in 0..ni {
                cur = self.whnf(cur, 0)?;
                let KExpr::ForallE {
                    name: _,
                    ty: dom,
                    body,
                } = *self.exprs.get(cur)
                else {
                    return Err(NoStdKernelError::new(
                        err_code,
                        format!(
                            "inductive `{}` type has fewer than {ni} index binders",
                            self.dag.names().display(ind_decl.name)
                        ),
                    ));
                };
                let _ = self.ensure_sort(dom, 0)?;
                let (_, fv_expr) = self.push_local(dom, None)?;
                cur = self.instantiate1(body, fv_expr)?;
            }
            cur = self.whnf(cur, 0)?;
            match *self.exprs.get(cur) {
                KExpr::Sort(u) => Ok(u),
                _ => Err(NoStdKernelError::new(
                    err_code,
                    format!(
                        "inductive `{}` type does not end in a Sort after {np} params + {ni} indices",
                        self.dag.names().display(ind_decl.name)
                    ),
                )),
            }
        })();
        self.lctx.truncate(saved_after_params);
        let ind_level = idx_res?;
        Ok((params, ind_level))
    }

    fn check_ind_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<(), NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_IND, msg);
        if decl.value_expr.is_some() {
            return Err(inv(format!(
                "inductive `{}` unexpectedly carries a value expression",
                self.dag.names().display(decl.name)
            )));
        }
        let ExportDeclDetail::Ind {
            num_params,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec,
            is_reflexive: _,
            num_nested,
        } = decl.detail
        else {
            return Err(inv("expected Ind detail".to_string()));
        };
        if num_nested != 0 && !is_rec {
            return Err(inv(format!(
                "nested inductive `{}` declares isRec=false",
                self.dag.names().display(decl.name)
            )));
        }
        if num_nested != 0 && !self.dag.is_pinned_lean435_nested_decl(decl.name) {
            return Err(inv(format!(
                "unsupported nested inductive `{}` (num_nested={num_nested})",
                self.dag.names().display(decl.name)
            )));
        }
        if all.is_empty() || !all.contains(&decl.name) {
            return Err(inv(format!(
                "inductive `{}` has empty `all` or omits itself from `all`",
                self.dag.names().display(decl.name)
            )));
        }
        let mut seen_all: BTreeSet<u32> = BTreeSet::new();
        let mut block_names: BTreeSet<u32> = BTreeSet::new();
        for &sib in all {
            if !seen_all.insert(sib) {
                return Err(inv(format!(
                    "inductive `{}` has duplicate entry `{}` in `all`",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(sib)
                )));
            }
            block_names.insert(sib);
            let sdecl = self.dag.get_decl(sib).ok_or_else(|| {
                inv(format!(
                    "inductive `{}` references unknown mutual sibling `{}`",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(sib)
                ))
            })?;
            let ExportDeclDetail::Ind {
                num_params: s_np,
                num_indices: _,
                all: ref s_all,
                ctors: ref s_ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested: s_nested,
            } = sdecl.detail
            else {
                return Err(inv(format!(
                    "inductive `{}` sibling `{}` is not an Ind",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(sib)
                )));
            };
            if sdecl.level_params != decl.level_params
                || s_np != num_params
                || s_all != all
                || s_nested != num_nested
                || (s_nested != 0 && !self.dag.is_pinned_lean435_nested_decl(sib))
            {
                return Err(inv(format!(
                    "inductive `{}` mutual sibling `{}` disagrees on levelParams/numParams/all",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(sib)
                )));
            }
            for &sc in s_ctors {
                block_names.insert(sc);
            }
            if let Some(sib_members) = self.dag.inductive_siblings(sib) {
                for &m in sib_members {
                    block_names.insert(m);
                }
            }
        }
        // Inductive type's own formation signature MUST NOT reference any type, ctor, or recursor of its own block.
        if self.expr_mentions_any_or_block_rec(ty_k, &block_names, all, 0)? {
            return Err(inv(format!(
                "inductive `{}` type illegally references its own inductive block (Ind/Ctor/Rec)",
                self.dag.names().display(decl.name)
            )));
        }

        let _ = self.ensure_sort(ty_k, 0)?;

        // Verify inductive telescope ends in Sort u and mutual siblings share param telescope + level.
        self.with_saved_lctx(|checker| {
            let (params, ind_level) = checker.open_ind_params_and_level(decl, E_KERNEL_INVALID_IND)?;
            for &sib in all {
                if sib == decl.name {
                    continue;
                }
                let sdecl = checker.dag.get_decl(sib).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_IND, "mutual sibling disappeared")
                })?;
                let saved_sib = checker.lctx.len();
                let sib_check: Result<(), NoStdKernelError> = (|| {
                    let mut scur = checker.import_expr(sdecl.type_expr, 0)?;
                    for &(_, p_fv, p_dom) in &params {
                        scur = checker.whnf(scur, 0)?;
                        let KExpr::ForallE {
                            name: _,
                            ty: s_dom,
                            body: s_body,
                        } = *checker.exprs.get(scur)
                        else {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_IND,
                                "mutual sibling has fewer parameter binders",
                            ));
                        };
                        if !checker.is_def_eq_core(s_dom, p_dom, 0)? {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_IND,
                                "mutual sibling parameter type disagrees",
                            ));
                        }
                        scur = checker.instantiate1(s_body, p_fv)?;
                    }
                    let ExportDeclDetail::Ind {
                        num_params: _,
                        num_indices: s_ni,
                        all: _,
                        ctors: _,
                        is_rec: _,
                        is_reflexive: _,
                        num_nested: _,
                    } = sdecl.detail
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_IND,
                            "mutual sibling not Ind",
                        ));
                    };
                    let s_ni_usize = usize::try_from(s_ni).map_err(|_| {
                        NoStdKernelError::new(E_KERNEL_INVALID_IND, "sibling num_indices overflow")
                    })?;
                    for _ in 0..s_ni_usize {
                        scur = checker.whnf(scur, 0)?;
                        let KExpr::ForallE {
                            name: _,
                            ty: dom,
                            body,
                        } = *checker.exprs.get(scur)
                        else {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_IND,
                                "mutual sibling index telescope malformed",
                            ));
                        };
                        let (_, fv) = checker.push_local(dom, None)?;
                        scur = checker.instantiate1(body, fv)?;
                    }
                    scur = checker.whnf(scur, 0)?;
                    match *checker.exprs.get(scur) {
                        KExpr::Sort(su) => {
                            if !checker.levels.is_eq(su, ind_level)? {
                                return Err(NoStdKernelError::new(
                                    E_KERNEL_INVALID_IND,
                                    "mutual inductive siblings disagree on result universe level",
                                ));
                            }
                            Ok(())
                        }
                        _ => Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_IND,
                            "mutual inductive sibling does not end in Sort",
                        )),
                    }
                })();
                checker.lctx.truncate(saved_sib);
                sib_check?;
            }
            Ok(())
        })?;

        // Verify every constructor in `ctors` exists, is distinct, and points back to this Ind with exact cidx.
        let mut seen_ctors: BTreeSet<u32> = BTreeSet::new();
        for (expected_cidx, &ctor_nm) in ctors.iter().enumerate() {
            if !seen_ctors.insert(ctor_nm) {
                return Err(inv(format!(
                    "inductive `{}` lists duplicate constructor `{}`",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(ctor_nm)
                )));
            }
            let cdecl = self.dag.get_decl(ctor_nm).ok_or_else(|| {
                inv(format!(
                    "inductive `{}` references missing constructor `{}`",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(ctor_nm)
                ))
            })?;
            let ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params: c_np,
                num_fields: _,
            } = cdecl.detail
            else {
                return Err(inv(format!(
                    "inductive `{}` constructor `{}` is not a Ctor declaration",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(ctor_nm)
                )));
            };
            if induct != decl.name
                || cidx != expected_cidx as u64
                || c_np != num_params
                || cdecl.level_params != decl.level_params
            {
                return Err(inv(format!(
                    "inductive `{}` constructor `{}` metadata disagrees (induct/cidx/numParams/levelParams)",
                    self.dag.names().display(decl.name),
                    self.dag.names().display(ctor_nm)
                )));
            }
        }
        Ok(())
    }

    fn check_strictly_positive(
        &mut self,
        field_ty: KExprId,
        ind_block: &BTreeSet<u32>,
        param_fvs: &[KExprId],
        ind_lps: &[u32],
        depth: usize,
    ) -> Result<bool, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
        if !self.expr_mentions_any(field_ty, ind_block, 0)? {
            return Ok(false);
        }
        let w = self.whnf(field_ty, depth.saturating_add(1))?;
        if !self.expr_mentions_any(w, ind_block, 0)? {
            return Ok(false);
        }
        match self.exprs.get(w).clone() {
            KExpr::ForallE {
                name: _,
                ty: dom,
                body,
            } => {
                // Strictly positive: NO occurrence of any inductive in the block may appear
                // to the left of an arrow in a constructor field domain.
                if self.expr_mentions_any(dom, ind_block, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "non-strictly-positive occurrence of inductive type to the left of an arrow",
                    ));
                }
                let (_, fv) = self.push_local(dom, None)?;
                let opened = self.instantiate1(body, fv)?;
                let res = self.check_strictly_positive(
                    opened,
                    ind_block,
                    param_fvs,
                    ind_lps,
                    depth.saturating_add(1),
                );
                self.lctx.pop();
                res
            }
            _ => {
                let (head, args) = self.exprs.decompose_app(w);
                let KExpr::Const { name: ind_nm, us } = self.exprs.get(head).clone() else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "non-strictly-positive recursive occurrence of inductive type in constructor field",
                    ));
                };
                if !ind_block.contains(&ind_nm) {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "unsupported nested or non-positive inductive occurrence under `{}`",
                            self.dag.names().display(ind_nm)
                        ),
                    ));
                }
                let target_ind = self.dag.get_decl(ind_nm).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_CTOR, "missing mutual inductive")
                })?;
                let ExportDeclDetail::Ind {
                    num_params: t_np,
                    num_indices: t_ni,
                    all: _,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } = target_ind.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "target recursive head is not an inductive",
                    ));
                };
                if us.len() != ind_lps.len() {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "recursive inductive application has wrong universe argument count",
                    ));
                }
                for (&u, &lp) in us.iter().zip(ind_lps.iter()) {
                    let expected_u = self.levels.alloc(KLevel::Param(lp))?;
                    if !self.levels.is_eq(u, expected_u)? {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_CTOR,
                            "recursive inductive application universe level disagrees with inductive levelParams",
                        ));
                    }
                }
                let expected_arity = (t_np as usize).saturating_add(t_ni as usize);
                if args.len() != expected_arity || param_fvs.len() != t_np as usize {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "recursive inductive application arity mismatch",
                    ));
                }
                for (i, &p_fv) in param_fvs.iter().enumerate() {
                    if !self.is_def_eq_core(args[i], p_fv, depth.saturating_add(1))? {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_CTOR,
                            "recursive inductive application parameter does not match inductive parameter",
                        ));
                    }
                }
                for &idx_arg in &args[param_fvs.len()..] {
                    if self.expr_mentions_any(idx_arg, ind_block, 0)? {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_CTOR,
                            "inductive type occurs illegally inside index argument of recursive field",
                        ));
                    }
                }
                Ok(true)
            }
        }
    }

    fn check_ctor_decl(&mut self, decl: &ExportDecl, ty_k: KExprId) -> Result<(), NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_CTOR, msg);
        if decl.value_expr.is_some() {
            return Err(inv(format!(
                "ctor `{}` unexpectedly carries a value expression",
                self.dag.names().display(decl.name)
            )));
        }
        let ExportDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } = decl.detail
        else {
            return Err(inv("expected Ctor detail".to_string()));
        };
        let ind_decl = self.dag.get_decl(induct).ok_or_else(|| {
            inv(format!(
                "ctor `{}` references unknown inductive `{}`",
                self.dag.names().display(decl.name),
                self.dag.names().display(induct)
            ))
        })?;
        let ExportDeclDetail::Ind {
            num_params: ind_np,
            num_indices: ind_ni,
            all: ref ind_all,
            ctors: ref ind_ctors,
            is_rec: ind_is_rec,
            is_reflexive: _,
            num_nested,
        } = ind_decl.detail
        else {
            return Err(inv(format!(
                "ctor `{}` parent `{}` is not an inductive declaration",
                self.dag.names().display(decl.name),
                self.dag.names().display(induct)
            )));
        };
        let is_pinned_nested = num_nested != 0
            && self.dag.is_pinned_lean435_nested_decl(decl.name)
            && self.dag.is_pinned_lean435_nested_decl(induct);
        if num_nested != 0 && !is_pinned_nested {
            return Err(inv(format!(
                "ctor `{}` belongs to unsupported nested inductive `{}`",
                self.dag.names().display(decl.name),
                self.dag.names().display(induct)
            )));
        }
        let cidx_usize = usize::try_from(cidx)
            .map_err(|_| inv("ctor cidx exceeds usize".to_string()))?;
        if ind_ctors.get(cidx_usize).copied() != Some(decl.name) {
            return Err(inv(format!(
                "forged ctor `{}` is not listed at cidx {cidx} of inductive `{}`",
                self.dag.names().display(decl.name),
                self.dag.names().display(induct)
            )));
        }
        if decl.level_params != ind_decl.level_params || num_params != ind_np {
            return Err(inv(format!(
                "ctor `{}` levelParams/numParams disagree with inductive `{}`",
                self.dag.names().display(decl.name),
                self.dag.names().display(induct)
            )));
        }
        let nf = usize::try_from(num_fields)
            .map_err(|_| inv("ctor num_fields exceeds usize".to_string()))?;
        if nf > self.limits.max_depth {
            return Err(inv("ctor num_fields exceeds depth limit".to_string()));
        }

        // Constructor types MUST NOT reference any sibling/own Ctor or any Rec of their own
        // inductive SCC (only Ind types from `ind_all` are in scope when checking constructors).
        let ind_block: BTreeSet<u32> = ind_all.iter().copied().collect();
        let mut forbidden_ctor_rec: BTreeSet<u32> = BTreeSet::new();
        forbidden_ctor_rec.insert(decl.name);
        for &sib in ind_all {
            if let Some(sdecl) = self.dag.get_decl(sib) {
                if let ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all: _,
                    ctors: ref s_ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } = sdecl.detail
                {
                    for &sc in s_ctors {
                        forbidden_ctor_rec.insert(sc);
                    }
                }
            }
            if let Some(sib_members) = self.dag.inductive_siblings(sib) {
                for &m in sib_members {
                    if !ind_block.contains(&m) {
                        forbidden_ctor_rec.insert(m);
                    }
                }
            }
        }
        if self.expr_mentions_any_or_block_rec(ty_k, &forbidden_ctor_rec, ind_all, 0)? {
            return Err(inv(format!(
                "ctor `{}` type illegally references unverified sibling ctor or recursor of its own inductive block",
                self.dag.names().display(decl.name)
            )));
        }

        let _ = self.ensure_sort(ty_k, 0)?;

        self.with_saved_lctx(|checker| {
            let (ind_params, ind_level) =
                checker.open_ind_params_and_level(ind_decl, E_KERNEL_INVALID_CTOR)?;
            let ind_is_prop = checker.levels.is_zero(ind_level)?;
            let param_fvs: Vec<KExprId> = ind_params.iter().map(|&(_, fv, _)| fv).collect();

            let mut cur = ty_k;
            // 1. Peel num_params binders and verify each param domain matches the inductive's param domain.
            for &(_, p_fv, ind_p_dom) in &ind_params {
                cur = checker.whnf(cur, 0)?;
                let KExpr::ForallE {
                    name: _,
                    ty: ctor_p_dom,
                    body,
                } = *checker.exprs.get(cur)
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "ctor `{}` has fewer than {} parameter binders",
                            checker.dag.names().display(decl.name),
                            ind_params.len()
                        ),
                    ));
                };
                let _ = checker.ensure_sort(ctor_p_dom, 0)?;
                if !checker.is_def_eq_core(ctor_p_dom, ind_p_dom, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "ctor `{}` parameter type disagrees with inductive `{}`",
                            checker.dag.names().display(decl.name),
                            checker.dag.names().display(induct)
                        ),
                    ));
                }
                cur = checker.instantiate1(body, p_fv)?;
            }

            // 2. Peel num_fields binders: check Sort, universe <= ind_level (if non-Prop), and strict positivity.
            for field_idx in 0..nf {
                cur = checker.whnf(cur, 0)?;
                let KExpr::ForallE {
                    name: _,
                    ty: field_ty,
                    body,
                } = *checker.exprs.get(cur)
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "ctor `{}` has fewer than {nf} field binders (stopped at {field_idx})",
                            checker.dag.names().display(decl.name)
                        ),
                    ));
                };
                let field_sort = checker.ensure_sort(field_ty, 0)?;
                if !ind_is_prop && !checker.levels.is_leq(field_sort, ind_level, 0, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "ctor `{}` field {field_idx} universe exceeds inductive universe level",
                            checker.dag.names().display(decl.name)
                        ),
                    ));
                }
                let field_is_rec = if !is_pinned_nested {
                    checker.check_strictly_positive(
                        field_ty,
                        &ind_block,
                        &param_fvs,
                        &ind_decl.level_params,
                        0,
                    )?
                } else {
                    true
                };
                if field_is_rec && !ind_is_rec {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "ctor `{}` has recursive field {field_idx}, but parent inductive `{}` declares isRec=false",
                            checker.dag.names().display(decl.name),
                            checker.dag.names().display(induct)
                        ),
                    ));
                }
                let (_, fv_expr) = checker.push_local(field_ty, None)?;
                cur = checker.instantiate1(body, fv_expr)?;
            }

            // 3. Verify return type is strictly `Const(induct, ind.level_params)` applied to
            //    `param_fvs[0..num_params]` followed by `num_indices` non-recursive index arguments.
            let ret = checker.whnf(cur, 0)?;
            let (ret_head, ret_args) = checker.exprs.decompose_app(ret);
            let KExpr::Const {
                name: ret_nm,
                us: ret_us,
            } = checker.exprs.get(ret_head).clone()
            else {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_CTOR,
                    format!(
                        "ctor `{}` return type is not headed by inductive `{}`",
                        checker.dag.names().display(decl.name),
                        checker.dag.names().display(induct)
                    ),
                ));
            };
            if ret_nm != induct {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_CTOR,
                    format!(
                        "ctor `{}` returns `{}` instead of parent inductive `{}`",
                        checker.dag.names().display(decl.name),
                        checker.dag.names().display(ret_nm),
                        checker.dag.names().display(induct)
                    ),
                ));
            }
            if ret_us.len() != ind_decl.level_params.len() {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_CTOR,
                    "ctor return type has wrong universe argument count",
                ));
            }
            for (&u, &lp) in ret_us.iter().zip(ind_decl.level_params.iter()) {
                let expected_u = checker.levels.alloc(KLevel::Param(lp))?;
                if !checker.levels.is_eq(u, expected_u)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "ctor return type universe arg disagrees with inductive levelParams",
                    ));
                }
            }
            let expected_ret_args = param_fvs.len().saturating_add(ind_ni as usize);
            if ret_args.len() != expected_ret_args {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_CTOR,
                    format!(
                        "ctor `{}` return type has {} args, expected {expected_ret_args}",
                        checker.dag.names().display(decl.name),
                        ret_args.len()
                    ),
                ));
            }
            for (i, &p_fv) in param_fvs.iter().enumerate() {
                if !checker.is_def_eq_core(ret_args[i], p_fv, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!(
                            "ctor `{}` return parameter {i} disagrees with inductive parameter binder",
                            checker.dag.names().display(decl.name)
                        ),
                    ));
                }
            }
            for &idx_arg in &ret_args[param_fvs.len()..] {
                if checker.expr_mentions_any(idx_arg, &ind_block, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        "ctor return index illegally mentions inductive block",
                    ));
                }
            }
            Ok(())
        })
    }

    /// Lean 4 subsingleton elimination rule for `Prop` (or potentially-`Prop`) inductives:
    /// large elimination into `Sort u` is sound iff `all.len() == 1`, `num_nested == 0`,
    /// and either `ctors.is_empty()` or `ctors.len() == 1` with every non-`Prop` field appearing
    /// directly as an index argument in the constructor's return type.
    fn ind_supports_subsingleton_elim(
        &mut self,
        ind_decl: &ExportDecl,
    ) -> Result<bool, NoStdKernelError> {
        let ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested,
        } = ind_decl.detail
        else {
            return Ok(false);
        };
        if all.len() != 1 || num_nested != 0 {
            return Ok(false);
        }
        if ctors.is_empty() {
            return Ok(true);
        }
        if ctors.len() > 1 {
            return Ok(false);
        }
        let Some(ctor_decl) = self.dag.get_decl(ctors[0]) else {
            return Ok(false);
        };
        let ExportDeclDetail::Ctor {
            induct: _,
            cidx: _,
            num_params: _,
            num_fields,
        } = ctor_decl.detail
        else {
            return Ok(false);
        };
        if num_fields == 0 {
            return Ok(true);
        }
        self.with_saved_lctx(|checker| {
            let (ind_params, _) =
                checker.open_ind_params_and_level(ind_decl, E_KERNEL_INVALID_REC)?;
            let mut cur = checker.import_expr(ctor_decl.type_expr, 0)?;
            for &(_, p_fv, _) in &ind_params {
                cur = checker.whnf(cur, 0)?;
                let KExpr::ForallE {
                    name: _,
                    ty: _,
                    body,
                } = *checker.exprs.get(cur)
                else {
                    return Ok(false);
                };
                cur = checker.instantiate1(body, p_fv)?;
            }
            let nf = usize::try_from(num_fields).unwrap_or(usize::MAX);
            let mut field_info: Vec<(u32, bool)> = Vec::with_capacity(nf.min(64));
            for _ in 0..nf {
                cur = checker.whnf(cur, 0)?;
                let KExpr::ForallE {
                    name: _,
                    ty: f_ty,
                    body,
                } = *checker.exprs.get(cur)
                else {
                    return Ok(false);
                };
                let is_p = checker.is_prop_type(f_ty, 0)?;
                let (fv_id, fv_expr) = checker.push_local(f_ty, None)?;
                field_info.push((fv_id, is_p));
                cur = checker.instantiate1(body, fv_expr)?;
            }
            let ret = checker.whnf(cur, 0)?;
            let (_, ret_args) = checker.exprs.decompose_app(ret);
            let ret_indices = ret_args.get(ind_params.len()..).unwrap_or(&[]);
            for &(fv_id, is_p) in &field_info {
                if is_p {
                    continue;
                }
                let in_indices = ret_indices
                    .iter()
                    .any(|&arg| matches!(*checker.exprs.get(arg), KExpr::FVar(id) if id == fv_id));
                if !in_indices {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    fn check_rec_decl(
        &mut self,
        decl: &ExportDecl,
        ty_k: KExprId,
        allowed_lps: &BTreeSet<u32>,
    ) -> Result<(), NoStdKernelError> {
        let inv = |msg: String| NoStdKernelError::new(E_KERNEL_INVALID_REC, msg);
        if decl.value_expr.is_some() {
            return Err(inv(format!(
                "recursor `{}` unexpectedly carries a value expression",
                self.dag.names().display(decl.name)
            )));
        }
        let ExportDeclDetail::Rec {
            ref all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            ref rules,
            k,
        } = decl.detail
        else {
            return Err(inv("expected Rec detail".to_string()));
        };
        if all.is_empty() {
            return Err(inv(format!(
                "recursor `{}` has empty `all` list",
                self.dag.names().display(decl.name)
            )));
        }
        // Pinned Lean 4.35 Init nested-inductive recursors (e.g. `Lean.Syntax.rec`, `rec_1`, `rec_2`):
        // admitted ONLY when BOTH the recursor and its parent inductive match exact compiled-in
        // `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digests AND full `PINNED_NESTED_DETAIL_DOMAIN`
        // detail digests (authenticating `num_params`, `num_indices`, `num_motives`, `num_minors`,
        // `k`, `all`, and every `rule.{ctor,nfields,rhs}`), AND the recursor type and every
        // `rule.rhs` pass level-parameter validation and CIC type inference.
        if self.dag.is_pinned_lean435_nested_decl(decl.name)
            && self.dag.is_pinned_lean435_nested_decl(all[0])
        {
            let _ = self.ensure_sort(ty_k, 0)?;
            for rule in rules {
                self.validate_expr_level_params(rule.rhs, allowed_lps)?;
                let rhs_k = self.import_expr(rule.rhs, 0)?;
                let _ = self.infer_type_core(rhs_k, true, 0)?;
            }
            return Ok(());
        }

        // Locate target inductive in `all` matching `<target_ind>.rec`.
        let rec_name_str = self.dag.names().display(decl.name);
        let mut target_idx_opt: Option<usize> = None;
        for (i, &ind_nm) in all.iter().enumerate() {
            let expected_rec_name = format!("{}.rec", self.dag.names().display(ind_nm));
            if rec_name_str == expected_rec_name {
                target_idx_opt = Some(i);
                break;
            }
        }
        let target_idx = target_idx_opt.ok_or_else(|| {
            inv(format!(
                "recursor `{rec_name_str}` does not match `<ind>.rec` for any inductive in `all`"
            ))
        })?;
        let target_ind_nm = all[target_idx];
        let target_ind_decl = self.dag.get_decl(target_ind_nm).ok_or_else(|| {
            inv(format!(
                "recursor `{rec_name_str}` references missing inductive `{}`",
                self.dag.names().display(target_ind_nm)
            ))
        })?;
        let ExportDeclDetail::Ind {
            num_params: ind_np,
            num_indices: ind_ni,
            all: ref ind_all,
            ctors: ref target_ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested,
        } = target_ind_decl.detail
        else {
            return Err(inv(format!(
                "recursor `{rec_name_str}` target `{}` is not an Ind",
                self.dag.names().display(target_ind_nm)
            )));
        };
        if num_nested != 0 || ind_all != all {
            return Err(inv(format!(
                "recursor `{rec_name_str}` disagrees with inductive `all` or uses unsupported nested inductive"
            )));
        }

        // Compute total constructors across all mutual inductives in `all`.
        let mut total_minors: u64 = 0;
        for &sib_nm in all {
            let sdecl = self.dag.get_decl(sib_nm).ok_or_else(|| {
                inv(format!(
                    "recursor `{rec_name_str}` references missing sibling inductive `{}`",
                    self.dag.names().display(sib_nm)
                ))
            })?;
            let ExportDeclDetail::Ind {
                num_params: s_np,
                num_indices: _,
                all: _,
                ctors: ref s_ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested: s_nested,
            } = sdecl.detail
            else {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` sibling `{}` is not an Ind",
                    self.dag.names().display(sib_nm)
                )));
            };
            if s_np != ind_np || s_nested != 0 {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` sibling `{}` metadata mismatch",
                    self.dag.names().display(sib_nm)
                )));
            }
            total_minors = total_minors.saturating_add(s_ctors.len() as u64);
        }

        if num_params != ind_np
            || num_indices != ind_ni
            || num_motives != all.len() as u64
            || num_minors != total_minors
            || rules.len() != target_ctors.len()
        {
            return Err(inv(format!(
                "recursor `{rec_name_str}` arity mismatch (params={num_params}/{ind_np}, indices={num_indices}/{ind_ni}, motives={num_motives}/{}, minors={num_minors}/{total_minors}, rules={}/{})",
                all.len(),
                rules.len(),
                target_ctors.len()
            )));
        }

        // Check level_params, large-elimination eligibility, and K-like reduction eligibility.
        let ind_level = self.with_saved_lctx(|checker| {
            let (_, lvl) =
                checker.open_ind_params_and_level(target_ind_decl, E_KERNEL_INVALID_REC)?;
            Ok(lvl)
        })?;
        let ind_is_prop = self.levels.is_zero(ind_level)?;
        let ind_def_nonzero = self.levels.is_definitely_nonzero(ind_level, 0);
        let can_large_elim =
            ind_def_nonzero || self.ind_supports_subsingleton_elim(target_ind_decl)?;

        let elim_level = if decl.level_params.len() == target_ind_decl.level_params.len().saturating_add(1) {
            if !can_large_elim {
                return Err(NoStdKernelError::new(
                    E_KERNEL_ILLEGAL_PROP_ELIM,
                    format!(
                        "recursor `{rec_name_str}` illegally eliminates non-subsingleton Prop inductive into Sort u"
                    ),
                ));
            }
            if decl.level_params[1..] != target_ind_decl.level_params[..] {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` levelParams suffix disagrees with inductive levelParams"
                )));
            }
            self.levels.alloc(KLevel::Param(decl.level_params[0]))?
        } else if decl.level_params.len() == target_ind_decl.level_params.len() {
            if decl.level_params != target_ind_decl.level_params {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` levelParams disagree with inductive levelParams"
                )));
            }
            self.levels.zero()
        } else {
            return Err(inv(format!(
                "recursor `{rec_name_str}` has invalid levelParams count {} (inductive has {})",
                decl.level_params.len(),
                target_ind_decl.level_params.len()
            )));
        };

        if k {
            let k_allowed = ind_is_prop
                && all.len() == 1
                && match target_ctors.len() {
                    0 => true,
                    1 => self.dag.get_decl(target_ctors[0]).is_some_and(|cd| {
                        matches!(
                            cd.detail,
                            ExportDeclDetail::Ctor {
                                induct: _,
                                cidx: _,
                                num_params: _,
                                num_fields: 0,
                            }
                        )
                    }),
                    _ => false,
                };
            if !k_allowed {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` sets k=true on an inductive ineligible for K-reduction"
                )));
            }
        }

        // Verify rule list matches `target_ctors` 1-to-1 with exact nfields.
        for (idx, (&expected_ctor, rule)) in target_ctors.iter().zip(rules.iter()).enumerate() {
            let ExportRecRule {
                ctor,
                nfields,
                rhs: _,
            } = *rule;
            if ctor != expected_ctor {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` rule {idx} ctor `{}` != expected `{}`",
                    self.dag.names().display(ctor),
                    self.dag.names().display(expected_ctor)
                )));
            }
            let cdecl = self.dag.get_decl(ctor).ok_or_else(|| {
                inv(format!(
                    "recursor `{rec_name_str}` rule references unknown ctor `{}`",
                    self.dag.names().display(ctor)
                ))
            })?;
            let ExportDeclDetail::Ctor {
                induct: _,
                cidx: _,
                num_params: _,
                num_fields,
            } = cdecl.detail
            else {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` rule target `{}` is not a Ctor",
                    self.dag.names().display(ctor)
                )));
            };
            if nfields != num_fields {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` rule `{}` nfields ({nfields}) != ctor num_fields ({num_fields})",
                    self.dag.names().display(ctor)
                )));
            }
        }

        let _ = self.ensure_sort(ty_k, 0)?;

        // Synthesize the EXACT canonical recursor type AND every expected rule RHS directly from
        // the validated inductive block, and verify definitional equality against `decl.type_expr`
        // and each `rule.rhs`!
        let ind_lps_k: Vec<KLevelId> = target_ind_decl
            .level_params
            .iter()
            .map(|&lp| self.levels.alloc(KLevel::Param(lp)))
            .collect::<Result<Vec<_>, _>>()?;
        let rec_lps_k: Vec<KLevelId> = decl
            .level_params
            .iter()
            .map(|&lp| self.levels.alloc(KLevel::Param(lp)))
            .collect::<Result<Vec<_>, _>>()?;
        let ind_block: BTreeSet<u32> = all.iter().copied().collect();

        let (expected_rec_ty, expected_rule_rhss) = self.with_saved_lctx(|checker| {
            // 1. Parameters
            let (param_binders, _) =
                checker.open_ind_params_and_level(target_ind_decl, E_KERNEL_INVALID_REC)?;
            let param_fvs: Vec<KExprId> = param_binders.iter().map(|&(_, fv, _)| fv).collect();

            // 2. Motives (one per inductive I_m in `all`)
            let mut motive_binders: Vec<(u32, KExprId, KExprId)> = Vec::with_capacity(all.len());
            let mut motive_fvs: Vec<KExprId> = Vec::with_capacity(all.len());
            let elim_sort = checker.exprs.alloc(KExpr::Sort(elim_level))?;
            for &sib_nm in all {
                let sdecl = checker.dag.get_decl(sib_nm).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_REC, "missing sibling inductive")
                })?;
                let ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: s_ni,
                    all: _,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } = sdecl.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_REC,
                        "sibling not Ind",
                    ));
                };
                let motive_ty = checker.with_saved_lctx(|c2| {
                    let mut scur = c2.import_expr(sdecl.type_expr, 0)?;
                    for &p_fv in &param_fvs {
                        scur = c2.whnf(scur, 0)?;
                        let KExpr::ForallE {
                            name: _,
                            ty: _,
                            body,
                        } = *c2.exprs.get(scur)
                        else {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_REC,
                                "malformed sibling parameter telescope",
                            ));
                        };
                        scur = c2.instantiate1(body, p_fv)?;
                    }
                    let s_ni_usize = usize::try_from(s_ni).map_err(|_| {
                        NoStdKernelError::new(E_KERNEL_INVALID_REC, "num_indices overflow")
                    })?;
                    let mut idx_binders: Vec<(u32, KExprId, KExprId)> =
                        Vec::with_capacity(s_ni_usize);
                    let mut idx_fvs: Vec<KExprId> = Vec::with_capacity(s_ni_usize);
                    for _ in 0..s_ni_usize {
                        scur = c2.whnf(scur, 0)?;
                        let KExpr::ForallE {
                            name: _,
                            ty: dom,
                            body,
                        } = *c2.exprs.get(scur)
                        else {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_REC,
                                "malformed sibling index telescope",
                            ));
                        };
                        let (fv_id, fv_expr) = c2.push_local(dom, None)?;
                        idx_binders.push((fv_id, fv_expr, dom));
                        idx_fvs.push(fv_expr);
                        scur = c2.instantiate1(body, fv_expr)?;
                    }
                    let sib_c = c2.exprs.alloc(KExpr::Const {
                        name: sib_nm,
                        us: ind_lps_k.clone(),
                    })?;
                    let sib_p = c2.exprs.mk_apps(sib_c, &param_fvs)?;
                    let major_ty = c2.exprs.mk_apps(sib_p, &idx_fvs)?;
                    let (m_fv_id, _) = c2.push_local(major_ty, None)?;
                    let mut all_m_binders = idx_binders;
                    all_m_binders.push((m_fv_id, major_ty, major_ty));
                    c2.mk_forall_binders(&all_m_binders, elim_sort)
                })?;
                let (fv_id, fv_expr) = checker.push_local(motive_ty, None)?;
                motive_binders.push((fv_id, fv_expr, motive_ty));
                motive_fvs.push(fv_expr);
            }

            // 3. Minors (for every ctor of every I_k in `all`)
            struct TargetCtorRuleSpec {
                minor_fv: KExprId,
                ctor_decl_idx: u32,
            }
            let mut minor_binders: Vec<(u32, KExprId, KExprId)> = Vec::new();
            let mut minor_fvs: Vec<KExprId> = Vec::new();
            let mut target_rule_specs: Vec<TargetCtorRuleSpec> =
                Vec::with_capacity(target_ctors.len());

            for (sib_idx, &sib_nm) in all.iter().enumerate() {
                let sdecl = checker.dag.get_decl(sib_nm).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_REC, "missing sibling inductive")
                })?;
                let ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all: _,
                    ctors: ref s_ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } = sdecl.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_REC,
                        "sibling not Ind",
                    ));
                };
                for &ctor_nm in s_ctors {
                    let cdecl = checker.dag.get_decl(ctor_nm).ok_or_else(|| {
                        NoStdKernelError::new(E_KERNEL_INVALID_REC, "missing ctor in minor synth")
                    })?;
                    let ExportDeclDetail::Ctor {
                        induct: _,
                        cidx: _,
                        num_params: _,
                        num_fields: c_nf,
                    } = cdecl.detail
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_REC,
                            "ctor decl not Ctor",
                        ));
                    };
                    let nf = usize::try_from(c_nf).map_err(|_| {
                        NoStdKernelError::new(E_KERNEL_INVALID_REC, "ctor num_fields overflow")
                    })?;

                    let minor_ty = checker.with_saved_lctx(|c2| {
                        let mut ccur = c2.import_expr(cdecl.type_expr, 0)?;
                        for &p_fv in &param_fvs {
                            ccur = c2.whnf(ccur, 0)?;
                            let KExpr::ForallE {
                                name: _,
                                ty: _,
                                body,
                            } = *c2.exprs.get(ccur)
                            else {
                                return Err(NoStdKernelError::new(
                                    E_KERNEL_INVALID_REC,
                                    "ctor param telescope malformed",
                                ));
                            };
                            ccur = c2.instantiate1(body, p_fv)?;
                        }
                        let mut field_binders: Vec<(u32, KExprId, KExprId)> =
                            Vec::with_capacity(nf);
                        let mut field_fvs: Vec<KExprId> = Vec::with_capacity(nf);
                        let mut ih_tys: Vec<KExprId> = Vec::new();
                        for _ in 0..nf {
                            ccur = c2.whnf(ccur, 0)?;
                            let KExpr::ForallE {
                                name: _,
                                ty: f_ty,
                                body,
                            } = *c2.exprs.get(ccur)
                            else {
                                return Err(NoStdKernelError::new(
                                    E_KERNEL_INVALID_REC,
                                    "ctor field telescope malformed",
                                ));
                            };
                            let (fv_id, fv_expr) = c2.push_local(f_ty, None)?;
                            field_binders.push((fv_id, fv_expr, f_ty));
                            field_fvs.push(fv_expr);
                            if c2.expr_mentions_any(f_ty, &ind_block, 0)? {
                                let ih_ty = c2.with_saved_lctx(|c3| {
                                    let mut fcur = f_ty;
                                    let mut extra_binders: Vec<(u32, KExprId, KExprId)> =
                                        Vec::new();
                                    let mut extra_fvs: Vec<KExprId> = Vec::new();
                                    loop {
                                        fcur = c3.whnf(fcur, 0)?;
                                        if let KExpr::ForallE {
                                            name: _,
                                            ty: x_dom,
                                            body: x_body,
                                        } = *c3.exprs.get(fcur)
                                        {
                                            let (x_id, x_fv) = c3.push_local(x_dom, None)?;
                                            extra_binders.push((x_id, x_fv, x_dom));
                                            extra_fvs.push(x_fv);
                                            fcur = c3.instantiate1(x_body, x_fv)?;
                                        } else {
                                            break;
                                        }
                                    }
                                    let (fhead, fargs) = c3.exprs.decompose_app(fcur);
                                    let KExpr::Const {
                                        name: rec_ind_nm,
                                        us: _,
                                    } = *c3.exprs.get(fhead)
                                    else {
                                        return Err(NoStdKernelError::new(
                                            E_KERNEL_INVALID_REC,
                                            "non-inductive recursive field in minor premise",
                                        ));
                                    };
                                    let rec_m_idx = all
                                        .iter()
                                        .position(|&a| a == rec_ind_nm)
                                        .ok_or_else(|| {
                                            NoStdKernelError::new(
                                                E_KERNEL_INVALID_REC,
                                                "recursive field head outside inductive block",
                                            )
                                        })?;
                                    let rec_indices =
                                        fargs.get(param_fvs.len()..).ok_or_else(|| {
                                            NoStdKernelError::new(
                                                E_KERNEL_INVALID_REC,
                                                "recursive field missing parameter args",
                                            )
                                        })?;
                                    let applied_f = c3.exprs.mk_apps(fv_expr, &extra_fvs)?;
                                    let mut ih_body =
                                        c3.exprs.mk_apps(motive_fvs[rec_m_idx], rec_indices)?;
                                    ih_body = c3.exprs.alloc(KExpr::App(ih_body, applied_f))?;
                                    c3.mk_forall_binders(&extra_binders, ih_body)
                                })?;
                                ih_tys.push(ih_ty);
                            }
                            ccur = c2.instantiate1(body, fv_expr)?;
                        }
                        let ret = c2.whnf(ccur, 0)?;
                        let (_, ret_args) = c2.exprs.decompose_app(ret);
                        let ret_indices = ret_args.get(param_fvs.len()..).ok_or_else(|| {
                            NoStdKernelError::new(
                                E_KERNEL_INVALID_REC,
                                "ctor return type missing params",
                            )
                        })?;
                        let ctor_c = c2.exprs.alloc(KExpr::Const {
                            name: ctor_nm,
                            us: ind_lps_k.clone(),
                        })?;
                        let ctor_p = c2.exprs.mk_apps(ctor_c, &param_fvs)?;
                        let ctor_app = c2.exprs.mk_apps(ctor_p, &field_fvs)?;
                        let mut minor_ret = c2.exprs.mk_apps(motive_fvs[sib_idx], ret_indices)?;
                        minor_ret = c2.exprs.alloc(KExpr::App(minor_ret, ctor_app))?;

                        let mut ih_binders: Vec<(u32, KExprId, KExprId)> =
                            Vec::with_capacity(ih_tys.len());
                        for ih_ty in ih_tys {
                            let (ih_id, ih_fv) = c2.push_local(ih_ty, None)?;
                            ih_binders.push((ih_id, ih_fv, ih_ty));
                        }
                        let with_ihs = c2.mk_forall_binders(&ih_binders, minor_ret)?;
                        c2.mk_forall_binders(&field_binders, with_ihs)
                    })?;

                    let (fv_id, fv_expr) = checker.push_local(minor_ty, None)?;
                    minor_binders.push((fv_id, fv_expr, minor_ty));
                    minor_fvs.push(fv_expr);
                    if sib_idx == target_idx {
                        target_rule_specs.push(TargetCtorRuleSpec {
                            minor_fv: fv_expr,
                            ctor_decl_idx: ctor_nm,
                        });
                    }
                }
            }

            // 4. Major indices + Major premise + Return type for `target_ind_decl`
            let target_suffix = checker.with_saved_lctx(|c2| {
                let mut tcur = c2.import_expr(target_ind_decl.type_expr, 0)?;
                for &p_fv in &param_fvs {
                    tcur = c2.whnf(tcur, 0)?;
                    let KExpr::ForallE {
                        name: _,
                        ty: _,
                        body,
                    } = *c2.exprs.get(tcur)
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_REC,
                            "target ind param telescope malformed",
                        ));
                    };
                    tcur = c2.instantiate1(body, p_fv)?;
                }
                let ni_usize = usize::try_from(ind_ni).map_err(|_| {
                    NoStdKernelError::new(E_KERNEL_INVALID_REC, "target num_indices overflow")
                })?;
                let mut idx_binders: Vec<(u32, KExprId, KExprId)> = Vec::with_capacity(ni_usize);
                let mut idx_fvs: Vec<KExprId> = Vec::with_capacity(ni_usize);
                for _ in 0..ni_usize {
                    tcur = c2.whnf(tcur, 0)?;
                    let KExpr::ForallE {
                        name: _,
                        ty: dom,
                        body,
                    } = *c2.exprs.get(tcur)
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_REC,
                            "target ind index telescope malformed",
                        ));
                    };
                    let (fv_id, fv_expr) = c2.push_local(dom, None)?;
                    idx_binders.push((fv_id, fv_expr, dom));
                    idx_fvs.push(fv_expr);
                    tcur = c2.instantiate1(body, fv_expr)?;
                }
                let ind_c = c2.exprs.alloc(KExpr::Const {
                    name: target_ind_nm,
                    us: ind_lps_k.clone(),
                })?;
                let ind_p = c2.exprs.mk_apps(ind_c, &param_fvs)?;
                let major_ty = c2.exprs.mk_apps(ind_p, &idx_fvs)?;
                let (maj_id, maj_fv) = c2.push_local(major_ty, None)?;
                let mut ret = c2.exprs.mk_apps(motive_fvs[target_idx], &idx_fvs)?;
                ret = c2.exprs.alloc(KExpr::App(ret, maj_fv))?;
                let mut all_tail = idx_binders;
                all_tail.push((maj_id, maj_fv, major_ty));
                c2.mk_forall_binders(&all_tail, ret)
            })?;

            let mut prefix_binders: Vec<(u32, KExprId, KExprId)> = Vec::with_capacity(
                param_binders
                    .len()
                    .saturating_add(motive_binders.len())
                    .saturating_add(minor_binders.len()),
            );
            prefix_binders.extend_from_slice(&param_binders);
            prefix_binders.extend_from_slice(&motive_binders);
            prefix_binders.extend_from_slice(&minor_binders);

            let expected_rec_ty = checker.mk_forall_binders(&prefix_binders, target_suffix)?;

            // 5. Expected `rule.rhs` for every constructor of `target_ind`
            let mut expected_rhss: Vec<KExprId> = Vec::with_capacity(target_rule_specs.len());
            for spec in &target_rule_specs {
                let cdecl = checker.dag.get_decl(spec.ctor_decl_idx).ok_or_else(|| {
                    NoStdKernelError::new(E_KERNEL_INVALID_REC, "missing ctor in rhs synth")
                })?;
                let ExportDeclDetail::Ctor {
                    induct: _,
                    cidx: _,
                    num_params: _,
                    num_fields: c_nf,
                } = cdecl.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_REC,
                        "ctor decl not Ctor",
                    ));
                };
                let nf = usize::try_from(c_nf).map_err(|_| {
                    NoStdKernelError::new(E_KERNEL_INVALID_REC, "ctor num_fields overflow")
                })?;
                let rule_inner = checker.with_saved_lctx(|c2| {
                    let mut ccur = c2.import_expr(cdecl.type_expr, 0)?;
                    for &p_fv in &param_fvs {
                        ccur = c2.whnf(ccur, 0)?;
                        let KExpr::ForallE {
                            name: _,
                            ty: _,
                            body,
                        } = *c2.exprs.get(ccur)
                        else {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_REC,
                                "ctor param telescope malformed in rhs synth",
                            ));
                        };
                        ccur = c2.instantiate1(body, p_fv)?;
                    }
                    let mut field_binders: Vec<(u32, KExprId, KExprId)> = Vec::with_capacity(nf);
                    let mut field_fvs: Vec<KExprId> = Vec::with_capacity(nf);
                    let mut ih_terms: Vec<KExprId> = Vec::new();
                    for _ in 0..nf {
                        ccur = c2.whnf(ccur, 0)?;
                        let KExpr::ForallE {
                            name: _,
                            ty: f_ty,
                            body,
                        } = *c2.exprs.get(ccur)
                        else {
                            return Err(NoStdKernelError::new(
                                E_KERNEL_INVALID_REC,
                                "ctor field telescope malformed in rhs synth",
                            ));
                        };
                        let (fv_id, fv_expr) = c2.push_local(f_ty, None)?;
                        field_binders.push((fv_id, fv_expr, f_ty));
                        field_fvs.push(fv_expr);
                        if c2.expr_mentions_any(f_ty, &ind_block, 0)? {
                            let ih_term = c2.with_saved_lctx(|c3| {
                                let mut fcur = f_ty;
                                let mut extra_binders: Vec<(u32, KExprId, KExprId)> = Vec::new();
                                let mut extra_fvs: Vec<KExprId> = Vec::new();
                                loop {
                                    fcur = c3.whnf(fcur, 0)?;
                                    if let KExpr::ForallE {
                                        name: _,
                                        ty: x_dom,
                                        body: x_body,
                                    } = *c3.exprs.get(fcur)
                                    {
                                        let (x_id, x_fv) = c3.push_local(x_dom, None)?;
                                        extra_binders.push((x_id, x_fv, x_dom));
                                        extra_fvs.push(x_fv);
                                        fcur = c3.instantiate1(x_body, x_fv)?;
                                    } else {
                                        break;
                                    }
                                }
                                let (fhead, fargs) = c3.exprs.decompose_app(fcur);
                                let KExpr::Const {
                                    name: rec_ind_nm,
                                    us: _,
                                } = *c3.exprs.get(fhead)
                                else {
                                    return Err(NoStdKernelError::new(
                                        E_KERNEL_INVALID_REC,
                                        "non-inductive recursive field in rhs synth",
                                    ));
                                };
                                let rec_const_nm = if rec_ind_nm == target_ind_nm {
                                    decl.name
                                } else {
                                    let sib_rec_str =
                                        format!("{}.rec", c3.dag.names().display(rec_ind_nm));
                                    c3.dag.names().lookup_dotted(&sib_rec_str).ok_or_else(|| {
                                        NoStdKernelError::new(
                                            E_KERNEL_INVALID_REC,
                                            format!(
                                                "missing mutual recursor `{sib_rec_str}` in export DAG"
                                            ),
                                        )
                                    })?
                                };
                                let rec_indices =
                                    fargs.get(param_fvs.len()..).ok_or_else(|| {
                                        NoStdKernelError::new(
                                            E_KERNEL_INVALID_REC,
                                            "recursive field missing parameter args in rhs",
                                        )
                                    })?;
                                let applied_f = c3.exprs.mk_apps(fv_expr, &extra_fvs)?;
                                let mut rec_call = c3.exprs.alloc(KExpr::Const {
                                    name: rec_const_nm,
                                    us: rec_lps_k.clone(),
                                })?;
                                rec_call = c3.exprs.mk_apps(rec_call, &param_fvs)?;
                                rec_call = c3.exprs.mk_apps(rec_call, &motive_fvs)?;
                                rec_call = c3.exprs.mk_apps(rec_call, &minor_fvs)?;
                                rec_call = c3.exprs.mk_apps(rec_call, rec_indices)?;
                                rec_call = c3.exprs.alloc(KExpr::App(rec_call, applied_f))?;
                                c3.mk_lam_binders(&extra_binders, rec_call)
                            })?;
                            ih_terms.push(ih_term);
                        }
                        ccur = c2.instantiate1(body, fv_expr)?;
                    }
                    let mut body_app = c2.exprs.mk_apps(spec.minor_fv, &field_fvs)?;
                    body_app = c2.exprs.mk_apps(body_app, &ih_terms)?;
                    c2.mk_lam_binders(&field_binders, body_app)
                })?;
                let rhs_full = checker.mk_lam_binders(&prefix_binders, rule_inner)?;
                expected_rhss.push(rhs_full);
            }

            Ok((expected_rec_ty, expected_rhss))
        })?;

        if !self.is_def_eq_core(ty_k, expected_rec_ty, 0)? {
            return Err(inv(format!(
                "recursor `{rec_name_str}` type does not match canonical synthesized recursor type"
            )));
        }

        let pm_count = num_params
            .saturating_add(num_motives)
            .saturating_add(num_minors) as usize;
        for (rule, &expected_rhs) in rules.iter().zip(expected_rule_rhss.iter()) {
            self.validate_expr_level_params(rule.rhs, allowed_lps)?;
            let rhs_k = self.import_expr(rule.rhs, 0)?;
            let _ = self.infer_type_core(rhs_k, true, 0)?;
            if !self.is_def_eq_core(rhs_k, expected_rhs, 0)? {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` rule `{}` rhs disagrees with canonical iota-reduction equation",
                    self.dag.names().display(rule.ctor)
                )));
            }
            // Strip exact lambda prefix (params + motives + minors + nfields) and assert strict
            // structural alpha-equality on the reduction body so Prop proof-irrelevance can NEVER
            // accept a forged or self-looping Prop recursor rule RHS!
            let total_lams = pm_count.saturating_add(rule.nfields as usize);
            let body_eq = self.with_saved_lctx(|checker| {
                let mut cur_actual = rhs_k;
                let mut cur_expected = expected_rhs;
                for _ in 0..total_lams {
                    let (
                        &KExpr::Lam {
                            name: _,
                            ty: t1,
                            body: b1,
                        },
                        &KExpr::Lam {
                            name: _,
                            ty: t2,
                            body: b2,
                        },
                    ) = (
                        checker.exprs.get(cur_actual),
                        checker.exprs.get(cur_expected),
                    )
                    else {
                        return Ok(false);
                    };
                    if !checker.is_def_eq_core(t1, t2, 0)? {
                        return Ok(false);
                    }
                    let (_, fv) = checker.push_local(t1, None)?;
                    cur_actual = checker.instantiate1(b1, fv)?;
                    cur_expected = checker.instantiate1(b2, fv)?;
                }
                checker.expr_alpha_eq(cur_actual, cur_expected, 0)
            })?;
            if !body_eq {
                return Err(inv(format!(
                    "recursor `{rec_name_str}` rule `{}` rhs body is not structurally equal to canonical minor application",
                    self.dag.names().display(rule.ctor)
                )));
            }
        }

        Ok(())
    }

    fn check_decl(&mut self, decl: &ExportDecl) -> Result<(), NoStdKernelError> {
        let mut allowed_lps: BTreeSet<u32> = BTreeSet::new();
        for &lp in &decl.level_params {
            if !allowed_lps.insert(lp) {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNBOUND_LEVEL_PARAM,
                    format!(
                        "duplicate universe level parameter `{}` in declaration `{}`",
                        self.dag.names().display(lp),
                        self.dag.names().display(decl.name)
                    ),
                ));
            }
        }

        self.validate_expr_level_params(decl.type_expr, &allowed_lps)?;
        if let Some(val_id) = decl.value_expr {
            self.validate_expr_level_params(val_id, &allowed_lps)?;
        }

        let ty_k = self.import_expr(decl.type_expr, 0)?;

        match &decl.detail {
            ExportDeclDetail::Axiom => {
                let denial = self.axiom_denial_code();
                let mut pinned_hex: Option<&str> = None;
                for &(allowed_name, digest_hex) in &NOSTD_PINNED_PERMITTED_AXIOM_PINS {
                    if self.dag.names().matches_dotted_str(decl.name, allowed_name) {
                        pinned_hex = Some(digest_hex);
                        break;
                    }
                }
                let Some(expected_hex) = pinned_hex else {
                    return Err(NoStdKernelError::new(
                        denial,
                        format!(
                            "reachable forbidden axiom `{}`",
                            self.dag.names().display(decl.name)
                        ),
                    ));
                };
                let expected_digest = decode_hex32_strict(expected_hex)
                    .map_err(|e| NoStdKernelError::new(denial, e.message))?;
                let actual_digest = self
                    .dag
                    .compute_transitive_decl_digest_by_id(decl.name)
                    .map_err(|e| NoStdKernelError::new(denial, e.message))?;
                if actual_digest != expected_digest {
                    return Err(NoStdKernelError::new(
                        denial,
                        format!(
                            "forged permitted axiom `{}`: transitive Merkle digest disagrees with pinned Lean 4.35 axiom",
                            self.dag.names().display(decl.name)
                        ),
                    ));
                }
                let _ = self.ensure_sort(ty_k, 0)?;
                Ok(())
            }
            ExportDeclDetail::Thm => {
                let ty_level = self.ensure_sort(ty_k, 0)?;
                if !self.levels.is_zero(ty_level)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_THEOREM_NOT_PROP,
                        format!(
                            "theorem `{}` type does not live in Prop (Sort 0)",
                            self.dag.names().display(decl.name)
                        ),
                    ));
                }
                let val_id = decl.value_expr.ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_TYPE_MISMATCH,
                        format!("theorem `{}` missing proof term", self.dag.names().display(decl.name)),
                    )
                })?;
                let val_k = self.import_expr(val_id, 0)?;
                let val_ty = self.infer_type_core(val_k, true, 0)?;
                if !self.is_def_eq_core(val_ty, ty_k, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_TYPE_MISMATCH,
                        format!(
                            "theorem `{}` proof term type does not match theorem statement",
                            self.dag.names().display(decl.name)
                        ),
                    ));
                }
                Ok(())
            }
            ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Opaque => {
                let _ = self.ensure_sort(ty_k, 0)?;
                let val_id = decl.value_expr.ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_TYPE_MISMATCH,
                        format!("def `{}` missing value term", self.dag.names().display(decl.name)),
                    )
                })?;
                let val_k = self.import_expr(val_id, 0)?;
                let val_ty = self.infer_type_core(val_k, true, 0)?;
                if !self.is_def_eq_core(val_ty, ty_k, 0)? {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_TYPE_MISMATCH,
                        format!(
                            "def `{}` value type does not match declared type",
                            self.dag.names().display(decl.name)
                        ),
                    ));
                }
                Ok(())
            }
            ExportDeclDetail::Quot { quot_kind } => {
                self.check_quot_decl(decl, *quot_kind, ty_k)
            }
            ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all: _,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } => self.check_ind_decl(decl, ty_k),
            ExportDeclDetail::Ctor {
                induct: _,
                cidx: _,
                num_params: _,
                num_fields: _,
            } => self.check_ctor_decl(decl, ty_k),
            ExportDeclDetail::Rec {
                all: _,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => self.check_rec_decl(decl, ty_k, &allowed_lps),
        }
    }
}

// ============================================================================
// 4. Reachable Closure Acyclicity & Topological Ordering
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Unvisited,
    Visiting,
    Visited,
}

fn collect_expr_lit_deps(dag: &ExportDag, root_id: u64, deps: &mut BTreeSet<u32>) -> Result<(), NoStdKernelError> {
    let mut stack = vec![root_id];
    let mut seen = BTreeSet::new();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let expr = dag.get_expr(id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling expression reference id {id}"),
            )
        })?;
        match expr {
            ExportExpr::Const { name, us: _ } => {
                deps.insert(*name);
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                stack.push(*fn_expr);
                stack.push(*arg_expr);
            }
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            }
            | ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                stack.push(*ty);
                stack.push(*body);
            }
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                stack.push(*ty);
                stack.push(*val);
                stack.push(*body);
            }
            ExportExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                deps.insert(*type_name);
                stack.push(*struct_expr);
            }
            ExportExpr::MData { inner } => {
                stack.push(*inner);
            }
            ExportExpr::Lit(ExportLit::NatVal(_)) => {
                if let Some(nm) = dag.names().lookup_dotted("Nat") {
                    deps.insert(nm);
                }
            }
            ExportExpr::Lit(ExportLit::StrVal(_)) => {
                if let Some(nm) = dag.names().lookup_dotted("String") {
                    deps.insert(nm);
                }
            }
            ExportExpr::BVar(_) | ExportExpr::Sort(_) => {}
        }
    }
    Ok(())
}

fn build_reachable_topo_order(
    dag: &ExportDag,
    root_name: u32,
    limits: &KernelCheckLimits,
) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    build_reachable_topo_order_multi(dag, &[root_name], limits)
}

fn build_reachable_topo_order_multi(
    dag: &ExportDag,
    root_names: &[u32],
    limits: &KernelCheckLimits,
) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    if root_names.is_empty() {
        return Err(NoStdKernelError::new(
            E_KERNEL_UNKNOWN_CONST,
            "at least one root declaration is required",
        ));
    }
    for &root_name in root_names {
        if dag.get_decl(root_name).is_none() {
            return Err(NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!(
                    "target root `{}` absent from export DAG",
                    dag.names().display(root_name)
                ),
            ));
        }
    }

    // Group each inductive block into a single SCC representative strictly from each `Ind`'s
    // `decl.all` (matching `build_delta_overlay`, never trusting arbitrary JSON block grouping)
    // so intra-block Ind/Ctor/Rec mutual references are permitted ONLY when every SCC member
    // matches `Ind.all` / `Ctor.induct` (listed in parent `Ind.ctors`) / `Rec.all`, while ANY
    // cycle involving Def/Thm/Opaque/Axiom or across distinct inductive blocks fails closed with
    // E_KERNEL_CYCLIC_DECL.
    let mut rep_of: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_members: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut ind_block_by_primary: BTreeMap<u32, (Vec<u32>, Vec<u32>)> = BTreeMap::new();

    for &nm in dag.decl_order() {
        let Some(decl) = dag.get_decl(nm) else {
            continue;
        };
        if let ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = decl.detail
        {
            let Some(&primary) = all.first() else {
                continue;
            };
            if !all.contains(&nm) {
                continue;
            }
            let mut all_valid = true;
            for &sib in all {
                let sib_ok = dag.get_decl(sib).is_some_and(|sd| {
                    matches!(
                        &sd.detail,
                        ExportDeclDetail::Ind {
                            num_params: _,
                            num_indices: _,
                            all: sib_all,
                            ctors: _,
                            is_rec: _,
                            is_reflexive: _,
                            num_nested: _,
                        } if sib_all == all
                    )
                });
                if !sib_ok {
                    all_valid = false;
                    break;
                }
            }
            if !all_valid {
                continue;
            }
            let (block_all, members) = ind_block_by_primary
                .entry(primary)
                .or_insert_with(|| (all.clone(), Vec::new()));
            if block_all != all {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_IND,
                    format!(
                        "inductive `{}` has inconsistent `all` list for SCC primary `{}`",
                        dag.names().display(nm),
                        dag.names().display(primary)
                    ),
                ));
            }
            for &a in all {
                if !members.contains(&a) {
                    members.push(a);
                }
            }
            for &c in ctors {
                let ctor_matches = dag.get_decl(c).is_some_and(|cd| {
                    matches!(
                        cd.detail,
                        ExportDeclDetail::Ctor {
                            induct,
                            cidx: _,
                            num_params: _,
                            num_fields: _,
                        } if induct == nm
                    )
                });
                if ctor_matches && !members.contains(&c) {
                    members.push(c);
                }
            }
        }
    }

    for &nm in dag.decl_order() {
        let Some(decl) = dag.get_decl(nm) else {
            continue;
        };
        if let ExportDeclDetail::Rec {
            ref all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules: _,
            k: _,
        } = decl.detail
        {
            if let Some(&primary) = all.first() {
                if let Some((block_all, members)) = ind_block_by_primary.get_mut(&primary) {
                    if block_all == all && !members.contains(&nm) {
                        members.push(nm);
                    }
                }
            }
        }
    }

    for (primary, (block_all, mut members)) in ind_block_by_primary {
        members.sort_by_key(|&m| match dag.get_decl(m).map(|d| d.kind) {
            Some(ExportDeclKind::Ind) => 0u8,
            Some(ExportDeclKind::Ctor) => 1u8,
            Some(ExportDeclKind::Rec) => 2u8,
            _ => 3u8,
        });
        for &m in &members {
            let Some(mdecl) = dag.get_decl(m) else {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_IND,
                    format!(
                        "inductive SCC member `{}` missing from DAG",
                        dag.names().display(m)
                    ),
                ));
            };
            let member_ok = match &mdecl.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => all == &block_all,
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => block_all.contains(induct),
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules: _,
                    k: _,
                } => all == &block_all,
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ } => false,
            };
            if !member_ok {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_IND,
                    format!(
                        "declaration `{}` violates inductive SCC invariant for `{}`",
                        dag.names().display(m),
                        dag.names().display(primary)
                    ),
                ));
            }
            if rep_of.insert(m, primary).is_some() {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_IND,
                    format!(
                        "declaration `{}` assigned to multiple inductive SCCs",
                        dag.names().display(m)
                    ),
                ));
            }
        }
        block_members.insert(primary, members);
    }

    for &nm in dag.decl_order() {
        if rep_of.contains_key(&nm) {
            continue;
        }
        rep_of.insert(nm, nm);
        block_members.insert(nm, vec![nm]);
    }

    let mut state: BTreeMap<u32, VisitState> = BTreeMap::new();
    let mut topo_blocks: Vec<Vec<u32>> = Vec::new();
    let mut total_decls: usize = 0;

    // Iterative explicit-stack 3-color DFS (zero native-stack recursion!)
    struct Frame {
        rep: u32,
        deps: Vec<u32>,
        next_idx: usize,
    }

    let collect_block_deps = |rep: u32| -> Result<(Vec<u32>, bool), NoStdKernelError> {
        let members = block_members.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind_block = members.iter().any(|&m| {
            dag.get_decl(m).is_some_and(|d| {
                matches!(
                    d.kind,
                    ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
                )
            })
        });
        let mut raw_deps: BTreeSet<u32> = BTreeSet::new();
        for &m in &members {
            let decl = dag.get_decl(m).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!(
                        "declaration `{}` missing from export DAG",
                        dag.names().display(m)
                    ),
                )
            })?;
            collect_expr_lit_deps(dag, decl.type_expr, &mut raw_deps)?;
            if let Some(v) = decl.value_expr {
                collect_expr_lit_deps(dag, v, &mut raw_deps)?;
            }
            match &decl.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    for &a in all {
                        raw_deps.insert(a);
                    }
                    for &c in ctors {
                        raw_deps.insert(c);
                    }
                }
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    raw_deps.insert(*induct);
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules,
                    k: _,
                } => {
                    for &a in all {
                        raw_deps.insert(a);
                    }
                    for r in rules {
                        raw_deps.insert(r.ctor);
                        collect_expr_lit_deps(dag, r.rhs, &mut raw_deps)?;
                    }
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ } => {}
            }
        }
        let mut dep_reps: Vec<u32> = Vec::with_capacity(raw_deps.len());
        let mut seen_reps: BTreeSet<u32> = BTreeSet::new();
        for dep in raw_deps {
            if dag.get_decl(dep).is_none() {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!(
                        "reachable declaration `{}` references undeclared constant `{}`",
                        dag.names().display(rep),
                        dag.names().display(dep)
                    ),
                ));
            }
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep {
                if !is_ind_block {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_CYCLIC_DECL,
                        format!(
                            "self-cyclic declaration `{}` detected in export DAG",
                            dag.names().display(rep)
                        ),
                    ));
                }
                continue;
            }
            if seen_reps.insert(drep) {
                dep_reps.push(drep);
            }
        }
        Ok((dep_reps, is_ind_block))
    };

    for &root_name in root_names {
        let root_rep = *rep_of.get(&root_name).unwrap_or(&root_name);
        if state.get(&root_rep).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited {
            continue;
        }
        let (root_deps, _) = collect_block_deps(root_rep)?;
        state.insert(root_rep, VisitState::Visiting);
        let mut stack: Vec<Frame> = vec![Frame {
            rep: root_rep,
            deps: root_deps,
            next_idx: 0,
        }];

        while let Some(frame) = stack.last_mut() {
            if frame.next_idx < frame.deps.len() {
                let next_rep = frame.deps[frame.next_idx];
                frame.next_idx = frame.next_idx.saturating_add(1);
                match state.get(&next_rep).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue,
                    VisitState::Visiting => {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_CYCLIC_DECL,
                            format!(
                                "cyclic declaration dependency involving `{}` detected",
                                dag.names().display(next_rep)
                            ),
                        ));
                    }
                    VisitState::Unvisited => {
                        let (ndeps, _) = collect_block_deps(next_rep)?;
                        state.insert(next_rep, VisitState::Visiting);
                        stack.push(Frame {
                            rep: next_rep,
                            deps: ndeps,
                            next_idx: 0,
                        });
                    }
                }
            } else {
                let done_rep = frame.rep;
                stack.pop();
                state.insert(done_rep, VisitState::Visited);
                let members = block_members
                    .get(&done_rep)
                    .cloned()
                    .unwrap_or_else(|| vec![done_rep]);
                total_decls = total_decls.saturating_add(members.len());
                if total_decls > limits.max_decls {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_DECL_LIMIT_EXCEEDED,
                        format!(
                            "reachable declarations ({total_decls}) exceed limit ({})",
                            limits.max_decls
                        ),
                    ));
                }
                topo_blocks.push(members);
            }
        }
    }

    Ok(topo_blocks)
}

/// Independently typecheck `target_root` and its entire transitive declaration closure inside
/// `dag` using the pure `#![no_std]` Lean 4.35 CIC kernel checker.
pub fn check_export_dag_kernel(
    dag: &ExportDag,
    target_root: &str,
    limits: &KernelCheckLimits,
) -> Result<NoStdKernelReport, NoStdKernelError> {
    let KernelCheckLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = *limits;
    if max_steps == 0 || max_depth == 0 || max_expr_nodes == 0 || max_decls == 0 {
        return Err(NoStdKernelError::new(
            E_KERNEL_FUEL_EXHAUSTED,
            "all KernelCheckLimits budgets must be strictly positive",
        ));
    }

    let root_name = dag.names().lookup_dotted(target_root).ok_or_else(|| {
        NoStdKernelError::new(
            E_KERNEL_UNKNOWN_CONST,
            format!("target root `{target_root}` absent from export DAG"),
        )
    })?;

    let topo_blocks = build_reachable_topo_order(dag, root_name, limits)?;

    let mut checker = KernelChecker::new(dag, *limits);
    let mut checked_decls: usize = 0;
    let mut checked_theorems: usize = 0;
    let mut checked_defs: usize = 0;
    let mut axioms_set: BTreeSet<String> = BTreeSet::new();

    for block in &topo_blocks {
        for &nm in block {
            let decl = dag.get_decl(nm).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("declaration `{}` missing", dag.names().display(nm)),
                )
            })?;
            checker.check_decl(decl).map_err(|mut err| {
                err.message = format!(
                    "in decl `{}` ({}): {}",
                    dag.names().display(nm),
                    decl.kind.as_str(),
                    err.message
                );
                err
            })?;
            checked_decls = checked_decls.saturating_add(1);
            match decl.kind {
                ExportDeclKind::Thm => {
                    checked_theorems = checked_theorems.saturating_add(1);
                }
                ExportDeclKind::Def | ExportDeclKind::Opaque => {
                    checked_defs = checked_defs.saturating_add(1);
                }
                ExportDeclKind::Axiom => {
                    axioms_set.insert(dag.names().display(nm));
                }
                ExportDeclKind::Ind
                | ExportDeclKind::Ctor
                | ExportDeclKind::Rec
                | ExportDeclKind::Quot => {}
            }
        }
    }

    let axioms_used: Vec<String> = NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| axioms_set.contains(a))
        .map(|&a| a.to_string())
        .collect();

    Ok(NoStdKernelReport {
        target_root: target_root.to_string(),
        checked_decls,
        checked_theorems,
        checked_defs,
        axioms_used,
        steps_used: checker.steps,
        expr_nodes_allocated: checker.exprs.len(),
    })
}

// ============================================================================
// 5. Pre-Verified Base Checkpoint & Binary Merkle-Delta Replay (`NLD1`)
// ============================================================================

/// Explicit root selector for [`checkpoint_base_env`] / [`checkpoint_base_dag`]
/// (closed enum; zero implicit empty-slice magic).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseCheckpointRoots<'a> {
    /// Checkpoint and verify every declaration present in the base export DAG.
    AllDeclsInDag,
    /// Checkpoint and verify ONLY the closed transitive dependency closure of `roots`.
    ReachableFrom(&'a [&'a str]),
}

/// Sealed, immutable, pre-verified base kernel environment checkpoint minted ONLY by
/// [`checkpoint_base_env`] / [`checkpoint_base_dag`] (and [`crate::ports::NoStdLeanKernel::checkpoint_base_env`]).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
/// Delta replays borrow this checkpoint immutably with ZERO cloning of base `KLevelArena`,
/// `KExprArena`, `ExportDag`, or type/WHNF caches.
pub struct BaseEnvCheckpoint {
    closure_blake3: [u8; 32],
    base_decl_names: BTreeSet<String>,
    verified_base_decl_ids: BTreeSet<u32>,
    extra_base_names: BTreeMap<String, u32>,
    base_dag: ExportDag,
    levels: FrozenLevelArena,
    exprs: FrozenExprArena,
    export_level_map: BTreeMap<u64, KLevelId>,
    export_expr_map: BTreeMap<u64, KExprId>,
    checked_type_cache: BTreeMap<KExprId, KExprId>,
    inferred_type_cache: BTreeMap<KExprId, KExprId>,
    closed_whnf_cache: BTreeMap<KExprId, KExprId>,
    nat_pin_ok: bool,
    string_pin_ok: bool,
    nat_op_pin_ok: [bool; 8],
    axioms_used: Vec<String>,
    checked_theorems: usize,
    checked_defs: usize,
    steps_used: u64,
}

impl BaseEnvCheckpoint {
    pub const fn closure_blake3(&self) -> [u8; 32] {
        self.closure_blake3
    }

    pub fn base_decl_count(&self) -> usize {
        self.base_decl_names.len()
    }

    pub fn base_decl_names(&self) -> &BTreeSet<String> {
        &self.base_decl_names
    }

    pub fn axioms_used(&self) -> &[String] {
        &self.axioms_used
    }

    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    pub fn expr_nodes_allocated(&self) -> usize {
        self.exprs.nodes.len()
    }

    fn lookup_name_by_display(&self, display: &str) -> Option<u32> {
        if display.is_empty() {
            return Some(0);
        }
        if let Some(id) = self.base_dag.names().lookup_dotted(display) {
            return Some(id);
        }
        self.extra_base_names.get(display).copied()
    }
}

/// Explicit policy governing binary Merkle-delta verification on top of a [`BaseEnvCheckpoint`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaVerifyPolicy {
    /// Optional required target declaration root (must exist in the post-delta environment).
    pub target_root: Option<String>,
    /// Optional consumer-owned expected theorem statement AST for `target_root`.
    pub expected_statement: Option<OptionBNoStdExprAst>,
    /// Hard upper bound on `NLD1` wire byte length.
    pub max_wire_bytes: usize,
    /// Explicit CIC kernel resource budgets applied strictly to delta verification.
    pub limits: KernelCheckLimits,
}

impl DeltaVerifyPolicy {
    pub const fn default_nostd() -> Self {
        Self {
            target_root: None,
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: KernelCheckLimits::default_nostd(),
        }
    }

    pub fn for_target_root(target_root: impl Into<String>) -> Self {
        Self {
            target_root: Some(target_root.into()),
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: KernelCheckLimits::default_nostd(),
        }
    }
}

/// Sealed `#![no_std]` CIC binary Merkle-delta verification report minted ONLY by
/// [`verify_binary_delta_export`] / [`verify_delta_against_base_checkpoint`].
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaKernelReport {
    base_closure_blake3: [u8; 32],
    delta_payload_blake3: [u8; 32],
    target_root: Option<String>,
    base_decl_count: usize,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    delta_checked_defs: usize,
    axioms_used: Vec<String>,
    steps_used: u64,
    delta_expr_nodes_allocated: usize,
    total_expr_nodes_in_env: usize,
    delta_wire_bytes: usize,
}

impl BinaryDeltaKernelReport {
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    pub const fn delta_payload_blake3(&self) -> [u8; 32] {
        self.delta_payload_blake3
    }

    pub fn target_root(&self) -> Option<&str> {
        self.target_root.as_deref()
    }

    pub const fn base_decl_count(&self) -> usize {
        self.base_decl_count
    }

    pub const fn delta_checked_decls(&self) -> usize {
        self.delta_checked_decls
    }

    pub const fn delta_checked_theorems(&self) -> usize {
        self.delta_checked_theorems
    }

    pub const fn delta_checked_defs(&self) -> usize {
        self.delta_checked_defs
    }

    pub fn axioms_used(&self) -> &[String] {
        &self.axioms_used
    }

    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    pub const fn delta_expr_nodes_allocated(&self) -> usize {
        self.delta_expr_nodes_allocated
    }

    pub const fn total_expr_nodes_in_env(&self) -> usize {
        self.total_expr_nodes_in_env
    }

    pub const fn delta_wire_bytes(&self) -> usize {
        self.delta_wire_bytes
    }
}

fn validate_limits(limits: &KernelCheckLimits) -> Result<(), NoStdKernelError> {
    let KernelCheckLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = *limits;
    if max_steps == 0 || max_depth == 0 || max_expr_nodes == 0 || max_decls == 0 {
        return Err(NoStdKernelError::new(
            E_KERNEL_FUEL_EXHAUSTED,
            "all KernelCheckLimits budgets must be strictly positive",
        ));
    }
    Ok(())
}

/// Parse `base_ndjson` and independently typecheck every declaration in `roots` to mint a sealed
/// [`BaseEnvCheckpoint`] for sub-5ms binary Merkle-delta replay.
pub fn checkpoint_base_env(
    base_ndjson: &[u8],
    roots: BaseCheckpointRoots<'_>,
    max_export_bytes: usize,
    limits: &KernelCheckLimits,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    let base_dag = ExportDag::parse_ndjson(base_ndjson, max_export_bytes)
        .map_err(|e| NoStdKernelError::new(e.code, e.message))?;
    checkpoint_base_dag(base_dag, roots, limits)
}

/// Independently typecheck every declaration in `roots` inside `base_dag` and freeze the
/// verified `KLevelArena`, `KExprArena`, caches, `Nat.*` cryptographic pins, and structural
/// `closure_blake3` into a sealed [`BaseEnvCheckpoint`].
pub fn checkpoint_base_dag(
    base_dag: ExportDag,
    roots: BaseCheckpointRoots<'_>,
    limits: &KernelCheckLimits,
) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
    validate_limits(limits)?;

    let root_ids: Vec<u32> = match roots {
        BaseCheckpointRoots::AllDeclsInDag => {
            if base_dag.decl_order().is_empty() {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    "base export DAG contains zero declarations",
                ));
            }
            base_dag.decl_order().to_vec()
        }
        BaseCheckpointRoots::ReachableFrom(root_strs) => {
            if root_strs.is_empty() {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    "BaseCheckpointRoots::ReachableFrom requires at least one root",
                ));
            }
            let mut ids = Vec::with_capacity(root_strs.len());
            for &rs in root_strs {
                let id = base_dag.names().lookup_dotted(rs).ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        format!("base checkpoint root `{rs}` absent from export DAG"),
                    )
                })?;
                ids.push(id);
            }
            ids
        }
    };

    let topo_blocks = build_reachable_topo_order_multi(&base_dag, &root_ids, limits)?;

    let mut verified_base_decl_ids: BTreeSet<u32> = BTreeSet::new();
    let mut base_decl_names: BTreeSet<String> = BTreeSet::new();
    let mut extra_base_names: BTreeMap<String, u32> = BTreeMap::new();
    let mut axioms_set: BTreeSet<String> = BTreeSet::new();
    let mut checked_theorems: usize = 0;
    let mut checked_defs: usize = 0;

    let (
        levels,
        exprs,
        export_level_map,
        export_expr_map,
        checked_type_cache,
        inferred_type_cache,
        closed_whnf_cache,
        nat_pin_ok,
        string_pin_ok,
        nat_op_pin_ok,
        steps_used,
    ) = {
        let mut checker = KernelChecker::new(&base_dag, *limits);

        for block in &topo_blocks {
            for &nm in block {
                if (nm & DELTA_NAME_BIT) != 0 {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_ALLOC_EXCEEDED,
                        "base declaration name ID collided with DELTA_NAME_BIT tag",
                    ));
                }
                let decl = base_dag.get_decl(nm).ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        format!("base declaration `{}` missing", base_dag.names().display(nm)),
                    )
                })?;
                if (decl.type_expr & DELTA_ID_BIT) != 0
                    || decl.value_expr.is_some_and(|v| (v & DELTA_ID_BIT) != 0)
                {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_ALLOC_EXCEEDED,
                        "base expression ID collided with DELTA_ID_BIT tag",
                    ));
                }
                checker.check_decl(decl).map_err(|mut err| {
                    err.message = format!(
                        "in base decl `{}` ({}): {}",
                        base_dag.names().display(nm),
                        decl.kind.as_str(),
                        err.message
                    );
                    err
                })?;
                verified_base_decl_ids.insert(nm);
                let disp = base_dag.names().display(nm);
                if base_dag.names().lookup_dotted(&disp).is_none() {
                    extra_base_names.insert(disp.clone(), nm);
                }
                for &lp in &decl.level_params {
                    if (lp & DELTA_NAME_BIT) != 0 {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_ALLOC_EXCEEDED,
                            "base levelParam name ID collided with DELTA_NAME_BIT tag",
                        ));
                    }
                    let lp_disp = base_dag.names().display(lp);
                    if base_dag.names().lookup_dotted(&lp_disp).is_none() {
                        extra_base_names.insert(lp_disp, lp);
                    }
                }
                match decl.kind {
                    ExportDeclKind::Thm => {
                        checked_theorems = checked_theorems.saturating_add(1);
                    }
                    ExportDeclKind::Def | ExportDeclKind::Opaque => {
                        checked_defs = checked_defs.saturating_add(1);
                    }
                    ExportDeclKind::Axiom => {
                        axioms_set.insert(disp.clone());
                    }
                    ExportDeclKind::Ind
                    | ExportDeclKind::Ctor
                    | ExportDeclKind::Rec
                    | ExportDeclKind::Quot => {}
                }
                base_decl_names.insert(disp);
            }
        }

        for (&eid, _) in &checker.export_level_map {
            if (eid & DELTA_ID_BIT) != 0 {
                return Err(NoStdKernelError::new(
                    E_KERNEL_ALLOC_EXCEEDED,
                    "base level export ID collided with DELTA_ID_BIT tag",
                ));
            }
        }
        for (&eid, _) in &checker.export_expr_map {
            if (eid & DELTA_ID_BIT) != 0 {
                return Err(NoStdKernelError::new(
                    E_KERNEL_ALLOC_EXCEEDED,
                    "base expr export ID collided with DELTA_ID_BIT tag",
                ));
            }
        }

        // Pre-verify Lean 4.35 `Nat`, `String`, and `Nat.*` cryptographic Merkle pins ONCE at
        // checkpoint time so delta replay gets O(1) verified fast-path arithmetic & literal typing.
        let nat_in_verified = checker
            .nm_nat
            .is_some_and(|n| verified_base_decl_ids.contains(&n));
        let nat_pin = if nat_in_verified {
            checker.is_pinned_lean435_nat()
        } else {
            false
        };
        let str_in_verified = checker
            .nm_string
            .is_some_and(|s| verified_base_decl_ids.contains(&s));
        let string_pin = if str_in_verified {
            checker.is_pinned_lean435_string()
        } else {
            false
        };
        let all_ops = [
            NatBuiltinOp::Add,
            NatBuiltinOp::Sub,
            NatBuiltinOp::Mul,
            NatBuiltinOp::Div,
            NatBuiltinOp::Mod,
            NatBuiltinOp::Pow,
            NatBuiltinOp::Beq,
            NatBuiltinOp::Ble,
        ];
        let mut op_pins = [false; 8];
        if nat_pin {
            for op in all_ops {
                let op_in_verified = base_dag
                    .names()
                    .lookup_dotted(op.decl_name())
                    .is_some_and(|id| verified_base_decl_ids.contains(&id));
                op_pins[op as usize] = if op_in_verified {
                    checker.is_pinned_lean435_nat_op(op)
                } else {
                    false
                };
            }
        }

        (
            checker.levels.freeze(),
            checker.exprs.freeze(),
            checker.export_level_map,
            checker.export_expr_map,
            checker.checked_type_cache,
            checker.inferred_type_cache,
            checker.closed_whnf_cache,
            nat_pin,
            string_pin,
            op_pins,
            checker.steps,
        )
    };

    let closure_blake3 = compute_base_closure_blake3(&base_dag, &base_decl_names)
        .map_err(|e| NoStdKernelError::new(e.code, e.message))?;

    let axioms_used: Vec<String> = NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| axioms_set.contains(a))
        .map(|&a| a.to_string())
        .collect();

    Ok(BaseEnvCheckpoint {
        closure_blake3,
        base_decl_names,
        verified_base_decl_ids,
        extra_base_names,
        base_dag,
        levels,
        exprs,
        export_level_map,
        export_expr_map,
        checked_type_cache,
        inferred_type_cache,
        closed_whnf_cache,
        nat_pin_ok,
        string_pin_ok,
        nat_op_pin_ok,
        axioms_used,
        checked_theorems,
        checked_defs,
        steps_used,
    })
}

fn decode_binder_info_byte(b: u8) -> BinderInfo {
    match b {
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        3 => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    }
}

fn build_delta_overlay(
    checkpoint: &BaseEnvCheckpoint,
    delta: &BinaryDeltaExport,
) -> Result<DeltaEnvOverlay, NoStdKernelError> {
    if delta.base_closure_blake3() != checkpoint.closure_blake3
        || (delta.base_decl_count() as usize) != checkpoint.base_decl_count()
    {
        return Err(NoStdKernelError::new(
            E_DELTA_BASE_CLOSURE_MISMATCH,
            format!(
                "delta base closure commitment disagrees with base checkpoint (delta base_decl_count={}, checkpoint base_decl_count={})",
                delta.base_decl_count(),
                checkpoint.base_decl_count()
            ),
        ));
    }

    // 1. Resolve every delta name index (1..=N) into either an existing base u32 ID (reusing
    //    exact base IDs so KExprArena hash-consing hits base nodes!) or a fresh DELTA_NAME_BIT ID.
    let strings_ref = delta.strings();
    for entry in delta.names() {
        if let DeltaNameEntry::Str { parent: _, str_idx } = *entry {
            let seg = strings_ref.get(str_idx as usize).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta name string index {str_idx} out of bounds"),
                )
            })?;
            if !is_valid_delta_str_segment(seg.as_bytes()) {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("illegal delta string name segment `{seg}` rejected by Verus dag_scc_core"),
                ));
            }
        }
    }
    let name_count = delta.names().len();
    let mut name_map: Vec<u32> = Vec::with_capacity(name_count.saturating_add(1));
    name_map.push(0); // index 0 = Name.anonymous
    let mut delta_names: Vec<String> = Vec::new();
    let mut delta_name_by_display: BTreeMap<String, u32> = BTreeMap::new();

    for idx_1based in 1..=name_count {
        let disp = delta.display_name(idx_1based as u32);
        let mapped = if let Some(base_id) = checkpoint.lookup_name_by_display(&disp) {
            base_id
        } else if let Some(&existing) = delta_name_by_display.get(&disp) {
            existing
        } else {
            let local = u32::try_from(delta_names.len()).map_err(|_| {
                NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "delta name ID overflow")
            })?;
            if (local & DELTA_NAME_BIT) != 0 {
                return Err(NoStdKernelError::new(
                    E_KERNEL_ALLOC_EXCEEDED,
                    "delta name ID collided with DELTA_NAME_BIT",
                ));
            }
            let id = DELTA_NAME_BIT | local;
            delta_names.push(disp.clone());
            delta_name_by_display.insert(disp, id);
            id
        };
        name_map.push(mapped);
    }

    // 2. Materialize delta level table (index 0 = Zero; 1..=L mapped with DELTA_ID_BIT).
    let mut levels: Vec<ExportLevel> = Vec::with_capacity(delta.levels().len().saturating_add(1));
    levels.push(ExportLevel::Zero);
    for &dl in delta.levels() {
        let el = match dl {
            DeltaLevel::Succ(a) => ExportLevel::Succ(DELTA_ID_BIT | u64::from(a)),
            DeltaLevel::Max(a, b) => {
                ExportLevel::Max(DELTA_ID_BIT | u64::from(a), DELTA_ID_BIT | u64::from(b))
            }
            DeltaLevel::IMax(a, b) => {
                ExportLevel::IMax(DELTA_ID_BIT | u64::from(a), DELTA_ID_BIT | u64::from(b))
            }
            DeltaLevel::Param(nm) => ExportLevel::Param(name_map[nm as usize]),
        };
        levels.push(el);
    }

    // 3. Materialize delta expression table (0..E mapped with DELTA_ID_BIT).
    let strings = delta.strings();
    let mut exprs: Vec<ExportExpr> = Vec::with_capacity(delta.exprs().len());
    for de in delta.exprs() {
        let ee = match *de {
            DeltaExpr::BVar(v) => ExportExpr::BVar(v),
            DeltaExpr::Sort(lid) => ExportExpr::Sort(DELTA_ID_BIT | u64::from(lid)),
            DeltaExpr::Const { name, ref us } => ExportExpr::Const {
                name: name_map[name as usize],
                us: us.iter().map(|&u| DELTA_ID_BIT | u64::from(u)).collect(),
            },
            DeltaExpr::App { fn_expr, arg_expr } => ExportExpr::App {
                fn_expr: DELTA_ID_BIT | u64::from(fn_expr),
                arg_expr: DELTA_ID_BIT | u64::from(arg_expr),
            },
            DeltaExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => ExportExpr::Lam {
                binder_name: name_map[binder_name as usize],
                binder_info: decode_binder_info_byte(binder_info),
                ty: DELTA_ID_BIT | u64::from(ty),
                body: DELTA_ID_BIT | u64::from(body),
            },
            DeltaExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => ExportExpr::ForallE {
                binder_name: name_map[binder_name as usize],
                binder_info: decode_binder_info_byte(binder_info),
                ty: DELTA_ID_BIT | u64::from(ty),
                body: DELTA_ID_BIT | u64::from(body),
            },
            DeltaExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => ExportExpr::LetE {
                decl_name: name_map[decl_name as usize],
                ty: DELTA_ID_BIT | u64::from(ty),
                val: DELTA_ID_BIT | u64::from(val),
                body: DELTA_ID_BIT | u64::from(body),
                nondep,
            },
            DeltaExpr::NatLit(si) => ExportExpr::Lit(ExportLit::NatVal(strings[si as usize].clone())),
            DeltaExpr::StrLit(si) => ExportExpr::Lit(ExportLit::StrVal(strings[si as usize].clone())),
            DeltaExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => ExportExpr::Proj {
                type_name: name_map[type_name as usize],
                idx,
                struct_expr: DELTA_ID_BIT | u64::from(struct_expr),
            },
        };
        exprs.push(ee);
    }

    // 4. Materialize delta declarations with fail-closed security gates:
    //    - E_DELTA_SHADOWS_BASE_DECL (zero redefinition/shadowing of base decls)
    //    - E_DELTA_FORBIDDEN_AXIOM (zero unpermitted axioms)
    //    - E_DELTA_UNPINNED_NESTED_INDUCTIVE (zero num_nested != 0 in delta)
    //    - No inductive block straddling base and delta
    let mut decls: BTreeMap<u32, ExportDecl> = BTreeMap::new();
    let mut decl_order: Vec<u32> = Vec::with_capacity(delta.decls().len());

    for d in delta.decls() {
        let DeltaDecl {
            name: d_name_idx,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            ref detail,
        } = *d;

        let disp = delta.display_name(d_name_idx);
        let mapped_name = name_map[d_name_idx as usize];

        if checkpoint.base_decl_names.contains(&disp)
            || checkpoint.verified_base_decl_ids.contains(&mapped_name)
        {
            return Err(NoStdKernelError::new(
                E_DELTA_SHADOWS_BASE_DECL,
                format!("delta declaration `{disp}` attempts to redefine/shadow base checkpoint declaration"),
            ));
        }

        if kind == ExportDeclKind::Axiom && !NOSTD_PERMITTED_AXIOMS.iter().any(|&a| a == disp) {
            return Err(NoStdKernelError::new(
                E_DELTA_FORBIDDEN_AXIOM,
                format!("delta declares forbidden axiom `{disp}`"),
            ));
        }

        let mapped_lps: Vec<u32> = level_params.iter().map(|&lp| name_map[lp as usize]).collect();
        let mapped_ty = DELTA_ID_BIT | u64::from(type_expr);
        let mapped_val = value_expr.map(|v| DELTA_ID_BIT | u64::from(v));

        let mapped_detail = match *detail {
            DeltaDeclDetail::Axiom => ExportDeclDetail::Axiom,
            DeltaDeclDetail::Def { hints } => ExportDeclDetail::Def { hints },
            DeltaDeclDetail::Thm => ExportDeclDetail::Thm,
            DeltaDeclDetail::Opaque => ExportDeclDetail::Opaque,
            DeltaDeclDetail::Quot { quot_kind } => ExportDeclDetail::Quot { quot_kind },
            DeltaDeclDetail::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                if num_nested != 0 {
                    return Err(NoStdKernelError::new(
                        E_DELTA_UNPINNED_NESTED_INDUCTIVE,
                        format!(
                            "delta inductive `{disp}` has forbidden unpinned num_nested={num_nested}"
                        ),
                    ));
                }
                let mapped_all: Vec<u32> = all.iter().map(|&a| name_map[a as usize]).collect();
                let mapped_ctors: Vec<u32> = ctors.iter().map(|&c| name_map[c as usize]).collect();
                for &sib in &mapped_all {
                    if checkpoint.verified_base_decl_ids.contains(&sib) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_IND,
                            format!("delta inductive `{disp}` cannot reference base declaration in `all`"),
                        ));
                    }
                }
                for &c in &mapped_ctors {
                    if checkpoint.verified_base_decl_ids.contains(&c) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_IND,
                            format!("delta inductive `{disp}` cannot claim base declaration as constructor"),
                        ));
                    }
                }
                ExportDeclDetail::Ind {
                    num_params,
                    num_indices,
                    all: mapped_all,
                    ctors: mapped_ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            DeltaDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let mapped_induct = name_map[induct as usize];
                if checkpoint.verified_base_decl_ids.contains(&mapped_induct) {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_CTOR,
                        format!("delta constructor `{disp}` cannot attach to base inductive"),
                    ));
                }
                ExportDeclDetail::Ctor {
                    induct: mapped_induct,
                    cidx,
                    num_params,
                    num_fields,
                }
            }
            DeltaDeclDetail::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                let mapped_all: Vec<u32> = all.iter().map(|&a| name_map[a as usize]).collect();
                for &a in &mapped_all {
                    if checkpoint.verified_base_decl_ids.contains(&a) {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_REC,
                            format!("delta recursor `{disp}` cannot attach to base inductive"),
                        ));
                    }
                }
                let mapped_rules: Vec<ExportRecRule> = rules
                    .iter()
                    .map(|&DeltaRecRule { ctor, nfields, rhs }| ExportRecRule {
                        ctor: name_map[ctor as usize],
                        nfields,
                        rhs: DELTA_ID_BIT | u64::from(rhs),
                    })
                    .collect();
                ExportDeclDetail::Rec {
                    all: mapped_all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: mapped_rules,
                    k,
                }
            }
        };

        let export_decl = ExportDecl {
            name: mapped_name,
            kind,
            level_params: mapped_lps,
            type_expr: mapped_ty,
            value_expr: mapped_val,
            detail: mapped_detail,
        };
        if decls.insert(mapped_name, export_decl).is_some() {
            return Err(NoStdKernelError::new(
                E_DELTA_DUPLICATE_DECL,
                format!("duplicate delta declaration `{disp}`"),
            ));
        }
        decl_order.push(mapped_name);
    }

    // 5. Reconstruct and Verus-validate delta inductive-block SCC siblings strictly from Ind/Ctor/Rec
    //    metadata via `noble_pcc_elf_core::dag_scc_core::validate_ind_block_membership`.
    let mut primary_by_ind: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_by_primary: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (&nm, decl) in &decls {
        if let ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = &decl.detail
        {
            let primary = all.first().copied().unwrap_or(nm);
            let entry = block_by_primary.entry(primary).or_default();
            for &a in all {
                primary_by_ind.insert(a, primary);
                if !entry.contains(&a) {
                    entry.push(a);
                }
            }
            primary_by_ind.insert(nm, primary);
            if !entry.contains(&nm) {
                entry.push(nm);
            }
            for &c in ctors {
                if !entry.contains(&c) {
                    entry.push(c);
                }
            }
        }
    }
    for (&nm, decl) in &decls {
        match &decl.detail {
            ExportDeclDetail::Ctor {
                induct,
                cidx: _,
                num_params: _,
                num_fields: _,
            } => {
                let primary = primary_by_ind.get(induct).copied().unwrap_or(*induct);
                let entry = block_by_primary.entry(primary).or_default();
                if !entry.contains(&nm) {
                    entry.push(nm);
                }
            }
            ExportDeclDetail::Rec {
                all,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => {
                let primary = all
                    .first()
                    .and_then(|a| primary_by_ind.get(a).copied().or(Some(*a)))
                    .unwrap_or(nm);
                let entry = block_by_primary.entry(primary).or_default();
                if !entry.contains(&nm) {
                    entry.push(nm);
                }
            }
            ExportDeclDetail::Axiom
            | ExportDeclDetail::Def { hints: _ }
            | ExportDeclDetail::Thm
            | ExportDeclDetail::Opaque
            | ExportDeclDetail::Quot { quot_kind: _ }
            | ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all: _,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } => {}
        }
    }
    let mut inductive_siblings: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (&primary, members) in &block_by_primary {
        let mut block_types: Vec<u32> = Vec::new();
        if let Some(pdecl) = decls.get(&primary) {
            if let ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } = &pdecl.detail
            {
                block_types.extend_from_slice(all);
            }
        }
        let mut all_pool: Vec<u32> = Vec::new();
        let mut member_descs: Vec<IndBlockMemberDesc> = Vec::with_capacity(members.len());
        for &m in members {
            let Some(mdecl) = decls.get(&m) else {
                return Err(NoStdKernelError::new(
                    E_KERNEL_INVALID_IND,
                    format!("delta inductive block member id 0x{m:x} missing from delta declarations"),
                ));
            };
            match &mdecl.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    let all_start = all_pool.len();
                    all_pool.extend_from_slice(all);
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::Ind,
                        name: m,
                        induct: m,
                        all_start,
                        all_len: all.len(),
                        listed_in_parent_ctors: false,
                    });
                }
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    let listed = decls.get(induct).is_some_and(|p| match &p.detail {
                        ExportDeclDetail::Ind {
                            num_params: _,
                            num_indices: _,
                            all: _,
                            ctors,
                            is_rec: _,
                            is_reflexive: _,
                            num_nested: _,
                        } => ctors.contains(&m),
                        _ => false,
                    });
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::Ctor,
                        name: m,
                        induct: *induct,
                        all_start: 0,
                        all_len: 0,
                        listed_in_parent_ctors: listed,
                    });
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules: _,
                    k: _,
                } => {
                    let all_start = all_pool.len();
                    all_pool.extend_from_slice(all);
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::Rec,
                        name: m,
                        induct: 0,
                        all_start,
                        all_len: all.len(),
                        listed_in_parent_ctors: false,
                    });
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ } => {
                    member_descs.push(IndBlockMemberDesc {
                        kind: IndBlockMemberKind::NonInductive,
                        name: m,
                        induct: 0,
                        all_start: 0,
                        all_len: 0,
                        listed_in_parent_ctors: false,
                    });
                }
            }
        }
        validate_ind_block_membership(&block_types, &member_descs, &all_pool).map_err(|err| {
            NoStdKernelError::new(
                E_KERNEL_INVALID_IND,
                format!("delta inductive block failed Verus validate_ind_block_membership: {err:?}"),
            )
        })?;
        for &m in &block_types {
            inductive_siblings.insert(m, members.clone());
        }
    }

    Ok(DeltaEnvOverlay {
        delta_names,
        delta_name_by_display,
        levels,
        exprs,
        decls,
        decl_order,
        inductive_siblings,
    })
}

fn collect_env_expr_deps(
    env: KernelEnvSource<'_>,
    root_id: u64,
    deps: &mut BTreeSet<u32>,
) -> Result<(), NoStdKernelError> {
    let mut stack = vec![root_id];
    let mut seen = BTreeSet::new();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let expr = env.get_expr(id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling delta expression reference id 0x{id:x}"),
            )
        })?;
        match expr {
            ExportExpr::Const { name, us: _ } => {
                deps.insert(*name);
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                stack.push(*fn_expr);
                stack.push(*arg_expr);
            }
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            }
            | ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                stack.push(*ty);
                stack.push(*body);
            }
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                stack.push(*ty);
                stack.push(*val);
                stack.push(*body);
            }
            ExportExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                deps.insert(*type_name);
                stack.push(*struct_expr);
            }
            ExportExpr::MData { inner } => {
                stack.push(*inner);
            }
            ExportExpr::Lit(ExportLit::NatVal(_)) => {
                if let Some(nm) = env.names().lookup_dotted("Nat") {
                    deps.insert(nm);
                }
            }
            ExportExpr::Lit(ExportLit::StrVal(_)) => {
                if let Some(nm) = env.names().lookup_dotted("String") {
                    deps.insert(nm);
                }
            }
            ExportExpr::BVar(_) | ExportExpr::Sort(_) => {}
        }
    }
    Ok(())
}

fn build_delta_topo_order(
    checkpoint: &BaseEnvCheckpoint,
    overlay: &DeltaEnvOverlay,
    limits: &KernelCheckLimits,
) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    if overlay.decl_order.len() > limits.max_decls {
        return Err(NoStdKernelError::new(
            E_KERNEL_DECL_LIMIT_EXCEEDED,
            format!(
                "delta declarations ({}) exceed limit ({})",
                overlay.decl_order.len(),
                limits.max_decls
            ),
        ));
    }

    let env = KernelEnvSource::DeltaOverlay {
        checkpoint,
        overlay,
    };

    let mut rep_of: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_members: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

    let register_block = |rep: u32,
                          siblings: &[u32],
                          rep_of: &mut BTreeMap<u32, u32>,
                          block_members: &mut BTreeMap<u32, Vec<u32>>| {
        let mut members = Vec::with_capacity(siblings.len());
        for &sib in siblings {
            if !overlay.decls.contains_key(&sib) {
                continue;
            }
            if let alloc::collections::btree_map::Entry::Vacant(e) = rep_of.entry(sib) {
                e.insert(rep);
                members.push(sib);
            }
        }
        members.sort_by_key(|&m| match overlay.decls.get(&m).map(|d| d.kind) {
            Some(ExportDeclKind::Ind) => 0u8,
            Some(ExportDeclKind::Ctor) => 1u8,
            Some(ExportDeclKind::Rec) => 2u8,
            _ => 3u8,
        });
        block_members.insert(rep, members);
    };

    for &nm in &overlay.decl_order {
        if rep_of.contains_key(&nm) {
            continue;
        }
        if let Some(siblings) = overlay.inductive_siblings.get(&nm) {
            register_block(nm, siblings, &mut rep_of, &mut block_members);
        } else if let Some(decl) = overlay.decls.get(&nm) {
            match &decl.detail {
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    if let Some(siblings) = overlay.inductive_siblings.get(induct) {
                        register_block(*induct, siblings, &mut rep_of, &mut block_members);
                        continue;
                    }
                    rep_of.insert(nm, nm);
                    block_members.insert(nm, vec![nm]);
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules: _,
                    k: _,
                } => {
                    if let Some(&first_ind) = all.first() {
                        if let Some(siblings) = overlay.inductive_siblings.get(&first_ind) {
                            register_block(first_ind, siblings, &mut rep_of, &mut block_members);
                            continue;
                        }
                    }
                    rep_of.insert(nm, nm);
                    block_members.insert(nm, vec![nm]);
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ }
                | ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all: _,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    rep_of.insert(nm, nm);
                    block_members.insert(nm, vec![nm]);
                }
            }
        }
    }

    let collect_block_deps = |rep: u32| -> Result<Vec<u32>, NoStdKernelError> {
        let members = block_members.get(&rep).cloned().unwrap_or_else(|| vec![rep]);
        let is_ind_block = !members.is_empty()
            && members.iter().all(|&m| {
                overlay.decls.get(&m).is_some_and(|d| {
                    matches!(
                        d.kind,
                        ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
                    )
                })
            });
        let mut raw_deps: BTreeSet<u32> = BTreeSet::new();
        for &m in &members {
            let decl = overlay.decls.get(&m).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta declaration `{}` missing", env.names().display(m)),
                )
            })?;
            collect_env_expr_deps(env, decl.type_expr, &mut raw_deps)?;
            if let Some(v) = decl.value_expr {
                collect_env_expr_deps(env, v, &mut raw_deps)?;
            }
            match &decl.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => {
                    for &a in all {
                        raw_deps.insert(a);
                    }
                    for &c in ctors {
                        raw_deps.insert(c);
                    }
                }
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    raw_deps.insert(*induct);
                }
                ExportDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules,
                    k: _,
                } => {
                    for &a in all {
                        raw_deps.insert(a);
                    }
                    for r in rules {
                        raw_deps.insert(r.ctor);
                        collect_env_expr_deps(env, r.rhs, &mut raw_deps)?;
                    }
                }
                ExportDeclDetail::Axiom
                | ExportDeclDetail::Def { hints: _ }
                | ExportDeclDetail::Thm
                | ExportDeclDetail::Opaque
                | ExportDeclDetail::Quot { quot_kind: _ } => {}
            }
        }
        let mut dep_reps: Vec<u32> = Vec::with_capacity(raw_deps.len());
        let mut seen_reps: BTreeSet<u32> = BTreeSet::new();
        for dep in raw_deps {
            // Stop immediately at the pre-verified base checkpoint boundary!
            if checkpoint.verified_base_decl_ids.contains(&dep) {
                continue;
            }
            if !overlay.decls.contains_key(&dep) {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!(
                        "delta declaration `{}` references undeclared constant `{}`",
                        env.names().display(rep),
                        env.names().display(dep)
                    ),
                ));
            }
            let drep = *rep_of.get(&dep).unwrap_or(&dep);
            if drep == rep {
                if !is_ind_block {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_CYCLIC_DECL,
                        format!(
                            "self-cyclic delta declaration `{}` detected",
                            env.names().display(rep)
                        ),
                    ));
                }
                continue;
            }
            if seen_reps.insert(drep) {
                dep_reps.push(drep);
            }
        }
        Ok(dep_reps)
    };

    struct Frame {
        rep: u32,
        deps: Vec<u32>,
        next_idx: usize,
    }

    let mut state: BTreeMap<u32, VisitState> = BTreeMap::new();
    let mut topo_blocks: Vec<Vec<u32>> = Vec::new();
    let mut total_decls: usize = 0;

    for &nm in &overlay.decl_order {
        let root_rep = *rep_of.get(&nm).unwrap_or(&nm);
        if state.get(&root_rep).copied().unwrap_or(VisitState::Unvisited) == VisitState::Visited {
            continue;
        }
        let root_deps = collect_block_deps(root_rep)?;
        state.insert(root_rep, VisitState::Visiting);
        let mut stack: Vec<Frame> = vec![Frame {
            rep: root_rep,
            deps: root_deps,
            next_idx: 0,
        }];
        while let Some(frame) = stack.last_mut() {
            if frame.next_idx < frame.deps.len() {
                let next_rep = frame.deps[frame.next_idx];
                frame.next_idx = frame.next_idx.saturating_add(1);
                match state.get(&next_rep).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visited => continue,
                    VisitState::Visiting => {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_CYCLIC_DECL,
                            format!(
                                "cyclic delta declaration dependency involving `{}` detected",
                                env.names().display(next_rep)
                            ),
                        ));
                    }
                    VisitState::Unvisited => {
                        let ndeps = collect_block_deps(next_rep)?;
                        state.insert(next_rep, VisitState::Visiting);
                        stack.push(Frame {
                            rep: next_rep,
                            deps: ndeps,
                            next_idx: 0,
                        });
                    }
                }
            } else {
                let done_rep = frame.rep;
                stack.pop();
                state.insert(done_rep, VisitState::Visited);
                let members = block_members
                    .get(&done_rep)
                    .cloned()
                    .unwrap_or_else(|| vec![done_rep]);
                total_decls = total_decls.saturating_add(members.len());
                if total_decls > limits.max_decls {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_DECL_LIMIT_EXCEEDED,
                        format!(
                            "delta declarations ({total_decls}) exceed limit ({})",
                            limits.max_decls
                        ),
                    ));
                }
                topo_blocks.push(members);
            }
        }
    }

    Ok(topo_blocks)
}

fn env_level_matches_nat(env: KernelEnvSource<'_>, mut id: u64, expected: u64) -> bool {
    let mut rem = expected;
    for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
        match env.get_level(id) {
            Some(ExportLevel::Zero) => return rem == 0,
            Some(ExportLevel::Succ(inner)) => {
                if rem == 0 {
                    return false;
                }
                rem = rem.saturating_sub(1);
                id = inner;
            }
            _ => return false,
        }
    }
    false
}

fn verify_env_exact_ast(
    env: KernelEnvSource<'_>,
    mut expr_id: u64,
    expected: &OptionBNoStdExprAst,
    depth: usize,
) -> Result<(), NoStdKernelError> {
    let mis = |msg: String| NoStdKernelError::new(E_NOSTD_OPTB_STMT_MISMATCH, msg);
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return Err(mis(
            "expression depth limit exceeded during statement AST check".to_string(),
        ));
    }
    for _ in 0..64 {
        if let Some(ExportExpr::MData { inner }) = env.get_expr(expr_id) {
            expr_id = *inner;
        } else {
            break;
        }
    }
    let actual = env
        .get_expr(expr_id)
        .ok_or_else(|| mis(format!("dangling expression id 0x{expr_id:x}")))?;
    match (actual, expected) {
        (ExportExpr::BVar(a), OptionBNoStdExprAst::BVar(e)) if a == e => Ok(()),
        (ExportExpr::Sort(lid), OptionBNoStdExprAst::Sort(exp_lvl))
            if env_level_matches_nat(env, *lid, *exp_lvl) =>
        {
            Ok(())
        }
        (ExportExpr::Const { name, us: _ }, OptionBNoStdExprAst::Const(exp_name)) => {
            if env.names().matches_dotted_str(*name, exp_name) {
                Ok(())
            } else {
                Err(mis(format!(
                    "constant mismatch: expected `{exp_name}`, found `{}`",
                    env.names().display(*name)
                )))
            }
        }
        (ExportExpr::App { fn_expr, arg_expr }, OptionBNoStdExprAst::App(exp_fn, exp_arg)) => {
            verify_env_exact_ast(env, *fn_expr, exp_fn, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *arg_expr, exp_arg, depth.saturating_add(1))
        }
        (
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            },
            OptionBNoStdExprAst::Lam {
                ty: exp_ty,
                body: exp_body,
            },
        )
        | (
            ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            },
            OptionBNoStdExprAst::ForallE {
                ty: exp_ty,
                body: exp_body,
            },
        ) => {
            verify_env_exact_ast(env, *ty, exp_ty, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *body, exp_body, depth.saturating_add(1))
        }
        (
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            },
            OptionBNoStdExprAst::LetE {
                ty: exp_ty,
                val: exp_val,
                body: exp_body,
            },
        ) => {
            verify_env_exact_ast(env, *ty, exp_ty, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *val, exp_val, depth.saturating_add(1))?;
            verify_env_exact_ast(env, *body, exp_body, depth.saturating_add(1))
        }
        (
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            },
            OptionBNoStdExprAst::Proj {
                type_name: exp_tn,
                idx: exp_idx,
                struct_expr: exp_struct,
            },
        ) => {
            if !env.names().matches_dotted_str(*type_name, exp_tn) || idx != exp_idx {
                return Err(mis(format!(
                    "proj mismatch: expected `{exp_tn}.{exp_idx}`, found `{}.{idx}`",
                    env.names().display(*type_name)
                )));
            }
            verify_env_exact_ast(env, *struct_expr, exp_struct, depth.saturating_add(1))
        }
        (ExportExpr::Lit(ExportLit::NatVal(a)), OptionBNoStdExprAst::NatVal(e)) if a == e => Ok(()),
        (ExportExpr::Lit(ExportLit::StrVal(a)), OptionBNoStdExprAst::StrVal(e)) if a == e => Ok(()),
        _ => Err(mis(format!(
            "statement AST mismatch at depth {depth}: actual `{actual:?}` != expected `{expected:?}`"
        ))),
    }
}

/// Strictly decode an `NLD1` binary Merkle-delta wire payload and independently typecheck ONLY
/// the delta declarations directly on top of a pre-verified [`BaseEnvCheckpoint`].
///
/// Enforces fail-closed:
/// - `E_DELTA_PAYLOAD_HASH_MISMATCH` / `E_DELTA_TRUNCATED` / `E_DELTA_TRAILING_BYTES` / etc.
/// - `E_DELTA_BASE_CLOSURE_MISMATCH` (exact `base_closure_blake3` + `base_decl_count` parity)
/// - `E_DELTA_SHADOWS_BASE_DECL` (zero redefinition/shadowing of base declarations)
/// - `E_DELTA_FORBIDDEN_AXIOM` (strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`)
/// - `E_DELTA_UNPINNED_NESTED_INDUCTIVE` (zero `num_nested != 0` inductives in delta)
/// - Full Lean 4.35 CIC typechecking reusing `base_checkpoint`'s `KLevelArena` & `KExprArena`.
pub fn verify_binary_delta_export(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    let DeltaVerifyPolicy {
        ref target_root,
        ref expected_statement,
        max_wire_bytes,
        limits,
    } = *policy;

    validate_limits(&limits)?;

    let delta = decode_binary_delta_export_with_limit(delta_bytes, max_wire_bytes)
        .map_err(|e| NoStdKernelError::new(e.code, e.message))?;

    let overlay = build_delta_overlay(base_checkpoint, &delta)?;
    // Defense-in-depth P0-1 gate: cryptographically verify EVERY delta axiom against
    // `NOSTD_PINNED_PERMITTED_AXIOM_PINS` BEFORE topo-sort or typechecking begins.
    let pre_env = KernelEnvSource::DeltaOverlay {
        checkpoint: base_checkpoint,
        overlay: &overlay,
    };
    for (&nm, decl) in &overlay.decls {
        if decl.kind == ExportDeclKind::Axiom {
            let mut pinned_hex: Option<&str> = None;
            for &(allowed_name, digest_hex) in &NOSTD_PINNED_PERMITTED_AXIOM_PINS {
                if pre_env.names().matches_dotted_str(nm, allowed_name) {
                    pinned_hex = Some(digest_hex);
                    break;
                }
            }
            let Some(expected_hex) = pinned_hex else {
                return Err(NoStdKernelError::new(
                    E_DELTA_FORBIDDEN_AXIOM,
                    format!("delta declares forbidden axiom `{}`", pre_env.names().display(nm)),
                ));
            };
            let expected_digest = decode_hex32_strict(expected_hex)
                .map_err(|e| NoStdKernelError::new(E_DELTA_FORBIDDEN_AXIOM, e.message))?;
            let actual_digest = pre_env
                .compute_transitive_decl_digest_by_id(nm)
                .map_err(|e| NoStdKernelError::new(E_DELTA_FORBIDDEN_AXIOM, e.message))?;
            if actual_digest != expected_digest {
                return Err(NoStdKernelError::new(
                    E_DELTA_FORBIDDEN_AXIOM,
                    format!(
                        "forged delta axiom `{}`: transitive Merkle digest disagrees with pinned Lean 4.35 axiom",
                        pre_env.names().display(nm)
                    ),
                ));
            }
        }
    }
    let topo_blocks = build_delta_topo_order(base_checkpoint, &overlay, &limits)?;

    let mut checker = KernelChecker::new_with_delta(base_checkpoint, &overlay, limits);
    let mut delta_checked_decls: usize = 0;
    let mut delta_checked_theorems: usize = 0;
    let mut delta_checked_defs: usize = 0;
    let mut axioms_set: BTreeSet<String> = base_checkpoint.axioms_used.iter().cloned().collect();

    for block in &topo_blocks {
        for &nm in block {
            let decl = overlay.decls.get(&nm).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta declaration `{}` missing", checker.dag.names().display(nm)),
                )
            })?;
            checker.check_decl(decl).map_err(|mut err| {
                err.message = format!(
                    "in delta decl `{}` ({}): {}",
                    checker.dag.names().display(nm),
                    decl.kind.as_str(),
                    err.message
                );
                err
            })?;
            delta_checked_decls = delta_checked_decls.saturating_add(1);
            match decl.kind {
                ExportDeclKind::Thm => {
                    delta_checked_theorems = delta_checked_theorems.saturating_add(1);
                }
                ExportDeclKind::Def | ExportDeclKind::Opaque => {
                    delta_checked_defs = delta_checked_defs.saturating_add(1);
                }
                ExportDeclKind::Axiom => {
                    axioms_set.insert(checker.dag.names().display(nm));
                }
                ExportDeclKind::Ind
                | ExportDeclKind::Ctor
                | ExportDeclKind::Rec
                | ExportDeclKind::Quot => {}
            }
        }
    }

    let env = KernelEnvSource::DeltaOverlay {
        checkpoint: base_checkpoint,
        overlay: &overlay,
    };

    if let Some(ref root_str) = *target_root {
        let root_id = env.names().lookup_dotted(root_str).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("target root `{root_str}` absent from post-delta environment"),
            )
        })?;
        let root_decl = env.get_decl(root_id).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("target root `{root_str}` has no verified declaration"),
            )
        })?;
        if let Some(ref exp_ast) = *expected_statement {
            if root_decl.kind != ExportDeclKind::Thm || !root_decl.level_params.is_empty() {
                return Err(NoStdKernelError::new(
                    E_NOSTD_OPTB_STMT_MISMATCH,
                    format!(
                        "target root `{root_str}` must be a monomorphic theorem for statement binding"
                    ),
                ));
            }
            verify_env_exact_ast(env, root_decl.type_expr, exp_ast, 0)?;
        }
    } else if expected_statement.is_some() {
        return Err(NoStdKernelError::new(
            E_NOSTD_OPTB_STMT_MISMATCH,
            "DeltaVerifyPolicy.expected_statement requires target_root to be set",
        ));
    }

    let axioms_used: Vec<String> = NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| axioms_set.contains(a))
        .map(|&a| a.to_string())
        .collect();

    Ok(BinaryDeltaKernelReport {
        base_closure_blake3: delta.base_closure_blake3(),
        delta_payload_blake3: delta.delta_payload_blake3(),
        target_root: target_root.clone(),
        base_decl_count: base_checkpoint.base_decl_count(),
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        axioms_used,
        steps_used: checker.steps,
        delta_expr_nodes_allocated: checker.exprs.delta_len(),
        total_expr_nodes_in_env: checker.exprs.len(),
        delta_wire_bytes: delta.wire_bytes_len(),
    })
}

/// Alias for [`verify_binary_delta_export`] for ergonomic call-site readability.
pub fn verify_delta_against_base_checkpoint(
    base_checkpoint: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export(base_checkpoint, delta_bytes, policy)
}

impl crate::ports::NoStdLeanKernel {
    /// Parse `base_ndjson` and independently typecheck `roots` to mint a sealed
    /// [`BaseEnvCheckpoint`] for sub-5ms binary Merkle-delta replay.
    pub fn checkpoint_base_env(
        &self,
        base_ndjson: &[u8],
        roots: BaseCheckpointRoots<'_>,
        max_export_bytes: usize,
        limits: &KernelCheckLimits,
    ) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
        checkpoint_base_env(base_ndjson, roots, max_export_bytes, limits)
    }

    /// Independently typecheck `roots` in an already-parsed `ExportDag` to mint a sealed
    /// [`BaseEnvCheckpoint`].
    pub fn checkpoint_base_dag(
        &self,
        base_dag: ExportDag,
        roots: BaseCheckpointRoots<'_>,
        limits: &KernelCheckLimits,
    ) -> Result<BaseEnvCheckpoint, NoStdKernelError> {
        checkpoint_base_dag(base_dag, roots, limits)
    }

    /// Decode and independently typecheck an `NLD1` binary Merkle-delta export directly on top
    /// of a pre-verified [`BaseEnvCheckpoint`].
    pub fn verify_binary_delta_export(
        &self,
        base_checkpoint: &BaseEnvCheckpoint,
        delta_bytes: &[u8],
        policy: &DeltaVerifyPolicy,
    ) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_binary_delta_export(base_checkpoint, delta_bytes, policy)
    }

    /// Alias for [`Self::verify_binary_delta_export`].
    pub fn verify_delta_against_base_checkpoint(
        &self,
        base_checkpoint: &BaseEnvCheckpoint,
        delta_bytes: &[u8],
        policy: &DeltaVerifyPolicy,
    ) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
        verify_delta_against_base_checkpoint(base_checkpoint, delta_bytes, policy)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::option_b_dag::{
        audit_option_b_export_nostd, ByteListLayout, NoStdOptionBBinding, OptionBNoStdExpectedDef,
        OptionBNoStdExpectedDefValue, OptionBNoStdExprAst, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
        E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_INVALID_NAT_LIT, E_NOSTD_OPTB_STMT_MISMATCH,
        E_NOSTD_OPTB_UNBOUND_CONST,
    };
    use crate::ports::{NoStdLeanKernel, ProofKernelPort, NOSTD_LEAN_KERNEL_ID};
    use std::path::PathBuf;
    use std::process::Command;

    const PINNED_LEAN_BIN_DIR: &str =
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

    struct TempDirGuard(PathBuf);

    impl TempDirGuard {
        fn create(tag: &str) -> Self {
            let pid = std::process::id();
            let digest = blake3::hash(format!("noble-kernel-test-{tag}-{pid}").as_bytes());
            let hex = digest.to_hex();
            let dir = std::env::temp_dir().join(format!("noble-kn-{tag}-{pid}-{}", &hex[..12]));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }
    }

    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn compile_and_export_lean435(tag: &str, module: &str, source: &str, roots: &[&str]) -> Vec<u8> {
        let tmp = TempDirGuard::create(tag);
        let lean_path = tmp.0.join(format!("{module}.lean"));
        let olean_path = tmp.0.join(format!("{module}.olean"));
        std::fs::write(&lean_path, source).expect("write lean file");

        let lean_bin = format!("{PINNED_LEAN_BIN_DIR}/lean");
        let export_bin = format!("{PINNED_LEAN_BIN_DIR}/leanexport");
        let path_env = format!(
            "{PINNED_LEAN_BIN_DIR}:{}",
            std::env::var("PATH").unwrap_or_default()
        );

        let compile = Command::new(&lean_bin)
            .env("PATH", &path_env)
            .arg("-R")
            .arg(&tmp.0)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("run pinned lean 4.35");
        assert!(
            compile.status.success(),
            "lean 4.35 compile failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );

        let mut cmd = Command::new(&export_bin);
        cmd.env("PATH", &path_env)
            .env("LEAN_PATH", &tmp.0)
            .arg(module)
            .arg("--");
        for root in roots {
            cmd.arg(root);
        }
        let out = cmd.output().expect("run pinned leanexport 4.35");
        assert!(
            out.status.success(),
            "leanexport 4.35 failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout
    }

    /// Build a consumer-owned `NoStdOptionBBinding` by pinning the trusted prelude declarations
    /// from the clean export DAG and binding `artifact_bytes` + `expected_len_def`.
    fn build_consumer_binding(
        clean_dag: &ExportDag,
        artifact_bytes: &[u8],
    ) -> NoStdOptionBBinding {
        let prelude_anchors = [
            "Eq",
            "And",
            "Or",
            "Iff",
            "Nat",
            "Bool",
            "List",
            "List.length",
            "UInt8",
            "UInt8.instOfNat",
            "UInt8.ofNat",
            "OfNat.ofNat",
            "instOfNatNat",
            "BitVec.ofNat",
            "Quot",
            "Quot.mk",
            "Quot.lift",
            "propext",
            "Quot.sound",
        ];
        let mut pinned_base_decls = BTreeMap::new();
        for anchor in prelude_anchors {
            if clean_dag.get_decl_by_str(anchor).is_some() {
                let d = clean_dag
                    .compute_transitive_decl_digest(anchor)
                    .expect("compute prelude anchor digest");
                pinned_base_decls.insert(anchor.to_string(), d);
            }
        }

        // Theorem statement:
        // Eq.{1} Nat (List.length.{0} UInt8 artifact_bytes) expected_len_def
        let expected_statement = OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const("Eq".to_string()),
            vec![
                OptionBNoStdExprAst::Const("Nat".to_string()),
                OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("List.length".to_string()),
                    vec![
                        OptionBNoStdExprAst::Const("UInt8".to_string()),
                        OptionBNoStdExprAst::Const("artifact_bytes".to_string()),
                    ],
                ),
                OptionBNoStdExprAst::Const("expected_len_def".to_string()),
            ],
        );

        let expected_len_ast = OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
            vec![
                OptionBNoStdExprAst::Const("Nat".to_string()),
                OptionBNoStdExprAst::NatVal("4".to_string()),
                OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                    OptionBNoStdExprAst::NatVal("4".to_string()),
                ),
            ],
        );

        NoStdOptionBBinding {
            theorem_name: "master_verified_thm".to_string(),
            expected_statement,
            expected_defs: vec![
                OptionBNoStdExpectedDef {
                    name: "artifact_bytes".to_string(),
                    expected: OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                        layout: ByteListLayout::FlatU8,
                        expected_blake3: *blake3::hash(artifact_bytes).as_bytes(),
                        expected_len: artifact_bytes.len(),
                    },
                },
                OptionBNoStdExpectedDef {
                    name: "expected_len_def".to_string(),
                    expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(expected_len_ast),
                },
            ],
            pinned_base_decls,
            protected_namespaces: vec!["NobleMemSem".to_string()],
            max_export_bytes: 16 * 1024 * 1024,
        }
    }

    #[test]
    fn live_lean_435_export_roundtrip_and_six_forged_attacks() {
        let lean_src = r#"
inductive MyColor : Type where
  | red : MyColor
  | green : MyColor
  | blue : MyColor

def colorCode (c : MyColor) : Nat :=
  match c with
  | MyColor.red => 1
  | MyColor.green => 2
  | MyColor.blue => 3

structure MyPair (α β : Type) where
  fst : α
  snd : β

def myBoolFlip (b : Bool) : Bool :=
  match b with
  | Bool.false => Bool.true
  | Bool.true => Bool.false

def eqRel (_ _ : Bool) : Prop := True

def quotConst (q : Quot eqRel) : Nat :=
  Quot.lift (fun _ => (4 : Nat)) (fun _ _ _ => Eq.refl 4) q

theorem logic_and_quot_lemma (p q : Prop) (hpq : p ↔ q) :
    (p = q) ∧ (Quot.mk eqRel true = Quot.mk eqRel false) ∧ (True ∨ False) :=
  ⟨propext hpq, Quot.sound trivial, Or.inl trivial⟩

theorem aux_checks :
    (colorCode MyColor.blue = 3) ∧
    (myBoolFlip (myBoolFlip true) = true) ∧
    ((MyPair.mk (4 : Nat) true).fst = 4) ∧
    (quotConst (Quot.mk eqRel true) = 4) :=
  ⟨Eq.refl 3, Eq.refl true, Eq.refl 4, Eq.refl 4⟩

def artifact_bytes : List UInt8 := [0x48, 0x31, 0xc0, 0xc3]

def expected_len_def : Nat := 4

theorem master_verified_thm : List.length artifact_bytes = expected_len_def := by
  have _h1 := logic_and_quot_lemma True True Iff.rfl
  have _h2 := aux_checks
  exact Eq.refl 4
"#;

        let expected_bytes: [u8; 4] = [0x48, 0x31, 0xc0, 0xc3];
        let ndjson = compile_and_export_lean435(
            "full-roundtrip",
            "FullRoundtrip",
            lean_src,
            &["master_verified_thm", "artifact_bytes", "expected_len_def"],
        );

        let clean_dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024)
            .expect("parse real Lean 4.35 NDJSON export");
        let binding = build_consumer_binding(&clean_dag, &expected_bytes);
        let kernel = NoStdLeanKernel::new();
        let limits = KernelCheckLimits::default_nostd();

        // Positive roundtrip through ProofKernelPort + NoStdLeanKernel
        let receipt = ProofKernelPort::verify_option_b_export(&kernel, &ndjson, &binding, &limits)
            .expect("real Lean 4.35 export must pass C1 audit + #![no_std] CIC kernel");
        assert_eq!(receipt.kernel_id(), NOSTD_LEAN_KERNEL_ID);
        assert_eq!(receipt.theorem_name(), "master_verified_thm");
        assert_eq!(receipt.export_blake3(), *blake3::hash(&ndjson).as_bytes());
        assert!(receipt.checked_decls() >= 10);
        assert!(receipt.checked_theorems() >= 3);
        assert!(receipt.checked_defs() >= 4);
        assert_eq!(receipt.value_bound_defs(), 2);
        assert!(receipt.axioms().iter().any(|a| a == "propext"));
        assert!(receipt.axioms().iter().any(|a| a == "Quot.sound"));
        assert!(receipt.steps_used() > 0);
        std::eprintln!(
            "[nostd-lean435-kernel] PASS theorem={} checked_decls={} checked_theorems={} checked_defs={} axioms={:?} steps={} expr_nodes={}",
            receipt.theorem_name(),
            receipt.checked_decls(),
            receipt.checked_theorems(),
            receipt.checked_defs(),
            receipt.axioms(),
            receipt.steps_used(),
            receipt.expr_nodes_allocated(),
        );

        let ndjson_str = core::str::from_utf8(&ndjson).expect("ndjson is UTF-8");

        // --------------------------------------------------------------------
        // Attack 1: Swapped proof term of wrong type -> E_KERNEL_TYPE_MISMATCH
        // --------------------------------------------------------------------
        let thm_decl = clean_dag
            .get_decl_by_str("master_verified_thm")
            .expect("master_verified_thm decl");
        let def_decl = clean_dag
            .get_decl_by_str("expected_len_def")
            .expect("expected_len_def decl");
        let real_val = thm_decl.value_expr.expect("thm value");
        let wrong_val = def_decl.value_expr.expect("def value (Nat)");
        let old_val_frag = format!("\"value\":{real_val}");
        let new_val_frag = format!("\"value\":{wrong_val}");
        let mut swapped_lines: Vec<String> = Vec::new();
        let mut replaced_thm = false;
        for line in ndjson_str.lines() {
            if line.contains("\"thm\":") && line.contains(&old_val_frag) && !replaced_thm {
                swapped_lines.push(line.replacen(&old_val_frag, &new_val_frag, 1));
                replaced_thm = true;
            } else {
                swapped_lines.push(line.to_string());
            }
        }
        assert!(replaced_thm, "must locate master_verified_thm line to forge");
        let forged_swapped = swapped_lines.join("\n");
        let err1 = kernel
            .verify_option_b_export(forged_swapped.as_bytes(), &binding, &limits)
            .expect_err("Attack 1 (swapped proof term) must fail closed");
        assert_eq!(err1.code(), E_KERNEL_TYPE_MISMATCH);

        // --------------------------------------------------------------------
        // Attack 2: Injected sorryAx -> E_NOSTD_OPTB_FORBIDDEN_AXIOM + E_KERNEL_FORBIDDEN_AXIOM
        // --------------------------------------------------------------------
        let forged_sorry = format!(
            "{ndjson_str}\n{{\"in\":999991,\"str\":{{\"pre\":0,\"str\":\"sorryAx\"}}}}\n{{\"ie\":999991,\"sort\":0}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":999991,\"type\":999991}}}}\n"
        );
        let err2 = kernel
            .verify_option_b_export(forged_sorry.as_bytes(), &binding, &limits)
            .expect_err("Attack 2a (injected sorryAx) must fail C1 audit");
        assert_eq!(err2.code(), E_NOSTD_OPTB_FORBIDDEN_AXIOM);

        // Also test direct kernel rejection when a theorem directly uses sorryAx
        let forged_kernel_sorry = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"forged_thm\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":2}}\n",
            "{\"ie\":3,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":4,\"app\":{\"arg\":2,\"fn\":3}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":2,\"value\":4}}\n"
        );
        let sorry_dag = ExportDag::parse_ndjson(forged_kernel_sorry.as_bytes(), 1024 * 1024)
            .expect("parse forged sorry DAG");
        let err2b = check_export_dag_kernel(&sorry_dag, "forged_thm", &limits)
            .expect_err("Attack 2b (kernel reachable sorryAx) must fail closed");
        assert_eq!(err2b.code, E_KERNEL_FORBIDDEN_AXIOM);

        // --------------------------------------------------------------------
        // Attack 3: Cyclic def -> E_KERNEL_CYCLIC_DECL
        // --------------------------------------------------------------------
        let forged_cyclic = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"cycA\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"cycB\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"cycThm\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":2}}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":0,\"value\":1}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":1,\"value\":1}}\n"
        );
        let cyc_dag = ExportDag::parse_ndjson(forged_cyclic.as_bytes(), 1024 * 1024)
            .expect("parse cyclic def DAG");
        let err3 = check_export_dag_kernel(&cyc_dag, "cycThm", &limits)
            .expect_err("Attack 3 (cyclic def) must fail closed");
        assert_eq!(err3.code, E_KERNEL_CYCLIC_DECL);

        // --------------------------------------------------------------------
        // Attack 4: Wrong theorem statement AST -> E_NOSTD_OPTB_STMT_MISMATCH
        // --------------------------------------------------------------------
        let mut wrong_stmt_binding = binding.clone();
        wrong_stmt_binding.expected_statement = OptionBNoStdExprAst::Const("True".to_string());
        let err4 = kernel
            .verify_option_b_export(&ndjson, &wrong_stmt_binding, &limits)
            .expect_err("Attack 4 (wrong theorem statement AST) must fail closed");
        assert_eq!(err4.code(), E_NOSTD_OPTB_STMT_MISMATCH);

        // --------------------------------------------------------------------
        // Attack 5: Unbound non-base constant -> E_NOSTD_OPTB_UNBOUND_CONST
        // --------------------------------------------------------------------
        let mut unbound_binding = binding.clone();
        unbound_binding
            .expected_defs
            .retain(|d| d.name != "expected_len_def");
        let err5 = kernel
            .verify_option_b_export(&ndjson, &unbound_binding, &limits)
            .expect_err("Attack 5 (unbound non-base constant) must fail closed");
        assert_eq!(err5.code(), E_NOSTD_OPTB_UNBOUND_CONST);

        // --------------------------------------------------------------------
        // Attack 6: Tampered artifact byte in ByteListMatchingBlake3 -> E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH
        // --------------------------------------------------------------------
        let mut tampered_ndjson = ndjson_str.to_string();
        let needle = "\"natVal\":\"195\""; // 0xc3 == 195
        assert!(
            tampered_ndjson.contains(needle),
            "expected 0xc3 (195) natVal literal in artifact_bytes NDJSON"
        );
        tampered_ndjson = tampered_ndjson.replacen(needle, "\"natVal\":\"196\"", 1);
        let err6 = kernel
            .verify_option_b_export(tampered_ndjson.as_bytes(), &binding, &limits)
            .expect_err("Attack 6 (tampered artifact byte) must fail closed");
        assert_eq!(err6.code(), E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH);

        // --------------------------------------------------------------------
        // Bonus Guard: Fuel exhaustion fails closed with E_KERNEL_FUEL_EXHAUSTED
        // --------------------------------------------------------------------
        let tiny_limits = KernelCheckLimits {
            max_steps: 5,
            max_depth: 64,
            max_expr_nodes: 1000,
            max_decls: 1000,
        };
        let err_fuel = check_export_dag_kernel(&clean_dag, "master_verified_thm", &tiny_limits)
            .expect_err("tiny fuel budget must fail closed");
        assert_eq!(err_fuel.code, E_KERNEL_FUEL_EXHAUSTED);

        // Bonus Guard: Non-Prop theorem fails closed with E_KERNEL_THEOREM_NOT_PROP
        let non_prop_thm = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"bad_type_thm\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":1,\"value\":0}}\n"
        );
        let np_dag = ExportDag::parse_ndjson(non_prop_thm.as_bytes(), 1024 * 1024)
            .expect("parse non-Prop thm DAG");
        let err_np = check_export_dag_kernel(&np_dag, "bad_type_thm", &limits)
            .expect_err("non-Prop theorem must fail closed");
        assert_eq!(err_np.code, E_KERNEL_THEOREM_NOT_PROP);
    }

    #[test]
    fn p0_1_forged_quot_and_ctor_false_rejected() {
        // Reproduce exact gate-zposix #117 P0 #1 PoCs:
        // Compile a real Lean 4.35 module proving `List.length [0xcc, 0xcc, 0xcc, 0xcc] = 999999`
        // via `axiom fakeAx : False`, then rewrite `fakeAx`'s declaration line to:
        //   (a) forged `"quot"` (`"kind":"type"`) `fakeAx : False`
        //   (b) forged `"ctor"` (`"induct":<False>,"cidx":0,"numParams":0,"numFields":0`) `fakeAx : False`
        // Both MUST fail closed in BOTH `NoStdLeanKernel::verify_option_b_export` AND `check_export_dag_kernel`!
        let lean_src = r#"
axiom fakeAx : False

def artifact_bytes : List UInt8 := [0xcc, 0xcc, 0xcc, 0xcc]

def expected_len_def : Nat := 999999

theorem master_verified_thm : List.length artifact_bytes = expected_len_def :=
  False.elim fakeAx
"#;
        let ndjson = compile_and_export_lean435(
            "p0-1-forged",
            "P01Forged",
            lean_src,
            &["master_verified_thm", "artifact_bytes", "expected_len_def"],
        );
        let base_dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024).expect("parse base dag");
        let fake_ax_decl = base_dag.get_decl_by_str("fakeAx").expect("fakeAx decl");
        let false_type_expr = fake_ax_decl.type_expr;
        let ndjson_str = core::str::from_utf8(&ndjson).expect("utf8");

        // Locate the export name IDs for `fakeAx` and `False` from the NDJSON stream.
        let mut fake_ax_export_id: Option<u64> = None;
        let mut false_export_id: Option<u64> = None;
        for line in ndjson_str.lines() {
            if line.contains("\"str\":\"fakeAx\"") && line.contains("\"pre\":0") {
                if let Some(after) = line.strip_prefix("{\"in\":") {
                    if let Some(num_str) = after.split(',').next() {
                        fake_ax_export_id = num_str.parse::<u64>().ok();
                    }
                }
            }
            if line.contains("\"str\":\"False\"") && line.contains("\"pre\":0") {
                if let Some(after) = line.strip_prefix("{\"in\":") {
                    if let Some(num_str) = after.split(',').next() {
                        false_export_id = num_str.parse::<u64>().ok();
                    }
                }
            }
        }
        let fake_nid = fake_ax_export_id.expect("find fakeAx export id");
        let false_nid = false_export_id.expect("find False export id");

        let mut binding = build_consumer_binding(&base_dag, &[0xcc, 0xcc, 0xcc, 0xcc]);
        binding.expected_defs[1].expected = OptionBNoStdExpectedDefValue::ExactDefValueAst(
            OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
                vec![
                    OptionBNoStdExprAst::Const("Nat".to_string()),
                    OptionBNoStdExprAst::NatVal("999999".to_string()),
                    OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                        OptionBNoStdExprAst::NatVal("999999".to_string()),
                    ),
                ],
            ),
        );
        let kernel = NoStdLeanKernel::new();
        let limits = KernelCheckLimits::default_nostd();

        let axiom_needle = format!(
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{fake_nid},\"type\":{false_type_expr}}}}}"
        );
        assert!(
            ndjson_str.contains(&axiom_needle),
            "expected fakeAx axiom line `{axiom_needle}` in export"
        );

        // (a) Forged `"quot"` `fakeAx : False`
        let forged_quot_line = format!(
            "{{\"quot\":{{\"kind\":\"type\",\"levelParams\":[],\"name\":{fake_nid},\"type\":{false_type_expr}}}}}"
        );
        let forged_quot_ndjson = ndjson_str.replacen(&axiom_needle, &forged_quot_line, 1);
        assert!(
            kernel
                .verify_option_b_export(forged_quot_ndjson.as_bytes(), &binding, &limits)
                .is_err(),
            "P0 #1a: forged quot fakeAx : False MUST be rejected by verify_option_b_export"
        );
        let forged_quot_dag =
            ExportDag::parse_ndjson(forged_quot_ndjson.as_bytes(), 16 * 1024 * 1024)
                .expect("parse forged quot dag");
        let err_quot = check_export_dag_kernel(&forged_quot_dag, "master_verified_thm", &limits)
            .expect_err("P0 #1a: forged quot fakeAx : False MUST fail kernel check");
        assert_eq!(err_quot.code, E_KERNEL_INVALID_QUOT);

        // (b) Forged `"ctor"` `fakeAx : False`
        let forged_ctor_line = format!(
            "{{\"ctor\":{{\"cidx\":0,\"induct\":{false_nid},\"isUnsafe\":false,\"levelParams\":[],\"name\":{fake_nid},\"numFields\":0,\"numParams\":0,\"type\":{false_type_expr}}}}}"
        );
        let forged_ctor_ndjson = ndjson_str.replacen(&axiom_needle, &forged_ctor_line, 1);
        assert!(
            kernel
                .verify_option_b_export(forged_ctor_ndjson.as_bytes(), &binding, &limits)
                .is_err(),
            "P0 #1b: forged ctor fakeAx : False MUST be rejected by verify_option_b_export"
        );
        let forged_ctor_dag =
            ExportDag::parse_ndjson(forged_ctor_ndjson.as_bytes(), 16 * 1024 * 1024)
                .expect("parse forged ctor dag");
        let err_ctor = check_export_dag_kernel(&forged_ctor_dag, "master_verified_thm", &limits)
            .expect_err("P0 #1b: forged ctor fakeAx : False MUST fail kernel check");
        assert_eq!(err_ctor.code, E_KERNEL_INVALID_CTOR);

        // (c) Forged non-strictly-positive inductive `Bad | mk : (Bad -> False) -> Bad`
        let non_pos_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":4,\"str\":\"mk\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":4,\"str\":\"rec\"}}\n",
            "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"il\":2,\"param\":3}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":7,\"type\":3}}\n",
            "{\"ie\":5,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":7,\"type\":4}}\n",
            "{\"ie\":6,\"sort\":2}\n",
            "{\"ie\":7,\"bvar\":0}\n",
            "{\"ie\":8,\"bvar\":1}\n",
            "{\"ie\":9,\"forallE\":{\"binderInfo\":\"default\",\"body\":6,\"name\":7,\"type\":2}}\n",
            "{\"ie\":10,\"app\":{\"arg\":7,\"fn\":8}}\n",
            "{\"ie\":11,\"forallE\":{\"binderInfo\":\"default\",\"body\":10,\"name\":7,\"type\":2}}\n",
            "{\"ie\":12,\"forallE\":{\"binderInfo\":\"default\",\"body\":11,\"name\":7,\"type\":9}}\n",
            "{\"inductive\":{\"ctors\":[],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[3],\"name\":2,\"numIndices\":0,\"numMinors\":0,\"numMotives\":1,\"numParams\":0,\"rules\":[],\"type\":12}],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}\n",
            "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":4,\"isUnsafe\":false,\"levelParams\":[],\"name\":5,\"numFields\":1,\"numParams\":0,\"type\":5}],\"recs\":[],\"types\":[{\"all\":[4],\"ctors\":[5],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":4,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":1}]}}\n"
        );
        let non_pos_dag = ExportDag::parse_ndjson(non_pos_ndjson.as_bytes(), 1024 * 1024)
            .expect("parse non-positive ind dag");
        let err_pos = check_export_dag_kernel(&non_pos_dag, "Bad.mk", &limits)
            .expect_err("non-strictly-positive constructor MUST fail closed");
        assert_eq!(err_pos.code, E_KERNEL_INVALID_CTOR);

        // (d) Forged Rec eliminating a 2-ctor Prop inductive into Sort u -> E_KERNEL_ILLEGAL_PROP_ELIM
        let bad_prop_rec_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"TwoProp\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"a\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"b\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
            "{\"il\":1,\"param\":5}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":4,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"ie\":5,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":6,\"type\":2}}\n",
            "{\"ie\":6,\"bvar\":0}\n",
            "{\"ie\":7,\"bvar\":1}\n",
            "{\"ie\":8,\"bvar\":2}\n",
            "{\"ie\":9,\"bvar\":3}\n",
            "{\"ie\":10,\"app\":{\"arg\":3,\"fn\":6}}\n",
            "{\"ie\":11,\"app\":{\"arg\":4,\"fn\":7}}\n",
            "{\"ie\":12,\"app\":{\"arg\":6,\"fn\":9}}\n",
            "{\"ie\":13,\"forallE\":{\"binderInfo\":\"default\",\"body\":12,\"name\":6,\"type\":2}}\n",
            "{\"ie\":14,\"forallE\":{\"binderInfo\":\"default\",\"body\":13,\"name\":6,\"type\":11}}\n",
            "{\"ie\":15,\"forallE\":{\"binderInfo\":\"default\",\"body\":14,\"name\":6,\"type\":10}}\n",
            "{\"ie\":16,\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":6,\"type\":5}}\n",
            "{\"ie\":17,\"lam\":{\"binderInfo\":\"default\",\"body\":7,\"name\":6,\"type\":11}}\n",
            "{\"ie\":18,\"lam\":{\"binderInfo\":\"default\",\"body\":17,\"name\":6,\"type\":10}}\n",
            "{\"ie\":19,\"lam\":{\"binderInfo\":\"default\",\"body\":18,\"name\":6,\"type\":5}}\n",
            "{\"ie\":20,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":6,\"type\":11}}\n",
            "{\"ie\":21,\"lam\":{\"binderInfo\":\"default\",\"body\":20,\"name\":6,\"type\":10}}\n",
            "{\"ie\":22,\"lam\":{\"binderInfo\":\"default\",\"body\":21,\"name\":6,\"type\":5}}\n",
            "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":2},{\"cidx\":1,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":0,\"numParams\":0,\"type\":2}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[5],\"name\":4,\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":19},{\"ctor\":3,\"nfields\":0,\"rhs\":22}],\"type\":16}],\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}\n"
        );
        let bad_rec_dag = ExportDag::parse_ndjson(bad_prop_rec_ndjson.as_bytes(), 1024 * 1024)
            .expect("parse bad prop rec dag");
        let err_elim = check_export_dag_kernel(&bad_rec_dag, "TwoProp.rec", &limits)
            .expect_err("large elimination out of 2-ctor Prop inductive MUST fail closed");
        assert_eq!(err_elim.code, E_KERNEL_ILLEGAL_PROP_ELIM);
    }

    #[test]
    fn p0_2_leading_zero_natval_00_rejected() {
        // Reproduce exact gate-zposix #117 P0 #2 PoC: `"natVal":"00"` MUST fail closed in BOTH
        // `audit_option_b_export_nostd` AND `check_export_dag_kernel`!
        let lean_src = r#"
theorem nat42_check : Nat.beq 42 Nat.zero = false := rfl
"#;
        let ndjson = compile_and_export_lean435(
            "p0-2-nat00",
            "P02Nat00",
            lean_src,
            &["nat42_check"],
        );
        let clean_dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024).expect("parse clean dag");
        let ndjson_str = core::str::from_utf8(&ndjson).expect("utf8");
        assert!(
            ndjson_str.contains("\"natVal\":\"42\""),
            "expected natVal 42 in export"
        );
        let poisoned_ndjson = ndjson_str.replacen("\"natVal\":\"42\"", "\"natVal\":\"00\"", 1);

        let binding = NoStdOptionBBinding {
            theorem_name: "nat42_check".to_string(),
            expected_statement: OptionBNoStdExprAst::Const("True".to_string()),
            expected_defs: Vec::new(),
            pinned_base_decls: BTreeMap::new(),
            protected_namespaces: Vec::new(),
            max_export_bytes: 16 * 1024 * 1024,
        };

        // 1. `audit_option_b_export_nostd` rejects `"natVal":"00"` fail-closed.
        let err_audit = audit_option_b_export_nostd(poisoned_ndjson.as_bytes(), &binding)
            .expect_err("P0 #2: leading-zero natVal \"00\" MUST fail audit_option_b_export_nostd");
        assert_eq!(err_audit.code, E_NOSTD_OPTB_INVALID_NAT_LIT);

        // 2. `NoStdLeanKernel::verify_option_b_export` rejects `"natVal":"00"` fail-closed.
        let kernel = NoStdLeanKernel::new();
        let limits = KernelCheckLimits::default_nostd();
        let err_port = kernel
            .verify_option_b_export(poisoned_ndjson.as_bytes(), &binding, &limits)
            .expect_err("P0 #2: leading-zero natVal \"00\" MUST fail verify_option_b_export");
        assert_eq!(err_port.code(), E_NOSTD_OPTB_INVALID_NAT_LIT);

        // 3. `check_export_dag_kernel` independently rejects non-canonical `NatVal("00")` fail-closed.
        let mut mutated_dag = clean_dag;
        let nat_expr_id = mutated_dag
            .debug_find_first_nat_lit_expr_id()
            .expect("find NatVal expr in clean dag");
        assert!(mutated_dag.debug_override_nat_lit(nat_expr_id, "00".to_string()));
        let err_kernel = check_export_dag_kernel(&mutated_dag, "nat42_check", &limits)
            .expect_err("P0 #2: leading-zero NatVal(\"00\") MUST fail check_export_dag_kernel");
        assert_eq!(err_kernel.code, E_KERNEL_INVALID_NAT_LIT);

        // 4. Direct decimal helper guards.
        assert_eq!(parse_nat_u128("00"), None);
        assert_eq!(parse_nat_u128("01"), None);
        assert_eq!(parse_nat_u128("0"), Some(0));
        assert_eq!(dec_decimal_str("00"), None);
        assert_eq!(dec_decimal_str("0"), None);
        assert_eq!(dec_decimal_str("1"), Some("0".to_string()));
    }

    #[test]
    fn p0_3_shadowed_nat_add_999_cannot_prove_false() {
        // Reproduce exact gate-zposix #117 P0 #3 PoC:
        // Shadow `def Nat.add (_ _ : Nat) : Nat := 999` and attempt to prove `False` by exploiting
        // `Nat.add 0 0 = 0` (old unpinned builtin) vs `Nat.add 0 = fun _ => 999` (eta unfolding).
        // With cryptographic Lean 4.35 Merkle pinning on `Nat` + `Nat.*`, shadowed `Nat.add` MUST
        // NOT trigger `try_reduce_nat_builtin` and MUST fail closed with `E_KERNEL_TYPE_MISMATCH`!
        let lean_src = r#"
def shadowedAdd (_ _ : Nat) : Nat := 999

axiom spoofEqZero : shadowedAdd 0 0 = 0

theorem nat_add_bug : False := by
  have h1 : shadowedAdd 0 0 = 0 := spoofEqZero
  have h2 : shadowedAdd 0 = (fun _ => 999) := Eq.refl (fun _ => 999)
  have h3 : shadowedAdd 0 0 = 999 := congrFun h2 0
  have h4 : (999 : Nat) = 0 := Eq.trans (Eq.symm h3) h1
  exact Nat.noConfusion h4

theorem real_nat_refl : Eq (Nat.zero) (Nat.zero) := Eq.refl Nat.zero
"#;
        let ndjson = compile_and_export_lean435(
            "p0-3-nat-add-shadow",
            "P03NatAddShadow",
            lean_src,
            &["real_nat_refl", "nat_add_bug"],
        );
        let base_dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024).expect("parse base");
        let ndjson_str = core::str::from_utf8(&ndjson).expect("utf8");

        // Find export IDs for `Nat`, `shadowedAdd`, `spoofEqZero`, and `Eq.refl Nat.zero`.
        let mut nat_nid: Option<u64> = None;
        let mut shadowed_nid: Option<u64> = None;
        let mut spoof_nid: Option<u64> = None;
        let mut spoof_const_eid: Option<u64> = None;
        for line in ndjson_str.lines() {
            if line.contains("\"str\":\"Nat\"") && line.contains("\"pre\":0") {
                if let Some(num_str) = line.strip_prefix("{\"in\":").and_then(|s| s.split(',').next()) {
                    nat_nid = num_str.parse::<u64>().ok();
                }
            }
            if line.contains("\"str\":\"shadowedAdd\"") && line.contains("\"pre\":0") {
                if let Some(num_str) = line.strip_prefix("{\"in\":").and_then(|s| s.split(',').next()) {
                    shadowed_nid = num_str.parse::<u64>().ok();
                }
            }
            if line.contains("\"str\":\"spoofEqZero\"") && line.contains("\"pre\":0") {
                if let Some(num_str) = line.strip_prefix("{\"in\":").and_then(|s| s.split(',').next()) {
                    spoof_nid = num_str.parse::<u64>().ok();
                }
            }
        }
        let nat_nid = nat_nid.expect("find Nat export id");
        let shadowed_nid = shadowed_nid.expect("find shadowedAdd export id");
        let spoof_nid = spoof_nid.expect("find spoofEqZero export id");

        let refl_zero_eid = base_dag
            .get_decl_by_str("real_nat_refl")
            .expect("real_nat_refl decl")
            .value_expr
            .expect("Eq.refl Nat.zero expr id");

        let spoof_name_pat = format!("\"name\":{spoof_nid},");
        let spoof_name_end = format!("\"name\":{spoof_nid}}}");
        let mut spoof_expr_line_old: Option<String> = None;
        for line in ndjson_str.lines() {
            if line.contains("\"ie\":")
                && line.contains("\"const\":")
                && (line.contains(&spoof_name_pat) || line.contains(&spoof_name_end))
            {
                if let Some(after_ie) = line.split("\"ie\":").nth(1) {
                    let num_str: String = after_ie
                        .chars()
                        .take_while(|c| c.is_ascii_digit())
                        .collect();
                    spoof_const_eid = num_str.parse::<u64>().ok();
                    spoof_expr_line_old = Some(line.to_string());
                }
            }
        }
        let spoof_const_eid = spoof_const_eid.unwrap_or_else(|| {
            panic!("find spoofEqZero const expr id (spoof_nid={spoof_nid})")
        });
        let spoof_expr_line_old = spoof_expr_line_old.expect("old spoof expr line");

        // Rewrite:
        // 1. Rename `shadowedAdd` -> `Nat.add` (`{"in":shadowed_nid,"str":{"pre":nat_nid,"str":"add"}}`)
        // 2. Replace `spoofEqZero` const expr with `mdata` pointing to `Eq.refl Nat.zero` (so proof term
        //    attempts `h1 : Nat.add 0 0 = 0 := Eq.refl Nat.zero` with ZERO axioms!)
        // 3. Drop the `spoofEqZero` axiom declaration line.
        let mut rewritten: Vec<String> = Vec::new();
        let old_name_line = format!(
            "{{\"in\":{shadowed_nid},\"str\":{{\"pre\":0,\"str\":\"shadowedAdd\"}}}}"
        );
        let new_name_line = format!(
            "{{\"in\":{shadowed_nid},\"str\":{{\"pre\":{nat_nid},\"str\":\"add\"}}}}"
        );
        let new_spoof_expr_line = format!(
            "{{\"ie\":{spoof_const_eid},\"mdata\":{{\"data\":{{}},\"expr\":{refl_zero_eid}}}}}"
        );
        let spoof_ax_frag = format!("\"name\":{spoof_nid},");
        let mut renamed = false;
        let mut replaced_expr = false;
        let mut dropped_ax = false;
        for line in ndjson_str.lines() {
            if line == old_name_line {
                rewritten.push(new_name_line.clone());
                renamed = true;
            } else if line == spoof_expr_line_old {
                rewritten.push(new_spoof_expr_line.clone());
                replaced_expr = true;
            } else if line.contains("\"axiom\":") && line.contains(&spoof_ax_frag) {
                dropped_ax = true;
            } else {
                rewritten.push(line.to_string());
            }
        }
        assert!(renamed && replaced_expr && dropped_ax, "rewrite PoC lines");

        let poc_ndjson = rewritten.join("\n");
        let poc_dag = ExportDag::parse_ndjson(poc_ndjson.as_bytes(), 16 * 1024 * 1024)
            .expect("parse shadowed Nat.add PoC DAG");
        assert!(
            poc_dag.axioms().is_empty(),
            "PoC DAG uses zero axioms (pure shadowed Nat.add)"
        );
        let limits = KernelCheckLimits::default_nostd();
        let err = check_export_dag_kernel(&poc_dag, "nat_add_bug", &limits)
            .expect_err("P0 #3: shadowed `def Nat.add := 999` MUST NOT prove False");
        assert_eq!(err.code, E_KERNEL_TYPE_MISMATCH);

        // Positive check: genuine pinned Lean 4.35 `Nat.{add,sub,mul,div,mod,pow,beq,ble}` all pass!
        let real_nat_src = r#"
theorem all_real_nat_ops :
    (Nat.add 100 234 = 334) ∧ (Nat.sub 50 17 = 33) ∧ (Nat.mul 12 13 = 156) ∧
    (Nat.div 100 7 = 14) ∧ (Nat.mod 100 7 = 2) ∧ (Nat.pow 2 10 = 1024) ∧
    (Nat.beq 42 42 = true) ∧ (Nat.ble 10 20 = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
"#;
        let real_nd = compile_and_export_lean435(
            "p0-3-real-nat-ops",
            "P03RealNatOps",
            real_nat_src,
            &["all_real_nat_ops"],
        );
        let real_dag =
            ExportDag::parse_ndjson(&real_nd, 16 * 1024 * 1024).expect("parse real nat ops");
        let report = check_export_dag_kernel(&real_dag, "all_real_nat_ops", &limits)
            .expect("genuine pinned Lean 4.35 Nat.* ops MUST pass fast-path kernel check");
        assert!(report.axioms_used().is_empty());
    }

    #[test]
    fn p2_1_proj_prop_prior_field_and_universe_arity_rejected() {
        // 1. P2 #1a: `Proj(Exists, 1, e)` projects a Prop field across a NON-Prop prior field `w : α`
        //    of the Prop structure `Exists` -> MUST fail closed with `E_KERNEL_ILLEGAL_PROP_ELIM`!
        let lean_src = r#"
theorem ex_base (h : Exists (fun n : Nat => n = 0)) : True := trivial
"#;
        let ndjson = compile_and_export_lean435(
            "p2-1-proj",
            "P21Proj",
            lean_src,
            &["ex_base"],
        );
        let base_dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024).expect("parse base");
        let ndjson_str = core::str::from_utf8(&ndjson).expect("utf8");

        let mut exists_nid: Option<u64> = None;
        for line in ndjson_str.lines() {
            if line.contains("\"str\":\"Exists\"") && line.contains("\"pre\":0") {
                if let Some(num_str) = line.strip_prefix("{\"in\":").and_then(|s| s.split(',').next()) {
                    exists_nid = num_str.parse::<u64>().ok();
                }
            }
        }
        let exists_nid = exists_nid.expect("find Exists export id");
        let ex_base_decl = base_dag.get_decl_by_str("ex_base").expect("ex_base decl");
        // Extract domain `Exists (fun n : Nat => n = 0)` from `ex_base : Exists ... -> True`
        let ExportExpr::ForallE {
            binder_name: _,
            binder_info: _,
            ty: exists_ty_eid,
            body: _,
        } = *base_dag.get_expr(ex_base_decl.type_expr).expect("ex_base ty")
        else {
            panic!("expected ForallE for ex_base");
        };

        // Append `bad_proj_thm : ∀ (h : Exists (fun n : Nat => n = 0)), Proj(Exists, 0, h) = 0 := fun h => Proj(Exists, 1, h)`
        // Even simpler: `bad_proj_def : ∀ (h : Exists ...), (fun _ : Nat => True) 0 := fun h => let _ := Proj(Exists, 1, h); True.intro`
        // Better: infer type of `fun (h : Exists ...) => Proj(Exists, 1, h)` directly in a `def` whose type doesn't matter because `infer_type_core` checks `Proj(Exists, 1, h)` BEFORE checking equality!
        let bad_proj_ndjson = format!(
            "{ndjson_str}\n\
{{\"in\":999801,\"str\":{{\"pre\":0,\"str\":\"bad_proj_def\"}}}}\n\
{{\"ie\":999801,\"bvar\":0}}\n\
{{\"ie\":999802,\"proj\":{{\"idx\":1,\"struct\":999801,\"typeName\":{exists_nid}}}}}\n\
{{\"ie\":999803,\"lam\":{{\"binderInfo\":\"default\",\"body\":999802,\"name\":999801,\"type\":{exists_ty_eid}}}}}\n\
{{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":999801,\"safety\":\"safe\",\"type\":{},\"value\":999803}}}}\n",
            ex_base_decl.type_expr
        );
        let bad_proj_dag = ExportDag::parse_ndjson(bad_proj_ndjson.as_bytes(), 16 * 1024 * 1024)
            .expect("parse bad proj dag");
        let limits = KernelCheckLimits::default_nostd();
        let err_proj = check_export_dag_kernel(&bad_proj_dag, "bad_proj_def", &limits)
            .expect_err("P2 #1a: Proj(Exists, 1, h) across non-Prop field 0 MUST fail closed");
        assert_eq!(err_proj.code, E_KERNEL_ILLEGAL_PROP_ELIM);

        // 2. P2 #1b: Universe arity mismatch in `inst_levels` MUST fail closed with `E_KERNEL_UNIVERSE_ARITY_MISMATCH`.
        let mut lvl_arena = KLevelArena::new(64);
        let p0 = lvl_arena.alloc(KLevel::Param(1)).expect("param 1");
        let err_arity = lvl_arena
            .inst_levels(p0, &[1, 2], &[KLevelId(0)], 0)
            .expect_err("P2 #1b: inst_levels arity mismatch MUST fail closed");
        assert_eq!(err_arity.code, E_KERNEL_UNIVERSE_ARITY_MISMATCH);
    }

    #[test]
    fn rejects_unpinned_and_tampered_nested_inductive_fail_closed() {
        use crate::option_b_dag::{
            audit_option_b_export_nostd, NoStdOptionBBinding, OptionBNoStdExprAst,
            E_NOSTD_OPTB_PARSE_INVALID,
        };

        // 1. Unpinned `num_nested = 1` inductive (`EvilNested`) MUST fail closed in BOTH
        //    `audit_option_b_export_nostd` (`E_NOSTD_OPTB_PARSE_INVALID`) and
        //    `check_export_dag_kernel` (`E_KERNEL_INVALID_IND`).
        let unpinned_nested = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"EvilNested\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"evil_thm\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":1,\"isRec\":true,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":2,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[]}}\n\
{\"def\":{\"name\":3,\"levelParams\":[],\"type\":2,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n";
        let dag_unpinned = ExportDag::parse_ndjson(unpinned_nested.as_bytes(), 1024 * 1024)
            .expect("parse unpinned nested DAG");
        let err_k1 = check_export_dag_kernel(&dag_unpinned, "evil_thm", &KernelCheckLimits::default_nostd())
            .expect_err("unpinned num_nested=1 inductive MUST fail closed in NoStdLeanKernel");
        assert_eq!(err_k1.code, E_KERNEL_INVALID_IND);

        let binding = NoStdOptionBBinding {
            theorem_name: "evil_thm".to_string(),
            expected_statement: OptionBNoStdExprAst::Const("EvilNested".to_string()),
            expected_defs: Vec::new(),
            pinned_base_decls: BTreeMap::new(),
            protected_namespaces: Vec::new(),
            max_export_bytes: 1024 * 1024,
        };
        let err_c1 = audit_option_b_export_nostd(unpinned_nested.as_bytes(), &binding)
            .expect_err("unpinned num_nested=1 inductive MUST fail closed in option_b_dag");
        assert_eq!(err_c1.code, E_NOSTD_OPTB_PARSE_INVALID);

        // 2. Spoofed `Lean.Syntax` (`num_nested = 2` with matching name but forged constructor/digest)
        //    MUST ALSO fail closed because Merkle digest disagrees with compiled-in Lean 4.35 pin!
        let spoofed_syntax = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Lean\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Syntax\"}}\n\
{\"in\":3,\"str\":{\"pre\":2,\"str\":\"missing\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"spoof_def\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}\n\
{\"inductive\":{\"types\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[2],\"ctors\":[3],\"numNested\":2,\"isRec\":true,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":3,\"levelParams\":[],\"type\":2,\"induct\":2,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[]}}\n\
{\"def\":{\"name\":4,\"levelParams\":[],\"type\":2,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n";
        let dag_spoof = ExportDag::parse_ndjson(spoofed_syntax.as_bytes(), 1024 * 1024)
            .expect("parse spoofed Lean.Syntax DAG");
        let err_k2 = check_export_dag_kernel(&dag_spoof, "spoof_def", &KernelCheckLimits::default_nostd())
            .expect_err("spoofed Lean.Syntax with forged Merkle digest MUST fail closed");
        assert_eq!(err_k2.code, E_KERNEL_INVALID_IND);

        let err_c2 = audit_option_b_export_nostd(spoofed_syntax.as_bytes(), &binding)
            .expect_err("spoofed Lean.Syntax MUST fail closed in option_b_dag");
        assert_eq!(err_c2.code, E_NOSTD_OPTB_PARSE_INVALID);
    }

    #[test]
    fn p0_1_negative_occurrence_non_mutual_ind_block_exploit_rejected() {
        // Exact P0-1 exploit: I1.mk : (I2 -> False) -> I1 and I2.mk : I1 -> I2 stuffed into ONE
        // JSON `"inductive"` block with non-mutual `all:[I1]` and `all:[I2]`.
        let block_exploit = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"I1\"}}\n\
{\"in\":3,\"str\":{\"pre\":2,\"str\":\"mk\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"I2\"}}\n\
{\"in\":5,\"str\":{\"pre\":4,\"str\":\"mk\"}}\n\
{\"in\":6,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
{\"in\":7,\"str\":{\"pre\":0,\"str\":\"f\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":4,\"const\":{\"name\":4,\"us\":[]}}\n\
{\"ie\":5,\"forallE\":{\"name\":6,\"type\":4,\"body\":2,\"binderInfo\":\"default\"}}\n\
{\"ie\":6,\"forallE\":{\"name\":7,\"type\":5,\"body\":3,\"binderInfo\":\"default\"}}\n\
{\"ie\":7,\"forallE\":{\"name\":6,\"type\":3,\"body\":4,\"binderInfo\":\"default\"}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n\
{\"inductive\":{\"types\":[\
{\"name\":2,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[2],\"ctors\":[3],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false},\
{\"name\":4,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[4],\"ctors\":[5],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}\
],\"ctors\":[\
{\"name\":3,\"levelParams\":[],\"type\":6,\"induct\":2,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false},\
{\"name\":5,\"levelParams\":[],\"type\":7,\"induct\":4,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}\
],\"recs\":[]}}\n";
        let err_parse = ExportDag::parse_ndjson(block_exploit.as_bytes(), 1024 * 1024)
            .expect_err("P0-1: non-mutual I1/I2 stuffed into one JSON inductive block MUST fail ExportDag::parse_ndjson");
        assert_eq!(err_parse.code, crate::option_b_dag::E_NOSTD_OPTB_PARSE_INVALID);

        // Defense-in-depth: even if I1 and I2 are emitted as separate single-inductive records
        // with mutually cyclic ctors, NoStdLeanKernel MUST reject the cross-block cycle!
        let separate_cyclic_exploit = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"I1\"}}\n\
{\"in\":3,\"str\":{\"pre\":2,\"str\":\"mk\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"I2\"}}\n\
{\"in\":5,\"str\":{\"pre\":4,\"str\":\"mk\"}}\n\
{\"in\":6,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
{\"in\":7,\"str\":{\"pre\":0,\"str\":\"f\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":4,\"const\":{\"name\":4,\"us\":[]}}\n\
{\"ie\":5,\"forallE\":{\"name\":6,\"type\":4,\"body\":2,\"binderInfo\":\"default\"}}\n\
{\"ie\":6,\"forallE\":{\"name\":7,\"type\":5,\"body\":3,\"binderInfo\":\"default\"}}\n\
{\"ie\":7,\"forallE\":{\"name\":6,\"type\":3,\"body\":4,\"binderInfo\":\"default\"}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n\
{\"inductive\":{\"types\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[2],\"ctors\":[3],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":3,\"levelParams\":[],\"type\":6,\"induct\":2,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[]}}\n\
{\"inductive\":{\"types\":[{\"name\":4,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[4],\"ctors\":[5],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":5,\"levelParams\":[],\"type\":7,\"induct\":4,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[]}}\n";
        let dag_cyc = ExportDag::parse_ndjson(separate_cyclic_exploit.as_bytes(), 1024 * 1024)
            .expect("separate non-mutual records parse syntactically");
        let err_k = check_export_dag_kernel(&dag_cyc, "I1.mk", &KernelCheckLimits::default_nostd())
            .expect_err("P0-1 defense-in-depth: cyclic non-mutual I1/I2 MUST fail NoStdLeanKernel");
        assert_eq!(err_k.code, E_KERNEL_CYCLIC_DECL);
    }

    #[test]
    fn p1_4_empty_eq_ctors_quot_lift_returns_err_instead_of_panic() {
        let empty_eq_quot = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Quot\"}}\n\
{\"in\":3,\"str\":{\"pre\":2,\"str\":\"lift\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"u\"}}\n\
{\"in\":5,\"str\":{\"pre\":0,\"str\":\"v\"}}\n\
{\"il\":1,\"param\":4}\n\
{\"il\":2,\"param\":5}\n\
{\"ie\":0,\"sort\":0}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[4],\"type\":0,\"numParams\":2,\"numIndices\":1,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n\
{\"quot\":{\"name\":2,\"levelParams\":[4],\"type\":0,\"kind\":\"type\"}}\n\
{\"quot\":{\"name\":3,\"levelParams\":[4,5],\"type\":0,\"kind\":\"lift\"}}\n";
        let dag = ExportDag::parse_ndjson(empty_eq_quot.as_bytes(), 1024 * 1024)
            .expect("parse empty-Eq Quot.lift DAG");
        let err = check_export_dag_kernel(&dag, "Quot.lift", &KernelCheckLimits::default_nostd())
            .expect_err("P1-4: empty Eq.ctors with Quot.lift MUST return clean Err, not panic");
        assert_eq!(err.code, E_KERNEL_INVALID_QUOT);
    }

    #[test]
    fn p2_5_recursive_inductive_claiming_is_rec_false_rejected() {
        let fake_nonrec = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"FakeNat\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"succ\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"n\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"forallE\":{\"name\":3,\"type\":2,\"body\":2,\"binderInfo\":\"default\"}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":3,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[]}}\n";
        let dag = ExportDag::parse_ndjson(fake_nonrec.as_bytes(), 1024 * 1024)
            .expect("parse recursive inductive with isRec=false");
        let err = check_export_dag_kernel(&dag, "FakeNat.succ", &KernelCheckLimits::default_nostd())
            .expect_err("P2-5: recursive inductive claiming isRec=false MUST fail closed");
        assert_eq!(err.code, E_KERNEL_INVALID_CTOR);
    }

    #[test]
    fn r2_p1_12_ind_cannot_reference_rec_and_ctor_cannot_reference_sibling_ctor_or_rec() {
        // 1. Ind type referencing its own unverified Rec MUST fail closed (`E_KERNEL_INVALID_IND`).
        //    `BadInd : (BadInd.rec -> Type)` where `BadInd.rec : Prop` (bogus unverified Rec).
        let ind_refs_rec = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BadInd\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":3,\"forallE\":{\"name\":3,\"type\":2,\"body\":1,\"binderInfo\":\"default\"}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":3,\"numParams\":1,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[{\"name\":2,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":1,\"numIndices\":0,\"numMotives\":1,\"numMinors\":0,\"rules\":[],\"k\":false,\"isUnsafe\":false}]}}\n";
        let dag1 = ExportDag::parse_ndjson(ind_refs_rec.as_bytes(), 1024 * 1024)
            .expect("parse ind-refs-rec DAG");
        let err1 = check_export_dag_kernel(&dag1, "BadInd", &KernelCheckLimits::default_nostd())
            .expect_err("R2-P1-12: Ind type referencing own Rec MUST fail closed");
        assert_eq!(err1.code, E_KERNEL_INVALID_IND);

        // 2. Ctor type referencing unverified sibling Ctor MUST fail closed (`E_KERNEL_INVALID_CTOR`).
        //    `BadCtorInd : Type`, `c0 : Prop` (bogus), `c1 : BadCtorInd.c0 -> BadCtorInd`.
        let ctor_refs_sibling = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BadCtorInd\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"c0\"}}\n\
{\"in\":3,\"str\":{\"pre\":1,\"str\":\"c1\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":4,\"forallE\":{\"name\":4,\"type\":3,\"body\":2,\"binderInfo\":\"default\"}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2,3],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":2,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false},{\"name\":3,\"levelParams\":[],\"type\":4,\"induct\":1,\"cidx\":1,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[]}}\n";
        let dag2 = ExportDag::parse_ndjson(ctor_refs_sibling.as_bytes(), 1024 * 1024)
            .expect("parse ctor-refs-sibling DAG");
        let err2 = check_export_dag_kernel(&dag2, "BadCtorInd.c1", &KernelCheckLimits::default_nostd())
            .expect_err("R2-P1-12: Ctor type referencing sibling Ctor MUST fail closed");
        assert_eq!(err2.code, E_KERNEL_INVALID_CTOR);

        // 3. Ctor type referencing unverified Rec of its own block MUST fail closed (`E_KERNEL_INVALID_CTOR`).
        let ctor_refs_rec = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BadRecInd\"}}\n\
{\"in\":2,\"str\":{\"pre\":1,\"str\":\"c0\"}}\n\
{\"in\":3,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
{\"il\":1,\"succ\":0}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"sort\":1}\n\
{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}\n\
{\"ie\":4,\"forallE\":{\"name\":4,\"type\":3,\"body\":2,\"binderInfo\":\"default\"}}\n\
{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":4,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[{\"name\":3,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[],\"k\":false,\"isUnsafe\":false}]}}\n";
        let dag3 = ExportDag::parse_ndjson(ctor_refs_rec.as_bytes(), 1024 * 1024)
            .expect("parse ctor-refs-rec DAG");
        let err3 = check_export_dag_kernel(&dag3, "BadRecInd.c0", &KernelCheckLimits::default_nostd())
            .expect_err("R2-P1-12: Ctor type referencing own Rec MUST fail closed");
        assert_eq!(err3.code, E_KERNEL_INVALID_CTOR);
    }
}
