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

use crate::option_b_dag::{
    ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel, ExportLit,
    QuotKind, ReducibilityHint, NOSTD_PERMITTED_AXIOMS,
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
/// Denial code: CIC type mismatch (`is_def_eq(inferred, expected) == false`).
pub const E_KERNEL_TYPE_MISMATCH: &str = "E_KERNEL_TYPE_MISMATCH";
/// Denial code: theorem type does not inhabit `Prop` (`Sort 0`).
pub const E_KERNEL_THEOREM_NOT_PROP: &str = "E_KERNEL_THEOREM_NOT_PROP";
/// Denial code: expression expected to be a type (`Sort u`) is not a sort.
pub const E_KERNEL_NOT_A_TYPE: &str = "E_KERNEL_NOT_A_TYPE";
/// Denial code: applied expression is not a function (`ForallE`).
pub const E_KERNEL_NOT_A_FUNCTION: &str = "E_KERNEL_NOT_A_FUNCTION";
/// Denial code: invalid structure projection or illegal `Prop` elimination.
pub const E_KERNEL_INVALID_PROJ: &str = "E_KERNEL_INVALID_PROJ";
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

struct KLevelArena {
    nodes: Vec<KLevel>,
    intern: BTreeMap<KLevel, KLevelId>,
    max_nodes: usize,
}

impl KLevelArena {
    fn new(max_nodes: usize) -> Self {
        let mut arena = Self {
            nodes: Vec::with_capacity(64),
            intern: BTreeMap::new(),
            max_nodes,
        };
        arena.nodes.push(KLevel::Zero);
        arena.intern.insert(KLevel::Zero, KLevelId(0));
        arena
    }

    fn zero(&self) -> KLevelId {
        KLevelId(0)
    }

    fn get(&self, id: KLevelId) -> KLevel {
        self.nodes[id.0 as usize]
    }

    fn alloc(&mut self, lvl: KLevel) -> Result<KLevelId, NoStdKernelError> {
        if let Some(&id) = self.intern.get(&lvl) {
            return Ok(id);
        }
        if self.nodes.len() >= self.max_nodes {
            return Err(NoStdKernelError::new(
                E_KERNEL_ALLOC_EXCEEDED,
                "universe level arena capacity exceeded",
            ));
        }
        let id = u32::try_from(self.nodes.len()).map_err(|_| {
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
                        return Ok(args[i]);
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

#[derive(Clone, Debug, PartialEq, Eq)]
enum KLiteral {
    Nat(String),
    Str(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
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

struct KExprArena {
    nodes: Vec<KExprNode>,
    max_nodes: usize,
}

impl KExprArena {
    fn new(max_nodes: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(256),
            max_nodes,
        }
    }

    fn len(&self) -> usize {
        self.nodes.len()
    }

    fn get(&self, id: KExprId) -> &KExpr {
        &self.nodes[id.0 as usize].expr
    }

    fn loose_bvar_range(&self, id: KExprId) -> u32 {
        self.nodes[id.0 as usize].loose_bvar_range
    }

    fn has_fvar(&self, id: KExprId) -> bool {
        self.nodes[id.0 as usize].has_fvar
    }

    fn alloc(&mut self, expr: KExpr) -> Result<KExprId, NoStdKernelError> {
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
        let id = u32::try_from(self.nodes.len()).map_err(|_| {
            NoStdKernelError::new(E_KERNEL_ALLOC_EXCEEDED, "expression arena id overflow")
        })?;
        self.nodes.push(KExprNode {
            expr,
            loose_bvar_range,
            has_fvar,
        });
        Ok(KExprId(id))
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
    if s.is_empty() || s == "0" || !s.bytes().all(|b| b.is_ascii_digit()) {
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
    s.parse::<u128>().ok()
}

// ============================================================================
// 3. Embedded CIC Typechecker Engine
// ============================================================================

struct KernelChecker<'a> {
    dag: &'a ExportDag,
    limits: KernelCheckLimits,
    steps: u64,
    levels: KLevelArena,
    exprs: KExprArena,
    export_level_map: BTreeMap<u64, KLevelId>,
    export_expr_map: BTreeMap<u64, KExprId>,
    lctx: Vec<LocalDecl>,
    next_fvar: u32,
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
}

impl<'a> KernelChecker<'a> {
    fn new(dag: &'a ExportDag, limits: KernelCheckLimits) -> Self {
        let names = dag.names();
        Self {
            dag,
            limits,
            steps: 0,
            levels: KLevelArena::new(limits.max_expr_nodes),
            exprs: KExprArena::new(limits.max_expr_nodes),
            export_level_map: BTreeMap::new(),
            export_expr_map: BTreeMap::new(),
            lctx: Vec::with_capacity(64),
            next_fvar: 1,
            checked_type_cache: BTreeMap::new(),
            inferred_type_cache: BTreeMap::new(),
            closed_whnf_cache: BTreeMap::new(),
            nm_nat: names.lookup_dotted("Nat"),
            nm_nat_zero: names.lookup_dotted("Nat.zero"),
            nm_nat_succ: names.lookup_dotted("Nat.succ"),
            nm_string: names.lookup_dotted("String"),
            nm_bool_true: names.lookup_dotted("Bool.true"),
            nm_bool_false: names.lookup_dotted("Bool.false"),
        }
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
                ExportExpr::BVar(_) | ExportExpr::Lit(_) => {}
            }
        }
        Ok(())
    }

    fn import_expr(&mut self, export_id: u64, depth: usize) -> Result<KExprId, NoStdKernelError> {
        self.check_depth(depth)?;
        self.consume_step()?;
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
        let names = self.dag.names();
        if args.len() == 2 {
            let is_nat_bin = names.matches_dotted_str(name, "Nat.add")
                || names.matches_dotted_str(name, "Nat.sub")
                || names.matches_dotted_str(name, "Nat.mul")
                || names.matches_dotted_str(name, "Nat.div")
                || names.matches_dotted_str(name, "Nat.mod")
                || names.matches_dotted_str(name, "Nat.pow")
                || names.matches_dotted_str(name, "Nat.beq")
                || names.matches_dotted_str(name, "Nat.ble");
            if !is_nat_bin {
                return Ok(None);
            }
            let Some(a) = self.eval_nat_u128(args[0], depth.saturating_add(1))? else {
                return Ok(None);
            };
            let Some(b) = self.eval_nat_u128(args[1], depth.saturating_add(1))? else {
                return Ok(None);
            };
            if names.matches_dotted_str(name, "Nat.beq") {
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
                return Ok(None);
            }
            if names.matches_dotted_str(name, "Nat.ble") {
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
                return Ok(None);
            }
            let val_opt = if names.matches_dotted_str(name, "Nat.add") {
                a.checked_add(b)
            } else if names.matches_dotted_str(name, "Nat.sub") {
                Some(a.saturating_sub(b))
            } else if names.matches_dotted_str(name, "Nat.mul") {
                a.checked_mul(b)
            } else if names.matches_dotted_str(name, "Nat.div") {
                Some(a.checked_div(b).unwrap_or(0))
            } else if names.matches_dotted_str(name, "Nat.mod") {
                Some(a.checked_rem(b).unwrap_or(a))
            } else if names.matches_dotted_str(name, "Nat.pow") {
                u32::try_from(b).ok().and_then(|exp| a.checked_pow(exp))
            } else {
                None
            };
            if let Some(v) = val_opt {
                return Ok(Some(
                    self.exprs.alloc(KExpr::Lit(KLiteral::Nat(v.to_string())))?,
                ));
            }
        }
        Ok(None)
    }

    fn expand_nat_lit_step(&mut self, e: KExprId) -> Result<Option<KExprId>, NoStdKernelError> {
        let KExpr::Lit(KLiteral::Nat(s)) = self.exprs.get(e).clone() else {
            return Ok(None);
        };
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
            all: _,
            ref ctors,
            is_rec,
            is_reflexive: _,
            num_nested: _,
        } = ind_decl.detail
        else {
            return Ok(None);
        };
        if is_rec || num_indices != 0 || ctors.len() != 1 {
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
        let cacheable = self.lctx.is_empty() && !self.exprs.has_fvar(orig);
        if cacheable {
            if let Some(&cached) = self.closed_whnf_cache.get(&orig) {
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

        let cacheable = self.lctx.is_empty() && !self.exprs.has_fvar(e);
        if cacheable {
            if check {
                if let Some(&cached) = self.checked_type_cache.get(&e) {
                    return Ok(cached);
                }
            } else if let Some(&cached) = self.inferred_type_cache.get(&e) {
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
            KExpr::Lit(KLiteral::Nat(_)) => {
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
                    all: _,
                    ref ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } = ind_decl.detail
                else {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "Proj typeName is not an inductive type",
                    ));
                };
                if ctors.len() != 1 || num_indices != 0 || (ty_args.len() as u64) != num_params {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_INVALID_PROJ,
                        "Proj requires a 1-constructor non-indexed structure",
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
                        ty: _,
                        body,
                    } = *self.exprs.get(cur_ty)
                    else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_INVALID_PROJ,
                            "malformed structure constructor field telescope",
                        ));
                    };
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
                        E_KERNEL_INVALID_PROJ,
                        "illegal projection of non-Prop field from Prop structure",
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
            all: _,
            ref ctors,
            is_rec,
            is_reflexive: _,
            num_nested: _,
        } = ind_decl.detail
        else {
            return Ok(false);
        };
        if is_rec
            || num_indices != 0
            || ctors.len() != 1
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
    // Declaration Checking
    // ========================================================================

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
                if !NOSTD_PERMITTED_AXIOMS
                    .iter()
                    .any(|a| self.dag.names().matches_dotted_str(decl.name, a))
                {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_FORBIDDEN_AXIOM,
                        format!(
                            "reachable forbidden axiom `{}`",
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
            ExportDeclDetail::Ind {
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
            }
            | ExportDeclDetail::Quot { quot_kind: _ } => {
                let _ = self.ensure_sort(ty_k, 0)?;
                Ok(())
            }
            ExportDeclDetail::Rec {
                all: _,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules,
                k: _,
            } => {
                let _ = self.ensure_sort(ty_k, 0)?;
                for rule in rules {
                    let Some(cdecl) = self.dag.get_decl(rule.ctor) else {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_UNKNOWN_CONST,
                            format!(
                                "recursor `{}` rule references unknown ctor `{}`",
                                self.dag.names().display(decl.name),
                                self.dag.names().display(rule.ctor)
                            ),
                        ));
                    };
                    if cdecl.kind != ExportDeclKind::Ctor {
                        return Err(NoStdKernelError::new(
                            E_KERNEL_TYPE_MISMATCH,
                            format!(
                                "recursor `{}` rule target `{}` is not a constructor",
                                self.dag.names().display(decl.name),
                                self.dag.names().display(rule.ctor)
                            ),
                        ));
                    }
                    self.validate_expr_level_params(rule.rhs, &allowed_lps)?;
                    let rhs_k = self.import_expr(rule.rhs, 0)?;
                    let _ = self.infer_type_core(rhs_k, true, 0)?;
                }
                Ok(())
            }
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
    if dag.get_decl(root_name).is_none() {
        return Err(NoStdKernelError::new(
            E_KERNEL_UNKNOWN_CONST,
            format!(
                "target root `{}` absent from export DAG",
                dag.names().display(root_name)
            ),
        ));
    }

    // Group each inductive block into a single SCC representative so intra-block
    // Ind/Ctor/Rec mutual references are permitted while ANY cycle involving Def/Thm/Opaque/Axiom
    // or across distinct inductive blocks fails closed with E_KERNEL_CYCLIC_DECL.
    let mut rep_of: BTreeMap<u32, u32> = BTreeMap::new();
    let mut block_members: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

    let register_block = |rep: u32,
                          siblings: &[u32],
                          rep_of: &mut BTreeMap<u32, u32>,
                          block_members: &mut BTreeMap<u32, Vec<u32>>| {
        let mut members = Vec::with_capacity(siblings.len());
        for &sib in siblings {
            if let alloc::collections::btree_map::Entry::Vacant(e) = rep_of.entry(sib) {
                e.insert(rep);
                members.push(sib);
            }
        }
        members.sort_by_key(|&m| match dag.get_decl(m).map(|d| d.kind) {
            Some(ExportDeclKind::Ind) => 0u8,
            Some(ExportDeclKind::Ctor) => 1u8,
            Some(ExportDeclKind::Rec) => 2u8,
            _ => 3u8,
        });
        block_members.insert(rep, members);
    };

    for &nm in dag.decl_order() {
        if rep_of.contains_key(&nm) {
            continue;
        }
        if let Some(siblings) = dag.inductive_siblings(nm) {
            register_block(nm, siblings, &mut rep_of, &mut block_members);
        } else if let Some(decl) = dag.get_decl(nm) {
            match &decl.detail {
                ExportDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => {
                    if let Some(siblings) = dag.inductive_siblings(*induct) {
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
                        if let Some(siblings) = dag.inductive_siblings(first_ind) {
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

    let root_rep = *rep_of.get(&root_name).unwrap_or(&root_name);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::option_b_dag::{
        ByteListLayout, NoStdOptionBBinding, OptionBNoStdExpectedDef,
        OptionBNoStdExpectedDefValue, OptionBNoStdExprAst, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
        E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_STMT_MISMATCH, E_NOSTD_OPTB_UNBOUND_CONST,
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
}
