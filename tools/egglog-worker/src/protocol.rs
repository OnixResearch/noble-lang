use serde::{Deserialize, Serialize};

/// Disjoint producer resource caps enforced inside `noble-egglog-worker`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Budgets {
    #[serde(default = "default_max_iterations")]
    pub max_iterations: usize,
    #[serde(default = "default_max_enodes")]
    pub max_enodes: usize,
    #[serde(default = "default_max_steps")]
    pub max_steps: usize,
}

impl Default for Budgets {
    fn default() -> Self {
        Self {
            max_iterations: default_max_iterations(),
            max_enodes: default_max_enodes(),
            max_steps: default_max_steps(),
        }
    }
}

const fn default_max_iterations() -> usize {
    8
}
const fn default_max_enodes() -> usize {
    50_000
}
const fn default_max_steps() -> usize {
    256
}

/// Non-authoritative producer diagnostics.
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct ProducerStats {
    pub iterations: usize,
    pub enodes: usize,
    pub elapsed_ms: u64,
    #[serde(default)]
    pub rules_used: Vec<String>,
}

/// Pure `BitVec 64` / `Bool` expression AST for `EGG-P1`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum Expr {
    Var {
        name: String,
    },
    Lit {
        value: i64,
    },
    Add {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Sub {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Mul {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// Explicitly unsupported ops (trigger `outside-profile` before saturation).
    Div {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Effect {
        name: String,
    },
    Pair {
        left: Box<Expr>,
        right: Box<Expr>,
    },
}

/// Contextual hypothesis for `EGG-P1`.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum Hypothesis {
    Eq {
        name: String,
        lhs: Expr,
        rhs: Expr,
    },
    Lt {
        name: String,
        lhs: Expr,
        rhs: Expr,
    },
    Le {
        name: String,
        lhs: Expr,
        rhs: Expr,
    },
    /// Signed 64-bit interval bound: `lo <= expr.toInt /\ expr.toInt <= hi`.
    InRange {
        name: String,
        expr: Expr,
        lo: i64,
        hi: i64,
    },
    /// Exact bit fact: `expr = 0 \/ expr = 1`.
    IsBit {
        name: String,
        expr: Expr,
    },
    /// Alignment / grid divisibility: `(2 : Int)^log2 | expr.toInt` (`0 <= log2 <= 63`).
    OnGrid {
        name: String,
        expr: Expr,
        log2: u32,
    },
}

/// Target proof goal for `EGG-P1`.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ProofGoal {
    Eq {
        lhs: Expr,
        rhs: Expr,
    },
    Lt {
        lhs: Expr,
        rhs: Expr,
    },
    Le {
        lhs: Expr,
        rhs: Expr,
    },
    /// Signed 64-bit interval bound (e.g., guard-elimination or contract range obligation).
    InRange {
        expr: Expr,
        lo: i64,
        hi: i64,
    },
    /// Exact bit goal: `expr = 0 \/ expr = 1`.
    IsBit {
        expr: Expr,
    },
    /// Power-of-two grid alignment goal: `(2 : Int)^log2 | expr.toInt`.
    OnGrid {
        expr: Expr,
        log2: u32,
    },
}

/// Request to synthesize a complete `MC1Proof.lean` directly from Noble's generated `MC1Obligation`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ContractProveRequest {
    pub obligation_lean: String,
    #[serde(default)]
    pub budgets: Budgets,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct EggP1Request {
    /// `"mc1"` (emits closed tactic-free Lean 4.35 proof) or `"preuse-r3"` (emits Noble S-expr).
    pub target: String,
    #[serde(default)]
    pub vars: Vec<String>,
    pub goal: ProofGoal,
    #[serde(default)]
    pub hypotheses: Vec<Hypothesis>,
    /// Reviewed exported lemma module alias for `preuse-r3` (e.g. `"bv64-algebra@1"`).
    #[serde(default)]
    pub lemma_module: Option<String>,
    #[serde(default)]
    pub budgets: Budgets,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum NgraphNode {
    Input {
        slot: u32,
    },
    Const {
        value: i64,
    },
    I64Add {
        a: u32,
        b: u32,
    },
    I64Sub {
        a: u32,
        b: u32,
    },
    I64Mul {
        a: u32,
        b: u32,
    },
    I64Eq {
        a: u32,
        b: u32,
    },
    /// Trapping / guarded / unsupported nodes.
    I64Div {
        a: u32,
        b: u32,
    },
    GuardExact {
        value_node: u32,
        exact: i64,
    },
    F32Op {
        name: String,
    },
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct InputFact {
    pub node: u32,
    pub exact: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CostModel {
    Nodes,
    Belt,
    U32Pair,
}

impl Default for CostModel {
    fn default() -> Self {
        Self::Nodes
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NgraphOptRequest {
    #[serde(default = "default_profile")]
    pub profile: String,
    pub nodes: Vec<NgraphNode>,
    pub outputs: Vec<u32>,
    #[serde(default)]
    pub input_facts: Vec<InputFact>,
    #[serde(default)]
    pub cost_model: CostModel,
    #[serde(default)]
    pub budgets: Budgets,
}

fn default_profile() -> String {
    "ngraph-i64/0".to_string()
}

/// One emitted `ngraph-cert/3` rewrite instruction (matches `cert_algebra::Rule` tokens 0..=15).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct AlgebraCertStep {
    pub rule_token: u64,
    pub rule_name: String,
    pub node: u32,
    pub operands: [u32; 2],
    pub aux: u32,
    pub first_bits: u64,
    pub second_bits: u64,
    pub claimed: u64,
}

/// One emitted `ngraph-cert-scoped/0` fold instruction (matches `cert_scoped::Rule`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ScopedCertStep {
    pub kind: String,
    pub node: u32,
    pub operands: [u32; 2],
    pub first_scope: String,
    pub first_guard: Option<u32>,
    pub first_bits: u64,
    pub second_scope: String,
    pub second_guard: Option<u32>,
    pub second_bits: u64,
    pub claimed: u64,
}

/// Stack / `WIRE-GRAPH-01` program AST with Datalog safety annotations.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum WireExpr {
    Id,
    Swap,
    Dup {
        is_data: bool,
    },
    Drop {
        is_data: bool,
    },
    Atom {
        name: String,
        #[serde(default)]
        has_effect: bool,
        #[serde(default)]
        trapping: bool,
        #[serde(default = "default_true")]
        is_data: bool,
        #[serde(default)]
        alloc_cost: u64,
        #[serde(default = "default_one")]
        step_cost: u64,
    },
    Dip {
        body: Box<WireExpr>,
    },
    Compose {
        left: Box<WireExpr>,
        right: Box<WireExpr>,
    },
    Reflect {
        body: Box<WireExpr>,
    },
}

const fn default_true() -> bool {
    true
}
const fn default_one() -> u64 {
    1
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct WireOptRequest {
    pub expr: WireExpr,
    #[serde(default)]
    pub budgets: Budgets,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct BabbleProgram {
    pub name: String,
    pub tokens: Vec<String>,
    #[serde(default)]
    pub has_effect: bool,
    #[serde(default)]
    pub trapping: bool,
    #[serde(default = "default_true")]
    pub is_data: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct BabbleExtractRequest {
    pub programs: Vec<BabbleProgram>,
    #[serde(default = "default_max_defs")]
    pub max_defs: usize,
    #[serde(default = "default_min_occ")]
    pub min_occurrences: usize,
    #[serde(default)]
    pub budgets: Budgets,
}

const fn default_max_defs() -> usize {
    4
}
const fn default_min_occ() -> usize {
    2
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ExtractedDef {
    pub name: String,
    pub body_tokens: Vec<String>,
    pub stack_in_arity: usize,
    pub stack_out_arity: usize,
    pub occurrences: usize,
    pub mdl_savings: usize,
    pub equivalence_law: String,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct RefactoredProgram {
    pub name: String,
    pub original_tokens: Vec<String>,
    pub normalized_tokens: Vec<String>,
    pub refactored_tokens: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct BabbleExtractResult {
    pub mdl_before: usize,
    pub mdl_after: usize,
    pub library_cost: usize,
    pub corpus_cost_after: usize,
    pub extracted_defs: Vec<ExtractedDef>,
    pub refactored_programs: Vec<RefactoredProgram>,
    pub rejected_unsafe_programs: Vec<String>,
}

/// Top-level worker request envelope.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "mode", rename_all = "kebab-case")]
pub enum Request {
    EggP1(EggP1Request),
    ContractProve(ContractProveRequest),
    NgraphOpt(NgraphOptRequest),
    WireOpt(WireOptRequest),
    BabbleExtract(BabbleExtractRequest),
}

/// Top-level worker response envelope matching `design.md` §5 taxonomy.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Response {
    pub schema: String,
    /// `"ok"` | `"unknown"` | `"unsupported"`
    pub status: String,
    /// `"checked-candidate"` | `"producer-exhausted"` | `"outside-profile"` | `"producer-internal"` | `"no-proof-found"`
    pub category: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_proof: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_theorem: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub preuse_term: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ngraph_cert_steps: Option<Vec<AlgebraCertStep>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scoped_cert_steps: Option<Vec<ScopedCertStep>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prune_unreachable: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub optimized_wire: Option<WireExpr>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub wire_steps: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cost_summary: Option<CostSummary>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub babble_result: Option<BabbleExtractResult>,
    pub stats: ProducerStats,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CostSummary {
    pub orig_alloc_cost: u64,
    pub opt_alloc_cost: u64,
    pub orig_step_cost: u64,
    pub opt_step_cost: u64,
    pub orig_nodes: usize,
    pub opt_nodes: usize,
    pub orig_depth: usize,
    pub opt_depth: usize,
    pub orig_model_cost: u64,
    pub opt_model_cost: u64,
}

impl Response {
    pub fn unsupported(category: &str, msg: impl Into<String>) -> Self {
        Self {
            schema: "noble-egglog-worker/v1".to_string(),
            status: "unsupported".to_string(),
            category: category.to_string(),
            message: Some(msg.into()),
            lean_proof: None,
            lean_theorem: None,
            preuse_term: None,
            ngraph_cert_steps: None,
            scoped_cert_steps: None,
            prune_unreachable: None,
            optimized_wire: None,
            wire_steps: None,
            cost_summary: None,
            babble_result: None,
            stats: ProducerStats::default(),
        }
    }

    pub fn unknown(category: &str, msg: impl Into<String>, stats: ProducerStats) -> Self {
        Self {
            schema: "noble-egglog-worker/v1".to_string(),
            status: "unknown".to_string(),
            category: category.to_string(),
            message: Some(msg.into()),
            lean_proof: None,
            lean_theorem: None,
            preuse_term: None,
            ngraph_cert_steps: None,
            scoped_cert_steps: None,
            prune_unreachable: None,
            optimized_wire: None,
            wire_steps: None,
            cost_summary: None,
            babble_result: None,
            stats,
        }
    }
}
