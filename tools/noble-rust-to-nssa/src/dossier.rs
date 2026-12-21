#![forbid(unsafe_code)]
//! Automatic 4-Layer Content-Addressed Dual-Spec Dossier & 100% Mutation-Kill Gate Synthesizer.
//!
//! Uses Noble's exact domain-separated BLAKE3 canonical JSON identity:
//!   `BLAKE3(domain || 0x00 || canonical_json)`
//! and fails closed with `E_SPEC_MUTANT_SURVIVED` whenever any semantic mutant survives.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};
use serde_json::Value;

pub const DOMAIN_SPEC_V1: &str = "noble-spec/v1";
pub const DOMAIN_CONTRACT_V1: &str = "noble-contract/v1";
pub const DOMAIN_ABI_V1: &str = "noble-abi/v1";
pub const DOMAIN_DOSSIER_V1: &str = "noble-dossier/v1";
pub const DOMAIN_DUAL_SPEC_V1: &str = "noble-dual-spec/v1";

pub const MIN_REQUIRED_MUTANTS: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DossierError {
    pub code: String,
    pub message: String,
    pub surviving_mutants: Vec<String>,
}

impl DossierError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            surviving_mutants: Vec::new(),
        }
    }

    pub fn mutant_survived(surviving: Vec<String>) -> Self {
        Self {
            code: "E_SPEC_MUTANT_SURVIVED".to_string(),
            message: format!(
                "{} semantic mutant(s) survived corpus discrimination: {}",
                surviving.len(),
                surviving.join(", ")
            ),
            surviving_mutants: surviving,
        }
    }
}

impl fmt::Display for DossierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for DossierError {}

/// Recursively canonicalize JSON with lexicographically sorted object keys.
pub fn canonicalize_json_value(v: &Value) -> Value {
    match v {
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => v.clone(),
        Value::Array(items) => Value::Array(items.iter().map(canonicalize_json_value).collect()),
        Value::Object(map) => {
            let mut sorted: BTreeMap<String, Value> = BTreeMap::new();
            for (k, val) in map {
                sorted.insert(k.clone(), canonicalize_json_value(val));
            }
            let mut out = serde_json::Map::with_capacity(sorted.len());
            for (k, val) in sorted {
                out.insert(k, val);
            }
            Value::Object(out)
        }
    }
}

pub fn canonical_json_string(v: &Value) -> Result<String, DossierError> {
    let canon = canonicalize_json_value(v);
    serde_json::to_string(&canon)
        .map_err(|e| DossierError::new("E_DOSSIER_JSON", format!("canonical JSON error: {e}")))
}

pub fn blake3_domain_hex(domain: &str, payload: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(payload);
    hasher.finalize().to_hex().to_string()
}

/// Concrete test case for dual-spec differential checking and mutation killing.
#[derive(Clone, Debug)]
pub struct ParserTestCase {
    pub name: String,
    pub op: i64,
    pub wire_bytes: Vec<u8>,
    pub expected_rc: i64,
    pub violated_clause: String,
}

/// Evaluator closure for a semantic mutant.
pub type MutantEvaluator = Box<dyn Fn(i64, &[u8]) -> i64>;

/// Semantic mutant evaluated against the test corpus.
pub struct SemanticMutant {
    pub id: String,
    pub description: String,
    pub eval: MutantEvaluator,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DecisionRow {
    pub case: String,
    pub rc: i64,
    pub mutation: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DualSpecSummary {
    pub agreed: bool,
    pub cases_checked: usize,
    pub agreement_blake3: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MutantResult {
    pub id: String,
    pub description: String,
    pub killed: bool,
    pub killed_by_case: Option<String>,
    pub expected_rc: Option<i64>,
    pub mutant_rc: Option<i64>,
    pub violated_clause: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MutationKillSummary {
    pub total_mutants: usize,
    pub killed_count: usize,
    pub kill_rate: f64,
    pub mutation_evidence_scope: String,
    pub results: Vec<MutantResult>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DossierIdentity {
    pub spec_domain: String,
    pub spec_sem_id: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub ssa_blake3: String,
    pub lean_module: String,
    pub lean_spec_def: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FrozenSpecDossier {
    pub schema: String,
    pub frozen: bool,
    pub entry_symbol: String,
    pub standard: String,
    pub identity: DossierIdentity,
    pub spec_canonical_json: String,
    pub contract_canonical_json: String,
    pub abi_canonical_json: String,
    pub decision_table: Vec<DecisionRow>,
    pub dual_spec_agreement: DualSpecSummary,
    pub mutation_kill_summary: MutationKillSummary,
    pub verification_tier: String,
    pub dossier_blake3: String,
}

pub struct DossierBuildInput<'a> {
    pub entry_symbol: &'a str,
    pub standard: &'a str,
    pub spec_sem_id: &'a str,
    pub ssa_blake3: &'a str,
    pub lean_module: &'a str,
    pub lean_spec_def: &'a str,
    pub pure_spec_ast: Value,
    pub capabilities: Vec<String>,
    pub decision_table: Vec<DecisionRow>,
    pub corpus: &'a [ParserTestCase],
    pub spec_a: &'a dyn Fn(i64, &[u8]) -> i64,
    pub spec_b: &'a dyn Fn(i64, &[u8]) -> i64,
    pub mutants: &'a [SemanticMutant],
}

/// Run dual-spec differential agreement + 100% mutation kill gate and synthesize a frozen 4-layer dossier.
pub fn synthesize_frozen_dossier(input: DossierBuildInput<'_>) -> Result<FrozenSpecDossier, DossierError> {
    if input.mutants.len() < MIN_REQUIRED_MUTANTS {
        return Err(DossierError::new(
            "E_SPEC_INSUFFICIENT_MUTANTS",
            format!(
                "expected >= {MIN_REQUIRED_MUTANTS} semantic mutants, got {}",
                input.mutants.len()
            ),
        ));
    }
    if input.corpus.is_empty() {
        return Err(DossierError::new("E_SPEC_EMPTY_CORPUS", "test corpus cannot be empty"));
    }

    // 1. Dual-spec differential check (spec_a vs spec_b vs expected_rc)
    let mut agreement_transcript = Vec::with_capacity(input.corpus.len());
    for tc in input.corpus {
        let rc_a = (input.spec_a)(tc.op, &tc.wire_bytes);
        let rc_b = (input.spec_b)(tc.op, &tc.wire_bytes);
        if rc_a != rc_b {
            return Err(DossierError::new(
                "E_REFUTED",
                format!(
                    "dual-spec mismatch on case `{}`: spec_a={} vs spec_b={}",
                    tc.name, rc_a, rc_b
                ),
            ));
        }
        if rc_a != tc.expected_rc {
            return Err(DossierError::new(
                "E_REFUTED",
                format!(
                    "spec mismatch vs corpus expectation on `{}`: spec={} expected={}",
                    tc.name, rc_a, tc.expected_rc
                ),
            ));
        }
        agreement_transcript.push(serde_json::json!({
            "case": tc.name,
            "op": tc.op,
            "len": tc.wire_bytes.len(),
            "rc": rc_a,
        }));
    }
    let agreement_json = canonical_json_string(&Value::Array(agreement_transcript))?;
    let agreement_blake3 = blake3_domain_hex(DOMAIN_DUAL_SPEC_V1, agreement_json.as_bytes());

    // 2. Mutation kill-rate harness (MUST kill 100%; fail closed with E_SPEC_MUTANT_SURVIVED)
    let mut results = Vec::with_capacity(input.mutants.len());
    let mut surviving = Vec::new();
    let mut killed_count = 0usize;

    for m in input.mutants {
        let mut killed_info: Option<(String, i64, i64, String)> = None;
        for tc in input.corpus {
            let expected = (input.spec_a)(tc.op, &tc.wire_bytes);
            let got = (m.eval)(tc.op, &tc.wire_bytes);
            if got != expected {
                killed_info = Some((tc.name.clone(), expected, got, tc.violated_clause.clone()));
                break;
            }
        }
        if let Some((case_name, exp_rc, mut_rc, clause)) = killed_info {
            killed_count = killed_count.saturating_add(1);
            results.push(MutantResult {
                id: m.id.clone(),
                description: m.description.clone(),
                killed: true,
                killed_by_case: Some(case_name),
                expected_rc: Some(exp_rc),
                mutant_rc: Some(mut_rc),
                violated_clause: Some(clause),
            });
        } else {
            surviving.push(m.id.clone());
            results.push(MutantResult {
                id: m.id.clone(),
                description: m.description.clone(),
                killed: false,
                killed_by_case: None,
                expected_rc: None,
                mutant_rc: None,
                violated_clause: None,
            });
        }
    }

    if !surviving.is_empty() {
        return Err(DossierError::mutant_survived(surviving));
    }

    // 3. 4-Layer Content-Addressed BLAKE3 Identity
    let spec_obj = serde_json::json!({
        "pure_spec_ast": input.pure_spec_ast,
        "spec_sem_id": input.spec_sem_id,
    });
    let spec_canonical_json = canonical_json_string(&spec_obj)?;
    let spec_id = blake3_domain_hex(DOMAIN_SPEC_V1, spec_canonical_json.as_bytes());

    let contract_obj = serde_json::json!({
        "capabilities": input.capabilities,
        "oom_success_region": {
            "max_entry_bytes": 4096,
            "min_free_arena_bytes": 4224,
            "min_guaranteed_capacity": 1
        },
        "ownership": {
            "disjoint_buffers": [["ctx", "io"]],
            "frame_preserved_outside": ["ctx[0..32)"],
            "memory_effect": "ram_only"
        },
        "sparse_grades": {
            "mmio_direct": "forbidden",
            "termination": "total_bounded_step"
        },
        "spec_id": spec_id,
        "types": {
            "entry_symbol": input.entry_symbol,
            "params": [
                {"index": 0, "kind": "buf.u8", "name": "ctx", "access": "writable_ram", "min_bytes": 128},
                {"index": 1, "kind": "buf.u8", "name": "io", "access": "readonly_ram", "min_bytes": 4096},
                {"index": 2, "kind": "i64", "name": "op"},
                {"index": 3, "kind": "i64", "name": "len"}
            ],
            "ret": "i64"
        }
    });
    let contract_canonical_json = canonical_json_string(&contract_obj)?;
    let contract_id = blake3_domain_hex(DOMAIN_CONTRACT_V1, contract_canonical_json.as_bytes());

    let abi_obj = serde_json::json!({
        "allowed_clobbers": ["r10", "r11", "r8", "r9", "rax", "rcx", "rdi", "rdx", "rflags", "rsi"],
        "calling_conv": "sysv64",
        "contract_id": contract_id,
        "max_stack_bytes": 64,
        "target": "x86_64-linux-sysv"
    });
    let abi_canonical_json = canonical_json_string(&abi_obj)?;
    let abi_id = blake3_domain_hex(DOMAIN_ABI_V1, abi_canonical_json.as_bytes());

    let identity = DossierIdentity {
        spec_domain: DOMAIN_SPEC_V1.to_string(),
        spec_sem_id: input.spec_sem_id.to_string(),
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3: input.ssa_blake3.to_string(),
        lean_module: input.lean_module.to_string(),
        lean_spec_def: input.lean_spec_def.to_string(),
    };

    let dual_spec_agreement = DualSpecSummary {
        agreed: true,
        cases_checked: input.corpus.len(),
        agreement_blake3,
    };

    let mutation_kill_summary = MutationKillSummary {
        total_mutants: input.mutants.len(),
        killed_count,
        kill_rate: 1.0,
        mutation_evidence_scope: "test_corpus_discriminating_power_only_not_human_intent".to_string(),
        results,
    };

    let dossier_core = serde_json::json!({
        "schema": "noble-frozen-spec-dossier-artifact/v2",
        "frozen": true,
        "entry_symbol": input.entry_symbol,
        "standard": input.standard,
        "identity": identity,
        "spec_canonical_json": spec_canonical_json,
        "contract_canonical_json": contract_canonical_json,
        "abi_canonical_json": abi_canonical_json,
        "decision_table": input.decision_table,
        "dual_spec_agreement": dual_spec_agreement,
        "mutation_kill_summary": mutation_kill_summary,
        "verification_tier": "T1_NATIVE_BYTES",
    });
    let core_json = canonical_json_string(&dossier_core)?;
    let dossier_blake3 = blake3_domain_hex(DOMAIN_DOSSIER_V1, core_json.as_bytes());

    Ok(FrozenSpecDossier {
        schema: "noble-frozen-spec-dossier-artifact/v2".to_string(),
        frozen: true,
        entry_symbol: input.entry_symbol.to_string(),
        standard: input.standard.to_string(),
        identity,
        spec_canonical_json,
        contract_canonical_json,
        abi_canonical_json,
        decision_table: input.decision_table,
        dual_spec_agreement,
        mutation_kill_summary,
        verification_tier: "T1_NATIVE_BYTES".to_string(),
        dossier_blake3,
    })
}

pub fn render_dossier_markdown(d: &FrozenSpecDossier) -> String {
    let mut out = String::new();
    out.push_str(&format!("# Frozen Spec Dossier: `{}` ({})\n\n", d.entry_symbol, d.standard));
    out.push_str("## 4-Layer Content-Addressed Identity\n\n");
    out.push_str(&format!("- `spec_id`: `{}`\n", d.identity.spec_id));
    out.push_str(&format!("- `contract_id`: `{}`\n", d.identity.contract_id));
    out.push_str(&format!("- `abi_id`: `{}`\n", d.identity.abi_id));
    out.push_str(&format!("- `ssa_blake3`: `{}`\n", d.identity.ssa_blake3));
    out.push_str(&format!("- `dossier_blake3`: `{}`\n", d.dossier_blake3));
    out.push_str(&format!("- `lean_module`: `{}` (`{}`)\n", d.identity.lean_module, d.identity.lean_spec_def));
    out.push_str(&format!("- `verification_tier`: `{}`\n\n", d.verification_tier));

    out.push_str("## Dual-Spec Differential Agreement\n\n");
    out.push_str(&format!(
        "- Agreed: `{}` across `{}` cases (`agreement_blake3`: `{}`)\n\n",
        d.dual_spec_agreement.agreed,
        d.dual_spec_agreement.cases_checked,
        d.dual_spec_agreement.agreement_blake3
    ));

    out.push_str("## Mutation Kill-Rate Gate (`100%` Required)\n\n");
    out.push_str(&format!(
        "- Killed: **{}/{}** (`{:.0}%`)\n\n",
        d.mutation_kill_summary.killed_count,
        d.mutation_kill_summary.total_mutants,
        d.mutation_kill_summary.kill_rate * 100.0
    ));
    out.push_str("| Mutant | Description | Killed By | Expected RC | Mutant RC |\n");
    out.push_str("|---|---|---|---:|---:|\n");
    for r in &d.mutation_kill_summary.results {
        out.push_str(&format!(
            "| `{}` | {} | `{}` | {} | {} |\n",
            r.id,
            r.description,
            r.killed_by_case.as_deref().unwrap_or("SURVIVED"),
            r.expected_rc.map(|v| v.to_string()).unwrap_or_else(|| "-".to_string()),
            r.mutant_rc.map(|v| v.to_string()).unwrap_or_else(|| "-".to_string()),
        ));
    }
    out
}
