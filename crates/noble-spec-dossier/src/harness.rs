//! Dual-Spec Differential Equivalence Engine, Deterministic xorshift64* PRNG,
//! and Fail-Closed 100% Mutation Kill-Rate Harness (`E_SPEC_MUTANT_SURVIVED`).

use std::collections::BTreeMap;

use serde::Serialize;
use serde_json::{json, Value};

use crate::canon::{blake3_domain, canonicalize_serde_value, Hex64};
use crate::identity::{make_diagnostic, Diagnostic, DiagnosticCode};

pub const DOMAIN_DUAL_SPEC_AGREEMENT: &str = "noble-dual-spec-agreement/v1";
pub const MUTATION_EVIDENCE_SCOPE: &str = "test_corpus_discriminating_power_only_not_human_intent";
pub const DEFAULT_DUAL_SPEC_SEED: u64 = 0x4e4f_424c_4553_5045;

/// Deterministic xorshift64* PRNG matching `tools/noble-spec-dossier/dossier.mjs:createSeededRng`.
#[derive(Clone, Debug)]
pub struct SeededRng {
    state: u64,
}

impl SeededRng {
    pub fn new(seed: u64) -> Self {
        let state = if seed == 0 {
            0x517c_c1b7_2722_0a95
        } else {
            seed
        };
        Self { state }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state ^= self.state >> 12;
        self.state ^= self.state << 25;
        self.state ^= self.state >> 27;
        self.state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn next_usize(&mut self, max_exclusive: usize) -> usize {
        if max_exclusive == 0 {
            return 0;
        }
        (self.next_u64() % (max_exclusive as u64)) as usize
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DistinguishingExample {
    pub input: Value,
    pub out_a: Value,
    pub out_b: Value,
    pub minimized_from_size: usize,
    pub minimized_size: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DualSpecAgreement {
    pub agreed: bool,
    pub cases_checked: usize,
    pub exhaustive_cases: usize,
    pub random_cases: usize,
    pub outcome_counts: BTreeMap<String, usize>,
    pub agreement_blake3: Hex64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DualSpecDiscrepancy {
    pub cases_checked: usize,
    pub exhaustive_cases: usize,
    pub random_cases: usize,
    pub distinguishing_example: DistinguishingExample,
    pub diagnostic: Diagnostic,
}

pub struct DualSpecConfig<'a, I, RG, SH, MS> {
    pub exhaustive_inputs: &'a [I],
    pub random_count: usize,
    pub random_input_generator: Option<RG>,
    pub shrink_input: Option<SH>,
    pub input_measure: MS,
    pub seed: u64,
}

/// Runs exhaustive + seeded randomized differential checking between two independently
/// authored executable specs (`spec_a`, `spec_b`). On any discrepancy, iteratively applies
/// `shrink_input` (if provided) to minimize the distinguishing concrete input.
pub fn run_dual_spec_check<I, O, FA, FB, RG, SH, MS>(
    spec_a: FA,
    spec_b: FB,
    config: DualSpecConfig<'_, I, RG, SH, MS>,
) -> Result<DualSpecAgreement, Box<DualSpecDiscrepancy>>
where
    I: Clone + Serialize,
    O: Serialize,
    FA: Fn(&I) -> O,
    FB: Fn(&I) -> O,
    RG: FnMut(&mut SeededRng, usize) -> I,
    SH: Fn(&I) -> Vec<I>,
    MS: Fn(&I) -> usize,
{
    let DualSpecConfig {
        exhaustive_inputs,
        random_count,
        mut random_input_generator,
        shrink_input,
        input_measure,
        seed,
    } = config;
    let mut checked = 0usize;
    let mut exhaustive_checked = 0usize;
    let mut random_checked = 0usize;
    let mut outcome_counts: BTreeMap<String, usize> = BTreeMap::new();

    let eval_pair = |input: &I| -> (bool, Value, Value) {
        let out_a_val = serde_json::to_value(spec_a(input)).unwrap_or(Value::Null);
        let out_b_val = serde_json::to_value(spec_b(input)).unwrap_or(Value::Null);
        let canon_a = canonicalize_serde_value(&out_a_val)
            .map(|c| c.into_inner())
            .unwrap_or_else(|_| out_a_val.to_string());
        let canon_b = canonicalize_serde_value(&out_b_val)
            .map(|c| c.into_inner())
            .unwrap_or_else(|_| out_b_val.to_string());
        (canon_a == canon_b, out_a_val, out_b_val)
    };

    let minimize = |initial_input: &I, initial_a: Value, initial_b: Value| -> DistinguishingExample {
        let mut best_input = initial_input.clone();
        let mut best_a = initial_a;
        let mut best_b = initial_b;
        let mut best_size = input_measure(&best_input);
        let initial_size = best_size;

        if let Some(ref shrink) = shrink_input {
            let mut improved = true;
            let mut rounds = 0usize;
            while improved && rounds < 64 {
                improved = false;
                rounds += 1;
                for cand in shrink(&best_input) {
                    let cand_size = input_measure(&cand);
                    if cand_size >= best_size {
                        continue;
                    }
                    let (eq, oa, ob) = eval_pair(&cand);
                    if !eq {
                        best_input = cand;
                        best_a = oa;
                        best_b = ob;
                        best_size = cand_size;
                        improved = true;
                        break;
                    }
                }
            }
        }

        DistinguishingExample {
            input: serde_json::to_value(&best_input).unwrap_or(Value::Null),
            out_a: best_a,
            out_b: best_b,
            minimized_from_size: initial_size,
            minimized_size: best_size,
        }
    };

    for input in exhaustive_inputs {
        let (eq, out_a, out_b) = eval_pair(input);
        checked += 1;
        exhaustive_checked += 1;
        if !eq {
            let dist = minimize(input, out_a, out_b);
            let diag = make_diagnostic(
                DiagnosticCode::ERefuted,
                format!(
                    "Dual-spec discrepancy detected during exhaustive check (minimized size {} -> {}); human adjudication required.",
                    dist.minimized_from_size, dist.minimized_size
                ),
                serde_json::to_value(&dist).unwrap_or(Value::Null),
            );
            return Err(Box::new(DualSpecDiscrepancy {
                cases_checked: checked,
                exhaustive_cases: exhaustive_checked,
                random_cases: random_checked,
                distinguishing_example: dist,
                diagnostic: diag,
            }));
        }
        let tag = out_a
            .get("outcome")
            .and_then(Value::as_str)
            .unwrap_or("ok")
            .to_string();
        *outcome_counts.entry(tag).or_insert(0) += 1;
    }

    if let Some(ref mut gen) = random_input_generator {
        let mut rng = SeededRng::new(seed);
        for i in 0..random_count {
            let input = gen(&mut rng, i);
            let (eq, out_a, out_b) = eval_pair(&input);
            checked += 1;
            random_checked += 1;
            if !eq {
                let dist = minimize(&input, out_a, out_b);
                let diag = make_diagnostic(
                    DiagnosticCode::ERefuted,
                    format!(
                        "Dual-spec discrepancy detected during randomized check #{i} (minimized size {} -> {}); human adjudication required.",
                        dist.minimized_from_size, dist.minimized_size
                    ),
                    serde_json::to_value(&dist).unwrap_or(Value::Null),
                );
                return Err(Box::new(DualSpecDiscrepancy {
                    cases_checked: checked,
                    exhaustive_cases: exhaustive_checked,
                    random_cases: random_checked,
                    distinguishing_example: dist,
                    diagnostic: diag,
                }));
            }
            let tag = out_a
                .get("outcome")
                .and_then(Value::as_str)
                .unwrap_or("ok")
                .to_string();
            *outcome_counts.entry(tag).or_insert(0) += 1;
        }
    }

    let summary = json!({
        "cases_checked": checked,
        "exhaustive_cases": exhaustive_checked,
        "outcome_counts": outcome_counts,
        "random_cases": random_checked,
        "seed": seed.to_string(),
    });
    let canon = canonicalize_serde_value(&summary)
        .map(|c| c.into_inner().into_bytes())
        .unwrap_or_default();
    let agreement_blake3 = blake3_domain(DOMAIN_DUAL_SPEC_AGREEMENT, &canon)
        .unwrap_or_else(|_| crate::canon::blake3_hex(&canon));

    Ok(DualSpecAgreement {
        agreed: true,
        cases_checked: checked,
        exhaustive_cases: exhaustive_checked,
        random_cases: random_checked,
        outcome_counts,
        agreement_blake3,
    })
}

// ---------------------------------------------------------------------------
// Mutation Kill-Rate Harness (Fail-Closed unless 100% Killed)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct CorpusCase<I> {
    pub name: String,
    pub input: I,
}

pub struct MutantCase<I, O> {
    pub id: String,
    pub description: String,
    pub eval: Box<dyn Fn(&I) -> O>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecCheckVerdict {
    Ok,
    Violated(String),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct KilledBy {
    pub test_name: String,
    pub violated_clause: String,
    pub expected_outcome: Option<String>,
    pub mutant_outcome: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MutantKillEntry {
    pub id: String,
    pub description: String,
    pub killed: bool,
    pub killed_by: Option<KilledBy>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MutationKillReport {
    pub corpus_mutation_kill_rate_pct: u64,
    pub killed_count: usize,
    pub total_mutants: usize,
    pub survived_mutants: Vec<String>,
    pub mutation_evidence_scope: &'static str,
    pub independent_human_review_required: bool,
    pub results: Vec<MutantKillEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MutationKillFailure {
    pub killed_count: usize,
    pub total_mutants: usize,
    pub survived_mutants: Vec<String>,
    pub mutation_evidence_scope: &'static str,
    pub independent_human_review_required: bool,
    pub results: Vec<MutantKillEntry>,
    pub diagnostic: Diagnostic,
}

/// Runs deliberately broken mutants against `spec_check` across `test_corpus`.
/// Fails closed with `E_SPEC_MUTANT_SURVIVED` unless 100% of mutants are killed.
pub fn run_mutation_kill_harness<I, O, FR, FC>(
    reference_spec: FR,
    spec_check: FC,
    mutants: &[MutantCase<I, O>],
    test_corpus: &[CorpusCase<I>],
) -> Result<MutationKillReport, Box<MutationKillFailure>>
where
    O: Serialize,
    FR: Fn(&I) -> O,
    FC: Fn(&I, &O, &O) -> SpecCheckVerdict,
{
    if mutants.is_empty() {
        let diag = make_diagnostic(
            DiagnosticCode::ESpecMutantSurvived,
            "run_mutation_kill_harness requires a non-empty mutants slice",
            json!({
                "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
                "independent_human_review_required": true,
            }),
        );
        return Err(Box::new(MutationKillFailure {
            killed_count: 0,
            total_mutants: 0,
            survived_mutants: Vec::new(),
            mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
            independent_human_review_required: true,
            results: Vec::new(),
            diagnostic: diag,
        }));
    }
    if test_corpus.is_empty() {
        let diag = make_diagnostic(
            DiagnosticCode::ESpecMutantSurvived,
            "run_mutation_kill_harness requires a non-empty test_corpus slice",
            json!({
                "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
                "independent_human_review_required": true,
            }),
        );
        return Err(Box::new(MutationKillFailure {
            killed_count: 0,
            total_mutants: mutants.len(),
            survived_mutants: mutants.iter().map(|m| m.id.clone()).collect(),
            mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
            independent_human_review_required: true,
            results: Vec::new(),
            diagnostic: diag,
        }));
    }

    let ref_outputs: Vec<O> = test_corpus
        .iter()
        .map(|tc| reference_spec(&tc.input))
        .collect();
    for (i, tc) in test_corpus.iter().enumerate() {
        if let SpecCheckVerdict::Violated(clause) =
            spec_check(&tc.input, &ref_outputs[i], &ref_outputs[i])
        {
            let diag = make_diagnostic(
                DiagnosticCode::ERefuted,
                format!(
                    "Reference spec failed its own specCheck on corpus item \"{}\": {clause}",
                    tc.name
                ),
                json!({
                    "test_name": tc.name,
                    "violated_clause": clause,
                }),
            );
            return Err(Box::new(MutationKillFailure {
                killed_count: 0,
                total_mutants: mutants.len(),
                survived_mutants: Vec::new(),
                mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
                independent_human_review_required: true,
                results: Vec::new(),
                diagnostic: diag,
            }));
        }
    }

    let mut results = Vec::with_capacity(mutants.len());
    let mut survived = Vec::new();

    for mutant in mutants {
        let mut killed_by = None;
        for (i, tc) in test_corpus.iter().enumerate() {
            let mutant_out = (mutant.eval)(&tc.input);
            if let SpecCheckVerdict::Violated(clause) =
                spec_check(&tc.input, &mutant_out, &ref_outputs[i])
            {
                let exp_val = serde_json::to_value(&ref_outputs[i]).unwrap_or(Value::Null);
                let mut_val = serde_json::to_value(&mutant_out).unwrap_or(Value::Null);
                killed_by = Some(KilledBy {
                    test_name: tc.name.clone(),
                    violated_clause: if clause.is_empty() {
                        "spec_predicate_failed".to_string()
                    } else {
                        clause
                    },
                    expected_outcome: exp_val
                        .get("outcome")
                        .and_then(Value::as_str)
                        .map(str::to_string),
                    mutant_outcome: mut_val
                        .get("outcome")
                        .and_then(Value::as_str)
                        .map(str::to_string),
                });
                break;
            }
        }
        let is_killed = killed_by.is_some();
        if !is_killed {
            survived.push(mutant.id.clone());
        }
        results.push(MutantKillEntry {
            id: mutant.id.clone(),
            description: mutant.description.clone(),
            killed: is_killed,
            killed_by,
        });
    }

    let killed_count = mutants.len() - survived.len();
    if !survived.is_empty() {
        let diag = make_diagnostic(
            DiagnosticCode::ESpecMutantSurvived,
            format!(
                "Spec failed mutation gate: {}/{} mutant(s) survived ({}).",
                survived.len(),
                mutants.len(),
                survived.join(", ")
            ),
            json!({
                "independent_human_review_required": true,
                "killed_count": killed_count,
                "mutation_evidence_scope": MUTATION_EVIDENCE_SCOPE,
                "survived_mutants": survived,
                "total_mutants": mutants.len(),
            }),
        );
        return Err(Box::new(MutationKillFailure {
            killed_count,
            total_mutants: mutants.len(),
            survived_mutants: survived,
            mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
            independent_human_review_required: true,
            results,
            diagnostic: diag,
        }));
    }

    Ok(MutationKillReport {
        corpus_mutation_kill_rate_pct: 100,
        killed_count,
        total_mutants: mutants.len(),
        survived_mutants: Vec::new(),
        mutation_evidence_scope: MUTATION_EVIDENCE_SCOPE,
        independent_human_review_required: true,
        results,
    })
}
