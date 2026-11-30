use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::evidence::{evidence_key, verify_cached};
use crate::identity::{scan_workspace, DeclKind, DeclRecord};
use crate::store::CodebaseStore;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ImpactReport {
    pub backend: String,
    pub unchanged: Vec<String>,
    /// Declarations whose local names/formatting changed while preserving `closure_hash` (0 stale proofs!).
    pub metadata_renames: Vec<String>,
    /// Declarations whose `closure_hash` changed semantically.
    pub semantic_changes: Vec<String>,
    /// Downstream dependents transitively affected by `semantic_changes`.
    pub impacted_dependents: Vec<String>,
    /// Contracts/proofs lacking valid cached evidence for their new `closure_hash`.
    pub stale_proofs: Vec<String>,
    /// Re-verified contracts when `--auto-prove` is requested.
    pub auto_proved: Vec<String>,
}

/// Computes rename-invariant diff and transitive stale-proof impact (`UCB-CACHE-01`).
pub fn analyze_impact(
    store: &mut dyn CodebaseStore,
    workspace_dir: &Path,
    checker_pin: &str,
    auto_prove_noble_bin: Option<&Path>,
) -> Result<ImpactReport, String> {
    let incoming = scan_workspace(workspace_dir)?;
    let stored_names = store.list_name_index()?;
    let mut stored_by_hash: BTreeMap<String, DeclRecord> = BTreeMap::new();
    for d in store.list_decls()? {
        stored_by_hash.insert(d.closure_hash.clone(), d);
    }

    // Build reverse dependency graph over incoming workspace
    let mut reverse_deps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut incoming_by_fq: BTreeMap<String, DeclRecord> = BTreeMap::new();
    for d in &incoming {
        let fq = d.fq_name();
        incoming_by_fq.insert(fq.clone(), d.clone());
        for dep in &d.deps {
            reverse_deps
                .entry(dep.clone())
                .or_default()
                .push(fq.clone());
        }
    }

    let mut unchanged = Vec::new();
    let mut metadata_renames = Vec::new();
    let mut semantic_changes = Vec::new();
    let mut changed_seeds: BTreeSet<String> = BTreeSet::new();

    for d in &incoming {
        let fq = d.fq_name();
        if let Some(old_hash) = stored_names.get(&fq) {
            if old_hash == &d.closure_hash {
                let old_syntax = stored_by_hash
                    .get(old_hash)
                    .map(|o| o.syntax_hash.as_str())
                    .unwrap_or("");
                if old_syntax == d.syntax_hash {
                    unchanged.push(fq);
                } else {
                    metadata_renames.push(fq);
                }
            } else {
                semantic_changes.push(fq.clone());
                changed_seeds.insert(fq);
                changed_seeds.insert(d.name.clone());
            }
        } else if stored_by_hash.contains_key(&d.closure_hash) {
            // Pure top-level rename to a new name with identical `closure_hash`!
            metadata_renames.push(fq);
        } else {
            semantic_changes.push(fq.clone());
            changed_seeds.insert(fq);
            changed_seeds.insert(d.name.clone());
        }
    }

    // BFS transitive reverse dependents
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = changed_seeds.iter().cloned().collect();
    let mut impacted_dependents = Vec::new();
    while let Some(node) = queue.pop_front() {
        if let Some(dependents) = reverse_deps.get(&node) {
            for dep_fq in dependents {
                if visited.insert(dep_fq.clone()) {
                    impacted_dependents.push(dep_fq.clone());
                    queue.push_back(dep_fq.clone());
                    if let Some(dr) = incoming_by_fq.get(dep_fq) {
                        queue.push_back(dr.name.clone());
                    }
                }
            }
        }
    }

    // Identify stale contracts/proofs: any Contract/Proof in semantic_changes or impacted_dependents
    // that does NOT have valid cached evidence for its new `closure_hash`.
    let mut stale_set: BTreeSet<String> = BTreeSet::new();
    for fq in semantic_changes.iter().chain(impacted_dependents.iter()) {
        if let Some(d) = incoming_by_fq.get(fq) {
            if matches!(d.kind, DeclKind::Contract | DeclKind::Proof) {
                let key = evidence_key(&d.closure_hash, checker_pin);
                if store.get_evidence(&key)?.is_none() {
                    stale_set.insert(fq.clone());
                }
            }
        }
    }
    let stale_proofs: Vec<String> = stale_set.into_iter().collect();

    let mut auto_proved = Vec::new();
    if let Some(noble_bin) = auto_prove_noble_bin {
        for fq in &stale_proofs {
            if let Some(d) = incoming_by_fq.get(fq) {
                if d.kind == DeclKind::Contract && d.source_path.ends_with(".noble-contract") {
                    let res = verify_cached(
                        store,
                        noble_bin,
                        Path::new(&d.source_path),
                        true,
                        None,
                        checker_pin,
                    )?;
                    if res.outcome == "proved" && res.independent_recheck {
                        auto_proved.push(fq.clone());
                    }
                }
            }
        }
    }

    Ok(ImpactReport {
        backend: store.backend_name().to_string(),
        unchanged,
        metadata_renames,
        semantic_changes,
        impacted_dependents,
        stale_proofs,
        auto_proved,
    })
}
