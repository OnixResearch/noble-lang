use serde::{Deserialize, Serialize};

use crate::identity::{normalize_pattern, DeclKind};
use crate::store::CodebaseStore;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct SearchHit {
    pub fq_name: String,
    pub kind: DeclKind,
    pub closure_hash: String,
    pub signature: String,
    pub normalized_sig: String,
    pub source_path: String,
}

/// Searches indexed declarations and exported lemmas modulo alpha-renaming (`UCB-FLOW-01`).
pub fn find_by_pattern(store: &dyn CodebaseStore, query: &str) -> Result<Vec<SearchHit>, String> {
    let norm_query = normalize_pattern(query);
    let mut hits = Vec::new();
    for d in store.list_decls()? {
        if d.normalized_sig == norm_query
            || d.normalized_sig.contains(&norm_query)
            || d.signature.contains(query)
        {
            hits.push(SearchHit {
                fq_name: d.fq_name(),
                kind: d.kind,
                closure_hash: d.closure_hash.clone(),
                signature: d.signature,
                normalized_sig: d.normalized_sig,
                source_path: d.source_path,
            });
        }
    }
    hits.sort_by(|a, b| a.fq_name.cmp(&b.fq_name));
    Ok(hits)
}
