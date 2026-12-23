#![forbid(unsafe_code)]
//! Superpower 2 — Global Proof-Memoized Early-Cutoff Compilation ("Prove Once Across All Humanity").
//!
//! Content-addresses `NLD1` proof deltas and `call_sw` callee summaries strictly by
//! alpha-normalized `(spec_id, contract_id, abi_id, semantics_blake3)` using `noble_ssa::nssa_merkle`
//! and `noble_verify_ext::recipe`:
//! - Alpha-renaming variables/comments/formatting in a real `.nssa` module preserves the exact
//!   alpha-normalized Merkle hash (`noble-merkle-ssa/v1`), hitting the memoized proof cache in
//!   `0 ms` (`caller_reproofs == 0`, `cache_hits > 0`).
//! - Swapping a `call_sw` callee implementation body behind an identical `(spec_id, contract_id, abi_id)`
//!   triggers `SemanticCutoffDecision::ContractPreservedReuseCallers`, reusing every caller's
//!   proof with `0` caller re-proofs (`caller_reproofs == 0`).
//! - Any semantic edit changing `spec_id`, `contract_id`, or `semantics_blake3` strictly misses
//!   and invalidates the cached proof (`cache_misses > 0`, `reproof_required == true`).

use std::collections::BTreeMap;
use std::time::Instant;

#[cfg(feature = "full-demo")]
use noble_ssa::nssa_merkle::hash_nssa_source;
use noble_verify_ext::recipe::{
    evaluate_semantic_early_cutoff, RecipeLayerIdentity, SemanticCutoffDecision,
};
#[cfg(feature = "full-demo")]
use noble_verify_ext::recipe::compute_alpha_canonical_ssa_blake3;
use serde::{Deserialize, Serialize};

#[cfg(feature = "full-demo")]
use crate::CaFabricBootstrap;
use crate::{CaFabricError, E_CA_FABRIC_INVALID_INPUT};

/// Alpha-normalized 4-part content-address key for memoized `NLD1` proof deltas and `call_sw` summaries.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ProofMemoKey {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub semantics_blake3: String,
}

impl ProofMemoKey {
    /// Compute canonical BLAKE3 digest over all 4 fields (ZERO `..` wildcards).
    pub fn canonical_digest_hex(&self) -> String {
        let Self {
            spec_id,
            contract_id,
            abi_id,
            semantics_blake3,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-proof-memo-key/v1\0");
        h.update(spec_id.as_bytes());
        h.update(b":");
        h.update(contract_id.as_bytes());
        h.update(b":");
        h.update(abi_id.as_bytes());
        h.update(b":");
        h.update(semantics_blake3.as_bytes());
        hex::encode(h.finalize().as_bytes())
    }
}

/// Memoized `NLD1` proof delta & `call_sw` summary record stored in [`GlobalProofMemoCache`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemoizedProofEntry {
    pub key: ProofMemoKey,
    pub nld1_blake3: String,
    pub nld1_bytes_len: usize,
    pub callee_summary_blake3: String,
    pub proven_stack_bytes: u32,
}

/// Outcome of querying [`GlobalProofMemoCache`] for a module or `call_sw` callee update.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MemoLookupResult {
    Hit {
        entry: MemoizedProofEntry,
        lookup_us: u64,
        caller_reproofs: u64,
    },
    Miss {
        reason: String,
        lookup_us: u64,
        caller_reproofs: u64,
    },
}

/// Bounded content-addressed global proof memoization table.
pub struct GlobalProofMemoCache {
    max_entries: usize,
    entries: BTreeMap<ProofMemoKey, MemoizedProofEntry>,
    caller_contract_index: BTreeMap<(String, String, String), MemoizedProofEntry>,
    cache_hits: u64,
    cache_misses: u64,
    caller_reproofs: u64,
}

/// Canonical alias used by live consumers (`noble-execd`, `noble-iroh-store`).
pub type ProofMemoCache = GlobalProofMemoCache;

impl GlobalProofMemoCache {
    pub fn new(max_entries: usize) -> Self {
        Self {
            max_entries: max_entries.max(1),
            entries: BTreeMap::new(),
            caller_contract_index: BTreeMap::new(),
            cache_hits: 0,
            cache_misses: 0,
            caller_reproofs: 0,
        }
    }

    pub fn insert(&mut self, entry: MemoizedProofEntry) -> Result<(), CaFabricError> {
        if self.entries.len() >= self.max_entries && !self.entries.contains_key(&entry.key) {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("proof memo cache full (max_entries={})", self.max_entries),
            ));
        }
        let contract_key = (
            entry.key.spec_id.clone(),
            entry.key.contract_id.clone(),
            entry.key.abi_id.clone(),
        );
        if let Some(existing) = self.caller_contract_index.get(&contract_key) {
            if existing.key.semantics_blake3 != entry.key.semantics_blake3 {
                return Err(CaFabricError::new(
                    E_CA_FABRIC_INVALID_INPUT,
                    format!(
                        "conflicting semantics_blake3 for contract ({}, {}, {}): existing `{}` != new `{}`",
                        contract_key.0,
                        contract_key.1,
                        contract_key.2,
                        existing.key.semantics_blake3,
                        entry.key.semantics_blake3,
                    ),
                ));
            }
        }
        self.caller_contract_index
            .insert(contract_key, entry.clone());
        self.entries.insert(entry.key.clone(), entry);
        Ok(())
    }

    /// Exact lookup by alpha-normalized `(spec_id, contract_id, abi_id, semantics_blake3)`.
    pub fn lookup_exact(&mut self, key: &ProofMemoKey) -> MemoLookupResult {
        let t0 = Instant::now();
        if let Some(entry) = self.entries.get(key) {
            let lookup_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(0);
            self.cache_hits = self.cache_hits.saturating_add(1);
            MemoLookupResult::Hit {
                entry: entry.clone(),
                lookup_us,
                caller_reproofs: 0,
            }
        } else {
            let lookup_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(0);
            self.cache_misses = self.cache_misses.saturating_add(1);
            self.caller_reproofs = self.caller_reproofs.saturating_add(1);
            MemoLookupResult::Miss {
                reason: "proof memo key absent (spec_id/contract_id/abi_id/semantics_blake3 changed)"
                    .to_string(),
                lookup_us,
                caller_reproofs: 1,
            }
        }
    }

    /// Evaluate early-cutoff when a `call_sw` callee changes from `old_identity` to `new_identity`
    /// under `spec_id`. Returns `Hit` (`caller_reproofs == 0`) if the callee's `(spec_id, contract_id, abi_id)`
    /// is preserved, or `Miss` (`caller_reproofs == 1`) if `spec_id`/`contract_id` changed!
    pub fn evaluate_callee_swap(
        &mut self,
        old_spec_id: &str,
        new_spec_id: &str,
        old_identity: &RecipeLayerIdentity,
        new_identity: &RecipeLayerIdentity,
    ) -> Result<(SemanticCutoffDecision, MemoLookupResult), CaFabricError> {
        let t0 = Instant::now();
        let decision = evaluate_semantic_early_cutoff(old_identity, new_identity)
            .map_err(|e| CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("early cutoff: {e}")))?;
        let lookup_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(0);

        if old_spec_id != new_spec_id {
            self.cache_misses = self.cache_misses.saturating_add(1);
            self.caller_reproofs = self.caller_reproofs.saturating_add(1);
            return Ok((
                SemanticCutoffDecision::FullReverifyRequired {
                    reason: format!("spec_id changed from `{old_spec_id}` to `{new_spec_id}`"),
                },
                MemoLookupResult::Miss {
                    reason: "callee spec_id changed: caller proof invalidated".to_string(),
                    lookup_us,
                    caller_reproofs: 1,
                },
            ));
        }

        match &decision {
            SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
                canonical_ssa_blake3: _,
            }
            | SemanticCutoffDecision::ContractPreservedReuseCallers {
                contract_id: _,
                abi_id: _,
            } => {
                let ckey = (
                    new_spec_id.to_string(),
                    new_identity.contract_id.clone(),
                    new_identity.abi_id.clone(),
                );
                if let Some(entry) = self.caller_contract_index.get(&ckey) {
                    self.cache_hits = self.cache_hits.saturating_add(1);
                    Ok((
                        decision,
                        MemoLookupResult::Hit {
                            entry: entry.clone(),
                            lookup_us,
                            caller_reproofs: 0,
                        },
                    ))
                } else {
                    self.cache_misses = self.cache_misses.saturating_add(1);
                    self.caller_reproofs = self.caller_reproofs.saturating_add(1);
                    Ok((
                        decision,
                        MemoLookupResult::Miss {
                            reason: "no cached callee summary for (spec_id, contract_id, abi_id)"
                                .to_string(),
                            lookup_us,
                            caller_reproofs: 1,
                        },
                    ))
                }
            }
            SemanticCutoffDecision::ContractPreservedNewAbi {
                contract_id: _,
                old_abi_id: _,
                new_abi_id: _,
            }
            | SemanticCutoffDecision::FullReverifyRequired { reason: _ } => {
                self.cache_misses = self.cache_misses.saturating_add(1);
                self.caller_reproofs = self.caller_reproofs.saturating_add(1);
                Ok((
                    decision,
                    MemoLookupResult::Miss {
                        reason: "contract_id or abi_id changed: caller re-proof required".to_string(),
                        lookup_us,
                        caller_reproofs: 1,
                    },
                ))
            }
        }
    }

    pub const fn cache_hits(&self) -> u64 {
        self.cache_hits
    }

    pub const fn cache_misses(&self) -> u64 {
        self.cache_misses
    }

    pub const fn caller_reproofs(&self) -> u64 {
        self.caller_reproofs
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Remove a specific memoized entry (e.g., on LMS revocation).
    pub fn remove_key(&mut self, key: &ProofMemoKey) -> Option<MemoizedProofEntry> {
        let removed = self.entries.remove(key);
        if removed.is_some() {
            let ckey = (
                key.spec_id.clone(),
                key.contract_id.clone(),
                key.abi_id.clone(),
            );
            self.caller_contract_index.remove(&ckey);
        }
        removed
    }

    /// Purge every memoized entry matching `predicate` (e.g., revoked `spec_id` or `nld1_blake3`).
    pub fn retain_entries<F>(&mut self, mut predicate: F)
    where
        F: FnMut(&ProofMemoKey, &MemoizedProofEntry) -> bool,
    {
        self.entries.retain(|k, v| predicate(k, v));
        self.caller_contract_index
            .retain(|_, v| self.entries.contains_key(&v.key));
    }
}

/// Compute the alpha-normalized `noble-merkle-ssa/v1` hash for the primary function of an `.nssa` source.
#[cfg(feature = "full-demo")]
pub fn alpha_merkle_hash_nssa(nssa_source: &str) -> Result<(String, String), CaFabricError> {
    let report = hash_nssa_source(nssa_source)
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("hash_nssa_source: {e}")))?;
    let primary = report.functions.first().ok_or_else(|| {
        CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            "nssa module contained zero functions",
        )
    })?;
    Ok((
        primary.merkle_hash.clone(),
        primary.alpha_normalized_ir.clone(),
    ))
}

/// Measured E2E report for Superpower 2 (Global Proof-Memoized Early-Cutoff).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofMemoDemoReport {
    pub raw_source_a_blake3: String,
    pub raw_source_b_alpha_renamed_blake3: String,
    pub alpha_merkle_hash_a: String,
    pub alpha_merkle_hash_b: String,
    pub alpha_merkle_identical: bool,
    pub alpha_rename_hit: bool,
    pub alpha_rename_lookup_us: u64,
    pub callee_body_swap_hit: bool,
    pub callee_body_swap_lookup_us: u64,
    pub semantic_edit_invalidated: bool,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub caller_reproofs_on_early_cutoff: u64,
    pub nld1_proof_delta_bytes: usize,
    pub nld1_proof_delta_blake3: String,
}

/// Execute Superpower 2 live using real `noble_ssa::nssa_merkle` alpha-normalized hashing,
/// real `NLD1` proof deltas from the bootstrapped `.npkg` v3, and `evaluate_semantic_early_cutoff`.
#[cfg(feature = "full-demo")]
pub fn run_proof_memo_demo(boot: &CaFabricBootstrap) -> Result<ProofMemoDemoReport, CaFabricError> {
    let nssa_original = "\
fn score_row(%lhs: i64, %rhs: i64) -> i64 {
  %sum = i64.add %lhs, %rhs
  %scaled = i64.mul %sum, 3
  ret %scaled
}
";
    // Alpha-renamed function + variable names + whitespace (identical semantics!).
    let nssa_alpha_renamed = "\
fn compute_row_renamed(%alpha_x: i64, %beta_y: i64) -> i64 {
  %tmp_acc = i64.add %alpha_x, %beta_y
  %out_val = i64.mul %tmp_acc, 3
  ret %out_val
}
";
    // Real semantic edit (* 3 -> * 5) that MUST invalidate proof memoization!
    let nssa_semantic_edit = "\
fn score_row(%lhs: i64, %rhs: i64) -> i64 {
  %sum = i64.add %lhs, %rhs
  %scaled = i64.mul %sum, 5
  ret %scaled
}
";

    let raw_a = hex::encode(blake3::hash(nssa_original.as_bytes()).as_bytes());
    let raw_b = hex::encode(blake3::hash(nssa_alpha_renamed.as_bytes()).as_bytes());
    if raw_a == raw_b {
        return Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            "expected distinct raw source digests for alpha-renamed module",
        ));
    }

    let (merkle_a, _ir_a) = alpha_merkle_hash_nssa(nssa_original)?;
    let (merkle_b, _ir_b) = alpha_merkle_hash_nssa(nssa_alpha_renamed)?;
    let (merkle_edited, _ir_ed) = alpha_merkle_hash_nssa(nssa_semantic_edit)?;

    if merkle_a != merkle_b {
        return Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            format!("alpha-renamed .nssa merkle mismatch: {merkle_a} != {merkle_b}"),
        ));
    }
    if merkle_a == merkle_edited {
        return Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            "semantic edit unexpectedly produced identical merkle hash",
        ));
    }

    let (_target_root, nld1_bytes) = boot
        .built_npkg
        .proof_bundle
        .symbol_deltas
        .get(noble_sqlite::SYM_SQL_VDBE_ROOT_EXEC)
        .ok_or_else(|| {
            CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                "bootstrapped proof bundle missing sql_vdbe_root_exec NLD1 delta",
            )
        })?;
    let nld1_b3 = hex::encode(blake3::hash(nld1_bytes).as_bytes());

    let mut cache = GlobalProofMemoCache::new(1024);
    let key_a = ProofMemoKey {
        spec_id: boot.verified_handle.spec_id().to_string(),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
        semantics_blake3: merkle_a.clone(),
    };
    cache.insert(MemoizedProofEntry {
        key: key_a.clone(),
        nld1_blake3: nld1_b3.clone(),
        nld1_bytes_len: nld1_bytes.len(),
        callee_summary_blake3: key_a.canonical_digest_hex(),
        proven_stack_bytes: noble_sqlite::SQL_VDBE_ROOT_PEAK_STACK_BYTES,
    })?;

    // Case 1: Alpha-renamed `.nssa` module -> 0-ms exact hit, 0 caller re-proofs!
    let key_b = ProofMemoKey {
        spec_id: boot.verified_handle.spec_id().to_string(),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
        semantics_blake3: merkle_b.clone(),
    };
    let (alpha_rename_hit, alpha_rename_lookup_us, reproofs_1) = match cache.lookup_exact(&key_b) {
        MemoLookupResult::Hit {
            entry: _,
            lookup_us,
            caller_reproofs,
        } => (true, lookup_us, caller_reproofs),
        MemoLookupResult::Miss {
            reason,
            lookup_us: _,
            caller_reproofs: _,
        } => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("alpha-renamed lookup unexpectedly missed: {reason}"),
            ));
        }
    };

    // Case 2: Swapping a `call_sw` callee body behind identical `(spec_id, contract_id, abi_id)` ->
    // `ContractPreservedReuseCallers`, 0 caller re-proofs!
    let old_id = RecipeLayerIdentity {
        canonical_ssa_blake3: compute_alpha_canonical_ssa_blake3(nssa_original),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
    };
    let swapped_body_ssa = "\
fn score_row(%lhs: i64, %rhs: i64) -> i64 {
  %s1 = i64.add %lhs, %rhs
  %s2 = i64.add %s1, %s1
  %s3 = i64.add %s2, %s1
  ret %s3
}
";
    let new_id_same_contract = RecipeLayerIdentity {
        canonical_ssa_blake3: compute_alpha_canonical_ssa_blake3(swapped_body_ssa),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
    };
    let (swap_decision, swap_outcome) = cache.evaluate_callee_swap(
        boot.verified_handle.spec_id(),
        boot.verified_handle.spec_id(),
        &old_id,
        &new_id_same_contract,
    )?;
    let (callee_body_swap_hit, callee_body_swap_lookup_us, reproofs_2) = match (swap_decision, swap_outcome) {
        (
            SemanticCutoffDecision::ContractPreservedReuseCallers {
                contract_id: _,
                abi_id: _,
            },
            MemoLookupResult::Hit {
                entry: _,
                lookup_us,
                caller_reproofs,
            },
        ) => (true, lookup_us, caller_reproofs),
        (other_dec, other_res) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("callee body swap did not hit early cutoff: {other_dec:?} / {other_res:?}"),
            ));
        }
    };

    // Case 3: Semantic edit changes `semantics_blake3` -> STRICT MISS!
    let key_edited = ProofMemoKey {
        spec_id: boot.verified_handle.spec_id().to_string(),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
        semantics_blake3: merkle_edited,
    };
    let semantic_edit_invalidated = match cache.lookup_exact(&key_edited) {
        MemoLookupResult::Miss {
            reason: _,
            lookup_us: _,
            caller_reproofs: _,
        } => true,
        MemoLookupResult::Hit {
            entry: _,
            lookup_us: _,
            caller_reproofs: _,
        } => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                "CRITICAL: semantic edit falsely hit proof memo cache",
            ));
        }
    };

    Ok(ProofMemoDemoReport {
        raw_source_a_blake3: raw_a,
        raw_source_b_alpha_renamed_blake3: raw_b,
        alpha_merkle_hash_a: merkle_a,
        alpha_merkle_hash_b: merkle_b,
        alpha_merkle_identical: true,
        alpha_rename_hit,
        alpha_rename_lookup_us,
        callee_body_swap_hit,
        callee_body_swap_lookup_us,
        semantic_edit_invalidated,
        cache_hits: cache.cache_hits(),
        cache_misses: cache.cache_misses(),
        caller_reproofs_on_early_cutoff: reproofs_1.saturating_add(reproofs_2),
        nld1_proof_delta_bytes: nld1_bytes.len(),
        nld1_proof_delta_blake3: nld1_b3,
    })
}
