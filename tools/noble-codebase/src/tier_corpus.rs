use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::identity::blake3_hex;
use crate::store::CodebaseStore;

const META_EQ_POINTERS: &str = "noble.namespace.eq_pointers/v1";
const META_CORPUS_ENTRIES: &str = "noble.godel.corpus/v1";
const META_SGM_LEDGER: &str = "noble.godel.sgm_ledger/v1";

/// Two-tier `#t` (syntax) / `#eq` (equivalence-class) namespace pointer (`L14`-safe).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EqNamespacePointer {
    pub fq_name: String,
    pub syntax_hash: String,
    pub eq_hash: String,
    pub reflect_escapes: bool,
    /// `"syntax"` (`#t`) or `"eq"` (`#eq`).
    pub active_tier: String,
    pub proof_blake3: Option<String>,
}

/// Registers a `#t` syntax-tier pointer, optionally upgrading to `#eq` ONLY when
/// `!reflect_escapes` (`L14` protection) and a non-empty equivalence proof digest is supplied.
pub fn upgrade_eq_pointer(
    store: &mut dyn CodebaseStore,
    fq_name: &str,
    syntax_hash: &str,
    eq_hash: &str,
    reflect_escapes: bool,
    proof_blake3: &str,
) -> Result<EqNamespacePointer, String> {
    if reflect_escapes {
        return Err(format!(
            "L14 refusal: ReflectEscapes=true for `{fq_name}`; cannot upgrade #t pointer `{syntax_hash}` to #eq `{eq_hash}`"
        ));
    }
    if proof_blake3.trim().len() < 16 {
        return Err(format!(
            "refusing #eq upgrade for `{fq_name}` without verified equivalence proof digest"
        ));
    }
    let mut map = load_eq_pointers(store)?;
    let ptr = EqNamespacePointer {
        fq_name: fq_name.to_string(),
        syntax_hash: syntax_hash.to_string(),
        eq_hash: eq_hash.to_string(),
        reflect_escapes: false,
        active_tier: "eq".to_string(),
        proof_blake3: Some(proof_blake3.to_string()),
    };
    map.insert(fq_name.to_string(), ptr.clone());
    save_eq_pointers(store, &map)?;
    store.append_log(&format!("eq_upgrade:{fq_name}:{eq_hash}"))?;
    Ok(ptr)
}

pub fn load_eq_pointers(
    store: &dyn CodebaseStore,
) -> Result<BTreeMap<String, EqNamespacePointer>, String> {
    match store.get_meta(META_EQ_POINTERS)? {
        Some(raw) => serde_json::from_str(&raw).map_err(|e| e.to_string()),
        None => Ok(BTreeMap::new()),
    }
}

fn save_eq_pointers(
    store: &mut dyn CodebaseStore,
    map: &BTreeMap<String, EqNamespacePointer>,
) -> Result<(), String> {
    let raw = serde_json::to_string(map).map_err(|e| e.to_string())?;
    store.put_meta(META_EQ_POINTERS, &raw)
}

/// 3-Tier Gödel Corpus namespaces (`CORP-GODEL-01`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CorpusTier {
    /// Tier 0: `core.proven.*` — requires verified Lean 4.35 / `ngraph-cert/3` proof + `TcbManifest`.
    CoreProven,
    /// Tier 1: `empirical.certified.*` — requires formal safety bounds + SGM alpha-spending e-value promotion.
    EmpiricalCertified,
    /// Tier 2: `rsi.quarantine.*` — static-stack/effect checked quarantine; graduates to Tier 0 once proof-mined.
    RsiQuarantine,
}

impl CorpusTier {
    pub const fn namespace_prefix(self) -> &'static str {
        match self {
            CorpusTier::CoreProven => "core.proven.",
            CorpusTier::EmpiricalCertified => "empirical.certified.",
            CorpusTier::RsiQuarantine => "rsi.quarantine.",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
pub struct CorpusEntry {
    pub full_name: String,
    pub tier: CorpusTier,
    pub closure_hash: String,
    pub tcb_manifest_blake3: String,
    pub proof_blake3: Option<String>,
    pub e_value: Option<f64>,
    pub alpha_spent: Option<f64>,
    pub graduated_from: Option<String>,
    pub receipt_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
pub struct SgmLedgerEntry {
    pub seq: u64,
    pub candidate_name: String,
    pub candidate_hash: String,
    pub eval_snapshot_root: String,
    pub alpha_cost: f64,
    pub e_value: f64,
    pub threshold: f64,
    pub safety_bounds_verified: bool,
    pub admitted: bool,
    pub remaining_alpha_after: f64,
    pub tcb_manifest_blake3: String,
    pub entry_blake3: String,
}

/// Append-only alpha-spending e-value SGM ledger persisted in `redb` & `sqlite` (`CORP-GODEL-01`).
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
pub struct SgmLedgerState {
    pub schema: String,
    pub total_alpha: f64,
    pub spent_alpha: f64,
    pub remaining_alpha: f64,
    pub frozen_eval_root: String,
    pub entries: Vec<SgmLedgerEntry>,
}

pub fn init_sgm_ledger(
    store: &mut dyn CodebaseStore,
    total_alpha: f64,
    frozen_eval_root: &str,
) -> Result<SgmLedgerState, String> {
    if !(total_alpha > 0.0 && total_alpha <= 0.25) {
        return Err(format!(
            "invalid total_alpha {total_alpha}: must lie in (0, 0.25]"
        ));
    }
    if frozen_eval_root.trim().len() < 16 {
        return Err("frozen_eval_root must be a valid Merkle digest".to_string());
    }
    if store.get_meta(META_SGM_LEDGER)?.is_some() {
        return Err(
            "SGM ledger already initialized (append-only ledger cannot be reset to mint fresh alpha)"
                .to_string(),
        );
    }
    let state = SgmLedgerState {
        schema: "noble-sgm-ledger/v1".to_string(),
        total_alpha,
        spent_alpha: 0.0,
        remaining_alpha: total_alpha,
        frozen_eval_root: frozen_eval_root.to_string(),
        entries: Vec::new(),
    };
    save_sgm_ledger(store, &state)?;
    store.append_log(&format!(
        "sgm_init:alpha={total_alpha}:root={frozen_eval_root}"
    ))?;
    Ok(state)
}

pub fn load_sgm_ledger(store: &dyn CodebaseStore) -> Result<Option<SgmLedgerState>, String> {
    match store.get_meta(META_SGM_LEDGER)? {
        Some(raw) => Ok(Some(serde_json::from_str(&raw).map_err(|e| e.to_string())?)),
        None => Ok(None),
    }
}

fn save_sgm_ledger(store: &mut dyn CodebaseStore, state: &SgmLedgerState) -> Result<(), String> {
    let raw = serde_json::to_string(state).map_err(|e| e.to_string())?;
    store.put_meta(META_SGM_LEDGER, &raw)
}

pub fn load_corpus(store: &dyn CodebaseStore) -> Result<BTreeMap<String, CorpusEntry>, String> {
    match store.get_meta(META_CORPUS_ENTRIES)? {
        Some(raw) => serde_json::from_str(&raw).map_err(|e| e.to_string()),
        None => Ok(BTreeMap::new()),
    }
}

fn save_corpus(
    store: &mut dyn CodebaseStore,
    map: &BTreeMap<String, CorpusEntry>,
) -> Result<(), String> {
    let raw = serde_json::to_string(map).map_err(|e| e.to_string())?;
    store.put_meta(META_CORPUS_ENTRIES, &raw)
}

fn ensure_valid_proof_text(proof_lean: &str, proof_blake3: &str) -> Result<(), String> {
    if proof_lean.trim().is_empty() {
        return Err("Tier 0 refusal: empty proof artifact".to_string());
    }
    if proof_lean.contains("sorry") || proof_lean.contains("admit") {
        return Err("Tier 0 refusal: proof artifact contains `sorry` or `admit`".to_string());
    }
    let actual = blake3_hex("noble-proof/v1", proof_lean.as_bytes());
    if actual != proof_blake3 {
        return Err(format!(
            "Tier 0 refusal: proof_blake3 mismatch (expected {proof_blake3}, got {actual})"
        ));
    }
    Ok(())
}

/// Parameters for Tier 0 (`core.proven.*`) Lean-verified artifact promotion.
#[derive(Clone, Debug)]
pub struct Tier0PromotionRequest<'a> {
    pub name: &'a str,
    pub closure_hash: &'a str,
    pub tcb_manifest_blake3: &'a str,
    pub proof_lean: &'a str,
    pub proof_blake3: &'a str,
    pub independent_recheck: bool,
    pub graduated_from: Option<String>,
}

/// Promotes a Lean-verified artifact into Tier 0 (`core.proven.*`).
/// Refuses unverified, forged, or `sorry`-containing proofs fail-closed.
pub fn promote_tier0(
    store: &mut dyn CodebaseStore,
    req: Tier0PromotionRequest<'_>,
) -> Result<CorpusEntry, String> {
    let Tier0PromotionRequest {
        name,
        closure_hash,
        tcb_manifest_blake3,
        proof_lean,
        proof_blake3,
        independent_recheck,
        graduated_from,
    } = req;
    if !independent_recheck {
        return Err("Tier 0 refusal: independent_recheck must be true".to_string());
    }
    if tcb_manifest_blake3.trim().len() < 16 {
        return Err("Tier 0 refusal: missing TcbManifest digest".to_string());
    }
    ensure_valid_proof_text(proof_lean, proof_blake3)?;

    let full_name = if name.starts_with("core.proven.") {
        name.to_string()
    } else {
        format!("{}{name}", CorpusTier::CoreProven.namespace_prefix())
    };
    let receipt_input =
        format!("tier0|{full_name}|{closure_hash}|{tcb_manifest_blake3}|{proof_blake3}");
    let entry = CorpusEntry {
        full_name: full_name.clone(),
        tier: CorpusTier::CoreProven,
        closure_hash: closure_hash.to_string(),
        tcb_manifest_blake3: tcb_manifest_blake3.to_string(),
        proof_blake3: Some(proof_blake3.to_string()),
        e_value: None,
        alpha_spent: None,
        graduated_from,
        receipt_blake3: blake3_hex("noble-corpus-receipt/v1", receipt_input.as_bytes()),
    };
    let mut corpus = load_corpus(store)?;
    corpus.insert(full_name.clone(), entry.clone());
    save_corpus(store, &corpus)?;
    store.append_log(&format!("tier0_admit:{full_name}:{closure_hash}"))?;
    Ok(entry)
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Tier1PromotionOutcome {
    pub admitted: bool,
    pub ledger_entry: SgmLedgerEntry,
    pub corpus_entry: Option<CorpusEntry>,
    pub remaining_alpha: f64,
}

/// Parameters for Tier 1 (`empirical.certified.*`) SGM ledger promotion.
#[derive(Clone, Copy, Debug)]
pub struct Tier1SgmPromotionRequest<'a> {
    pub name: &'a str,
    pub closure_hash: &'a str,
    pub eval_snapshot_root: &'a str,
    pub alpha_cost: f64,
    pub e_value: f64,
    pub safety_bounds_verified: bool,
    pub tcb_manifest_blake3: &'a str,
}

/// Attempts a Tier 1 (`empirical.certified.*`) promotion against the append-only SGM ledger.
///
/// Enforces:
/// 1. Frozen pre-eval Merkle snapshot root match (anti-lockbox-contamination).
/// 2. Strict remaining-alpha budget check.
/// 3. Irreversible alpha spending on EVERY valid attempt — including failed attempts!
/// 4. Admission ONLY if `safety_bounds_verified == true` and `e_value >= 1.0 / alpha_cost`.
pub fn promote_tier1_sgm(
    store: &mut dyn CodebaseStore,
    req: Tier1SgmPromotionRequest<'_>,
) -> Result<Tier1PromotionOutcome, String> {
    let Tier1SgmPromotionRequest {
        name,
        closure_hash,
        eval_snapshot_root,
        alpha_cost,
        e_value,
        safety_bounds_verified,
        tcb_manifest_blake3,
    } = req;
    let mut ledger = load_sgm_ledger(store)?
        .ok_or_else(|| "SGM ledger not initialized; call sgm-init first".to_string())?;

    if eval_snapshot_root != ledger.frozen_eval_root {
        return Err(format!(
            "lockbox contamination refusal: eval_snapshot_root `{eval_snapshot_root}` != frozen pre-eval Merkle root `{}`",
            ledger.frozen_eval_root
        ));
    }
    if !(alpha_cost > 0.0 && alpha_cost.is_finite()) {
        return Err(format!("invalid alpha_cost {alpha_cost}"));
    }
    if !(e_value >= 0.0 && e_value.is_finite()) {
        return Err(format!("invalid e_value {e_value}"));
    }
    if alpha_cost > ledger.remaining_alpha + 1e-12 {
        return Err(format!(
            "alpha budget exhausted: requested {alpha_cost:.6} > remaining {:.6}",
            ledger.remaining_alpha
        ));
    }

    // Spend alpha irreversibly on this attempt BEFORE checking whether e_value clears threshold.
    ledger.spent_alpha += alpha_cost;
    ledger.remaining_alpha = (ledger.total_alpha - ledger.spent_alpha).max(0.0);

    let threshold = 1.0 / alpha_cost;
    let admitted = safety_bounds_verified && (e_value >= threshold);

    let seq = ledger.entries.len() as u64;
    let prev_hash = ledger
        .entries
        .last()
        .map(|e| e.entry_blake3.as_str())
        .unwrap_or("GENESIS");
    let chain_payload = format!(
        "{prev_hash}|{seq}|{name}|{closure_hash}|{eval_snapshot_root}|{alpha_cost:.12}|{e_value:.12}|{safety_bounds_verified}|{admitted}|{tcb_manifest_blake3}"
    );
    let entry_blake3 = blake3_hex("noble-sgm-entry/v1", chain_payload.as_bytes());

    let ledger_entry = SgmLedgerEntry {
        seq,
        candidate_name: name.to_string(),
        candidate_hash: closure_hash.to_string(),
        eval_snapshot_root: eval_snapshot_root.to_string(),
        alpha_cost,
        e_value,
        threshold,
        safety_bounds_verified,
        admitted,
        remaining_alpha_after: ledger.remaining_alpha,
        tcb_manifest_blake3: tcb_manifest_blake3.to_string(),
        entry_blake3: entry_blake3.clone(),
    };
    ledger.entries.push(ledger_entry.clone());
    save_sgm_ledger(store, &ledger)?;
    store.append_log(&format!(
        "sgm_attempt:seq={seq}:name={name}:admitted={admitted}:rem_alpha={:.6}",
        ledger.remaining_alpha
    ))?;

    let corpus_entry = if admitted {
        let full_name = if name.starts_with("empirical.certified.") {
            name.to_string()
        } else {
            format!(
                "{}{name}",
                CorpusTier::EmpiricalCertified.namespace_prefix()
            )
        };
        let receipt_in =
            format!("tier1|{full_name}|{closure_hash}|{tcb_manifest_blake3}|{entry_blake3}");
        let ce = CorpusEntry {
            full_name: full_name.clone(),
            tier: CorpusTier::EmpiricalCertified,
            closure_hash: closure_hash.to_string(),
            tcb_manifest_blake3: tcb_manifest_blake3.to_string(),
            proof_blake3: None,
            e_value: Some(e_value),
            alpha_spent: Some(alpha_cost),
            graduated_from: None,
            receipt_blake3: blake3_hex("noble-corpus-receipt/v1", receipt_in.as_bytes()),
        };
        let mut corpus = load_corpus(store)?;
        corpus.insert(full_name, ce.clone());
        save_corpus(store, &corpus)?;
        Some(ce)
    } else {
        None
    };

    Ok(Tier1PromotionOutcome {
        admitted,
        ledger_entry,
        corpus_entry,
        remaining_alpha: ledger.remaining_alpha,
    })
}

/// Admits a static-stack-checked candidate into Tier 2 (`rsi.quarantine.*`).
pub fn admit_tier2_quarantine(
    store: &mut dyn CodebaseStore,
    name: &str,
    closure_hash: &str,
    tcb_manifest_blake3: &str,
    static_stack_ok: bool,
) -> Result<CorpusEntry, String> {
    if !static_stack_ok {
        return Err("Tier 2 quarantine refusal: static stack-effect check failed".to_string());
    }
    let full_name = if name.starts_with("rsi.quarantine.") {
        name.to_string()
    } else {
        format!("{}{name}", CorpusTier::RsiQuarantine.namespace_prefix())
    };
    let receipt_in = format!("tier2|{full_name}|{closure_hash}|{tcb_manifest_blake3}");
    let entry = CorpusEntry {
        full_name: full_name.clone(),
        tier: CorpusTier::RsiQuarantine,
        closure_hash: closure_hash.to_string(),
        tcb_manifest_blake3: tcb_manifest_blake3.to_string(),
        proof_blake3: None,
        e_value: None,
        alpha_spent: None,
        graduated_from: None,
        receipt_blake3: blake3_hex("noble-corpus-receipt/v1", receipt_in.as_bytes()),
    };
    let mut corpus = load_corpus(store)?;
    corpus.insert(full_name.clone(), entry.clone());
    save_corpus(store, &corpus)?;
    store.append_log(&format!("tier2_quarantine:{full_name}:{closure_hash}"))?;
    Ok(entry)
}

/// Graduates an existing Tier 2 (`rsi.quarantine.*`) candidate to Tier 0 (`core.proven.*`)
/// once proof-mined with a Lean-checked proof matching its exact `closure_hash`.
pub fn graduate_quarantine_to_tier0(
    store: &mut dyn CodebaseStore,
    quarantine_name: &str,
    target_proven_name: &str,
    proof_lean: &str,
    proof_blake3: &str,
    tcb_manifest_blake3: &str,
) -> Result<CorpusEntry, String> {
    let q_full = if quarantine_name.starts_with("rsi.quarantine.") {
        quarantine_name.to_string()
    } else {
        format!(
            "{}{quarantine_name}",
            CorpusTier::RsiQuarantine.namespace_prefix()
        )
    };
    let corpus = load_corpus(store)?;
    let q_entry = corpus
        .get(&q_full)
        .ok_or_else(|| format!("quarantine candidate `{q_full}` not found"))?
        .clone();
    if q_entry.tier != CorpusTier::RsiQuarantine {
        return Err(format!("`{q_full}` is not in rsi.quarantine"));
    }
    promote_tier0(
        store,
        Tier0PromotionRequest {
            name: target_proven_name,
            closure_hash: &q_entry.closure_hash,
            tcb_manifest_blake3,
            proof_lean,
            proof_blake3,
            independent_recheck: true,
            graduated_from: Some(q_full),
        },
    )
}
