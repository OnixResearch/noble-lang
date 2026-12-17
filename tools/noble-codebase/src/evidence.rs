use std::path::Path;
use std::process::Command;

use serde::{Deserialize, Serialize};

use crate::identity::{blake3_hex, parse_contract_file};
use crate::store::{compute_evidence_key, CodebaseStore, EvidenceRecord};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CachedVerifyOutcome {
    pub backend: String,
    pub contract: String,
    pub closure_hash: String,
    pub evidence_key: String,
    pub checker_pin: String,
    pub cache_hit: bool,
    pub outcome: String,
    pub independent_recheck: bool,
    pub proof_blake3: Option<String>,
}

pub fn evidence_key(closure_hash: &str, checker_pin: &str) -> String {
    compute_evidence_key(closure_hash, checker_pin)
}

/// Runs content-addressed proof verification against `store` (`UCB-CACHE-01`).
/// - Cache hit: verifies stored BLAKE3 integrity digest and returns without launching Lean.
/// - Cache miss: invokes `noble verify` (with `--proof-producer egglog` or `--proof FILE`),
///   caches ONLY `outcome == "proved" && independent_recheck == true`, and refuses to cache
///   any failed/unknown/unrechecked outcome.
pub fn verify_cached(
    store: &mut dyn CodebaseStore,
    noble_bin: &Path,
    contract_path: &Path,
    use_egglog: bool,
    proof_path: Option<&Path>,
    checker_pin: &str,
) -> Result<CachedVerifyOutcome, String> {
    let src = std::fs::read_to_string(contract_path)
        .map_err(|e| format!("failed reading {}: {e}", contract_path.display()))?;
    let decl = parse_contract_file(contract_path, &src)
        .ok_or_else(|| format!("not a valid .noble-contract: {}", contract_path.display()))?;
    store.put_decl(&decl)?;

    let key = evidence_key(&decl.closure_hash, checker_pin);
    if let Some(ev) = store.get_evidence(&key)? {
        if ev.evidence_key != key
            || ev.closure_hash != decl.closure_hash
            || ev.checker_pin != checker_pin
        {
            return Err(format!(
                "cached evidence binding mismatch for contract `{}` (key `{key}`)",
                decl.fq_name()
            ));
        }
        return Ok(CachedVerifyOutcome {
            backend: store.backend_name().to_string(),
            contract: decl.fq_name(),
            closure_hash: decl.closure_hash,
            evidence_key: key,
            checker_pin: checker_pin.to_string(),
            cache_hit: true,
            outcome: ev.outcome,
            independent_recheck: ev.independent_recheck,
            proof_blake3: Some(ev.proof_blake3),
        });
    }

    let tmp_emit = std::env::temp_dir().join(format!(
        "noble-codebase-emit-{}-{}",
        std::process::id(),
        &key[..12]
    ));
    let _ = std::fs::remove_dir_all(&tmp_emit);

    let mut cmd = Command::new(noble_bin);
    cmd.arg("verify").arg(contract_path);
    if use_egglog {
        cmd.arg("--proof-producer").arg("egglog");
    } else if let Some(p) = proof_path {
        cmd.arg("--proof").arg(p);
    }
    cmd.arg("--emit").arg(&tmp_emit);

    let out = cmd
        .output()
        .map_err(|e| format!("failed spawning noble verify: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let report: serde_json::Value = serde_json::from_str(stdout.trim()).map_err(|e| {
        format!(
            "invalid noble verify JSON: {e} (stderr: {})",
            String::from_utf8_lossy(&out.stderr)
        )
    })?;

    let outcome = report
        .get("outcome")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown")
        .to_string();
    let rechecked = report
        .get("independent_recheck")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);

    let mut proof_blake3 = None;
    if outcome == "proved" && rechecked {
        let proof_file = tmp_emit.join("MC1Proof.lean");
        let proof_lean = std::fs::read_to_string(&proof_file).unwrap_or_default();
        let pb = blake3_hex("noble-proof/v1", proof_lean.as_bytes());
        let ev = EvidenceRecord {
            evidence_key: key.clone(),
            closure_hash: decl.closure_hash.clone(),
            checker_pin: checker_pin.to_string(),
            outcome: outcome.clone(),
            independent_recheck: true,
            producer: if use_egglog {
                "egglog".to_string()
            } else {
                "manual".to_string()
            },
            proof_lean,
            proof_blake3: pb.clone(),
        };
        store.put_evidence(&ev)?;
        store.append_log(&format!("cache_evidence:{key}"))?;
        proof_blake3 = Some(pb);
    }
    let _ = std::fs::remove_dir_all(&tmp_emit);

    Ok(CachedVerifyOutcome {
        backend: store.backend_name().to_string(),
        contract: decl.fq_name(),
        closure_hash: decl.closure_hash,
        evidence_key: key,
        checker_pin: checker_pin.to_string(),
        cache_hit: false,
        outcome,
        independent_recheck: rechecked,
        proof_blake3,
    })
}
