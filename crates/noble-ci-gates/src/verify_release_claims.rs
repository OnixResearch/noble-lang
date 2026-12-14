#![forbid(unsafe_code)]
//! Connected Verification & Release Profile Gate (`verify-release-claims`).
//!
//! Direct Rust port of `scripts/verify-release-claims.mjs`.
//! Exercises the compiled `noble-lower`, `noble-pcc`, and `noble-pcc-legacy` binaries end-to-end,
//! verifies all 5 frozen Dual-Spec Dossiers and the detached human approval record natively in Rust
//! (zero Bun/JS dependency), runs all tamper & discriminating negative controls, and checks or
//! generates `docs/vault/06-generated-release-claim-ledger.adoc`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::Serialize;
use serde_json::{json, Value};

const LEDGER_RELPATH: &str = "docs/vault/06-generated-release-claim-ledger.adoc";
const FROZEN_NVME_DOSSIER_RELPATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json";
const FROZEN_COMPOSED_DOSSIER_RELPATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json";
const FROZEN_COMPOSED_APPROVAL_RELPATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json";
const FROZEN_GPU_DOSSIER_RELPATH: &str =
    "tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json";
const FROZEN_RFC8439_DOSSIER_RELPATH: &str =
    "tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v1.json";
const FROZEN_MCP_EGRESS_DOSSIER_RELPATH: &str =
    "tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json";

const CLAIM_RECORD_DOMAIN: &str = "noble-claim-record/v2";

struct FrozenDossierPin {
    label: &'static str,
    relpath: &'static str,
    artifact_schema: &'static str,
    dossier_blake3: &'static str,
    spec_id: &'static str,
    contract_id: &'static str,
    abi_id: &'static str,
}

const FROZEN_NVME_PIN: FrozenDossierPin = FrozenDossierPin {
    label: "r5-nvme-queue-behavioral.v2",
    relpath: FROZEN_NVME_DOSSIER_RELPATH,
    artifact_schema: "noble-frozen-spec-dossier-artifact/v2",
    dossier_blake3: "cbb80cca9347b220a33606cfdf9390f16c19405f34b5699667fc465fd5a2d1e8",
    spec_id: "c6ddf13168995553b55ae51849b2ed0fefacbdfde633349144968942e61e3d5d",
    contract_id: "47fca442e661624dec3463cad5589734e4177e0ce73fccc0d32692d0b2361b01",
    abi_id: "e9c879bbe3bf1d63deaa09833150caff745ad702b8083b63b2db3401d2106fae",
};

const FROZEN_GPU_PIN: FrozenDossierPin = FrozenDossierPin {
    label: "r5-gpu-compositor.v1",
    relpath: FROZEN_GPU_DOSSIER_RELPATH,
    artifact_schema: "noble-frozen-spec-dossier-artifact/v1",
    dossier_blake3: "b52d7305d56f447dfbf8637ea5bd150ad870ebcb09cef49018a0259d2ce42b83",
    spec_id: "c71ae0ed88dc74f7878d7d4744d1aff38c165c5dc01bcb73e9033b01e550f8a2",
    contract_id: "befe387246c03dceef454748b5909940b552ece683adf8cb68760733593e3869",
    abi_id: "8f5ec2a3e231924851bea21bdcc61768f5e2f0826c81d602026e659fd590764a",
};

const FROZEN_RFC8439_PIN: FrozenDossierPin = FrozenDossierPin {
    label: "rfc8439-chacha20-poly1305.v1",
    relpath: FROZEN_RFC8439_DOSSIER_RELPATH,
    artifact_schema: "noble-frozen-spec-dossier-artifact/v1",
    dossier_blake3: "2697eaf205c31aa1b5172b3e4968484915f5e21d9b1a78df542d2888914d8ef5",
    spec_id: "a434347957feb557a7f9627715405e40737d515d062812885e1082c4b8e3cf62",
    contract_id: "a78568922e2b37d445ffddab7c9cd1576ea87b02f5ac9e3e9c3f17053c748458",
    abi_id: "1737e78dc14fca1942b085dce18e24c23bd2232c3ae7a3f25a9084cf359bd88a",
};

const FROZEN_MCP_EGRESS_PIN: FrozenDossierPin = FrozenDossierPin {
    label: "mcp-egress-filter.v1",
    relpath: FROZEN_MCP_EGRESS_DOSSIER_RELPATH,
    artifact_schema: "noble-frozen-spec-dossier-artifact/v2",
    dossier_blake3: "8a41fca2f9b5235f206c63bea286e8d18464f3c0e4cf9bfc558e54106ad6cb7a",
    spec_id: "2a38b856410eb6a8520c9ebfc4cdc0b65061a13e3288c4eef3159a2927f61ed5",
    contract_id: "b3a643a42f438ef7c55a852db2b012672098479b48aec867dab545bb96036314",
    abi_id: "95f003f2d4a3f0a102095746fbf692251b707ed3d18170a49d909fcc06b12010",
};

const FROZEN_COMPOSED_PIN: FrozenDossierPin = FrozenDossierPin {
    label: "r5-composed-auth-nvme.v1",
    relpath: FROZEN_COMPOSED_DOSSIER_RELPATH,
    artifact_schema: "noble-frozen-spec-dossier-artifact/v2",
    dossier_blake3: "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6",
    spec_id: "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f",
    contract_id: "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a",
    abi_id: "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99",
};

const COMPOSED_APPROVAL_BLAKE3: &str =
    "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7";
const COMPOSED_ROOT_SYMBOL: &str = "os_step_root_nvme_auth_exec";
const COMPOSED_ROOT_FILE_OFFSET: usize = 8192;
const COMPOSED_ROOT_PROVEN_BODY_UNION: u64 = 13857;
const COMPOSED_ROOT_PADDING_BYTES: u64 = 34;
const COMPOSED_ROOT_ARTIFACT_BLAKE3: &str =
    "9b009dccdce94dd159413b9f3f9ee94bf67ae81e750ae7cc2349de9e38c887dd";
const COMPOSED_THEOREM: &str = "NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified";

const NVME_SYMBOL: &str = "os_nvme_queue_exec";
const NVME_VADDR_STR: &str = "0x0020d000";
const NVME_LEN: u64 = 3433;
const NVME_EXPECTED_OFFSET: usize = 57344;
const NVME_EXPECTED_BLAKE3: &str =
    "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c";
const NVME_COMPOSITION_THEOREM: &str = "consumer_sw_pcc_sound_connected_e2e";

const GPU_SYMBOL: &str = "os_gpu_compositor_exec";
const GPU_VADDR_STR: &str = "0x0020e000";
const GPU_LEN: u64 = 4070;
const GPU_EXPECTED_BLAKE3: &str =
    "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010";
const GPU_COMPOSITION_THEOREM: &str =
    "NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified";

/// Domain-separated BLAKE3 matching `crates/noble-ssa/src/ir.rs:blake3_domain`.
pub fn blake3_domain(domain: &str, payload: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(payload);
    hasher.finalize().to_hex().to_string()
}

/// Deterministic compact sorted-key canonical JSON serializer.
pub fn canonical_json(value: &Value) -> Result<String, String> {
    let norm = canonicalize_value(value)?;
    serde_json::to_string(&norm).map_err(|e| format!("canonical JSON serialization failed: {e}"))
}

fn canonicalize_value(value: &Value) -> Result<Value, String> {
    match value {
        Value::Null | Value::Bool(_) | Value::String(_) => Ok(value.clone()),
        Value::Number(n) => {
            if let Some(f) = n.as_f64() {
                if !f.is_finite() {
                    return Err(format!("non-finite number in canonical JSON: {n}"));
                }
                if f == 0.0 && n.is_f64() {
                    return Ok(Value::Number(0.into()));
                }
            }
            Ok(Value::Number(n.clone()))
        }
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(canonicalize_value(item)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let mut out = serde_json::Map::new();
            for k in keys {
                out.insert(k.clone(), canonicalize_value(&map[k])?);
            }
            Ok(Value::Object(out))
        }
    }
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn hex_to_32_bytes(hex: &str) -> Result<[u8; 32], String> {
    if !is_hex64(hex) {
        return Err(format!(
            "Expected 64-char lowercase hex BLAKE3 digest, got: {hex}"
        ));
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16)
            .map_err(|e| format!("invalid hex in {hex}: {e}"))?;
    }
    Ok(out)
}

fn push_len_prefixed(hasher: &mut blake3::Hasher, s: &str) {
    let bytes = s.as_bytes();
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

#[derive(Clone, Debug, Serialize)]
pub struct ClaimRecord {
    pub claim_id: String,
    pub kind: String,
    pub proposition: String,
    pub artifact_blake3: String,
    pub entry_symbol: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub canonical_ssa_blake3: String,
    pub observation_model: String,
    pub composition_theorem: Option<String>,
    pub assumptions: Vec<String>,
    pub checker_closure: String,
    pub dependencies: Vec<String>,
}

/// Matches `crates/noble-pcc/src/claim_registry.rs:compute_claim_id` bit-for-bit.
pub fn compute_claim_id(rec: &ClaimRecord) -> Result<String, String> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CLAIM_RECORD_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    push_len_prefixed(&mut hasher, &rec.kind);
    push_len_prefixed(&mut hasher, &rec.proposition);
    hasher.update(&hex_to_32_bytes(&rec.artifact_blake3)?);
    push_len_prefixed(&mut hasher, &rec.entry_symbol);
    hasher.update(&hex_to_32_bytes(&rec.spec_id)?);
    hasher.update(&hex_to_32_bytes(&rec.contract_id)?);
    hasher.update(&hex_to_32_bytes(&rec.abi_id)?);
    hasher.update(&hex_to_32_bytes(&rec.canonical_ssa_blake3)?);
    push_len_prefixed(&mut hasher, &rec.observation_model);
    match rec.composition_theorem {
        Some(ref thm) => {
            hasher.update(&[1u8]);
            push_len_prefixed(&mut hasher, thm);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }
    hasher.update(&(rec.assumptions.len() as u64).to_le_bytes());
    for a in &rec.assumptions {
        push_len_prefixed(&mut hasher, a);
    }
    push_len_prefixed(&mut hasher, &rec.checker_closure);
    hasher.update(&(rec.dependencies.len() as u64).to_le_bytes());
    for d in &rec.dependencies {
        hasher.update(&hex_to_32_bytes(d)?);
    }
    Ok(hasher.finalize().to_hex().to_string())
}

fn make_record(mut rec: ClaimRecord) -> Result<ClaimRecord, String> {
    rec.claim_id = compute_claim_id(&rec)?;
    Ok(rec)
}

fn assert_eq_str(ctx: &str, actual: Option<&str>, expected: &str) -> Result<(), String> {
    if actual != Some(expected) {
        return Err(format!(
            "{ctx}: expected \"{expected}\", got {actual:?}"
        ));
    }
    Ok(())
}

fn assert_eq_u64(ctx: &str, actual: Option<u64>, expected: u64) -> Result<(), String> {
    if actual != Some(expected) {
        return Err(format!("{ctx}: expected {expected}, got {actual:?}"));
    }
    Ok(())
}

fn assert_eq_i64(ctx: &str, actual: Option<i64>, expected: i64) -> Result<(), String> {
    if actual != Some(expected) {
        return Err(format!("{ctx}: expected {expected}, got {actual:?}"));
    }
    Ok(())
}

fn assert_eq_bool(ctx: &str, actual: Option<bool>, expected: bool) -> Result<(), String> {
    if actual != Some(expected) {
        return Err(format!("{ctx}: expected {expected}, got {actual:?}"));
    }
    Ok(())
}

fn require_str<'a>(val: &'a Value, path: &str) -> Result<&'a str, String> {
    val.as_str()
        .ok_or_else(|| format!("missing string field `{path}`"))
}

fn require_u64(val: &Value, path: &str) -> Result<u64, String> {
    val.as_u64()
        .ok_or_else(|| format!("missing u64 field `{path}`"))
}

fn read_json_file(path: &Path) -> Result<Value, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    serde_json::from_str(&raw).map_err(|e| format!("invalid JSON in {}: {e}", path.display()))
}

#[derive(Clone, Debug)]
pub struct VerifiedFrozenDossier {
    pub dossier_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dual_spec_cases: u64,
    pub mutation_kill_rate: u64,
    pub spec_canonical_json: String,
    pub contract_canonical_json: String,
    pub abi_canonical_json: String,
}

/// Independently verify a committed frozen Dual-Spec Dossier JSON artifact in pure Rust.
pub fn verify_frozen_dossier_file(
    repo_root: &Path,
    relpath: &str,
    expected_schema: &str,
    expected_dossier_blake3: &str,
    expected_spec_id: &str,
    expected_contract_id: &str,
    expected_abi_id: &str,
) -> Result<VerifiedFrozenDossier, String> {
    let full = repo_root.join(relpath);
    let artifact = read_json_file(&full)?;
    assert_eq_str(
        &format!("{relpath}.schema"),
        artifact.get("schema").and_then(Value::as_str),
        expected_schema,
    )?;

    let spec_canon_raw = require_str(
        artifact.get("spec_canonical_json").unwrap_or(&Value::Null),
        &format!("{relpath}.spec_canonical_json"),
    )?;
    let contract_canon_raw = require_str(
        artifact.get("contract_canonical_json").unwrap_or(&Value::Null),
        &format!("{relpath}.contract_canonical_json"),
    )?;
    let abi_canon_raw = require_str(
        artifact.get("abi_canonical_json").unwrap_or(&Value::Null),
        &format!("{relpath}.abi_canonical_json"),
    )?;

    // Parse and re-canonicalize each layer JSON to prove canonical form
    let spec_val: Value = serde_json::from_str(spec_canon_raw)
        .map_err(|e| format!("{relpath}: invalid spec_canonical_json: {e}"))?;
    let contract_val: Value = serde_json::from_str(contract_canon_raw)
        .map_err(|e| format!("{relpath}: invalid contract_canonical_json: {e}"))?;
    let abi_val: Value = serde_json::from_str(abi_canon_raw)
        .map_err(|e| format!("{relpath}: invalid abi_canonical_json: {e}"))?;

    let recomputed_spec_canon = canonical_json(&spec_val)?;
    if recomputed_spec_canon != spec_canon_raw {
        return Err(format!("{relpath}: spec_canonical_json is not canonical"));
    }
    let recomputed_contract_canon = canonical_json(&contract_val)?;
    if recomputed_contract_canon != contract_canon_raw {
        return Err(format!("{relpath}: contract_canonical_json is not canonical"));
    }
    let recomputed_abi_canon = canonical_json(&abi_val)?;
    if recomputed_abi_canon != abi_canon_raw {
        return Err(format!("{relpath}: abi_canonical_json is not canonical"));
    }

    let spec_domain = if spec_val.get("behavioral_spec_binding").is_some() {
        "noble-spec/v2"
    } else {
        "noble-spec/v1"
    };
    let recomputed_spec_id = blake3_domain(spec_domain, spec_canon_raw.as_bytes());
    let recomputed_contract_id = blake3_domain("noble-contract/v1", contract_canon_raw.as_bytes());
    let recomputed_abi_id = blake3_domain("noble-abi/v1", abi_canon_raw.as_bytes());

    assert_eq_str(
        &format!("{relpath}.recomputed_spec_id"),
        Some(recomputed_spec_id.as_str()),
        expected_spec_id,
    )?;
    assert_eq_str(
        &format!("{relpath}.recomputed_contract_id"),
        Some(recomputed_contract_id.as_str()),
        expected_contract_id,
    )?;
    assert_eq_str(
        &format!("{relpath}.recomputed_abi_id"),
        Some(recomputed_abi_id.as_str()),
        expected_abi_id,
    )?;

    let dossier = artifact
        .get("dossier")
        .and_then(Value::as_object)
        .ok_or_else(|| format!("{relpath}: missing object `dossier`"))?;
    assert_eq_bool(
        &format!("{relpath}.dossier.frozen"),
        dossier.get("frozen").and_then(Value::as_bool),
        true,
    )?;

    let dossier_schema = require_str(
        dossier.get("schema").unwrap_or(&Value::Null),
        &format!("{relpath}.dossier.schema"),
    )?;
    if dossier_schema != "noble-spec-dossier/v1" && dossier_schema != "noble-spec-dossier/v2" {
        return Err(format!(
            "{relpath}: unsupported dossier.schema `{dossier_schema}`"
        ));
    }
    let declared_dossier_blake3 = require_str(
        dossier.get("dossier_blake3").unwrap_or(&Value::Null),
        &format!("{relpath}.dossier.dossier_blake3"),
    )?;

    let mut core_map = dossier.clone();
    core_map.remove("dossier_blake3");
    let core_canon = canonical_json(&Value::Object(core_map))?;
    let recomputed_dossier_blake3 = blake3_domain(dossier_schema, core_canon.as_bytes());

    assert_eq_str(
        &format!("{relpath}.recomputed_dossier_blake3"),
        Some(recomputed_dossier_blake3.as_str()),
        declared_dossier_blake3,
    )?;
    assert_eq_str(
        &format!("{relpath}.pinned_dossier_blake3"),
        Some(recomputed_dossier_blake3.as_str()),
        expected_dossier_blake3,
    )?;

    let identity = dossier
        .get("identity")
        .ok_or_else(|| format!("{relpath}: missing dossier.identity"))?;
    assert_eq_str(
        &format!("{relpath}.dossier.identity.spec_id"),
        identity.get("spec_id").and_then(Value::as_str),
        expected_spec_id,
    )?;
    assert_eq_str(
        &format!("{relpath}.dossier.identity.contract_id"),
        identity.get("contract_id").and_then(Value::as_str),
        expected_contract_id,
    )?;
    assert_eq_str(
        &format!("{relpath}.dossier.identity.abi_ids[0].abi_id"),
        identity
            .get("abi_ids")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .and_then(|e| e.get("abi_id"))
            .and_then(Value::as_str),
        expected_abi_id,
    )?;

    let dual = dossier
        .get("dual_spec_agreement")
        .ok_or_else(|| format!("{relpath}: missing dual_spec_agreement"))?;
    assert_eq_bool(
        &format!("{relpath}.dual_spec_agreement.agreed"),
        dual.get("agreed").and_then(Value::as_bool),
        true,
    )?;
    let dual_spec_cases = require_u64(
        dual.get("cases_checked").unwrap_or(&Value::Null),
        &format!("{relpath}.dual_spec_agreement.cases_checked"),
    )?;
    if dual_spec_cases == 0 {
        return Err(format!("{relpath}: dual_spec_agreement.cases_checked must be > 0"));
    }

    let mut_summary = dossier
        .get("mutation_kill_summary")
        .ok_or_else(|| format!("{relpath}: missing mutation_kill_summary"))?;
    let kill_rate_ok = mut_summary
        .get("kill_rate")
        .and_then(Value::as_f64)
        .is_some_and(|r| (r - 1.0).abs() < 1e-12);
    if !kill_rate_ok {
        return Err(format!(
            "{relpath}: E_SPEC_MUTANT_SURVIVED: mutation_kill_summary.kill_rate must be 1"
        ));
    }
    if let Some(results) = mut_summary.get("results").and_then(Value::as_array) {
        if results.is_empty() {
            return Err(format!("{relpath}: mutation_kill_summary.results is empty"));
        }
        for (idx, item) in results.iter().enumerate() {
            if item.get("killed").and_then(Value::as_bool) != Some(true) {
                return Err(format!(
                    "{relpath}: E_SPEC_MUTANT_SURVIVED at mutant index {idx}"
                ));
            }
        }
    }

    Ok(VerifiedFrozenDossier {
        dossier_blake3: recomputed_dossier_blake3,
        spec_id: recomputed_spec_id,
        contract_id: recomputed_contract_id,
        abi_id: recomputed_abi_id,
        dual_spec_cases,
        mutation_kill_rate: 1,
        spec_canonical_json: spec_canon_raw.to_string(),
        contract_canonical_json: contract_canon_raw.to_string(),
        abi_canonical_json: abi_canon_raw.to_string(),
    })
}

fn verify_frozen_pin(
    repo_root: &Path,
    pin: &FrozenDossierPin,
) -> Result<VerifiedFrozenDossier, String> {
    verify_frozen_dossier_file(
        repo_root,
        pin.relpath,
        pin.artifact_schema,
        pin.dossier_blake3,
        pin.spec_id,
        pin.contract_id,
        pin.abi_id,
    )
    .map_err(|e| format!("frozen dossier `{}` check failed: {e}", pin.label))
}

fn verify_detached_composed_approval(repo_root: &Path) -> Result<String, String> {
    let full = repo_root.join(FROZEN_COMPOSED_APPROVAL_RELPATH);
    if !full.is_file() {
        return Err(format!(
            "Detached Step 2 human approval record missing at {FROZEN_COMPOSED_APPROVAL_RELPATH}"
        ));
    }
    let raw_bytes = fs::read(&full)
        .map_err(|e| format!("failed reading {FROZEN_COMPOSED_APPROVAL_RELPATH}: {e}"))?;
    let approval_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
    if approval_blake3 != COMPOSED_APPROVAL_BLAKE3 {
        return Err(format!(
            "Detached approval BLAKE3 mismatch: got {approval_blake3}, expected {COMPOSED_APPROVAL_BLAKE3}"
        ));
    }
    let rec: Value = serde_json::from_slice(&raw_bytes)
        .map_err(|e| format!("invalid JSON in {FROZEN_COMPOSED_APPROVAL_RELPATH}: {e}"))?;
    assert_eq_str(
        "approval.schema",
        rec.get("schema").and_then(Value::as_str),
        "noble-spec-dossier-human-approval/v1",
    )?;
    assert_eq_str(
        "approval.dossier_path",
        rec.get("dossier_path").and_then(Value::as_str),
        FROZEN_COMPOSED_DOSSIER_RELPATH,
    )?;
    assert_eq_str(
        "approval.dossier_blake3",
        rec.get("dossier_blake3").and_then(Value::as_str),
        FROZEN_COMPOSED_PIN.dossier_blake3,
    )?;
    assert_eq_str(
        "approval.spec_id",
        rec.get("spec_id").and_then(Value::as_str),
        FROZEN_COMPOSED_PIN.spec_id,
    )?;
    assert_eq_str(
        "approval.contract_id",
        rec.get("contract_id").and_then(Value::as_str),
        FROZEN_COMPOSED_PIN.contract_id,
    )?;
    assert_eq_str(
        "approval.abi_id",
        rec.get("abi_id").and_then(Value::as_str),
        FROZEN_COMPOSED_PIN.abi_id,
    )?;
    assert_eq_str(
        "approval.frozen_commit",
        rec.get("frozen_commit").and_then(Value::as_str),
        "70c6266c",
    )?;
    assert_eq_str(
        "approval.approved_by",
        rec.get("approved_by").and_then(Value::as_str),
        "Britton",
    )?;
    assert_eq_str(
        "approval.approved_at_utc",
        rec.get("approved_at_utc").and_then(Value::as_str),
        "2026-12-06T19:04:06Z",
    )?;
    assert_eq_str(
        "approval.approval_channel",
        rec.get("approval_channel").and_then(Value::as_str),
        "explicit_interactive_human_approval_before_wave1_dispatch",
    )?;
    assert_eq_str(
        "approval.signature_kind",
        rec.get("signature_kind").and_then(Value::as_str),
        "detached_repository_approval_record_no_external_pk_key",
    )?;
    assert_eq_u64(
        "approval.decision_table_rows",
        rec.get("decision_table_rows").and_then(Value::as_u64),
        12,
    )?;
    assert_eq_bool(
        "approval.flush_requires_write",
        rec.get("flush_requires_write").and_then(Value::as_bool),
        true,
    )?;
    assert_eq_bool(
        "approval.poll_cqe_ingress_16b_before_root_entry",
        rec.get("poll_cqe_ingress_16b_before_root_entry")
            .and_then(Value::as_bool),
        true,
    )?;
    Ok(approval_blake3)
}

struct Stage0Result {
    nvme: VerifiedFrozenDossier,
    gpu: VerifiedFrozenDossier,
    rfc8439: VerifiedFrozenDossier,
    mcp_egress: VerifiedFrozenDossier,
    composed: VerifiedFrozenDossier,
    composed_approval_blake3: String,
}

fn verify_stage0_behavioral_identities(
    repo_root: &Path,
    nx_nvme: &Value,
    p2b_gpu: &Value,
) -> Result<Stage0Result, String> {
    let nvme = verify_frozen_pin(repo_root, &FROZEN_NVME_PIN)?;
    let gpu = verify_frozen_pin(repo_root, &FROZEN_GPU_PIN)?;
    let rfc8439 = verify_frozen_pin(repo_root, &FROZEN_RFC8439_PIN)?;
    let mcp_egress = verify_frozen_pin(repo_root, &FROZEN_MCP_EGRESS_PIN)?;
    let composed = verify_frozen_pin(repo_root, &FROZEN_COMPOSED_PIN)?;

    // Live Rust Dual-Spec Differential + 100% Mutation Kill-Rate Gate (`noble-spec-dossier`,
    // `E_SPEC_MUTANT_SURVIVED`) across ALL 5 frozen behavioral dossiers.
    let live = crate::live_dossier_gates::run_all_five_live_dossier_gates(repo_root)?;
    for (label, frozen_cases, summary) in [
        ("nvme", nvme.dual_spec_cases, &live.nvme),
        ("gpu", gpu.dual_spec_cases, &live.gpu),
        ("rfc8439", rfc8439.dual_spec_cases, &live.rfc8439),
        ("mcp_egress", mcp_egress.dual_spec_cases, &live.mcp_egress),
        ("composed", composed.dual_spec_cases, &live.composed),
    ] {
        if summary.dual_spec_cases as u64 != frozen_cases {
            return Err(format!(
                "Stage 0 live dual-spec case count drift for {label}: live {} != frozen {frozen_cases}",
                summary.dual_spec_cases
            ));
        }
        if summary.mutation_kill_rate_pct != 100
            || summary.total_mutants == 0
            || summary.killed_mutants != summary.total_mutants
        {
            return Err(format!(
                "E_SPEC_MUTANT_SURVIVED: live mutation gate for {label} killed {}/{} ({}%)",
                summary.killed_mutants, summary.total_mutants, summary.mutation_kill_rate_pct
            ));
        }
    }

    // Invariance Vector 1: Candidate SSA/bytes invariance — ZERO candidate SSA hash or target/stack in Layers 1–2
    let nvme_ssa = require_str(
        nx_nvme.get("canonical_ssa_blake3").unwrap_or(&Value::Null),
        "nx_nvme.canonical_ssa_blake3",
    )?;
    if nvme.spec_canonical_json.contains(nvme_ssa)
        || nvme.contract_canonical_json.contains(nvme_ssa)
        || nvme.contract_canonical_json.contains("x86_64")
        || nvme.contract_canonical_json.contains("856")
        || !nvme.abi_canonical_json.contains("\"max_stack_bytes\":856")
    {
        return Err("Stage 0 Vector 1 failed: Layer 1-2 leaked candidate SSA/target/stack".to_string());
    }

    // Invariance Vector 2: Capability change mutates contract_id & abi_id, leaving spec_id unchanged
    let mut extra_cap_contract: Value = serde_json::from_str(&nvme.contract_canonical_json)
        .map_err(|e| format!("parsing nvme contract JSON: {e}"))?;
    {
        let caps = extra_cap_contract
            .get_mut("capabilities")
            .and_then(Value::as_array_mut)
            .ok_or_else(|| "nvme contract missing capabilities array".to_string())?;
        let mut sorted: BTreeSet<String> = caps
            .iter()
            .filter_map(Value::as_str)
            .map(ToOwned::to_owned)
            .collect();
        sorted.insert("nvme.queue.mmio_doorbell".to_string());
        *caps = sorted.into_iter().map(Value::String).collect();
    }
    let extra_cap_contract_id =
        blake3_domain("noble-contract/v1", canonical_json(&extra_cap_contract)?.as_bytes());
    let mut extra_cap_abi: Value = serde_json::from_str(&nvme.abi_canonical_json)
        .map_err(|e| format!("parsing nvme abi JSON: {e}"))?;
    extra_cap_abi["contract_id"] = Value::String(extra_cap_contract_id.clone());
    let extra_cap_abi_id =
        blake3_domain("noble-abi/v1", canonical_json(&extra_cap_abi)?.as_bytes());
    if extra_cap_contract["spec_id"].as_str() != Some(nvme.spec_id.as_str())
        || extra_cap_contract_id == nvme.contract_id
        || extra_cap_abi_id == nvme.abi_id
    {
        return Err("Stage 0 Vector 2 failed: capability change did not isolate contract_id/abi_id".to_string());
    }

    // Invariance Vector 3: max_stack_bytes / target change mutates abi_id only
    let mut alt_stack_abi: Value = serde_json::from_str(&nvme.abi_canonical_json)
        .map_err(|e| format!("parsing nvme abi JSON: {e}"))?;
    let base_stack = require_u64(
        alt_stack_abi.get("max_stack_bytes").unwrap_or(&Value::Null),
        "nvme.abi.max_stack_bytes",
    )?;
    alt_stack_abi["max_stack_bytes"] = Value::Number((base_stack + 128).into());
    let alt_stack_abi_id =
        blake3_domain("noble-abi/v1", canonical_json(&alt_stack_abi)?.as_bytes());
    if alt_stack_abi["contract_id"].as_str() != Some(nvme.contract_id.as_str())
        || alt_stack_abi_id == nvme.abi_id
    {
        return Err("Stage 0 Vector 3a failed: stack ceiling change did not mutate abi_id".to_string());
    }

    let mut arm64_abi: Value = serde_json::from_str(&nvme.abi_canonical_json)
        .map_err(|e| format!("parsing nvme abi JSON: {e}"))?;
    arm64_abi["target"] = Value::String("aarch64-aapcs-pvh".to_string());
    let arm64_abi_id = blake3_domain("noble-abi/v1", canonical_json(&arm64_abi)?.as_bytes());
    if arm64_abi["contract_id"].as_str() != Some(nvme.contract_id.as_str())
        || arm64_abi_id == nvme.abi_id
    {
        return Err("Stage 0 Vector 3b failed: target change did not mutate abi_id".to_string());
    }

    // GPU Layer 2 candidate/target/stack invariance
    let gpu_ssa = require_str(
        p2b_gpu
            .get("pvh_elf_gpu_compositor_join")
            .and_then(|j| j.get("ssa_blake3"))
            .unwrap_or(&Value::Null),
        "p2b_gpu.pvh_elf_gpu_compositor_join.ssa_blake3",
    )?;
    if gpu.contract_canonical_json.contains(gpu_ssa)
        || gpu.contract_canonical_json.contains("x86_64")
        || gpu.contract_canonical_json.contains("872")
    {
        return Err("Stage 0 GPU invariance failed: Layer 2 leaked candidate SSA/target/stack".to_string());
    }

    let composed_approval_blake3 = verify_detached_composed_approval(repo_root)?;

    Ok(Stage0Result {
        nvme,
        gpu,
        rfc8439,
        mcp_egress,
        composed,
        composed_approval_blake3,
    })
}

fn resolve_tool_binary(
    explicit: Option<PathBuf>,
    env_name: &str,
    bin_name: &str,
    repo_root: &Path,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!("explicit binary '{bin_name}' not found: {}", p.display()));
    }
    if let Ok(env_val) = std::env::var(env_name) {
        if !env_val.is_empty() {
            let p = PathBuf::from(env_val);
            if p.is_file() {
                return Ok(p);
            }
            return Err(format!("{env_name} binary '{bin_name}' not found: {}", p.display()));
        }
    }
    let mut candidates = Vec::new();
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            candidates.push(dir.join(bin_name));
        }
    }
    candidates.push(repo_root.join("target/release").join(bin_name));
    candidates.push(repo_root.join("target/debug").join(bin_name));
    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
        if !target_dir.is_empty() {
            candidates.push(PathBuf::from(&target_dir).join("release").join(bin_name));
            candidates.push(PathBuf::from(&target_dir).join("debug").join(bin_name));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        if !home.is_empty() {
            candidates.push(PathBuf::from(&home).join(".cargo-target/release").join(bin_name));
            candidates.push(PathBuf::from(&home).join(".cargo-target/debug").join(bin_name));
        }
    }
    for c in &candidates {
        if c.is_file() {
            return Ok(c.clone());
        }
    }
    let checked = candidates
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    Err(format!(
        "Required binary '{bin_name}' not found (checked {checked}). Build with: cargo build --release -p noble-pcc -p noble-lower"
    ))
}

fn run_cmd(
    repo_root: &Path,
    bin: &Path,
    args: &[String],
    expect_failure: bool,
    label: &str,
) -> Result<Output, String> {
    let out = Command::new(bin)
        .current_dir(repo_root)
        .args(args)
        .output()
        .map_err(|e| format!("{label} failed to spawn: {e}"))?;
    if !expect_failure && !out.status.success() {
        return Err(format!(
            "{label} exited with status {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    if expect_failure && out.status.success() {
        return Err(format!(
            "{label} unexpectedly succeeded (expected non-zero exit)"
        ));
    }
    Ok(out)
}

fn combined_output(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn parse_stdout_json(out: &Output, label: &str) -> Result<Value, String> {
    let s = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&s).map_err(|e| format!("{label}: invalid JSON stdout: {e}\n{s}"))
}

fn render_ledger_adoc(
    stage0: &Stage0Result,
    profile_report: &Value,
    full_profile_report: &Value,
    nvme_report: &Value,
    gpu_report: &Value,
    bundle_report: &Value,
    table_adoc: &str,
) -> Result<String, String> {
    let joined_kernels = bundle_report
        .get("joined_kernels")
        .and_then(Value::as_array)
        .ok_or_else(|| "bundle_report missing joined_kernels".to_string())?;
    let mut joined_parts = Vec::with_capacity(joined_kernels.len());
    for j in joined_kernels {
        let sym = require_str(j.get("entry_symbol").unwrap_or(&Value::Null), "joined.entry_symbol")?;
        let src = require_str(
            j.get("source_observation_model").unwrap_or(&Value::Null),
            "joined.source_observation_model",
        )?;
        let tgt = require_str(
            j.get("target_observation_model").unwrap_or(&Value::Null),
            "joined.target_observation_model",
        )?;
        let thm = require_str(
            j.get("composition_theorem").unwrap_or(&Value::Null),
            "joined.composition_theorem",
        )?;
        joined_parts.push(format!("`{sym}`: `{src}` -> `{tgt}` via `{thm}`"));
    }
    let joined_summary = joined_parts.join("; ");

    let fmt_profile_row = |rep: &Value| -> Result<String, String> {
        let profile = require_str(rep.get("profile").unwrap_or(&Value::Null), "profile")?;
        let status = require_str(rep.get("status").unwrap_or(&Value::Null), "status")?;
        let live_replayed = rep
            .get("live_replayed")
            .and_then(Value::as_bool)
            .ok_or_else(|| "missing live_replayed".to_string())?;
        let admitted = rep
            .get("admitted")
            .and_then(Value::as_bool)
            .ok_or_else(|| "missing admitted".to_string())?;
        let authority_mode = require_str(
            rep.get("authority_mode").unwrap_or(&Value::Null),
            "authority_mode",
        )?;
        let boot = rep
            .get("boot_audit")
            .ok_or_else(|| "missing boot_audit".to_string())?;
        let entry = require_u64(
            boot.get("boot_entry_vaddr").unwrap_or(&Value::Null),
            "boot_entry_vaddr",
        )?;
        let pml4 = require_u64(
            boot.get("pml4_vaddr").unwrap_or(&Value::Null),
            "pml4_vaddr",
        )?;
        let guard = require_u64(
            boot.get("guard_vaddr").unwrap_or(&Value::Null),
            "guard_vaddr",
        )?;
        let init_only = boot
            .get("initial_embedded_mappings_only")
            .and_then(Value::as_bool)
            .ok_or_else(|| "missing initial_embedded_mappings_only".to_string())?;
        let total_rx = require_u64(
            rep.get("total_exec_rx_bytes").unwrap_or(&Value::Null),
            "total_exec_rx_bytes",
        )?;
        let covered_rx = require_u64(
            rep.get("covered_rx_bytes").unwrap_or(&Value::Null),
            "covered_rx_bytes",
        )?;
        let unverified_rx = require_u64(
            rep.get("unverified_rx_bytes").unwrap_or(&Value::Null),
            "unverified_rx_bytes",
        )?;
        let max_unverified_rx = require_u64(
            rep.get("max_unverified_rx_bytes").unwrap_or(&Value::Null),
            "max_unverified_rx_bytes",
        )?;
        Ok(format!(
            "| `{profile}` | `{status}` (`live_replayed={live_replayed}`, `admitted={admitted}`) | `{authority_mode}` | `0x{entry:x}` / `0x{pml4:x}` / `0x{guard:x}` (`initial_embedded_mappings_only={init_only}`) | {total_rx} B / {covered_rx} B / {unverified_rx} B (<= {max_unverified_rx} B)"
        ))
    };

    let fmt_entry_row = |symbol: &str, rep: &Value| -> Result<String, String> {
        let vaddr = require_u64(rep.get("vaddr").unwrap_or(&Value::Null), "entry.vaddr")?;
        let len = require_u64(rep.get("len").unwrap_or(&Value::Null), "entry.len")?;
        let file_offset = require_u64(
            rep.get("file_offset").unwrap_or(&Value::Null),
            "entry.file_offset",
        )?;
        let range_b3 = require_str(
            rep.get("range_blake3").unwrap_or(&Value::Null),
            "entry.range_blake3",
        )?;
        let img_b3 = require_str(
            rep.get("image_blake3").unwrap_or(&Value::Null),
            "entry.image_blake3",
        )?;
        let wx = rep
            .get("wx_enforced")
            .and_then(Value::as_bool)
            .ok_or_else(|| "missing wx_enforced".to_string())?;
        let fb = rep
            .get("file_backed")
            .and_then(Value::as_bool)
            .ok_or_else(|| "missing file_backed".to_string())?;
        Ok(format!(
            "| `{symbol}` | `0x{vaddr:x}` | {len} | {file_offset} | `{range_b3}` | `{img_b3}` | `wx_enforced={wx}, file_backed={fb}`"
        ))
    };

    let lines = vec![
        "= Generated Release Claim Ledger (Machine-Checked by noble-pcc)".to_string(),
        ":scope: noble".to_string(),
        ":toc: macro".to_string(),
        String::new(),
        "NOTE: This ledger is generated deterministically by `scripts/verify-release-claims.mjs`".to_string(),
        "via the compiled `noble-lower` and `noble-pcc` binaries (`verify-release-profile`,".to_string(),
        "`verify-static-pvh-entry`, and `check-claim-registry`) and verified read-only against".to_string(),
        "the independently frozen Dual-Spec Dossiers (`r5-nvme-queue-behavioral.v2.json`,".to_string(),
        "`r5-gpu-compositor.v1.json`, `r5-composed-auth-nvme.v1.json`, RFC 8439, and MCP egress).".to_string(),
        "JSON-loaded `ClaimRegistry` entries are strictly `declarative-display-only` and NEVER".to_string(),
        "mint `ReplayedKernelClaim` or `AdmittedOsImage`. Do not edit by hand; regenerate with".to_string(),
        "`bun scripts/verify-release-claims.mjs` and verify in CI with".to_string(),
        "`bun scripts/verify-release-claims.mjs --check-only`.".to_string(),
        String::new(),
        "== Stage 0: Frozen 4-Layer Behavioral Identity (`noble-spec/v1` -> `noble-contract/v1` -> `noble-abi/v1`)".to_string(),
        String::new(),
        "|===".to_string(),
        "| Kernel | Dossier BLAKE3 | Layer 1 `spec_id` | Layer 2 `contract_id` | Layer 3 `abi_id` | Dual-Spec & Mutation Gate".to_string(),
        format!(
            "| `{NVME_SYMBOL}` | `{}` | `{}` | `{}` | `{}` | `cases={}, mutation_kill_rate={}`",
            stage0.nvme.dossier_blake3,
            stage0.nvme.spec_id,
            stage0.nvme.contract_id,
            stage0.nvme.abi_id,
            stage0.nvme.dual_spec_cases,
            stage0.nvme.mutation_kill_rate
        ),
        format!(
            "| `{GPU_SYMBOL}` | `{}` | `{}` | `{}` | `{}` | `cases={}, mutation_kill_rate={}`",
            stage0.gpu.dossier_blake3,
            stage0.gpu.spec_id,
            stage0.gpu.contract_id,
            stage0.gpu.abi_id,
            stage0.gpu.dual_spec_cases,
            stage0.gpu.mutation_kill_rate
        ),
        format!(
            "| `rfc8439_chacha20_poly1305` | `{}` | `{}` | `{}` | `{}` | `cases={}, mutation_kill_rate={}`",
            stage0.rfc8439.dossier_blake3,
            stage0.rfc8439.spec_id,
            stage0.rfc8439.contract_id,
            stage0.rfc8439.abi_id,
            stage0.rfc8439.dual_spec_cases,
            stage0.rfc8439.mutation_kill_rate
        ),
        format!(
            "| `mcp_egress_gatekeeper` | `{}` | `{}` | `{}` | `{}` | `cases={}, mutation_kill_rate={}`",
            stage0.mcp_egress.dossier_blake3,
            stage0.mcp_egress.spec_id,
            stage0.mcp_egress.contract_id,
            stage0.mcp_egress.abi_id,
            stage0.mcp_egress.dual_spec_cases,
            stage0.mcp_egress.mutation_kill_rate
        ),
        "|===".to_string(),
        String::new(),
        "== Stage 1: Compiled-In Release Profile & Verus Boot Audit (`noble-pcc verify-release-profile`)".to_string(),
        String::new(),
        "|===".to_string(),
        "| Profile | Status | Authority Mode | Boot Entry / PML4 / Guard | Exec RX / Covered / Uncovered (Ceiling)".to_string(),
        fmt_profile_row(profile_report)?,
        fmt_profile_row(full_profile_report)?,
        "|===".to_string(),
        String::new(),
        "=== Static PVH-ELF Entry Verification (`noble-pcc verify-static-pvh-entry`)".to_string(),
        String::new(),
        "|===".to_string(),
        "| Entry Symbol | Virtual Address | Length (B) | File Offset | Range BLAKE3 | Loader Image BLAKE3 | W^X & File-Backed".to_string(),
        fmt_entry_row(NVME_SYMBOL, nvme_report)?,
        fmt_entry_row(GPU_SYMBOL, gpu_report)?,
        "|===".to_string(),
        String::new(),
        "== Stage 2: Closed ClaimRegistry Summary (`noble-pcc check-claim-registry`)".to_string(),
        String::new(),
        "|===".to_string(),
        "| Metric | Value".to_string(),
        format!(
            "| Registry Provenance | `{}`",
            require_str(
                bundle_report.get("provenance").unwrap_or(&Value::Null),
                "bundle.provenance"
            )?
        ),
        format!(
            "| Total Accepted Claims | {}",
            require_u64(
                bundle_report.get("total_records").unwrap_or(&Value::Null),
                "bundle.total_records"
            )?
        ),
        format!(
            "| `ModelTheorem` | {}",
            require_u64(
                bundle_report.get("model_theorem_count").unwrap_or(&Value::Null),
                "bundle.model_theorem_count"
            )?
        ),
        format!(
            "| `SourceProperty` | {}",
            require_u64(
                bundle_report.get("source_property_count").unwrap_or(&Value::Null),
                "bundle.source_property_count"
            )?
        ),
        format!(
            "| `ByteRefinement` | {}",
            require_u64(
                bundle_report.get("byte_refinement_count").unwrap_or(&Value::Null),
                "bundle.byte_refinement_count"
            )?
        ),
        format!(
            "| `ImageComposition` | {}",
            require_u64(
                bundle_report
                    .get("image_composition_count")
                    .unwrap_or(&Value::Null),
                "bundle.image_composition_count"
            )?
        ),
        format!(
            "| `ObservedRun` | {}",
            require_u64(
                bundle_report.get("observed_run_count").unwrap_or(&Value::Null),
                "bundle.observed_run_count"
            )?
        ),
        format!(
            "| Connected Joined Kernels | {} ({joined_summary})",
            joined_kernels.len()
        ),
        "|===".to_string(),
        String::new(),
        "== Authoritative Claim Tables (Emitted by `noble-pcc check-claim-registry --out-adoc`)".to_string(),
        String::new(),
        table_adoc.trim_end().to_string(),
        String::new(),
    ];

    Ok(lines.join("\n"))
}

struct VerifyReleaseClaimsOpts {
    check_only: bool,
    live_replay: bool,
    olean_dir: Option<PathBuf>,
    out_admitted_composed_elf: Option<PathBuf>,
    out_admitted_composed_json: Option<PathBuf>,
    noble_pcc: Option<PathBuf>,
    noble_pcc_legacy: Option<PathBuf>,
    noble_lower: Option<PathBuf>,
    repo_root_override: Option<PathBuf>,
}

/// Execute `noble-ci-gates verify-release-claims`.
pub fn run_verify_release_claims_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut opts = VerifyReleaseClaimsOpts {
        check_only: false,
        live_replay: false,
        olean_dir: std::env::var("NOBLE_OLEAN_DIR")
            .ok()
            .filter(|s| !s.is_empty())
            .map(PathBuf::from),
        out_admitted_composed_elf: None,
        out_admitted_composed_json: None,
        noble_pcc: None,
        noble_pcc_legacy: None,
        noble_lower: None,
        repo_root_override: None,
    };

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--check-only" => {
                opts.check_only = true;
                i += 1;
            }
            "--live-replay" => {
                opts.live_replay = true;
                i += 1;
            }
            "--olean-dir" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--olean-dir requires a path".to_string())?;
                opts.olean_dir = Some(PathBuf::from(val));
                i += 2;
            }
            "--out-admitted-composed-elf" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--out-admitted-composed-elf requires a path".to_string())?;
                opts.out_admitted_composed_elf = Some(PathBuf::from(val));
                i += 2;
            }
            "--out-admitted-composed-json" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--out-admitted-composed-json requires a path".to_string())?;
                opts.out_admitted_composed_json = Some(PathBuf::from(val));
                i += 2;
            }
            "--noble-pcc" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-pcc requires a path".to_string())?;
                opts.noble_pcc = Some(PathBuf::from(val));
                i += 2;
            }
            "--noble-pcc-legacy" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-pcc-legacy requires a path".to_string())?;
                opts.noble_pcc_legacy = Some(PathBuf::from(val));
                i += 2;
            }
            "--noble-lower" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-lower requires a path".to_string())?;
                opts.noble_lower = Some(PathBuf::from(val));
                i += 2;
            }
            "--repo-root" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--repo-root requires a path".to_string())?;
                opts.repo_root_override = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                return Err(format!("unknown argument `{other}`"));
            }
        }
    }

    let root = opts
        .repo_root_override
        .as_deref()
        .unwrap_or(repo_root);
    let noble_pcc_bin = resolve_tool_binary(opts.noble_pcc.clone(), "NOBLE_PCC_BIN", "noble-pcc", root)?;
    let noble_pcc_legacy_bin = resolve_tool_binary(
        opts.noble_pcc_legacy.clone(),
        "NOBLE_PCC_LEGACY_BIN",
        "noble-pcc-legacy",
        root,
    )?;
    let noble_lower_bin =
        resolve_tool_binary(opts.noble_lower.clone(), "NOBLE_LOWER_BIN", "noble-lower", root)?;

    let nx_nvme = read_json_file(
        &root.join("verification/gpu-lower/receipts/nx-nvme-connected-e2e-receipt.json"),
    )?;
    let p2b_gpu = read_json_file(
        &root.join("verification/gpu-lower/receipts/p2b-gpu-ipc-napi-specs-receipt.json"),
    )?;

    let stage0 = verify_stage0_behavioral_identities(root, &nx_nvme, &p2b_gpu)?;

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-release-claims-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("failed creating temp dir {}: {e}", tmp_dir.display()))?;

    let ctx = ReleaseRunContext {
        root,
        opts: &opts,
        noble_pcc_bin: &noble_pcc_bin,
        noble_pcc_legacy_bin: &noble_pcc_legacy_bin,
        noble_lower_bin: &noble_lower_bin,
        nx_nvme: &nx_nvme,
        p2b_gpu: &p2b_gpu,
        stage0: &stage0,
        tmp_dir: &tmp_dir,
    };
    let result = run_stages_1_and_2(&ctx);

    let _ = fs::remove_dir_all(&tmp_dir);
    result
}

struct ReleaseRunContext<'a> {
    root: &'a Path,
    opts: &'a VerifyReleaseClaimsOpts,
    noble_pcc_bin: &'a Path,
    noble_pcc_legacy_bin: &'a Path,
    noble_lower_bin: &'a Path,
    nx_nvme: &'a Value,
    p2b_gpu: &'a Value,
    stage0: &'a Stage0Result,
    tmp_dir: &'a Path,
}

fn run_stages_1_and_2(ctx: &ReleaseRunContext<'_>) -> Result<(), String> {
    let root = ctx.root;
    let tmp_dir = ctx.tmp_dir;
    let stage0 = ctx.stage0;
    let nvme_spec_id = &stage0.nvme.spec_id;
    let nvme_contract_id = &stage0.nvme.contract_id;
    let nvme_abi_id = &stage0.nvme.abi_id;
    let gpu_spec_id = &stage0.gpu.spec_id;
    let gpu_contract_id = &stage0.gpu.contract_id;
    let gpu_abi_id = &stage0.gpu.abi_id;

    // -------------------------------------------------------------------------
    // Stage 1: Real R5-HW PVH ELF Build + verify-release-profile + verify-static-pvh-entry
    // -------------------------------------------------------------------------
    let pvh_elf_path = tmp_dir.join("pure-noble-os-r5-hw.elf");
    let pvh_elf_str = pvh_elf_path.display().to_string();
    run_cmd(
        root,
        ctx.noble_lower_bin,
        &[
            "build-pure-noble-os".to_string(),
            "--r5-hw".to_string(),
            "--out".to_string(),
            pvh_elf_str.clone(),
        ],
        false,
        "noble-lower build-pure-noble-os --r5-hw",
    )?;

    // Stage 1A Positive Control: r5-hw-nvme-connected
    let profile_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-nvme-connected".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
        ],
        false,
        "noble-pcc verify-release-profile --profile r5-hw-nvme-connected",
    )?;
    let profile_report = parse_stdout_json(&profile_res, "r5-hw-nvme-connected")?;
    assert_eq_bool("1A.passed", profile_report.get("passed").and_then(Value::as_bool), true)?;
    assert_eq_str("1A.profile", profile_report.get("profile").and_then(Value::as_str), "r5-hw-nvme-connected")?;
    assert_eq_bool("1A.live_replayed", profile_report.get("live_replayed").and_then(Value::as_bool), false)?;
    assert_eq_bool("1A.admitted", profile_report.get("admitted").and_then(Value::as_bool), false)?;
    assert_eq_str("1A.authority_mode", profile_report.get("authority_mode").and_then(Value::as_str), "static-profile-check-unreplayed")?;
    let boot = profile_report.get("boot_audit").ok_or_else(|| "1A missing boot_audit".to_string())?;
    assert_eq_u64("1A.boot_entry_vaddr", boot.get("boot_entry_vaddr").and_then(Value::as_u64), 0x0020_0000)?;
    assert_eq_u64("1A.xen_phys32_entry", boot.get("xen_phys32_entry").and_then(Value::as_u64), 0x0020_0000)?;
    assert_eq_u64("1A.pml4_vaddr", boot.get("pml4_vaddr").and_then(Value::as_u64), 0x0020_f000)?;
    assert_eq_u64("1A.guard_vaddr", boot.get("guard_vaddr").and_then(Value::as_u64), 0x0023_0000)?;
    assert_eq_bool("1A.initial_embedded_mappings_only", boot.get("initial_embedded_mappings_only").and_then(Value::as_bool), true)?;
    assert_eq_u64("1A.total_exec_rx_bytes", profile_report.get("total_exec_rx_bytes").and_then(Value::as_u64), 61440)?;
    assert_eq_u64("1A.covered_rx_bytes", profile_report.get("covered_rx_bytes").and_then(Value::as_u64), NVME_LEN)?;
    assert_eq_u64("1A.unverified_rx_bytes", profile_report.get("unverified_rx_bytes").and_then(Value::as_u64), 61440 - NVME_LEN)?;
    assert_eq_u64("1A.max_unverified_rx_bytes", profile_report.get("max_unverified_rx_bytes").and_then(Value::as_u64), 61440 - NVME_LEN)?;
    let p_entries = profile_report
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| "1A missing entries".to_string())?;
    assert_eq_u64("1A.entries.len", Some(p_entries.len() as u64), 1)?;
    assert_eq_str("1A.e0.entry_symbol", p_entries[0].get("entry_symbol").and_then(Value::as_str), NVME_SYMBOL)?;
    assert_eq_str("1A.e0.range_blake3", p_entries[0].get("range_blake3").and_then(Value::as_str), NVME_EXPECTED_BLAKE3)?;
    assert_eq_str("1A.e0.spec_id", p_entries[0].get("spec_id").and_then(Value::as_str), nvme_spec_id)?;
    assert_eq_str("1A.e0.contract_id", p_entries[0].get("contract_id").and_then(Value::as_str), nvme_contract_id)?;
    assert_eq_str("1A.e0.abi_id", p_entries[0].get("abi_id").and_then(Value::as_str), nvme_abi_id)?;
    assert_eq_str("1A.e0.source_observation_model", p_entries[0].get("source_observation_model").and_then(Value::as_str), "noble-storeworld-ssa")?;
    assert_eq_str("1A.e0.target_observation_model", p_entries[0].get("target_observation_model").and_then(Value::as_str), "x86_64-sysv-pvh")?;
    assert_eq_str("1A.e0.composition_theorem", p_entries[0].get("composition_theorem").and_then(Value::as_str), NVME_COMPOSITION_THEOREM)?;

    // Stage 1B Positive Control: r5-hw-full
    let full_pos_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-full".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
        ],
        false,
        "positive control: verify-release-profile --profile r5-hw-full",
    )?;
    let full_profile_report = parse_stdout_json(&full_pos_res, "r5-hw-full")?;
    assert_eq_bool("1B.passed", full_profile_report.get("passed").and_then(Value::as_bool), true)?;
    assert_eq_str("1B.profile", full_profile_report.get("profile").and_then(Value::as_str), "r5-hw-full")?;
    assert_eq_bool("1B.live_replayed", full_profile_report.get("live_replayed").and_then(Value::as_bool), false)?;
    assert_eq_bool("1B.admitted", full_profile_report.get("admitted").and_then(Value::as_bool), false)?;
    assert_eq_str("1B.authority_mode", full_profile_report.get("authority_mode").and_then(Value::as_str), "static-profile-check-unreplayed")?;
    assert_eq_u64("1B.total_exec_rx_bytes", full_profile_report.get("total_exec_rx_bytes").and_then(Value::as_u64), 61440)?;
    assert_eq_u64("1B.covered_rx_bytes", full_profile_report.get("covered_rx_bytes").and_then(Value::as_u64), NVME_LEN + GPU_LEN)?;
    assert_eq_u64("1B.unverified_rx_bytes", full_profile_report.get("unverified_rx_bytes").and_then(Value::as_u64), 53937)?;
    assert_eq_u64("1B.max_unverified_rx_bytes", full_profile_report.get("max_unverified_rx_bytes").and_then(Value::as_u64), 53937)?;
    let f_entries = full_profile_report
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| "1B missing entries".to_string())?;
    assert_eq_u64("1B.entries.len", Some(f_entries.len() as u64), 2)?;
    assert_eq_str("1B.e0.entry_symbol", f_entries[0].get("entry_symbol").and_then(Value::as_str), NVME_SYMBOL)?;
    assert_eq_str("1B.e0.range_blake3", f_entries[0].get("range_blake3").and_then(Value::as_str), NVME_EXPECTED_BLAKE3)?;
    assert_eq_str("1B.e1.entry_symbol", f_entries[1].get("entry_symbol").and_then(Value::as_str), GPU_SYMBOL)?;
    assert_eq_str("1B.e1.range_blake3", f_entries[1].get("range_blake3").and_then(Value::as_str), GPU_EXPECTED_BLAKE3)?;
    assert_eq_str("1B.e1.spec_id", f_entries[1].get("spec_id").and_then(Value::as_str), gpu_spec_id)?;
    assert_eq_str("1B.e1.contract_id", f_entries[1].get("contract_id").and_then(Value::as_str), gpu_contract_id)?;
    assert_eq_str("1B.e1.abi_id", f_entries[1].get("abi_id").and_then(Value::as_str), gpu_abi_id)?;
    assert_eq_str("1B.e1.composition_theorem", f_entries[1].get("composition_theorem").and_then(Value::as_str), GPU_COMPOSITION_THEOREM)?;

    // Stage 1C: verify-static-pvh-entry on NVMe + GPU slots
    let nvme_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "verify-static-pvh-entry".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
            "--vaddr".to_string(),
            NVME_VADDR_STR.to_string(),
            "--len".to_string(),
            NVME_LEN.to_string(),
            "--expected-blake3".to_string(),
            NVME_EXPECTED_BLAKE3.to_string(),
        ],
        false,
        "noble-pcc verify-static-pvh-entry (os_nvme_queue_exec)",
    )?;
    let nvme_report = parse_stdout_json(&nvme_res, "verify-static-pvh-entry nvme")?;
    assert_eq_bool("1C.nvme.verified", nvme_report.get("verified").and_then(Value::as_bool), true)?;
    assert_eq_bool("1C.nvme.file_backed", nvme_report.get("file_backed").and_then(Value::as_bool), true)?;
    assert_eq_bool("1C.nvme.wx_enforced", nvme_report.get("wx_enforced").and_then(Value::as_bool), true)?;
    assert_eq_u64("1C.nvme.file_offset", nvme_report.get("file_offset").and_then(Value::as_u64), NVME_EXPECTED_OFFSET as u64)?;
    assert_eq_str("1C.nvme.range_blake3", nvme_report.get("range_blake3").and_then(Value::as_str), NVME_EXPECTED_BLAKE3)?;
    let profile_img_b3 = require_str(
        profile_report.get("image_blake3").unwrap_or(&Value::Null),
        "1A.image_blake3",
    )?;
    assert_eq_str("1C.nvme.image_blake3", nvme_report.get("image_blake3").and_then(Value::as_str), profile_img_b3)?;

    let gpu_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "verify-static-pvh-entry".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
            "--vaddr".to_string(),
            GPU_VADDR_STR.to_string(),
            "--len".to_string(),
            GPU_LEN.to_string(),
            "--expected-blake3".to_string(),
            GPU_EXPECTED_BLAKE3.to_string(),
        ],
        false,
        "noble-pcc verify-static-pvh-entry (os_gpu_compositor_exec)",
    )?;
    let gpu_report = parse_stdout_json(&gpu_res, "verify-static-pvh-entry gpu")?;
    assert_eq_bool("1C.gpu.verified", gpu_report.get("verified").and_then(Value::as_bool), true)?;
    assert_eq_bool("1C.gpu.file_backed", gpu_report.get("file_backed").and_then(Value::as_bool), true)?;
    assert_eq_bool("1C.gpu.wx_enforced", gpu_report.get("wx_enforced").and_then(Value::as_bool), true)?;
    assert_eq_str("1C.gpu.range_blake3", gpu_report.get("range_blake3").and_then(Value::as_str), GPU_EXPECTED_BLAKE3)?;
    assert_eq_str(
        "1C.gpu.image_blake3",
        gpu_report.get("image_blake3").and_then(Value::as_str),
        profile_img_b3,
    )?;

    // Stage 1D: 1-bit tampered PVH ELF at 0x0020d000 (offset 57344)
    let tampered_elf_path = tmp_dir.join("pure-noble-os-r5-hw-tampered.elf");
    let mut elf_bytes = fs::read(&pvh_elf_path)
        .map_err(|e| format!("failed reading {}: {e}", pvh_elf_path.display()))?;
    if NVME_EXPECTED_OFFSET >= elf_bytes.len() {
        return Err("PVH ELF smaller than NVME_EXPECTED_OFFSET".to_string());
    }
    elf_bytes[NVME_EXPECTED_OFFSET] ^= 0x01;
    fs::write(&tampered_elf_path, &elf_bytes)
        .map_err(|e| format!("failed writing tampered ELF: {e}"))?;
    let tampered_str = tampered_elf_path.display().to_string();

    let profile_tamper_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-nvme-connected".to_string(),
            "--elf".to_string(),
            tampered_str.clone(),
        ],
        true,
        "negative control: 1-bit tampered PVH ELF via verify-release-profile",
    )?;
    if !combined_output(&profile_tamper_res).contains("E_LOADER_RANGE_BLAKE3_MISMATCH") {
        return Err("1-bit tampered PVH ELF must fail closed via verify-release-profile with E_LOADER_RANGE_BLAKE3_MISMATCH".to_string());
    }

    let tamper_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "verify-static-pvh-entry".to_string(),
            "--elf".to_string(),
            tampered_str,
            "--vaddr".to_string(),
            NVME_VADDR_STR.to_string(),
            "--len".to_string(),
            NVME_LEN.to_string(),
            "--expected-blake3".to_string(),
            NVME_EXPECTED_BLAKE3.to_string(),
        ],
        true,
        "negative control: 1-bit tampered PVH ELF at 0x0020d000",
    )?;
    if !combined_output(&tamper_res).contains("E_LOADER_RANGE_BLAKE3_MISMATCH") {
        return Err("1-bit tampered PVH ELF must fail closed with E_LOADER_RANGE_BLAKE3_MISMATCH".to_string());
    }

    // Stage 1D-GPU: 1-bit tampered GPU slot at 0x0020e000
    let gpu_file_offset = require_u64(
        gpu_report.get("file_offset").unwrap_or(&Value::Null),
        "gpu_report.file_offset",
    )? as usize;
    let tampered_gpu_path = tmp_dir.join("pure-noble-os-r5-hw-tampered-gpu.elf");
    let mut gpu_tampered_bytes = fs::read(&pvh_elf_path)
        .map_err(|e| format!("failed reading {}: {e}", pvh_elf_path.display()))?;
    if gpu_file_offset >= gpu_tampered_bytes.len() {
        return Err("PVH ELF smaller than gpu_report.file_offset".to_string());
    }
    gpu_tampered_bytes[gpu_file_offset] ^= 0x01;
    fs::write(&tampered_gpu_path, &gpu_tampered_bytes)
        .map_err(|e| format!("failed writing tampered GPU ELF: {e}"))?;
    let full_gpu_tamper_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-full".to_string(),
            "--elf".to_string(),
            tampered_gpu_path.display().to_string(),
        ],
        true,
        "negative control: 1-bit tampered PVH ELF at 0x0020e000 via r5-hw-full",
    )?;
    if !combined_output(&full_gpu_tamper_res).contains("E_LOADER_RANGE_BLAKE3_MISMATCH") {
        return Err("1-bit tampered GPU slot must fail closed on r5-hw-full with E_LOADER_RANGE_BLAKE3_MISMATCH".to_string());
    }

    // Stage 1E: Discriminating negative control (generic bytes only on identical ELF)
    let generic_neg_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-nvme-generic-bytes-only".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
        ],
        true,
        "discriminating negative control: generic byte-refinement-only on identical R5-HW ELF",
    )?;
    if !combined_output(&generic_neg_res).contains("E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE") {
        return Err("generic StoreWorld byte-refinement-only on identical 3,433 NVMe bytes MUST fail closed with E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE".to_string());
    }

    // Stage 1F: Optional Live Dual-Kernel Replay Gate
    let mut olean_args: Vec<String> = Vec::new();
    if let Some(ref od) = ctx.opts.olean_dir {
        olean_args.push("--olean-dir".to_string());
        olean_args.push(od.display().to_string());
    }

    let mut live_replay_summary = Value::Null;
    if ctx.opts.live_replay {
        let mut pos_args = vec![
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-nvme-connected".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
            "--require-live-replay".to_string(),
        ];
        pos_args.extend(olean_args.clone());
        let live_pos_res = run_cmd(
            root,
            ctx.noble_pcc_legacy_bin,
            &pos_args,
            false,
            "live replay positive control: r5-hw-nvme-connected --require-live-replay",
        )?;
        let live_pos = parse_stdout_json(&live_pos_res, "live r5-hw-nvme-connected")?;
        assert_eq_bool("1F.pos.passed", live_pos.get("passed").and_then(Value::as_bool), true)?;
        assert_eq_bool("1F.pos.live_replayed", live_pos.get("live_replayed").and_then(Value::as_bool), true)?;
        assert_eq_bool("1F.pos.admitted", live_pos.get("admitted").and_then(Value::as_bool), true)?;
        assert_eq_str("1F.pos.authority_mode", live_pos.get("authority_mode").and_then(Value::as_str), "live-replayed-admitted-os-image")?;
        let admitted_digest = require_str(
            live_pos.get("admitted_os_image_digest").unwrap_or(&Value::Null),
            "1F.pos.admitted_os_image_digest",
        )?;
        if !is_hex64(admitted_digest) {
            return Err(format!("1F.pos.admitted_os_image_digest not 64-hex: {admitted_digest}"));
        }
        let lp_entries = live_pos.get("entries").and_then(Value::as_array).ok_or_else(|| "1F.pos missing entries".to_string())?;
        assert_eq_u64("1F.pos.entries.len", Some(lp_entries.len() as u64), 1)?;
        assert_eq_str("1F.pos.e0.entry_symbol", lp_entries[0].get("entry_symbol").and_then(Value::as_str), NVME_SYMBOL)?;
        assert_eq_str("1F.pos.e0.range_blake3", lp_entries[0].get("range_blake3").and_then(Value::as_str), NVME_EXPECTED_BLAKE3)?;
        assert_eq_str("1F.pos.e0.spec_id", lp_entries[0].get("spec_id").and_then(Value::as_str), nvme_spec_id)?;
        assert_eq_str("1F.pos.e0.contract_id", lp_entries[0].get("contract_id").and_then(Value::as_str), nvme_contract_id)?;
        assert_eq_str("1F.pos.e0.abi_id", lp_entries[0].get("abi_id").and_then(Value::as_str), nvme_abi_id)?;
        assert_eq_str("1F.pos.e0.composition_theorem", lp_entries[0].get("composition_theorem").and_then(Value::as_str), NVME_COMPOSITION_THEOREM)?;
        assert_eq_str("1F.pos.e0.source_observation_model", lp_entries[0].get("source_observation_model").and_then(Value::as_str), "noble-storeworld-ssa")?;
        assert_eq_str("1F.pos.e0.target_observation_model", lp_entries[0].get("target_observation_model").and_then(Value::as_str), "x86_64-sysv-pvh")?;
        assert_eq_bool("1F.pos.e0.live_replayed", lp_entries[0].get("live_replayed").and_then(Value::as_bool), true)?;
        let lp_receipt_b3 = require_str(
            lp_entries[0].get("release_receipt_blake3").unwrap_or(&Value::Null),
            "1F.pos.e0.release_receipt_blake3",
        )?;
        if !is_hex64(lp_receipt_b3) {
            return Err("1F.pos.e0.release_receipt_blake3 not 64-hex".to_string());
        }

        let mut neg_args = vec![
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-nvme-generic-bytes-only".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
            "--require-live-replay".to_string(),
        ];
        neg_args.extend(olean_args.clone());
        let live_neg_res = run_cmd(
            root,
            ctx.noble_pcc_legacy_bin,
            &neg_args,
            true,
            "live replay discriminating negative control: generic StoreWorld evidence",
        )?;
        if !combined_output(&live_neg_res).contains("E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE") {
            return Err("live generic StoreWorld evidence MUST fail closed with E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE".to_string());
        }

        let mut full_args = vec![
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-full".to_string(),
            "--elf".to_string(),
            pvh_elf_str.clone(),
            "--require-live-replay".to_string(),
        ];
        full_args.extend(olean_args.clone());
        let live_full_res = run_cmd(
            root,
            ctx.noble_pcc_legacy_bin,
            &full_args,
            false,
            "live replay positive control: r5-hw-full --require-live-replay",
        )?;
        let live_full = parse_stdout_json(&live_full_res, "live r5-hw-full")?;
        assert_eq_bool("1F.full.passed", live_full.get("passed").and_then(Value::as_bool), true)?;
        assert_eq_bool("1F.full.live_replayed", live_full.get("live_replayed").and_then(Value::as_bool), true)?;
        assert_eq_bool("1F.full.admitted", live_full.get("admitted").and_then(Value::as_bool), true)?;
        assert_eq_str("1F.full.authority_mode", live_full.get("authority_mode").and_then(Value::as_str), "live-replayed-admitted-os-image")?;
        let lf_digest = require_str(
            live_full.get("admitted_os_image_digest").unwrap_or(&Value::Null),
            "1F.full.admitted_os_image_digest",
        )?;
        if !is_hex64(lf_digest) {
            return Err("1F.full.admitted_os_image_digest not 64-hex".to_string());
        }
        assert_eq_u64("1F.full.covered_rx_bytes", live_full.get("covered_rx_bytes").and_then(Value::as_u64), NVME_LEN + GPU_LEN)?;
        assert_eq_u64("1F.full.unverified_rx_bytes", live_full.get("unverified_rx_bytes").and_then(Value::as_u64), 53937)?;
        let lf_entries = live_full.get("entries").and_then(Value::as_array).ok_or_else(|| "1F.full missing entries".to_string())?;
        assert_eq_u64("1F.full.entries.len", Some(lf_entries.len() as u64), 2)?;
        assert_eq_str("1F.full.e0.entry_symbol", lf_entries[0].get("entry_symbol").and_then(Value::as_str), NVME_SYMBOL)?;
        assert_eq_str("1F.full.e0.range_blake3", lf_entries[0].get("range_blake3").and_then(Value::as_str), NVME_EXPECTED_BLAKE3)?;
        assert_eq_str("1F.full.e0.composition_theorem", lf_entries[0].get("composition_theorem").and_then(Value::as_str), NVME_COMPOSITION_THEOREM)?;
        assert_eq_bool("1F.full.e0.live_replayed", lf_entries[0].get("live_replayed").and_then(Value::as_bool), true)?;
        if !is_hex64(require_str(lf_entries[0].get("release_receipt_blake3").unwrap_or(&Value::Null), "1F.full.e0.release_receipt_blake3")?) {
            return Err("1F.full.e0.release_receipt_blake3 not 64-hex".to_string());
        }
        assert_eq_str("1F.full.e1.entry_symbol", lf_entries[1].get("entry_symbol").and_then(Value::as_str), GPU_SYMBOL)?;
        assert_eq_str("1F.full.e1.range_blake3", lf_entries[1].get("range_blake3").and_then(Value::as_str), GPU_EXPECTED_BLAKE3)?;
        assert_eq_str("1F.full.e1.spec_id", lf_entries[1].get("spec_id").and_then(Value::as_str), gpu_spec_id)?;
        assert_eq_str("1F.full.e1.contract_id", lf_entries[1].get("contract_id").and_then(Value::as_str), gpu_contract_id)?;
        assert_eq_str("1F.full.e1.abi_id", lf_entries[1].get("abi_id").and_then(Value::as_str), gpu_abi_id)?;
        assert_eq_str("1F.full.e1.composition_theorem", lf_entries[1].get("composition_theorem").and_then(Value::as_str), GPU_COMPOSITION_THEOREM)?;
        assert_eq_bool("1F.full.e1.live_replayed", lf_entries[1].get("live_replayed").and_then(Value::as_bool), true)?;
        if !is_hex64(require_str(lf_entries[1].get("release_receipt_blake3").unwrap_or(&Value::Null), "1F.full.e1.release_receipt_blake3")?) {
            return Err("1F.full.e1.release_receipt_blake3 not 64-hex".to_string());
        }

        live_replay_summary = json!({
            "connected_positive_admitted": live_pos["admitted"],
            "connected_composition_theorem": lp_entries[0]["composition_theorem"],
            "admitted_os_image_digest": live_pos["admitted_os_image_digest"],
            "release_receipt_blake3": lp_entries[0]["release_receipt_blake3"],
            "r5_hw_full_admitted": live_full["admitted"],
            "r5_hw_full_unverified_rx_bytes": live_full["unverified_rx_bytes"],
            "r5_hw_full_gpu_composition_theorem": lf_entries[1]["composition_theorem"],
            "r5_hw_full_admitted_os_image_digest": live_full["admitted_os_image_digest"],
            "generic_identical_bytes_neg_control": "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE",
        });
    }

    // -------------------------------------------------------------------------
    // Stage 1G: Step 2 Composed Authorized NVMe
    // -------------------------------------------------------------------------
    let composed_elf_path = match ctx.opts.out_admitted_composed_elf {
        Some(ref p) => p.clone(),
        None => tmp_dir.join("pure-noble-os-r5-hw-composed.elf"),
    };
    let composed_elf_str = composed_elf_path.display().to_string();
    run_cmd(
        root,
        ctx.noble_lower_bin,
        &[
            "build-pure-noble-os".to_string(),
            "--r5-hw-composed".to_string(),
            "--out".to_string(),
            composed_elf_str.clone(),
        ],
        false,
        "noble-lower build-pure-noble-os --r5-hw-composed",
    )?;

    let composed_static_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-composed-authorized-nvme".to_string(),
            "--elf".to_string(),
            composed_elf_str.clone(),
        ],
        false,
        "noble-pcc verify-release-profile --profile r5-hw-composed-authorized-nvme (static)",
    )?;
    let composed_static = parse_stdout_json(&composed_static_res, "r5-hw-composed static")?;
    assert_eq_bool("1G.passed", composed_static.get("passed").and_then(Value::as_bool), true)?;
    assert_eq_str("1G.profile", composed_static.get("profile").and_then(Value::as_str), "r5-hw-composed-authorized-nvme")?;
    assert_eq_bool("1G.admitted", composed_static.get("admitted").and_then(Value::as_bool), false)?;
    assert_eq_bool("1G.live_replayed", composed_static.get("live_replayed").and_then(Value::as_bool), false)?;
    assert_eq_str("1G.authority_mode", composed_static.get("authority_mode").and_then(Value::as_str), "static-profile-check-unreplayed")?;
    assert_eq_str("1G.dossier_blake3", composed_static.get("dossier_blake3").and_then(Value::as_str), FROZEN_COMPOSED_PIN.dossier_blake3)?;
    assert_eq_str("1G.dossier_approval_blake3", composed_static.get("dossier_approval_blake3").and_then(Value::as_str), &stage0.composed_approval_blake3)?;
    if composed_static.get("release_receipt").is_some_and(|v| !v.is_null()) {
        return Err("1G static check must have null release_receipt".to_string());
    }
    assert_eq_u64("1G.total_exec_rx_bytes", composed_static.get("total_exec_rx_bytes").and_then(Value::as_u64), 20480)?;
    assert_eq_u64("1G.covered_rx_bytes", composed_static.get("covered_rx_bytes").and_then(Value::as_u64), COMPOSED_ROOT_PROVEN_BODY_UNION)?;
    assert_eq_u64("1G.unverified_rx_bytes", composed_static.get("unverified_rx_bytes").and_then(Value::as_u64), 6623)?;
    assert_eq_u64("1G.max_unverified_rx_bytes", composed_static.get("max_unverified_rx_bytes").and_then(Value::as_u64), 8192)?;
    assert_eq_u64("1G.bridge.edges", composed_static.pointer("/composed_bridge_audit/bridge_to_nonroot_subsystem_edges").and_then(Value::as_u64), 0)?;
    assert_eq_u64("1G.bridge.submit", composed_static.pointer("/composed_bridge_audit/verified_submit_tx_count").and_then(Value::as_u64), 1)?;
    assert_eq_u64("1G.bridge.poll", composed_static.pointer("/composed_bridge_audit/verified_poll_tx_count").and_then(Value::as_u64), 1)?;
    assert_eq_u64("1G.ratchet.pred", composed_static.pointer("/ratchet_verdict/predecessor_unverified_rx_bytes").and_then(Value::as_u64), 58007)?;
    assert_eq_u64("1G.ratchet.cand", composed_static.pointer("/ratchet_verdict/candidate_unverified_rx_bytes").and_then(Value::as_u64), 6623)?;
    assert_eq_i64("1G.ratchet.delta", composed_static.pointer("/ratchet_verdict/delta_vs_predecessor").and_then(Value::as_i64), -51384)?;
    assert_eq_bool("1G.ratchet.strict", composed_static.pointer("/ratchet_verdict/strict_reduction_satisfied").and_then(Value::as_bool), true)?;
    let cs_entries = composed_static.get("entries").and_then(Value::as_array).ok_or_else(|| "1G missing entries".to_string())?;
    assert_eq_u64("1G.entries.len", Some(cs_entries.len() as u64), 1)?;
    assert_eq_str("1G.e0.composition_theorem", cs_entries[0].get("composition_theorem").and_then(Value::as_str), COMPOSED_THEOREM)?;
    assert_eq_str("1G.e0.entry_symbol", cs_entries[0].get("entry_symbol").and_then(Value::as_str), COMPOSED_ROOT_SYMBOL)?;
    assert_eq_str("1G.e0.range_blake3", cs_entries[0].get("range_blake3").and_then(Value::as_str), COMPOSED_ROOT_ARTIFACT_BLAKE3)?;
    assert_eq_str("1G.e0.spec_id", cs_entries[0].get("spec_id").and_then(Value::as_str), FROZEN_COMPOSED_PIN.spec_id)?;
    assert_eq_str("1G.e0.contract_id", cs_entries[0].get("contract_id").and_then(Value::as_str), FROZEN_COMPOSED_PIN.contract_id)?;
    assert_eq_str("1G.e0.abi_id", cs_entries[0].get("abi_id").and_then(Value::as_str), FROZEN_COMPOSED_PIN.abi_id)?;

    // 1-bit tamper inside linked composed root
    let composed_tamper_path = tmp_dir.join("pure-noble-os-r5-hw-composed-tampered.elf");
    let mut composed_bytes = fs::read(&composed_elf_path)
        .map_err(|e| format!("failed reading composed ELF: {e}"))?;
    let tamper_off = COMPOSED_ROOT_FILE_OFFSET + 17;
    if tamper_off >= composed_bytes.len() {
        return Err("composed ELF smaller than tamper offset".to_string());
    }
    composed_bytes[tamper_off] ^= 0x01;
    fs::write(&composed_tamper_path, &composed_bytes)
        .map_err(|e| format!("failed writing tampered composed ELF: {e}"))?;
    let composed_tamper_res = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-composed-authorized-nvme".to_string(),
            "--elf".to_string(),
            composed_tamper_path.display().to_string(),
        ],
        true,
        "negative control: 1-bit tampered --r5-hw-composed root ELF",
    )?;
    if !combined_output(&composed_tamper_res).contains("E_LOADER_RANGE_BLAKE3_MISMATCH") {
        return Err("1-bit tampered --r5-hw-composed root MUST fail closed with E_LOADER_RANGE_BLAKE3_MISMATCH".to_string());
    }

    let mut composed_live_summary = Value::Null;
    if ctx.opts.live_replay {
        let mut live_args = vec![
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-composed-authorized-nvme".to_string(),
            "--elf".to_string(),
            composed_elf_str,
            "--require-live-replay".to_string(),
        ];
        live_args.extend(olean_args);
        let composed_live_res = run_cmd(
            root,
            ctx.noble_pcc_legacy_bin,
            &live_args,
            false,
            "live replay positive control: r5-hw-composed-authorized-nvme --require-live-replay",
        )?;
        let composed_live = parse_stdout_json(&composed_live_res, "r5-hw-composed live")?;
        assert_eq_bool("1G.live.passed", composed_live.get("passed").and_then(Value::as_bool), true)?;
        assert_eq_bool("1G.live.admitted", composed_live.get("admitted").and_then(Value::as_bool), true)?;
        assert_eq_bool("1G.live.live_replayed", composed_live.get("live_replayed").and_then(Value::as_bool), true)?;
        assert_eq_str("1G.live.authority_mode", composed_live.get("authority_mode").and_then(Value::as_str), "live-replayed-admitted-os-image")?;
        if !is_hex64(require_str(composed_live.get("admitted_os_image_digest").unwrap_or(&Value::Null), "1G.live.admitted_os_image_digest")?) {
            return Err("1G.live.admitted_os_image_digest not 64-hex".to_string());
        }
        assert_eq_str("1G.live.dossier_blake3", composed_live.get("dossier_blake3").and_then(Value::as_str), FROZEN_COMPOSED_PIN.dossier_blake3)?;
        assert_eq_str("1G.live.dossier_approval_blake3", composed_live.get("dossier_approval_blake3").and_then(Value::as_str), &stage0.composed_approval_blake3)?;
        assert_eq_str("1G.live.e0.composition_theorem", composed_live.pointer("/entries/0/composition_theorem").and_then(Value::as_str), COMPOSED_THEOREM)?;
        let rr = composed_live
            .get("release_receipt")
            .filter(|v| v.is_object())
            .ok_or_else(|| "live composed admission MUST embed v2 release_receipt".to_string())?;
        assert_eq_str("1G.live.rr.schema", rr.get("schema").and_then(Value::as_str), "noble-pcc-release-receipt/v2")?;
        assert_eq_str("1G.live.rr.subject_kind", rr.get("subject_kind").and_then(Value::as_str), "composed_nvme_auth_e2e")?;
        assert_eq_str("1G.live.rr.trust_model", rr.get("trust_model").and_then(Value::as_str), "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid")?;
        let e0_rr_b3 = require_str(composed_live.pointer("/entries/0/release_receipt_blake3").unwrap_or(&Value::Null), "1G.live.e0.release_receipt_blake3")?;
        assert_eq_str("1G.live.rr.receipt_blake3", rr.get("receipt_blake3").and_then(Value::as_str), e0_rr_b3)?;
        assert_eq_u64("1G.live.total_exec_rx_bytes", composed_live.get("total_exec_rx_bytes").and_then(Value::as_u64), 20480)?;
        assert_eq_u64("1G.live.covered_rx_bytes", composed_live.get("covered_rx_bytes").and_then(Value::as_u64), COMPOSED_ROOT_PROVEN_BODY_UNION)?;
        assert_eq_u64("1G.live.unverified_rx_bytes", composed_live.get("unverified_rx_bytes").and_then(Value::as_u64), 6623)?;
        assert_eq_bool("1G.live.graph.admitted", composed_live.pointer("/certified_root_graph/admitted").and_then(Value::as_bool), true)?;
        assert_eq_u64("1G.live.graph.node_count", composed_live.pointer("/certified_root_graph/node_count").and_then(Value::as_u64), 5)?;
        assert_eq_u64("1G.live.graph.edge_count", composed_live.pointer("/certified_root_graph/edge_count").and_then(Value::as_u64), 14)?;
        assert_eq_u64("1G.live.graph.verified_three_way_sites", composed_live.pointer("/certified_root_graph/verified_three_way_sites").and_then(Value::as_u64), 14)?;
        assert_eq_u64("1G.live.graph.required_services_verified", composed_live.pointer("/certified_root_graph/required_services_verified").and_then(Value::as_u64), 4)?;
        assert_eq_u64("1G.live.graph.proven_body_union_bytes", composed_live.pointer("/certified_root_graph/proven_body_union_bytes").and_then(Value::as_u64), COMPOSED_ROOT_PROVEN_BODY_UNION)?;
        assert_eq_u64("1G.live.graph.root_padding_bytes", composed_live.pointer("/certified_root_graph/root_padding_bytes").and_then(Value::as_u64), COMPOSED_ROOT_PADDING_BYTES)?;
        let children = composed_live.get("child_entries").and_then(Value::as_array).ok_or_else(|| "1G.live missing child_entries".to_string())?;
        assert_eq_u64("1G.live.child_entries.len", Some(children.len() as u64), 4)?;
        for (idx, child) in children.iter().enumerate() {
            assert_eq_bool(&format!("1G.live.child[{idx}].live_replayed"), child.get("live_replayed").and_then(Value::as_bool), true)?;
            let cb3 = require_str(child.get("release_receipt_blake3").unwrap_or(&Value::Null), &format!("1G.live.child[{idx}].release_receipt_blake3"))?;
            if !is_hex64(cb3) {
                return Err(format!("1G.live.child[{idx}].release_receipt_blake3 not 64-hex"));
            }
        }
        if let Some(ref out_json) = ctx.opts.out_admitted_composed_json {
            let pretty = serde_json::to_string_pretty(&composed_live)
                .map_err(|e| format!("serializing composed live JSON: {e}"))?;
            fs::write(out_json, format!("{pretty}\n"))
                .map_err(|e| format!("failed writing {}: {e}", out_json.display()))?;
        }
        composed_live_summary = json!({
            "admitted": composed_live["admitted"],
            "admitted_os_image_digest": composed_live["admitted_os_image_digest"],
            "root_release_receipt_blake3": composed_live["entries"][0]["release_receipt_blake3"],
            "certified_root_graph_blake3": composed_live["certified_root_graph"]["graph_blake3"],
            "composed_bridge_receipt_blake3": composed_live["composed_bridge_audit"]["receipt_blake3"],
            "ratchet_verdict_blake3": composed_live["ratchet_verdict"]["verdict_blake3"],
        });
    }

    // -------------------------------------------------------------------------
    // Stage 1H: Step 3 Parametric NVMe Submission (Candidate A + Blind AI Impl B)
    // -------------------------------------------------------------------------
    let step3_cand_a_ssa = root.join("kernels/os/os_nvme_queue_v2.nssa");
    let step3_cand_b_ssa = root.join("kernels/os/os_nvme_queue_v2_ai_b.nssa");
    let step3_img_a = tmp_dir.join("step3-img-a.elf");
    let step3_img_b = tmp_dir.join("step3-img-b.elf");

    run_cmd(
        root,
        ctx.noble_lower_bin,
        &[
            "build-pure-noble-os".to_string(),
            "--r5-hw-composed".to_string(),
            "--nvme-queue-ssa".to_string(),
            step3_cand_a_ssa.display().to_string(),
            "--out".to_string(),
            step3_img_a.display().to_string(),
        ],
        false,
        "Step 3 build-pure-noble-os Candidate A",
    )?;
    run_cmd(
        root,
        ctx.noble_lower_bin,
        &[
            "build-pure-noble-os".to_string(),
            "--r5-hw-composed".to_string(),
            "--nvme-queue-ssa".to_string(),
            step3_cand_b_ssa.display().to_string(),
            "--out".to_string(),
            step3_img_b.display().to_string(),
        ],
        false,
        "Step 3 build-pure-noble-os Blind AI Impl B",
    )?;

    let step3_a_out = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-authorized-nvme-submit".to_string(),
            "--elf".to_string(),
            step3_img_a.display().to_string(),
            "--candidate-nvme-ssa".to_string(),
            step3_cand_a_ssa.display().to_string(),
        ],
        false,
        "Step 3 static verify-release-profile Candidate A",
    )?;
    let step3_static_a = parse_stdout_json(&step3_a_out, "Step 3 Candidate A")?;

    let step3_b_out = run_cmd(
        root,
        ctx.noble_pcc_legacy_bin,
        &[
            "verify-release-profile".to_string(),
            "--profile".to_string(),
            "r5-hw-authorized-nvme-submit".to_string(),
            "--elf".to_string(),
            step3_img_b.display().to_string(),
            "--candidate-nvme-ssa".to_string(),
            step3_cand_b_ssa.display().to_string(),
        ],
        false,
        "Step 3 static verify-release-profile Blind AI Impl B",
    )?;
    let step3_static_b = parse_stdout_json(&step3_b_out, "Step 3 Blind AI Impl B")?;

    for (label, rep, exp_unverified, exp_len) in [
        ("Candidate A", &step3_static_a, 6623u64, 13891u64),
        ("Blind AI Impl B", &step3_static_b, 6202u64, 14312u64),
    ] {
        assert_eq_bool(&format!("1H.{label}.passed"), rep.get("passed").and_then(Value::as_bool), true)?;
        assert_eq_str(&format!("1H.{label}.profile"), rep.get("profile").and_then(Value::as_str), "r5-hw-authorized-nvme-submit")?;
        assert_eq_bool(&format!("1H.{label}.admitted"), rep.get("admitted").and_then(Value::as_bool), false)?;
        assert_eq_bool(&format!("1H.{label}.live_replayed"), rep.get("live_replayed").and_then(Value::as_bool), false)?;
        assert_eq_str(&format!("1H.{label}.authority_mode"), rep.get("authority_mode").and_then(Value::as_str), "static-profile-check-unreplayed")?;
        assert_eq_str(&format!("1H.{label}.dossier_blake3"), rep.get("dossier_blake3").and_then(Value::as_str), FROZEN_COMPOSED_PIN.dossier_blake3)?;
        assert_eq_str(&format!("1H.{label}.dossier_approval_blake3"), rep.get("dossier_approval_blake3").and_then(Value::as_str), &stage0.composed_approval_blake3)?;
        assert_eq_str(&format!("1H.{label}.e0.spec_id"), rep.pointer("/entries/0/spec_id").and_then(Value::as_str), FROZEN_COMPOSED_PIN.spec_id)?;
        assert_eq_str(&format!("1H.{label}.e0.contract_id"), rep.pointer("/entries/0/contract_id").and_then(Value::as_str), FROZEN_COMPOSED_PIN.contract_id)?;
        assert_eq_str(&format!("1H.{label}.e0.abi_id"), rep.pointer("/entries/0/abi_id").and_then(Value::as_str), FROZEN_COMPOSED_PIN.abi_id)?;
        assert_eq_str(&format!("1H.{label}.e0.composition_theorem"), rep.pointer("/entries/0/composition_theorem").and_then(Value::as_str), "consumer_parametric_e2e_certified")?;
        assert_eq_u64(&format!("1H.{label}.unverified_rx_bytes"), rep.get("unverified_rx_bytes").and_then(Value::as_u64), exp_unverified)?;
        assert_eq_u64(&format!("1H.{label}.e0.len"), rep.pointer("/entries/0/len").and_then(Value::as_u64), exp_len)?;
        assert_eq_u64(&format!("1H.{label}.bridge.edges"), rep.pointer("/composed_bridge_audit/bridge_to_nonroot_subsystem_edges").and_then(Value::as_u64), 0)?;
        assert_eq_bool(&format!("1H.{label}.ratchet.strict"), rep.pointer("/ratchet_verdict/strict_reduction_satisfied").and_then(Value::as_bool), true)?;
    }

    if step3_static_a["image_blake3"] == step3_static_b["image_blake3"]
        || step3_static_a["entries"][0]["range_blake3"] == step3_static_b["entries"][0]["range_blake3"]
        || step3_static_a["entries"][0]["canonical_ssa_blake3"]
            == step3_static_b["entries"][0]["canonical_ssa_blake3"]
    {
        return Err("1H: Candidate A and Blind AI Impl B must produce distinct images/ranges/SSA".to_string());
    }

    // -------------------------------------------------------------------------
    // Stage 2: Live Closed ClaimRegistry Gate via Real noble-pcc Binary
    // -------------------------------------------------------------------------
    let p2_nvme = read_json_file(&root.join("verification/gpu-lower/receipts/p2-nvme-e2e-spec-receipt.json"))?;
    let p3_pt = read_json_file(&root.join("verification/gpu-lower/receipts/p3-pt-boot-bridge-receipt.json"))?;
    let p2c_bv = read_json_file(&root.join("verification/gpu-lower/receipts/p2c-bp-bv-validator-receipt.json"))?;
    let p2c_pddb = read_json_file(&root.join("verification/gpu-lower/receipts/p2c-pddb-aead-spec-receipt.json"))?;
    let r5_live = read_json_file(&root.join("verification/gpu-lower/receipts/r5-live-nvme-gpu-hw-receipt.json"))?;

    let zero32 = "0".repeat(64);
    let lean_dual_closure = "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh";
    let nvme_assumptions = vec![
        "single-core-if=0".to_string(),
        "nvme-controller-phase-compliance".to_string(),
        "wx-4kib-pvh-loader".to_string(),
    ];
    let gpu_assumptions = vec![
        "single-core-if=0".to_string(),
        "ring0-authenticated-caller-cap".to_string(),
        "wx-4kib-pvh-loader".to_string(),
    ];

    let pt_boot_model = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ModelTheorem".to_string(),
        proposition: format!(
            "NoblePtBootInitBridge ({} theorems: PVH W^X + guard page + lendMut/invlpg + IRQ preservation)",
            require_u64(p3_pt.pointer("/lean_verification/exported_theorem_count").unwrap_or(&Value::Null), "p3_pt.exported_theorem_count")?
        ),
        artifact_blake3: require_str(p3_pt.pointer("/live_r5_hw_pvh_alignment/elf_blake3").unwrap_or(&Value::Null), "p3_pt.elf_blake3")?.to_string(),
        entry_symbol: "NoblePtBootInitBridge".to_string(),
        spec_id: blake3_domain(
            "noble-spec/v1",
            format!(
                "NoblePtBootInitBridge:{}",
                require_str(p3_pt.pointer("/lean_verification/proof_sha256").unwrap_or(&Value::Null), "p3_pt.proof_sha256")?
            ).as_bytes(),
        ),
        contract_id: blake3_domain("noble-contract/v1", b"NoblePtBootInitBridge:model"),
        abi_id: blake3_domain("noble-abi/v1", b"x86_64-pvh-pt-model"),
        canonical_ssa_blake3: zero32.clone(),
        observation_model: "x86_64-mmu-tlb-model".to_string(),
        composition_theorem: None,
        assumptions: vec![
            "x86_64-mmu-cr0-wp-nxe".to_string(),
            "pvh-identity-pt-load".to_string(),
            "single-core-if=0".to_string(),
        ],
        checker_closure: lean_dual_closure.to_string(),
        dependencies: Vec::new(),
    })?;

    let bp_bv_model = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ModelTheorem".to_string(),
        proposition: format!(
            "NobleBlockParamBvSem ({} theorems: total 64-bit sdiv/srem/shr BV semantics + decoded x86-64 opcode validator)",
            require_u64(p2c_bv.pointer("/stage1_lean_proof/exported_theorem_count").unwrap_or(&Value::Null), "p2c_bv.exported_theorem_count")?
        ),
        artifact_blake3: blake3_domain(
            "noble-artifact/v1",
            format!(
                "bp_o1_dispatch:{}",
                require_str(p2c_bv.pointer("/stage2_rust_emitter_and_tests/emitter_sha256").unwrap_or(&Value::Null), "p2c_bv.emitter_sha256")?
            ).as_bytes(),
        ),
        entry_symbol: "NobleBlockParamBvSem".to_string(),
        spec_id: blake3_domain(
            "noble-spec/v1",
            format!(
                "NobleBlockParamBvSem:{}",
                require_str(p2c_bv.pointer("/stage1_lean_proof/spec_sha256").unwrap_or(&Value::Null), "p2c_bv.spec_sha256")?
            ).as_bytes(),
        ),
        contract_id: blake3_domain("noble-contract/v1", b"NobleBlockParamBvSem:model"),
        abi_id: blake3_domain("noble-abi/v1", b"x86_64-bv64-opcode-model"),
        canonical_ssa_blake3: zero32.clone(),
        observation_model: "x86_64-bv64-decoded-opcodes".to_string(),
        composition_theorem: None,
        assumptions: vec!["x86_64-isa-idiv-shr-semantics".to_string()],
        checker_closure: lean_dual_closure.to_string(),
        dependencies: Vec::new(),
    })?;

    let pddb_thm_count = p2c_pddb
        .pointer("/verification/theorems")
        .and_then(Value::as_array)
        .map(Vec::len)
        .ok_or_else(|| "p2c_pddb missing verification.theorems".to_string())?;
    let pddb_aead_model = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ModelTheorem".to_string(),
        proposition: format!(
            "NoblePddbAeadSpec ({pddb_thm_count} theorems: crash-safe AEAD + durable nonce reservation model; fixture-only SSA)"
        ),
        artifact_blake3: zero32.clone(),
        entry_symbol: "NoblePddbAeadSpec".to_string(),
        spec_id: blake3_domain(
            "noble-spec/v1",
            format!(
                "NoblePddbAeadSpec:{}",
                require_str(p2c_pddb.pointer("/source/sha256").unwrap_or(&Value::Null), "p2c_pddb.source.sha256")?
            ).as_bytes(),
        ),
        contract_id: blake3_domain("noble-contract/v1", b"NoblePddbAeadSpec:model"),
        abi_id: blake3_domain("noble-abi/v1", b"abstract-aead-journal-model"),
        canonical_ssa_blake3: zero32.clone(),
        observation_model: "abstract-crash-recovery-model".to_string(),
        composition_theorem: None,
        assumptions: vec!["durable-nvme-reservation-journal-required-for-prod".to_string()],
        checker_closure: lean_dual_closure.to_string(),
        dependencies: Vec::new(),
    })?;

    let nx_nvme_ssa = require_str(ctx.nx_nvme.get("canonical_ssa_blake3").unwrap_or(&Value::Null), "nx_nvme.canonical_ssa_blake3")?;
    let gpu_ssa = require_str(ctx.p2b_gpu.pointer("/pvh_elf_gpu_compositor_join/ssa_blake3").unwrap_or(&Value::Null), "p2b_gpu.ssa_blake3")?;
    let nvme_range_b3 = require_str(nvme_report.get("range_blake3").unwrap_or(&Value::Null), "nvme_report.range_blake3")?;
    let nvme_image_b3 = require_str(nvme_report.get("image_blake3").unwrap_or(&Value::Null), "nvme_report.image_blake3")?;
    let gpu_range_b3 = require_str(gpu_report.get("range_blake3").unwrap_or(&Value::Null), "gpu_report.range_blake3")?;

    let nvme_source_prop = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "SourceProperty".to_string(),
        proposition: format!(
            "NobleNvmeConnectedE2E ({} theorems: exact evalStoreWorldProg submit-full/accept/error-cqe/stale-cqe + 4 constructive witnesses)",
            require_u64(ctx.nx_nvme.pointer("/stage3_connected_e2e_proof/exported_theorem_count").unwrap_or(&Value::Null), "nx_nvme.exported_theorem_count")?
        ),
        artifact_blake3: zero32.clone(),
        entry_symbol: NVME_SYMBOL.to_string(),
        spec_id: nvme_spec_id.clone(),
        contract_id: nvme_contract_id.clone(),
        abi_id: nvme_abi_id.clone(),
        canonical_ssa_blake3: nx_nvme_ssa.to_string(),
        observation_model: "noble-storeworld-ssa".to_string(),
        composition_theorem: None,
        assumptions: nvme_assumptions.clone(),
        checker_closure: lean_dual_closure.to_string(),
        dependencies: Vec::new(),
    })?;

    let gpu_source_prop = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "SourceProperty".to_string(),
        proposition: "NobleGpuConnectedE2E (6 frozen evalStoreWorldProg cases: create_oob/denied/accept, composite_denied/accept, invalid_op + 6 constructive witnesses)".to_string(),
        artifact_blake3: zero32.clone(),
        entry_symbol: GPU_SYMBOL.to_string(),
        spec_id: gpu_spec_id.clone(),
        contract_id: gpu_contract_id.clone(),
        abi_id: gpu_abi_id.clone(),
        canonical_ssa_blake3: gpu_ssa.to_string(),
        observation_model: "noble-storeworld-ssa".to_string(),
        composition_theorem: None,
        assumptions: gpu_assumptions.clone(),
        checker_closure: lean_dual_closure.to_string(),
        dependencies: Vec::new(),
    })?;

    let nvme_byte_ref = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ByteRefinement".to_string(),
        proposition: format!(
            "x86-64 PVH RX bytes ({NVME_LEN} B @ {NVME_VADDR_STR}, stack<={} B) composed via rfl consumer bridge with os_nvme_queue_exec",
            require_u64(ctx.nx_nvme.get("static_stack_bound_bytes").unwrap_or(&Value::Null), "nx_nvme.static_stack_bound_bytes")?
        ),
        artifact_blake3: nvme_range_b3.to_string(),
        entry_symbol: NVME_SYMBOL.to_string(),
        spec_id: nvme_spec_id.clone(),
        contract_id: nvme_contract_id.clone(),
        abi_id: nvme_abi_id.clone(),
        canonical_ssa_blake3: nx_nvme_ssa.to_string(),
        observation_model: "x86_64-sysv-pvh".to_string(),
        composition_theorem: Some(NVME_COMPOSITION_THEOREM.to_string()),
        assumptions: nvme_assumptions.clone(),
        checker_closure: lean_dual_closure.to_string(),
        dependencies: vec![nvme_source_prop.claim_id.clone()],
    })?;

    let gpu_byte_ref = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ByteRefinement".to_string(),
        proposition: format!(
            "x86-64 PVH RX bytes ({GPU_LEN} B @ {GPU_VADDR_STR}, stack<=872 B) composed via rfl consumer bridge with os_gpu_compositor_exec"
        ),
        artifact_blake3: gpu_range_b3.to_string(),
        entry_symbol: GPU_SYMBOL.to_string(),
        spec_id: gpu_spec_id.clone(),
        contract_id: gpu_contract_id.clone(),
        abi_id: gpu_abi_id.clone(),
        canonical_ssa_blake3: gpu_ssa.to_string(),
        observation_model: "x86_64-sysv-pvh".to_string(),
        composition_theorem: Some(GPU_COMPOSITION_THEOREM.to_string()),
        assumptions: gpu_assumptions.clone(),
        checker_closure: lean_dual_closure.to_string(),
        dependencies: vec![gpu_source_prop.claim_id.clone()],
    })?;

    let pvh_image_comp = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ImageComposition".to_string(),
        proposition: format!(
            "R5-HW Pure-Noble PVH ELF ({} B, 0 C lines, Verus audit_r5_boot_image PASS, uncovered RX {} B <= {} B)",
            require_u64(r5_live.pointer("/build/elf_size_bytes").unwrap_or(&Value::Null), "r5_live.elf_size_bytes")?,
            require_u64(profile_report.get("unverified_rx_bytes").unwrap_or(&Value::Null), "profile.unverified_rx_bytes")?,
            require_u64(profile_report.get("max_unverified_rx_bytes").unwrap_or(&Value::Null), "profile.max_unverified_rx_bytes")?,
        ),
        artifact_blake3: nvme_image_b3.to_string(),
        entry_symbol: "r5_hw_pure_noble_os_pvh_elf".to_string(),
        spec_id: blake3_domain("noble-spec/v1", b"r5_hw_pure_noble_os_pvh_elf:image-composition"),
        contract_id: blake3_domain("noble-contract/v1", b"r5_hw_pure_noble_os_pvh_elf:wx-rx-entries"),
        abi_id: blake3_domain("noble-abi/v1", b"x86_64-pvh-elf64-static"),
        canonical_ssa_blake3: zero32.clone(),
        observation_model: "elf64-loader-view-static-pvh".to_string(),
        composition_theorem: Some("noble_pcc_core::pvh_pt_audit::audit_r5_boot_image".to_string()),
        assumptions: vec![
            "pvh-loader-honors-pt-load".to_string(),
            "wx-4kib-pvh-loader".to_string(),
            "initial-embedded-mappings-only".to_string(),
        ],
        checker_closure: "noble-pcc:verify-release-profile+Verus-audit_r5_boot_image+LoaderImage<StaticPvh>".to_string(),
        dependencies: vec![
            pt_boot_model.claim_id.clone(),
            nvme_byte_ref.claim_id.clone(),
            gpu_byte_ref.claim_id.clone(),
        ],
    })?;

    let nvme_observed = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ObservedRun".to_string(),
        proposition: format!(
            "Live Zen 5 silicon run: full_sq_rc={}, stale_phase_rc={}, error_cqe_rc={} (drained={})",
            p2_nvme.pointer("/stage4_neg_control_and_live_zen5/full_sq_reject_rc").and_then(Value::as_i64).ok_or_else(|| "p2_nvme missing full_sq_reject_rc".to_string())?,
            p2_nvme.pointer("/stage4_neg_control_and_live_zen5/stale_phase_rc").and_then(Value::as_i64).ok_or_else(|| "p2_nvme missing stale_phase_rc".to_string())?,
            p2_nvme.pointer("/stage4_neg_control_and_live_zen5/error_cqe_rc").and_then(Value::as_i64).ok_or_else(|| "p2_nvme missing error_cqe_rc".to_string())?,
            p2_nvme.pointer("/stage4_neg_control_and_live_zen5/error_cqe_drained_count").and_then(Value::as_u64).ok_or_else(|| "p2_nvme missing error_cqe_drained_count".to_string())?,
        ),
        artifact_blake3: nvme_range_b3.to_string(),
        entry_symbol: NVME_SYMBOL.to_string(),
        spec_id: nvme_spec_id.clone(),
        contract_id: nvme_contract_id.clone(),
        abi_id: nvme_abi_id.clone(),
        canonical_ssa_blake3: nx_nvme_ssa.to_string(),
        observation_model: "live-zen5-silicon-observed".to_string(),
        composition_theorem: None,
        assumptions: vec!["empirical-hardware-run-not-a-proof".to_string()],
        checker_closure: "observed-run:p2-nvme-e2e-spec-receipt".to_string(),
        dependencies: Vec::new(),
    })?;

    let r5_live_observed = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ObservedRun".to_string(),
        proposition: format!(
            "Live QEMU/KVM R5-HW run: 2-boot NVMe persistence, SIGKILL torn-write recovery, {}/{} GPU pixels, PIT IRQ0 monotonic",
            require_u64(r5_live.pointer("/test3_live_gpu_framebuffer_screendump/ppm_exact_match_pixels").unwrap_or(&Value::Null), "r5_live.ppm_exact_match_pixels")?,
            require_u64(r5_live.pointer("/test3_live_gpu_framebuffer_screendump/ppm_total_pixels").unwrap_or(&Value::Null), "r5_live.ppm_total_pixels")?,
        ),
        artifact_blake3: require_str(r5_live.pointer("/build/elf_blake3").unwrap_or(&Value::Null), "r5_live.elf_blake3")?.to_string(),
        entry_symbol: "r5_hw_pure_noble_os_pvh_elf".to_string(),
        spec_id: blake3_domain("noble-spec/v1", b"r5_hw_live_kvm_smoke"),
        contract_id: blake3_domain("noble-contract/v1", b"r5_hw_live_kvm_smoke"),
        abi_id: blake3_domain("noble-abi/v1", b"x86_64-pvh-kvm"),
        canonical_ssa_blake3: zero32.clone(),
        observation_model: "live-qemu-kvm-observed".to_string(),
        composition_theorem: None,
        assumptions: vec!["empirical-kvm-run-not-a-proof".to_string()],
        checker_closure: "observed-run:r5-live-nvme-gpu-hw-receipt".to_string(),
        dependencies: Vec::new(),
    })?;

    let all_records = vec![
        pt_boot_model,
        bp_bv_model,
        pddb_aead_model,
        nvme_source_prop.clone(),
        gpu_source_prop.clone(),
        nvme_byte_ref,
        gpu_byte_ref,
        pvh_image_comp,
        nvme_observed.clone(),
        r5_live_observed.clone(),
    ];

    let registry_path = tmp_dir.join("claim-registry.json");
    let out_adoc_path = tmp_dir.join("claim-table.adoc");
    let reg_json = serde_json::to_string_pretty(&json!({ "records": all_records }))
        .map_err(|e| format!("serializing claim registry: {e}"))?;
    fs::write(&registry_path, format!("{reg_json}\n"))
        .map_err(|e| format!("writing claim registry: {e}"))?;

    let nvme_query = format!("{nvme_spec_id}:{nvme_contract_id}:{nx_nvme_ssa}:{nvme_range_b3}");
    let gpu_query = format!("{gpu_spec_id}:{gpu_contract_id}:{gpu_ssa}:{gpu_range_b3}");

    let reg_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "check-claim-registry".to_string(),
            "--registry".to_string(),
            registry_path.display().to_string(),
            "--require-kernel".to_string(),
            nvme_query.clone(),
            "--require-kernel".to_string(),
            gpu_query.clone(),
            "--out-adoc".to_string(),
            out_adoc_path.display().to_string(),
        ],
        false,
        "noble-pcc check-claim-registry (connected NVMe + GPU bundle)",
    )?;
    let bundle_report = parse_stdout_json(&reg_res, "check-claim-registry")?;
    assert_eq_bool("2.passed", bundle_report.get("passed").and_then(Value::as_bool), true)?;
    assert_eq_str("2.provenance", bundle_report.get("provenance").and_then(Value::as_str), "declarative-display-only")?;
    assert_eq_u64("2.total_records", bundle_report.get("total_records").and_then(Value::as_u64), all_records.len() as u64)?;
    assert_eq_u64("2.model_theorem_count", bundle_report.get("model_theorem_count").and_then(Value::as_u64), 3)?;
    assert_eq_u64("2.source_property_count", bundle_report.get("source_property_count").and_then(Value::as_u64), 2)?;
    assert_eq_u64("2.byte_refinement_count", bundle_report.get("byte_refinement_count").and_then(Value::as_u64), 2)?;
    assert_eq_u64("2.image_composition_count", bundle_report.get("image_composition_count").and_then(Value::as_u64), 1)?;
    assert_eq_u64("2.observed_run_count", bundle_report.get("observed_run_count").and_then(Value::as_u64), 2)?;
    let jk = bundle_report.get("joined_kernels").and_then(Value::as_array).ok_or_else(|| "2 missing joined_kernels".to_string())?;
    assert_eq_u64("2.joined_kernels.len", Some(jk.len() as u64), 2)?;
    assert_eq_str("2.jk0.entry_symbol", jk[0].get("entry_symbol").and_then(Value::as_str), NVME_SYMBOL)?;
    assert_eq_str("2.jk0.source_observation_model", jk[0].get("source_observation_model").and_then(Value::as_str), "noble-storeworld-ssa")?;
    assert_eq_str("2.jk0.target_observation_model", jk[0].get("target_observation_model").and_then(Value::as_str), "x86_64-sysv-pvh")?;
    assert_eq_str("2.jk0.composition_theorem", jk[0].get("composition_theorem").and_then(Value::as_str), NVME_COMPOSITION_THEOREM)?;
    assert_eq_str("2.jk0.provenance", jk[0].get("provenance").and_then(Value::as_str), "declarative-display-only")?;
    assert_eq_str("2.jk1.entry_symbol", jk[1].get("entry_symbol").and_then(Value::as_str), GPU_SYMBOL)?;
    assert_eq_str("2.jk1.composition_theorem", jk[1].get("composition_theorem").and_then(Value::as_str), GPU_COMPOSITION_THEOREM)?;

    // Stage 2 Negative Control A: GPU ByteRefinement missing composition_theorem
    let gpu_missing_thm_byte_ref = make_record(ClaimRecord {
        claim_id: zero32.clone(),
        kind: "ByteRefinement".to_string(),
        proposition: format!("Generic StoreWorld byte refinement only for {GPU_SYMBOL} (missing connected composition theorem)"),
        artifact_blake3: gpu_range_b3.to_string(),
        entry_symbol: GPU_SYMBOL.to_string(),
        spec_id: gpu_spec_id.clone(),
        contract_id: gpu_contract_id.clone(),
        abi_id: gpu_abi_id.clone(),
        canonical_ssa_blake3: gpu_ssa.to_string(),
        observation_model: "x86_64-sysv-pvh".to_string(),
        composition_theorem: None,
        assumptions: gpu_assumptions,
        checker_closure: lean_dual_closure.to_string(),
        dependencies: vec![gpu_source_prop.claim_id.clone()],
    })?;
    let gpu_missing_path = tmp_dir.join("gpu-missing-theorem-registry.json");
    fs::write(
        &gpu_missing_path,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({ "records": [gpu_source_prop, gpu_missing_thm_byte_ref] }))
                .map_err(|e| format!("serializing neg control A: {e}"))?
        ),
    )
    .map_err(|e| format!("writing neg control A: {e}"))?;
    let gpu_missing_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "check-claim-registry".to_string(),
            "--registry".to_string(),
            gpu_missing_path.display().to_string(),
            "--require-kernel".to_string(),
            gpu_query,
        ],
        true,
        "negative control: GPU ByteRefinement missing composition_theorem",
    )?;
    if !combined_output(&gpu_missing_res).contains("E_CLAIM_MISSING_COMPOSITION_THEOREM") {
        return Err("GPU ByteRefinement without composition_theorem must fail closed with E_CLAIM_MISSING_COMPOSITION_THEOREM".to_string());
    }

    // Render and check/write ledger AsciiDoc
    let table_adoc = fs::read_to_string(&out_adoc_path)
        .map_err(|e| format!("reading claim-table.adoc: {e}"))?;
    let rendered_ledger = render_ledger_adoc(
        stage0,
        &profile_report,
        &full_profile_report,
        &nvme_report,
        &gpu_report,
        &bundle_report,
        &table_adoc,
    )?;

    for forbidden in [
        format!("{}{}", "/", "home/"),
        format!("{}{}", "/", "Users/"),
        format!("{}{}", "/", "tmp/"),
    ] {
        if rendered_ledger.contains(&forbidden) {
            return Err(format!(
                "Generated ledger must not contain host-local path '{forbidden}'"
            ));
        }
    }

    let ledger_path = root.join(LEDGER_RELPATH);
    if ctx.opts.check_only {
        if !ledger_path.is_file() {
            return Err(format!("Committed ledger missing at {LEDGER_RELPATH}"));
        }
        let existing = fs::read_to_string(&ledger_path)
            .map_err(|e| format!("reading {LEDGER_RELPATH}: {e}"))?;
        if existing != rendered_ledger {
            return Err(format!(
                "Committed {LEDGER_RELPATH} is out of date! Regenerate with: noble-ci-gates verify-release-claims"
            ));
        }
    } else {
        fs::write(&ledger_path, &rendered_ledger)
            .map_err(|e| format!("writing {LEDGER_RELPATH}: {e}"))?;
    }

    // Stage 2 Negative Control B: ObservedRun-only registry
    let obs_only_path = tmp_dir.join("observed-only-registry.json");
    fs::write(
        &obs_only_path,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({ "records": [nvme_observed, r5_live_observed] }))
                .map_err(|e| format!("serializing neg control B: {e}"))?
        ),
    )
    .map_err(|e| format!("writing neg control B: {e}"))?;
    let obs_neg_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "check-claim-registry".to_string(),
            "--registry".to_string(),
            obs_only_path.display().to_string(),
            "--require-kernel".to_string(),
            nvme_query.clone(),
        ],
        true,
        "negative control: ObservedRun-only registry",
    )?;
    if !combined_output(&obs_neg_res).contains("E_CLAIM_MISSING_BYTE_REFINEMENT") {
        return Err("ObservedRun-only registry must fail closed with E_CLAIM_MISSING_BYTE_REFINEMENT".to_string());
    }

    // Stage 2 Negative Control C: generic NVMe ByteRefinement missing composition_theorem
    let nvme_generic_byte_ref = make_record(ClaimRecord {
        claim_id: zero32,
        kind: "ByteRefinement".to_string(),
        proposition: format!("Generic StoreWorld byte refinement only for {NVME_SYMBOL} (missing connected composition theorem)"),
        artifact_blake3: nvme_range_b3.to_string(),
        entry_symbol: NVME_SYMBOL.to_string(),
        spec_id: nvme_spec_id.clone(),
        contract_id: nvme_contract_id.clone(),
        abi_id: nvme_abi_id.clone(),
        canonical_ssa_blake3: nx_nvme_ssa.to_string(),
        observation_model: "x86_64-sysv-pvh".to_string(),
        composition_theorem: None,
        assumptions: nvme_assumptions,
        checker_closure: lean_dual_closure.to_string(),
        dependencies: vec![nvme_source_prop.claim_id.clone()],
    })?;
    let nvme_generic_path = tmp_dir.join("nvme-generic-only-registry.json");
    fs::write(
        &nvme_generic_path,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({ "records": [nvme_source_prop, nvme_generic_byte_ref] }))
                .map_err(|e| format!("serializing neg control C: {e}"))?
        ),
    )
    .map_err(|e| format!("writing neg control C: {e}"))?;
    let nvme_generic_neg_res = run_cmd(
        root,
        ctx.noble_pcc_bin,
        &[
            "check-claim-registry".to_string(),
            "--registry".to_string(),
            nvme_generic_path.display().to_string(),
            "--require-kernel".to_string(),
            nvme_query,
        ],
        true,
        "negative control: generic NVMe ByteRefinement missing composition_theorem on identical 3,433 bytes",
    )?;
    if !combined_output(&nvme_generic_neg_res).contains("E_CLAIM_MISSING_COMPOSITION_THEOREM") {
        return Err("Generic NVMe ByteRefinement without composition_theorem on identical 3,433 bytes MUST fail closed with E_CLAIM_MISSING_COMPOSITION_THEOREM".to_string());
    }

    let boot_entry = require_u64(boot.get("boot_entry_vaddr").unwrap_or(&Value::Null), "boot_entry")?;
    let pml4_vaddr = require_u64(boot.get("pml4_vaddr").unwrap_or(&Value::Null), "pml4")?;
    let guard_vaddr = require_u64(boot.get("guard_vaddr").unwrap_or(&Value::Null), "guard")?;

    let summary = json!({
        "status": "passed",
        "mode": if ctx.opts.check_only { "check-only" } else { "generate" },
        "ledger": LEDGER_RELPATH,
        "pvh_image_blake3": profile_report["image_blake3"],
        "stage0_frozen_behavioral_identity": {
            "dossier_blake3": stage0.nvme.dossier_blake3,
            "spec_id": nvme_spec_id,
            "contract_id": nvme_contract_id,
            "abi_id": nvme_abi_id,
            "dual_spec_cases": stage0.nvme.dual_spec_cases,
            "mutation_kill_rate": stage0.nvme.mutation_kill_rate,
            "invariance_vectors_verified": 3,
        },
        "stage1_release_profile": {
            "positive_profile": profile_report["profile"],
            "positive_status": profile_report["status"],
            "boot_entry_vaddr": format!("0x{boot_entry:x}"),
            "pml4_vaddr": format!("0x{pml4_vaddr:x}"),
            "guard_vaddr": format!("0x{guard_vaddr:x}"),
            "unverified_rx_bytes": profile_report["unverified_rx_bytes"],
            "max_unverified_rx_bytes": profile_report["max_unverified_rx_bytes"],
            "r5_hw_full_positive_status": full_profile_report["status"],
            "r5_hw_full_unverified_rx_bytes": full_profile_report["unverified_rx_bytes"],
            "r5_hw_full_entries": f_entries.len(),
            "r5_hw_full_gpu_tamper_neg_control": "E_LOADER_RANGE_BLAKE3_MISMATCH",
            "tamper_neg_control": "E_LOADER_RANGE_BLAKE3_MISMATCH",
            "generic_identical_bytes_neg_control": "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE",
            "live_replay": live_replay_summary,
        },
        "stage1_pvh_entries_verified": 2,
        "stage1_composed_authorized_nvme": {
            "dossier_blake3": stage0.composed.dossier_blake3,
            "dossier_approval_blake3": stage0.composed_approval_blake3,
            "composition_theorem": COMPOSED_THEOREM,
            "spec_id": FROZEN_COMPOSED_PIN.spec_id,
            "contract_id": FROZEN_COMPOSED_PIN.contract_id,
            "abi_id": FROZEN_COMPOSED_PIN.abi_id,
            "dual_spec_cases": stage0.composed.dual_spec_cases,
            "mutation_kill_rate": stage0.composed.mutation_kill_rate,
            "image_blake3": composed_static["image_blake3"],
            "total_exec_rx_bytes": composed_static["total_exec_rx_bytes"],
            "covered_rx_bytes": composed_static["covered_rx_bytes"],
            "unverified_rx_bytes": composed_static["unverified_rx_bytes"],
            "max_unverified_rx_bytes": composed_static["max_unverified_rx_bytes"],
            "predecessor_unverified_rx_bytes": composed_static["ratchet_verdict"]["predecessor_unverified_rx_bytes"],
            "delta_vs_predecessor": composed_static["ratchet_verdict"]["delta_vs_predecessor"],
            "tamper_neg_control": "E_LOADER_RANGE_BLAKE3_MISMATCH",
            "live_replay": composed_live_summary,
        },
        "stage1_step3_parametric_nvme_submit_static": {
            "profile": "r5-hw-authorized-nvme-submit",
            "shared_spec_id": step3_static_a["entries"][0]["spec_id"],
            "shared_contract_id": step3_static_a["entries"][0]["contract_id"],
            "shared_abi_id": step3_static_a["entries"][0]["abi_id"],
            "candidate_a": {
                "image_blake3": step3_static_a["image_blake3"],
                "root_len": step3_static_a["entries"][0]["len"],
                "unverified_rx_bytes": step3_static_a["unverified_rx_bytes"],
            },
            "candidate_b_blind_ai": {
                "image_blake3": step3_static_b["image_blake3"],
                "root_len": step3_static_b["entries"][0]["len"],
                "unverified_rx_bytes": step3_static_b["unverified_rx_bytes"],
            },
        },
        "stage2_claim_counts": {
            "provenance": bundle_report["provenance"],
            "total": bundle_report["total_records"],
            "ModelTheorem": bundle_report["model_theorem_count"],
            "SourceProperty": bundle_report["source_property_count"],
            "ByteRefinement": bundle_report["byte_refinement_count"],
            "ImageComposition": bundle_report["image_composition_count"],
            "ObservedRun": bundle_report["observed_run_count"],
            "joined_kernels": jk.len(),
        },
        "stage2_gpu_missing_theorem_neg_control": "E_CLAIM_MISSING_COMPOSITION_THEOREM",
        "stage2_nvme_generic_identical_bytes_neg_control": "E_CLAIM_MISSING_COMPOSITION_THEOREM",
        "stage2_observed_only_neg_control": "E_CLAIM_MISSING_BYTE_REFINEMENT",
    });

    let pretty = serde_json::to_string_pretty(&summary)
        .map_err(|e| format!("serializing release claims summary: {e}"))?;
    println!("{pretty}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn claim_id_rejects_bad_hex_and_is_deterministic() {
        let zero = "0".repeat(64);
        let rec = ClaimRecord {
            claim_id: zero.clone(),
            kind: "ModelTheorem".to_string(),
            proposition: "prop".to_string(),
            artifact_blake3: zero.clone(),
            entry_symbol: "sym".to_string(),
            spec_id: zero.clone(),
            contract_id: zero.clone(),
            abi_id: zero.clone(),
            canonical_ssa_blake3: zero.clone(),
            observation_model: "model".to_string(),
            composition_theorem: Some("thm".to_string()),
            assumptions: vec!["a".to_string()],
            checker_closure: "closure".to_string(),
            dependencies: vec![zero],
        };
        let id1 = compute_claim_id(&rec).expect("valid claim_id");
        let id2 = compute_claim_id(&rec).expect("deterministic claim_id");
        assert_eq!(id1, id2);
        assert!(is_hex64(&id1));

        let mut bad = rec;
        bad.spec_id = "not-hex".to_string();
        assert!(compute_claim_id(&bad).is_err());
    }
}
