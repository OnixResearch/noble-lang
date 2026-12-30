//! Honest Transport of Externally Produced Proof Evidence (`evidence_transport`).
//!
//! Direct Rust port of `tools/noble-crypto-so/evidence-transport.mjs`.
//! Authenticates bytes, signs v2 boundary envelopes with explicit `null` for absent optional
//! evidence (NEVER fabricating receipts, theorem statements, or `verified` flags), validates
//! externally supplied symbol-receipt bundles + Option B exports, rederives every receipt
//! through the trusted `noble-witness-check` CLI, and enforces honest verdict tier assertions.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde_json::{json, Map, Value};

use crate::lms_signer::{decode_hex, TestLmsSigner};

pub const BOUNDARY_ENVELOPE_SCHEMA_V2: &str = "noble-lms-boundary-package-envelope/v2";
pub const BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2: &str = "noble-lms-boundary-package/v2";
pub const NPKG_PINNED_SPEC_MANIFEST_SCHEMA: &str = "noble-pinned-spec-manifest/v2";

pub const AUTHENTICATED_UNREPLAYED_STATUS: &str = "authenticated_unreplayed";
pub const STATEMENT_CHECKED_UNADMITTED_STATUS: &str = "statement_checked_unadmitted";
pub const STATEMENT_REPLAYED_STATUS: &str = "statement_replayed";
pub const STATEMENT_CHECKED_DEPTH: &str = "statement_checked";

pub const AUTHENTICATED_BYTES_TIER: &str = "AUTHENTICATED_BYTES";
pub const UNVERIFIED_NATIVE_BYTES_TIER: &str = "UNVERIFIED_NATIVE_BYTES";
pub const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";

#[derive(Clone, Debug, Default)]
pub struct OptionalBoundaryEvidence {
    pub dossier_blake3: Option<String>,
    pub impl_cert_blake3: Option<String>,
    pub merkle_v2_blake3: Option<String>,
    pub receipt_blake3: Option<String>,
    pub claim_id: Option<String>,
}

pub fn assert_hex32<'a>(value: &'a str, label: &str) -> Result<&'a str, String> {
    let is_lower_hex = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
    if value.len() != 64 || !value.bytes().all(is_lower_hex) {
        return Err(format!(
            "{label} must be 64 lowercase hex characters, got \"{value}\""
        ));
    }
    Ok(value)
}

fn assert_optional_hex32(value: Option<&str>, label: &str) -> Result<Option<String>, String> {
    match value {
        None => Ok(None),
        Some(v) => Ok(Some(assert_hex32(v, label)?.to_string())),
    }
}

pub(crate) fn deterministic_lms_nonce(leaf_q: u32) -> [u8; 32] {
    std::array::from_fn(|i| ((0x42u32 + leaf_q + (i as u32)) & 0xff) as u8)
}

pub(crate) fn checked_command_stdout(
    out: std::process::Output,
    on_err: impl FnOnce(Option<i32>, &str, &str) -> String,
) -> Result<Vec<u8>, String> {
    if out.status.success() {
        return Ok(out.stdout);
    }
    Err(on_err(
        out.status.code(),
        &String::from_utf8_lossy(&out.stdout),
        &String::from_utf8_lossy(&out.stderr),
    ))
}

fn encode_tagged_digest(out: &mut Vec<u8>, hex: Option<&str>) -> Result<(), String> {
    match hex {
        None => out.push(0u8),
        Some(h) => {
            let bytes = decode_hex(h)?;
            let digest: [u8; 32] = bytes
                .as_slice()
                .try_into()
                .map_err(|_| format!("expected 32-byte hex digest, got {} bytes", bytes.len()))?;
            out.push(1u8);
            out.extend_from_slice(&digest);
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub struct BoundaryEnvelopeV2Inputs {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: Option<String>,
    pub so_blake3: String,
    pub impl_cert_blake3: Option<String>,
    pub merkle_v2_blake3: Option<String>,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: Option<String>,
    pub symbol_text_blake3: String,
    pub claim_id: Option<String>,
}

pub fn canonical_boundary_envelope_v2_signing_message(
    inputs: &BoundaryEnvelopeV2Inputs,
) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    out.extend_from_slice(BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2.as_bytes());
    encode_tagged_digest(&mut out, Some(inputs.spec_id.as_str()))?;
    encode_tagged_digest(&mut out, Some(inputs.contract_id.as_str()))?;
    encode_tagged_digest(&mut out, Some(inputs.abi_id.as_str()))?;
    encode_tagged_digest(&mut out, inputs.dossier_blake3.as_deref())?;
    encode_tagged_digest(&mut out, Some(inputs.so_blake3.as_str()))?;
    encode_tagged_digest(&mut out, inputs.impl_cert_blake3.as_deref())?;
    encode_tagged_digest(&mut out, inputs.merkle_v2_blake3.as_deref())?;
    out.push(0u8);
    out.extend_from_slice(&inputs.static_stack_bound_bytes.to_le_bytes());
    encode_tagged_digest(&mut out, inputs.receipt_blake3.as_deref())?;
    encode_tagged_digest(&mut out, Some(inputs.symbol_text_blake3.as_str()))?;
    encode_tagged_digest(&mut out, inputs.claim_id.as_deref())?;
    Ok(out)
}

pub fn build_boundary_package_envelope_v2(
    signer: &TestLmsSigner,
    leaf_q: u32,
    manifest: &Value,
    optional: &OptionalBoundaryEvidence,
) -> Result<Value, String> {
    let spec_id = manifest["spec_id"]
        .as_str()
        .ok_or("manifest.spec_id missing")?;
    let contract_id = manifest["contract_id"]
        .as_str()
        .ok_or("manifest.contract_id missing")?;
    let abi_id = manifest["abi_id"]
        .as_str()
        .ok_or("manifest.abi_id missing")?;
    let so_blake3 = manifest["so_blake3"]
        .as_str()
        .ok_or("manifest.so_blake3 missing")?;
    let symbol_text_blake3 = manifest["text_blake3"]
        .as_str()
        .ok_or("manifest.text_blake3 missing")?;
    let static_stack_bound_bytes = manifest["max_stack_bound_bytes"]
        .as_u64()
        .ok_or("manifest.max_stack_bound_bytes missing")?;

    let inputs = BoundaryEnvelopeV2Inputs {
        spec_id: assert_hex32(spec_id, "manifest.spec_id")?.to_string(),
        contract_id: assert_hex32(contract_id, "manifest.contract_id")?.to_string(),
        abi_id: assert_hex32(abi_id, "manifest.abi_id")?.to_string(),
        dossier_blake3: assert_optional_hex32(
            optional.dossier_blake3.as_deref(),
            "boundary envelope dossier_blake3",
        )?,
        so_blake3: assert_hex32(so_blake3, "manifest.so_blake3")?.to_string(),
        impl_cert_blake3: assert_optional_hex32(
            optional.impl_cert_blake3.as_deref(),
            "boundary envelope impl_cert_blake3",
        )?,
        merkle_v2_blake3: assert_optional_hex32(
            optional.merkle_v2_blake3.as_deref(),
            "boundary envelope merkle_v2_blake3",
        )?,
        static_stack_bound_bytes,
        receipt_blake3: assert_optional_hex32(
            optional.receipt_blake3.as_deref(),
            "boundary envelope receipt_blake3",
        )?,
        symbol_text_blake3: assert_hex32(symbol_text_blake3, "manifest.text_blake3")?.to_string(),
        claim_id: assert_optional_hex32(
            optional.claim_id.as_deref(),
            "boundary envelope claim_id",
        )?,
    };

    let msg = canonical_boundary_envelope_v2_signing_message(&inputs)?;
    let nonce = deterministic_lms_nonce(leaf_q);

    Ok(json!({
        "schema": BOUNDARY_ENVELOPE_SCHEMA_V2,
        "signature_kind": "lms_shake_m32_h5_cnsa2",
        "spec_id": inputs.spec_id,
        "contract_id": inputs.contract_id,
        "abi_id": inputs.abi_id,
        "so_blake3": inputs.so_blake3,
        "symbol_text_blake3": inputs.symbol_text_blake3,
        "static_stack_bound_bytes": inputs.static_stack_bound_bytes,
        "dossier_blake3": inputs.dossier_blake3,
        "impl_cert_blake3": inputs.impl_cert_blake3,
        "merkle_v2_blake3": inputs.merkle_v2_blake3,
        "receipt_blake3": inputs.receipt_blake3,
        "claim_id": inputs.claim_id,
        "lms_signature_hex": signer.sign_hex(leaf_q, &nonce, &msg),
    }))
}

fn hash_len_str(hasher: &mut blake3::Hasher, s: &str) {
    let len_le = (s.len() as u64).to_le_bytes();
    for piece in [len_le.as_slice(), s.as_bytes(), &[0u8]] {
        hasher.update(piece);
    }
}

fn hash_json_fields(hasher: &mut blake3::Hasher, obj: &Value, keys: &[&str]) {
    for &key in keys {
        hash_len_str(hasher, &value_as_string_repr(&obj[key]));
    }
}

fn value_as_string_repr(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        Value::Null => "null".to_string(),
        other => other.to_string(),
    }
}

/// Canonical `"noble-pcc-release-receipt-digest/v2"` digest matching `noble-pcc`.
pub fn compute_v2_receipt_digest(rcpt: &Value) -> Result<String, String> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-pcc-release-receipt-digest/v2\0");
    hash_json_fields(
        &mut hasher,
        rcpt,
        &[
            "schema",
            "subject_kind",
            "trust_model",
            "artifact_blake3",
            "claim_id",
            "source_closure_blake3",
            "base_closure_blake3",
            "export_blake3",
            "lean_binary_sha256",
            "libleanshared_sha256",
            "leanexport_sha256",
            "nanoda_sha256",
            "con_ron_sha256",
            "leanchecker_paranoid_sha256",
        ],
    );
    let stack = rcpt["nanoda_stack_size_bytes"]
        .as_u64()
        .ok_or("receipt missing nanoda_stack_size_bytes")?;
    let decls = rcpt["con_ron_declarations_checked"]
        .as_u64()
        .ok_or("receipt missing con_ron_declarations_checked")?;
    let axioms = rcpt["axioms"]
        .as_array()
        .ok_or("receipt missing axioms array")?;
    hasher.update(&stack.to_le_bytes());
    hasher.update(&decls.to_le_bytes());
    hasher.update(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        hash_len_str(&mut hasher, &value_as_string_repr(ax));
    }
    for field in ["verification_depth", "statement_authority"] {
        if let Some(val) = rcpt.get(field).filter(|v| !v.is_null()) {
            hasher.update(field.as_bytes());
            hasher.update(&[0u8]);
            hash_len_str(&mut hasher, &value_as_string_repr(val));
        }
    }
    Ok(hasher.finalize().to_hex().to_string())
}

pub fn compute_symbol_receipt_bundle_digest(bundle: &Value) -> Result<String, String> {
    let symbols = bundle["symbols"]
        .as_array()
        .ok_or("bundle missing symbols array")?;
    let mut sorted: Vec<&Value> = symbols.iter().collect();
    sorted.sort_by_key(|v| v["symbol_name"].as_str().unwrap_or(""));

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-symbol-receipt-bundle-digest/v1\0");
    hash_json_fields(
        &mut hasher,
        bundle,
        &["schema", "spec_id", "contract_id", "abi_id", "so_blake3"],
    );
    hasher.update(&(sorted.len() as u64).to_le_bytes());
    for s in sorted {
        hash_json_fields(
            &mut hasher,
            s,
            &[
                "symbol_name",
                "spec_id",
                "abi_id",
                "artifact_blake3",
                "stmt_blake3",
                "claim_id",
                "release_receipt_blake3",
            ],
        );
        let lms_sig = s
            .get("lms_receipt_signature_hex")
            .and_then(Value::as_str)
            .unwrap_or("");
        hash_len_str(&mut hasher, lms_sig);
        let ikv = s["independent_kernel_verified"].as_bool().unwrap_or(false);
        hasher.update(&[u8::from(ikv)]);
    }
    Ok(hasher.finalize().to_hex().to_string())
}

fn read_json_file(path: &Path, label: &str) -> Result<Value, String> {
    let raw = fs::read_to_string(path).map_err(|e| {
        format!(
            "{label} is missing or unreadable at {}: {e}",
            path.display()
        )
    })?;
    serde_json::from_str(&raw)
        .map_err(|e| format!("{label} at {} is not valid JSON: {e}", path.display()))
}

fn assert_relative_export_path<'a>(rel: &'a str, symbol_name: &str) -> Result<&'a str, String> {
    if rel.is_empty() {
        return Err(format!(
            "symbol {symbol_name}: option_b_export.ndjson_path must be a non-empty string"
        ));
    }
    let p = Path::new(rel);
    if p.is_absolute()
        || rel.contains('\0')
        || p.components().any(|c| matches!(c, Component::ParentDir))
    {
        return Err(format!(
            "symbol {symbol_name}: option_b_export.ndjson_path escapes the exports directory: {rel}"
        ));
    }
    Ok(rel)
}

fn evidence_path(root: &Path, rel: &str, symbol_name: &str) -> Result<PathBuf, String> {
    let clean_rel = assert_relative_export_path(rel, symbol_name)?;
    let candidate = root.join(clean_rel);
    if !candidate.exists() {
        return Err(format!(
            "symbol {symbol_name}: matched export is missing or evidence file absent: {rel}"
        ));
    }
    let root_real = fs::canonicalize(root)
        .map_err(|e| format!("failed canonicalizing {}: {e}", root.display()))?;
    let real = fs::canonicalize(&candidate)
        .map_err(|e| format!("failed canonicalizing {}: {e}", candidate.display()))?;
    if !real.starts_with(&root_real) || !real.is_file() {
        return Err(format!(
            "symbol {symbol_name}: evidence path escapes its directory or is not a regular file: {rel}"
        ));
    }
    Ok(real)
}

#[derive(Clone, Debug)]
pub struct ValidatedSymbolReceipt {
    pub symbol_name: String,
    pub entry: Value,
    pub symbol: Value,
    pub export_blake3: String,
    pub ndjson_path: PathBuf,
}

#[derive(Clone, Debug)]
pub struct ValidatedReceiptBundle {
    pub bundle_blake3: String,
    pub symbols: Vec<ValidatedSymbolReceipt>,
}

fn require_typed_fields<T: PartialEq + Copy>(
    obj: &Value,
    checks: &[(&str, T, &str)],
    extract: impl Fn(&Value) -> Option<T>,
) -> Result<(), String> {
    for &(key, want, msg) in checks {
        if extract(&obj[key]) != Some(want) {
            return Err(msg.to_string());
        }
    }
    Ok(())
}

fn require_nonempty_str_fields(
    obj: &Value,
    fields: &[&str],
    make_err: impl Fn(&str) -> String,
) -> Result<(), String> {
    for &field in fields {
        if obj[field].as_str().is_none_or(str::is_empty) {
            return Err(make_err(field));
        }
    }
    Ok(())
}

fn load_required_evidence_json(
    evidence_dir: &Path,
    rel: &str,
    symbol_name: &str,
    missing_msg: &str,
    label: &str,
) -> Result<(PathBuf, Value), String> {
    require_path(evidence_dir.join(rel).exists(), || missing_msg.to_string())?;
    let path = evidence_path(evidence_dir, rel, symbol_name)?;
    let val = read_json_file(&path, label)?;
    Ok((path, val))
}

fn require_str_field(
    obj: &Value,
    key: &str,
    expected: &str,
    msg: impl FnOnce() -> String,
) -> Result<(), String> {
    (obj[key].as_str() == Some(expected))
        .then_some(())
        .ok_or_else(msg)
}

fn require_path(ok: bool, msg: impl FnOnce() -> String) -> Result<(), String> {
    ok.then_some(()).ok_or_else(msg)
}

pub fn validate_symbol_receipt_evidence(
    bundle: &Value,
    manifest: &Value,
    exports_dir: &Path,
) -> Result<ValidatedReceiptBundle, String> {
    if !bundle.is_object() {
        return Err("symbol receipt bundle must be an object".to_string());
    }
    require_str_field(bundle, "schema", "noble-symbol-receipt-bundle/v1", || {
        "receipt bundle schema must be noble-symbol-receipt-bundle/v1".to_string()
    })?;
    require_str_field(bundle, "signature_kind", "lms_shake_m32_h5_cnsa2", || {
        "receipt bundle signature_kind must be lms_shake_m32_h5_cnsa2".to_string()
    })?;
    let b_spec = assert_hex32(
        bundle["spec_id"].as_str().unwrap_or(""),
        "receipt bundle spec_id",
    )?;
    let b_contract = assert_hex32(
        bundle["contract_id"].as_str().unwrap_or(""),
        "receipt bundle contract_id",
    )?;
    let b_abi = assert_hex32(
        bundle["abi_id"].as_str().unwrap_or(""),
        "receipt bundle abi_id",
    )?;
    let b_so = assert_hex32(
        bundle["so_blake3"].as_str().unwrap_or(""),
        "receipt bundle so_blake3",
    )?;
    let b_hash = assert_hex32(
        bundle["bundle_blake3"].as_str().unwrap_or(""),
        "receipt bundle bundle_blake3",
    )?;
    if bundle["lms_signature_hex"]
        .as_str()
        .is_none_or(str::is_empty)
    {
        return Err("receipt bundle is missing its LMS signature; only an independently signed bundle may be transported".to_string());
    }
    require_str_field(manifest, "spec_id", b_spec, || {
        "receipt bundle spec_id mismatch".to_string()
    })?;
    require_str_field(manifest, "contract_id", b_contract, || {
        "receipt bundle contract_id mismatch".to_string()
    })?;
    let manifest_syms = manifest["symbols"]
        .as_array()
        .ok_or("manifest missing symbols array")?;
    if manifest_syms.is_empty() {
        return Err("empty symbol roster".to_string());
    }
    require_str_field(manifest, "abi_id", b_abi, || {
        format!(
            "receipt bundle abi_id {b_abi} != manifest abi_id {:?}",
            manifest["abi_id"]
        )
    })?;
    require_str_field(manifest, "so_blake3", b_so, || {
        format!(
            "receipt bundle so_blake3 {b_so} != manifest so_blake3 {:?}",
            manifest["so_blake3"]
        )
    })?;

    let recomputed_bundle = compute_symbol_receipt_bundle_digest(bundle)?;
    if recomputed_bundle != b_hash {
        return Err(format!(
            "receipt bundle digest mismatch: declared {b_hash}, recomputed {recomputed_bundle}"
        ));
    }

    let mut layout: BTreeMap<&str, &Value> = BTreeMap::new();
    for s in manifest_syms {
        if let Some(n) = s["name"].as_str() {
            layout.insert(n, s);
        }
    }
    let entries = bundle["symbols"]
        .as_array()
        .ok_or("receipt bundle missing symbols array")?;
    require_path(entries.len() == manifest_syms.len(), || {
        format!(
            "receipt bundle has {} symbols but the package exports {}",
            entries.len(),
            manifest_syms.len()
        )
    })?;

    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut normalized = Vec::with_capacity(entries.len());

    for entry in entries {
        let name = entry["symbol_name"]
            .as_str()
            .ok_or("receipt entry missing symbol_name")?;
        let Some(&sym) = layout.get(name) else {
            return Err(format!("receipt bundle contains unknown symbol {name}"));
        };
        if !seen.insert(name.to_string()) {
            return Err(format!("receipt bundle contains duplicate symbol {name}"));
        }
        require_str_field(entry, "abi_id", b_abi, || {
            format!("symbol {name}: abi_id mismatch")
        })?;
        assert_hex32(
            entry["spec_id"].as_str().unwrap_or(""),
            &format!("symbol {name} spec_id"),
        )?;
        assert_hex32(
            entry["stmt_blake3"].as_str().unwrap_or(""),
            &format!("symbol {name} stmt_blake3"),
        )?;
        let entry_claim_id = assert_hex32(
            entry["claim_id"].as_str().unwrap_or(""),
            &format!("symbol {name} claim_id"),
        )?;
        let entry_art = assert_hex32(
            entry["artifact_blake3"].as_str().unwrap_or(""),
            &format!("symbol {name} artifact_blake3"),
        )?;
        require_str_field(sym, "artifact_blake3", entry_art, || {
            format!("symbol {name}: receipt artifact_blake3 != manifest PF_X slice digest")
        })?;
        require_typed_fields(
            entry,
            &[(
                "independent_kernel_verified",
                true,
                &format!("symbol {name}: receipt does not declare independent kernel verification"),
            )],
            Value::as_bool,
        )?;
        let rcpt = &entry["release_receipt"];
        if !rcpt.is_object() {
            return Err(format!("symbol {name}: missing release_receipt"));
        }
        require_path(
            entry["release_receipt_blake3"].as_str() == rcpt["receipt_blake3"].as_str(),
            || {
                format!(
                    "symbol {name}: entry release_receipt_blake3 does not match receipt.receipt_blake3"
                )
            },
        )?;
        let recomputed_rcpt = compute_v2_receipt_digest(rcpt)?;
        require_str_field(rcpt, "receipt_blake3", &recomputed_rcpt, || {
            format!(
                "symbol {name}: receipt self-digest mismatch (declared {:?}, recomputed {recomputed_rcpt})",
                rcpt["receipt_blake3"]
            )
        })?;
        require_path(
            rcpt["artifact_blake3"].as_str() == sym["artifact_blake3"].as_str(),
            || format!("symbol {name}: receipt artifact_blake3 != manifest PF_X slice digest"),
        )?;
        require_str_field(rcpt, "claim_id", entry_claim_id, || {
            format!("symbol {name}: receipt claim_id does not match the bundle entry")
        })?;
        let depth = rcpt["verification_depth"].as_str().unwrap_or("");
        if depth == STATEMENT_CHECKED_DEPTH {
            return Err(format!(
                "symbol {name}: receipt depth is {STATEMENT_CHECKED_DEPTH} (diagnostics only); it cannot back a package receipt"
            ));
        }
        let auth = rcpt["statement_authority"].as_str().unwrap_or("");
        if auth != "consumer_generated"
            || (depth != "compilation_verified" && depth != "spec_verified")
        {
            return Err(format!(
                "symbol {name}: receipt requires consumer_generated authority and a certified depth"
            ));
        }
        let exp = &entry["option_b_export"];
        if !exp.is_object() {
            return Err(format!(
                "symbol {name}: missing option_b_export metadata; a receipt without its matched export is partial evidence"
            ));
        }
        require_nonempty_str_fields(exp, &["target_theorem", "artifact_def"], |field| {
            format!("symbol {name}: option_b_export.{field} is empty")
        })?;
        assert_hex32(
            exp["candidate_ssa_blake3"].as_str().unwrap_or(""),
            &format!("symbol {name} normalized SSA digest"),
        )?;
        let rel_ndjson = exp["ndjson_path"].as_str().unwrap_or("");
        let ndjson_path = evidence_path(exports_dir, rel_ndjson, name)?;
        let ndjson_bytes = fs::read(&ndjson_path)
            .map_err(|e| format!("symbol {name}: failed reading export: {e}"))?;
        let export_blake3 = blake3::hash(&ndjson_bytes).to_hex().to_string();
        require_str_field(rcpt, "export_blake3", &export_blake3, || {
            format!(
                "symbol {name}: export BLAKE3 {export_blake3} != receipt export_blake3 {:?}",
                rcpt["export_blake3"]
            )
        })?;
        normalized.push(ValidatedSymbolReceipt {
            symbol_name: name.to_string(),
            entry: entry.clone(),
            symbol: sym.clone(),
            export_blake3,
            ndjson_path,
        });
    }

    for sym in manifest_syms {
        if let Some(n) = sym["name"].as_str() {
            if !seen.contains(n) {
                return Err(format!(
                    "receipt bundle is partial: exported symbol {n} has no receipt"
                ));
            }
        }
    }

    normalized.sort_by(|a, b| a.symbol_name.cmp(&b.symbol_name));
    Ok(ValidatedReceiptBundle {
        bundle_blake3: b_hash.to_string(),
        symbols: normalized,
    })
}

fn write_delimited<T>(
    open: char,
    close: char,
    items: impl IntoIterator<Item = T>,
    out: &mut String,
    mut write_item: impl FnMut(T, &mut String),
) {
    out.push(open);
    let mut first = true;
    for item in items {
        if !first {
            out.push(',');
        }
        first = false;
        write_item(item, out);
    }
    out.push(close);
}

fn write_stable_json(val: &Value, out: &mut String) {
    match val {
        Value::Array(arr) => write_delimited('[', ']', arr.iter(), out, write_stable_json),
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            write_delimited('{', '}', keys, out, |k, buf| {
                buf.push_str(&serde_json::to_string(k).unwrap_or_default());
                buf.push(':');
                write_stable_json(&map[k], buf);
            });
        }
        other => out.push_str(&serde_json::to_string(other).unwrap_or_default()),
    }
}

fn stable_stringify(val: &Value) -> String {
    let mut out = String::new();
    write_stable_json(val, &mut out);
    out
}

fn read_json_outside_evidence(
    evidence_dir: &Path,
    file_path: &Path,
    label: &str,
) -> Result<Value, String> {
    let evidence_real = fs::canonicalize(evidence_dir)
        .map_err(|e| format!("failed canonicalizing {}: {e}", evidence_dir.display()))?;
    require_path(file_path.exists(), || {
        format!("{label} key pin is missing at {}", file_path.display())
    })?;
    let real = fs::canonicalize(file_path)
        .map_err(|e| format!("failed canonicalizing {}: {e}", file_path.display()))?;
    if real == evidence_real || real.starts_with(&evidence_real) {
        return Err(format!(
            "{label} key pin must be supplied independently, outside the evidence directory (got {})",
            file_path.display()
        ));
    }
    read_json_file(file_path, label)
}

fn lms_pubkey_hex(pubkey_json: &Value) -> Result<String, String> {
    let hex = pubkey_json["lms_pubkey_hex"]
        .as_str()
        .or_else(|| pubkey_json["pubkey_hex"].as_str())
        .ok_or("independent LMS pubkey JSON has no lms_pubkey_hex/pubkey_hex field")?;
    if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("independent LMS pubkey JSON has invalid hex".to_string());
    }
    Ok(hex.to_ascii_lowercase())
}

#[derive(Clone, Debug)]
pub struct RederivedReceipt {
    pub symbol_name: String,
    pub receipt: Value,
    pub receipt_blake3: String,
}

#[derive(Clone, Debug)]
pub struct LoadedTransportEvidence {
    pub pubkey_hex: String,
    pub approval: Value,
    pub bundle: Value,
    pub exports_dir: PathBuf,
    pub profiles_dir: PathBuf,
    pub rederived: Vec<RederivedReceipt>,
}

pub fn load_transport_evidence(
    evidence_dir: &Path,
    manifest: &Value,
    witness_bin: &Path,
    independent_pubkey_path: &Path,
) -> Result<LoadedTransportEvidence, String> {
    require_path(evidence_dir.is_dir(), || {
        format!(
            "transport evidence directory does not exist: {}",
            evidence_dir.display()
        )
    })?;
    require_path(witness_bin.is_file(), || {
        format!(
            "trusted witness CLI is required to rederive receipts: {}",
            witness_bin.display()
        )
    })?;
    let pubkey_json =
        read_json_outside_evidence(evidence_dir, independent_pubkey_path, "LMS pubkey")?;
    let pubkey_hex = lms_pubkey_hex(&pubkey_json)?;

    let approval_path = evidence_dir.join("approval.json");
    let receipts_path = evidence_dir.join("symbol-receipts.json");
    let profiles_dir = evidence_dir.join("profiles");
    let exports_dir = evidence_dir.join("exports");
    let store_world_dir = evidence_dir.join("storeworld");

    for (label, p, want_dir) in [
        ("approval envelope", &approval_path, false),
        ("symbol receipts", &receipts_path, false),
        ("exports", &exports_dir, true),
        ("StoreWorld evidence", &store_world_dir, true),
        ("signed spec profiles", &profiles_dir, true),
    ] {
        let ok = if want_dir { p.is_dir() } else { p.exists() };
        let kind = if want_dir { " directory" } else { "" };
        require_path(ok, || {
            format!(
                "transport evidence is partial: missing {label}{kind} at {}",
                p.display()
            )
        })?;
    }

    let approval = read_json_file(&approval_path, "approval envelope")?;
    if approval["schema"].as_str() != Some(BOUNDARY_ENVELOPE_SCHEMA_V2) {
        return Err(format!(
            "approval envelope schema {:?} is not {BOUNDARY_ENVELOPE_SCHEMA_V2}; legacy envelopes with invented certificate fields are not transportable",
            approval["schema"]
        ));
    }
    if approval["abi_id"] != manifest["abi_id"] || approval["so_blake3"] != manifest["so_blake3"] {
        return Err("approval envelope identity disagrees with the manifest".to_string());
    }
    if approval["spec_id"] != manifest["spec_id"] {
        return Err("approval spec mismatch".to_string());
    }
    if approval["contract_id"] != manifest["contract_id"] {
        return Err("approval contract mismatch".to_string());
    }

    let bundle = read_json_file(&receipts_path, "symbol receipts")?;
    let validated = validate_symbol_receipt_evidence(&bundle, manifest, &exports_dir)?;

    let mut rederived = Vec::with_capacity(validated.symbols.len());
    for sym in &validated.symbols {
        let name = &sym.symbol_name;
        if !is_valid_c_ident(name) {
            return Err(format!("invalid StoreWorld symbol: {name}"));
        }
        let sw_rel = format!("storeworld/{name}.json");
        let (_sw_path, store_world) = load_required_evidence_json(
            evidence_dir,
            &sw_rel,
            name,
            &format!("transport evidence is partial: missing StoreWorld binding for {name}"),
            &format!("StoreWorld binding for {name}"),
        )?;

        let prof_rel = format!("profiles/{name}.json");
        let (spec_manifest_path, profile) = load_required_evidence_json(
            evidence_dir,
            &prof_rel,
            name,
            &format!("missing signed spec profile manifest for {name}"),
            &format!("signed spec profile for {name}"),
        )?;

        for (field, expected, reason) in [
            ("spec_id", &sym.entry["spec_id"], "profile spec mismatch"),
            ("abi_id", &manifest["abi_id"], "profile ABI mismatch"),
            (
                "contract_id",
                &manifest["contract_id"],
                "profile contract mismatch",
            ),
            (
                "target_theorem_ast_blake3",
                &sym.entry["stmt_blake3"],
                "theorem AST digest mismatch",
            ),
        ] {
            require_path(&profile[field] == expected, || {
                format!("symbol {name}: {reason}")
            })?;
        }
        let sym_stack = sym.symbol["stack_bound_bytes"]
            .as_u64()
            .ok_or_else(|| format!("symbol {name}: missing stack_bound_bytes"))?;
        if profile["max_stack_bytes"].as_u64() != Some(sym_stack) {
            return Err(format!("symbol {name}: stack bound mismatch"));
        }

        require_nonempty_str_fields(
            &store_world,
            &[
                "ssa_path",
                "prog_def",
                "entry_pre_def",
                "nonvacuous_theorem",
            ],
            |field| format!("symbol {name}: StoreWorld binding is missing {field}"),
        )?;
        let ssa_path_str = store_world["ssa_path"]
            .as_str()
            .ok_or_else(|| format!("symbol {name}: StoreWorld binding is missing ssa_path"))?;
        let ssa_abs = evidence_path(evidence_dir, ssa_path_str, name)?;
        let ssa_bytes = fs::read(&ssa_abs)
            .map_err(|e| format!("symbol {name}: failed reading {}: {e}", ssa_abs.display()))?;
        let ssa_digest = blake3::hash(&ssa_bytes).to_hex().to_string();
        if sym.symbol["nssa_blake3"].as_str() != Some(ssa_digest.as_str()) {
            return Err(format!("symbol {name}: source digest mismatch"));
        }

        let exp = &sym.entry["option_b_export"];
        let mut args = vec![
            "verify-option-b-export".to_string(),
            "--ndjson".to_string(),
            sym.ndjson_path.to_string_lossy().into_owned(),
            "--manifest".to_string(),
            spec_manifest_path.to_string_lossy().into_owned(),
            "--lms-pubkey-hex".to_string(),
            pubkey_hex.clone(),
            "--target-theorem".to_string(),
            exp["target_theorem"].as_str().unwrap_or("").to_string(),
            "--artifact-def".to_string(),
            exp["artifact_def"].as_str().unwrap_or("").to_string(),
            "--artifact-len".to_string(),
            sym.symbol["size_bytes"].as_u64().unwrap_or(0).to_string(),
            "--candidate-ssa-blake3".to_string(),
            exp["candidate_ssa_blake3"]
                .as_str()
                .unwrap_or("")
                .to_string(),
            "--expected-prop-merkle".to_string(),
            sym.entry["stmt_blake3"].as_str().unwrap_or("").to_string(),
            "--artifact-blake3".to_string(),
            sym.symbol["artifact_blake3"]
                .as_str()
                .unwrap_or("")
                .to_string(),
            "--ssa".to_string(),
            ssa_abs.to_string_lossy().into_owned(),
            "--prog-def".to_string(),
            store_world["prog_def"].as_str().unwrap_or("").to_string(),
            "--entry-pre-def".to_string(),
            store_world["entry_pre_def"]
                .as_str()
                .unwrap_or("")
                .to_string(),
            "--nonvacuous-theorem".to_string(),
            store_world["nonvacuous_theorem"]
                .as_str()
                .unwrap_or("")
                .to_string(),
            "--live-replay".to_string(),
        ];
        if exp["artifact_chunked"].as_bool() == Some(true) {
            args.push("--artifact-chunked".to_string());
        }
        let spec_def = store_world.get("spec_def").and_then(Value::as_str);
        let spec_ast = store_world.get("spec_ast_blake3").and_then(Value::as_str);
        if spec_def.is_some() || spec_ast.is_some() {
            let (Some(sd), Some(sa)) = (spec_def, spec_ast) else {
                return Err(format!(
                    "symbol {name}: spec_def and spec_ast_blake3 must be supplied together"
                ));
            };
            args.push("--spec-def".to_string());
            args.push(sd.to_string());
            args.push("--spec-ast-blake3".to_string());
            args.push(sa.to_string());
        }

        let out = Command::new(witness_bin)
            .args(&args)
            .output()
            .map_err(|e| format!("failed spawning witness CLI for {name}: {e}"))?;
        let stdout = checked_command_stdout(out, |code, stdout, stderr| {
            format!(
                "trusted witness CLI failed to rederive receipt for {name} (exit {code:?}): {stdout}\n{stderr}"
            )
        })?;
        let receipt: Value = serde_json::from_slice(&stdout)
            .map_err(|e| format!("trusted witness CLI emitted non-JSON for {name}: {e}"))?;
        require_str_field(&receipt, "schema", RELEASE_RECEIPT_SCHEMA, || {
            format!(
                "trusted witness CLI emitted schema {:?} for {name}, expected {RELEASE_RECEIPT_SCHEMA}",
                receipt["schema"]
            )
        })?;
        require_str_field(
            &receipt,
            "statement_authority",
            "consumer_generated",
            || format!("symbol {name}: rederived receipt is not consumer_generated"),
        )?;
        let rdepth = receipt["verification_depth"].as_str().unwrap_or("");
        if rdepth != "compilation_verified" && rdepth != "spec_verified" {
            return Err(format!(
                "symbol {name}: rederived receipt depth {rdepth} is not a consumer obligation"
            ));
        }
        if stable_stringify(&receipt) != stable_stringify(&sym.entry["release_receipt"]) {
            return Err(format!(
                "symbol {name}: transported receipt differs from the rederived trusted-CLI receipt"
            ));
        }
        if receipt["export_blake3"].as_str() != Some(sym.export_blake3.as_str()) {
            return Err(format!(
                "symbol {name}: rederived receipt export_blake3 disagrees with the matched export"
            ));
        }
        let rb3 = receipt["receipt_blake3"].as_str().unwrap_or("").to_string();
        rederived.push(RederivedReceipt {
            symbol_name: name.clone(),
            receipt,
            receipt_blake3: rb3,
        });
    }

    Ok(LoadedTransportEvidence {
        pubkey_hex,
        approval,
        bundle,
        exports_dir,
        profiles_dir,
        rederived,
    })
}

fn is_valid_c_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Byte pins v2: explicit `witness: "none"` (no spec ids invented) or `"symbol_receipts"`.
pub fn build_spec_pins_manifest(
    manifest: &Value,
    bundle: Option<&Value>,
    witness: &str,
) -> Result<Value, String> {
    if witness != "none" && witness != "symbol_receipts" {
        return Err(format!("invalid witness mode: {witness}"));
    }
    if witness == "symbol_receipts" && bundle.is_none() {
        return Err(
            "pins with witness=symbol_receipts require the authenticated receipt bundle"
                .to_string(),
        );
    }
    let text_vaddr = manifest["text_vaddr"]
        .as_u64()
        .ok_or("manifest missing text_vaddr")?;
    let mut syms: Vec<&Value> = manifest["symbols"]
        .as_array()
        .ok_or("manifest missing symbols")?
        .iter()
        .collect();
    syms.sort_by_key(|v| v["name"].as_str().unwrap_or(""));

    let mut sorted_symbols = Map::new();
    for sym in syms {
        let name = sym["name"].as_str().ok_or("symbol missing name")?;
        let vaddr = sym["vaddr"].as_u64().ok_or("symbol missing vaddr")?;
        if vaddr < text_vaddr {
            return Err(format!("bad exec_offset for {name}"));
        }
        let exec_offset = vaddr - text_vaddr;
        let spec_id = if witness == "symbol_receipts" {
            let b = bundle.ok_or_else(|| {
                "pins with witness=symbol_receipts require the authenticated receipt bundle"
                    .to_string()
            })?;
            let rcpt_entry = b["symbols"]
                .as_array()
                .and_then(|arr| arr.iter().find(|e| e["symbol_name"].as_str() == Some(name)))
                .ok_or_else(|| format!("pins: receipt bundle has no symbol {name}"))?;
            let sid = assert_hex32(
                rcpt_entry["spec_id"].as_str().unwrap_or(""),
                &format!("pins {name} spec_id"),
            )?;
            Value::String(sid.to_string())
        } else {
            Value::Null
        };
        sorted_symbols.insert(
            name.to_string(),
            json!({
                "spec_id": spec_id,
                "artifact_blake3": sym["artifact_blake3"],
                "exec_offset": exec_offset,
            }),
        );
    }

    let bundle_b3 = if witness == "symbol_receipts" {
        bundle
            .ok_or_else(|| {
                "pins with witness=symbol_receipts require the authenticated receipt bundle"
                    .to_string()
            })?["bundle_blake3"]
            .clone()
    } else {
        Value::Null
    };

    let mut out = json!({
        "schema": NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
        "abi_id": manifest["abi_id"],
        "contract_id": manifest["contract_id"],
        "witness": witness,
        "symbol_receipts_blake3": bundle_b3,
        "symbols": sorted_symbols,
    });
    if let Some(exec_hex) = manifest["text_blake3"].as_str() {
        let valid = assert_hex32(exec_hex, "manifest.text_blake3")?;
        out["expected_exec_text_blake3"] = Value::String(valid.to_string());
    }
    if let Some(art_hex) = manifest["so_blake3"].as_str() {
        let valid = assert_hex32(art_hex, "manifest.so_blake3")?;
        out["expected_artifact_blake3"] = Value::String(valid.to_string());
    }
    Ok(out)
}

#[derive(Clone, Debug, Default)]
pub struct ExpectedVerdict<'a> {
    pub abi_id: Option<&'a str>,
    pub npkg_blake3: Option<&'a str>,
    pub exported_symbol_count: Option<u64>,
}

fn assert_common_span_fields(
    verdict: &Value,
    expected: &ExpectedVerdict<'_>,
) -> Result<(), String> {
    require_typed_fields(
        verdict,
        &[
            (
                "authenticated",
                true,
                "verdict must report authenticated=true",
            ),
            (
                "admitted",
                false,
                "generic package/export checking must NOT admit consumer proof authority",
            ),
            (
                "verified",
                false,
                "generic package/export checking must NOT claim a verified proof",
            ),
        ],
        Value::as_bool,
    )?;
    if verdict.get("uncovered_text_bytes").is_some() {
        let Some(exec_text_len) = verdict["exec_text_len"].as_u64() else {
            return Err("an .npkg verdict must report exec_text_len".to_string());
        };
        let uncovered = verdict["uncovered_text_bytes"].as_u64();
        if uncovered.is_none_or(|bytes| bytes > exec_text_len) {
            return Err(
                "uncovered_text_bytes must be a count no larger than exec_text_len".to_string(),
            );
        }
        require_typed_fields(
            verdict,
            &[(
                "unverified_text_bytes",
                exec_text_len,
                "an unverified .npkg verdict must count every exec_text byte as unverified",
            )],
            Value::as_u64,
        )?;
    } else {
        require_typed_fields(
            verdict,
            &[(
                "unverified_text_bytes",
                0,
                "authenticated span coverage must have 0 unverified text bytes",
            )],
            Value::as_u64,
        )?;
    }
    for (key, want, msg) in [
        ("abi_id", expected.abi_id, "abi_id mismatch"),
        ("npkg_blake3", expected.npkg_blake3, "npkg_blake3 mismatch"),
    ] {
        if let Some(w) = want {
            require_str_field(verdict, key, w, || msg.to_string())?;
        }
    }
    Ok(())
}

pub fn assert_authenticated_unreplayed_verdict(
    verdict: &Value,
    expected: &ExpectedVerdict<'_>,
) -> Result<(), String> {
    require_str_field(verdict, "status", AUTHENTICATED_UNREPLAYED_STATUS, || {
        format!(
            "expected status {AUTHENTICATED_UNREPLAYED_STATUS}, got {:?}",
            verdict["status"]
        )
    })?;
    assert_common_span_fields(verdict, expected)?;
    require_typed_fields(
        verdict,
        &[
            (
                "live_replayed",
                false,
                "static verdict must report live_replayed=false",
            ),
            (
                "independent_kernel_verified",
                false,
                "static verdict must report independent_kernel_verified=false",
            ),
        ],
        Value::as_bool,
    )?;
    require_typed_fields(
        verdict,
        &[
            (
                "verified_symbol_count",
                0,
                "static verdict must report verified_symbol_count=0",
            ),
            (
                "replayed_symbol_count",
                0,
                "static verdict must report replayed_symbol_count=0",
            ),
        ],
        Value::as_u64,
    )?;
    if let Some(exp_cnt) = expected.exported_symbol_count {
        require_typed_fields(
            verdict,
            &[(
                "exported_symbol_count",
                exp_cnt,
                "exported_symbol_count mismatch",
            )],
            Value::as_u64,
        )?;
        if let Some(auth_cnt) = verdict
            .get("authenticated_symbol_count")
            .and_then(Value::as_u64)
        {
            if auth_cnt != exp_cnt {
                return Err("authenticated_symbol_count mismatch".to_string());
            }
        }
    }
    if let Some(sr) = verdict.get("symbol_receipts").filter(|v| !v.is_null()) {
        require_typed_fields(
            sr,
            &[(
                "live_replayed",
                false,
                "receipt-bearing static verdict must not claim replay",
            )],
            Value::as_bool,
        )?;
        if sr
            .get("replayed_symbol_count")
            .and_then(Value::as_u64)
            .unwrap_or(0)
            != 0
        {
            return Err(
                "receipt-bearing static verdict must have replayed_symbol_count=0".to_string(),
            );
        }
        if let Some(exp_cnt) = expected.exported_symbol_count {
            let bound = sr
                .get("receipt_bound_symbol_count")
                .or_else(|| sr.get("verified_symbol_count"))
                .and_then(Value::as_u64);
            if bound != Some(exp_cnt) {
                return Err("static receipts must cover every exported symbol".to_string());
            }
        }
    } else if verdict.get("pinned_spec_ids").is_some_and(|v| !v.is_null()) {
        return Err("no-witness verdict must not claim a pinned spec map".to_string());
    }
    if let Some(depth) = verdict.get("verification_depth").and_then(Value::as_str) {
        if depth == "spec_verified" || depth == "compilation_verified" {
            return Err(format!("static authentication is not a {depth} proof"));
        }
    }
    Ok(())
}

pub fn assert_statement_checked_unadmitted_verdict(
    verdict: &Value,
    expected: &ExpectedVerdict<'_>,
) -> Result<(), String> {
    require_str_field(
        verdict,
        "status",
        STATEMENT_CHECKED_UNADMITTED_STATUS,
        || {
            format!(
                "expected status {STATEMENT_CHECKED_UNADMITTED_STATUS}, got {:?}",
                verdict["status"]
            )
        },
    )?;
    assert_common_span_fields(verdict, expected)?;
    require_typed_fields(
        verdict,
        &[
            (
                "live_replayed",
                true,
                "replay verdict must report live_replayed=true",
            ),
            (
                "independent_kernel_verified",
                true,
                "replay verdict must report independent_kernel_verified=true",
            ),
        ],
        Value::as_bool,
    )?;
    require_typed_fields(
        verdict,
        &[(
            "verified_symbol_count",
            0,
            "generic replay must not claim symbol proof admissions",
        )],
        Value::as_u64,
    )?;
    let sr = verdict
        .get("symbol_receipts")
        .filter(|v| v.is_object())
        .ok_or("replay verdict must carry the symbol receipt summary")?;
    require_typed_fields(
        sr,
        &[
            (
                "replay_is_diagnostic_only",
                true,
                "replay must be labelled diagnostics-only",
            ),
            (
                "live_replayed",
                true,
                "summary must report live_replayed=true",
            ),
        ],
        Value::as_bool,
    )?;
    if let Some(exp_cnt) = expected.exported_symbol_count {
        if sr["exported_symbol_count"].as_u64() != Some(exp_cnt)
            || sr["replayed_symbol_count"].as_u64() != Some(exp_cnt)
        {
            return Err("replay symbol_receipts counts mismatch".to_string());
        }
    }
    if let Some(syms) = sr.get("symbols").and_then(Value::as_array) {
        for sym in syms {
            let name = sym["symbol_name"].as_str().unwrap_or("<unknown>");
            require_typed_fields(
                sym,
                &[
                    (
                        "live_replayed",
                        true,
                        &format!("symbol {name} was not replayed"),
                    ),
                    (
                        "per_symbol_lms_authenticated",
                        true,
                        &format!("symbol {name} receipt is not LMS-authenticated"),
                    ),
                ],
                Value::as_bool,
            )?;
        }
    }
    Ok(())
}

pub fn assert_option_b_statement_replayed_verdict(verdict: &Value) -> Result<(), String> {
    require_str_field(verdict, "status", STATEMENT_REPLAYED_STATUS, || {
        "expected status=statement_replayed".to_string()
    })?;
    require_typed_fields(
        verdict,
        &[
            ("admitted", false, "expected admitted=false"),
            ("verified", false, "expected verified=false"),
            ("live_replayed", true, "expected live_replayed=true"),
            (
                "independent_kernel_verified",
                true,
                "expected independent_kernel_verified=true",
            ),
        ],
        Value::as_bool,
    )?;
    require_str_field(
        verdict,
        "verification_depth",
        STATEMENT_CHECKED_DEPTH,
        || "expected verification_depth=statement_checked".to_string(),
    )?;
    Ok(())
}

pub fn assert_transport_only_install_verdict(
    verdict: &Value,
    expected: &ExpectedVerdict<'_>,
) -> Result<Value, String> {
    assert_statement_checked_unadmitted_verdict(verdict, expected)?;
    Ok(json!({
        "admission_policy": "authenticated_replay_diagnostic_only",
        "semantic_admission": false,
        "verification_depth": STATEMENT_CHECKED_DEPTH,
    }))
}
