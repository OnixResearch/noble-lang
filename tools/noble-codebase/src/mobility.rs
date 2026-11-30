use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};

use crate::identity::{blake3_hex, DeclRecord};
use crate::store::{decode_hex, encode_hex, CodebaseStore};

/// Content-addressed pure closure bundle for Aspen/Syndicate code mobility (`aspen-closure/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct AspenClosureBundle {
    pub schema: String,
    pub root_fq_name: String,
    pub root_closure_hash: String,
    pub definitions: BTreeMap<String, DeclRecord>,
    /// BLAKE3 chunk hash -> hex bytes of raw source / dependency artifacts.
    pub chunks_hex: BTreeMap<String, String>,
    pub bundle_blake3: String,
}

impl AspenClosureBundle {
    pub fn compute_digest(&self) -> String {
        let mut h = blake3::Hasher::new();
        h.update(b"aspen-closure/v1\0");
        h.update(self.root_fq_name.as_bytes());
        h.update(b"::");
        h.update(self.root_closure_hash.as_bytes());
        h.update(b"\n");
        for (k, v) in &self.definitions {
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(serde_json::to_string(v).unwrap_or_default().as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.chunks_hex {
            h.update(k.as_bytes());
            h.update(b":");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        h.finalize().to_hex().to_string()
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct AdmitOutcome {
    pub backend: String,
    pub root_fq_name: String,
    pub root_closure_hash: String,
    pub admitted: bool,
    pub already_cached: bool,
    pub definitions_count: usize,
    pub chunks_verified: usize,
}

/// Bundles a pure `Data`-only definition and its transitive closure into an `aspen-closure/v1`
/// envelope. Refuses non-`Data` linear resources and ambient host effects (`mobility-ineligible`).
pub fn bundle_closure(
    store: &dyn CodebaseStore,
    root_fq_name: &str,
) -> Result<AspenClosureBundle, String> {
    let root_hash = store
        .get_hash_by_name(root_fq_name)?
        .ok_or_else(|| format!("declaration `{root_fq_name}` not found in store"))?;
    let all_decls = store.list_decls()?;
    let mut by_hash: BTreeMap<String, DeclRecord> = BTreeMap::new();
    let mut by_name: BTreeMap<String, String> = BTreeMap::new();
    for d in all_decls {
        by_name.insert(d.name.clone(), d.closure_hash.clone());
        by_name.insert(d.fq_name(), d.closure_hash.clone());
        by_hash.insert(d.closure_hash.clone(), d);
    }

    let mut definitions = BTreeMap::new();
    let mut chunks_hex = BTreeMap::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(root_hash.clone());

    while let Some(h) = queue.pop_front() {
        if !visited.insert(h.clone()) {
            continue;
        }
        let decl = by_hash
            .get(&h)
            .ok_or_else(|| format!("missing transitive dependency hash `{h}`"))?;
        if !decl.is_data_only {
            return Err(format!(
                "mobility-ineligible: `{}` captures non-Data linear resources or host effects",
                decl.fq_name()
            ));
        }
        if !decl.effects.is_empty() {
            return Err(format!(
                "mobility-ineligible: `{}` declares ambient effects {:?}",
                decl.fq_name(),
                decl.effects
            ));
        }
        let chunk_h = blake3_hex("aspen-chunk/v1", decl.raw_source.as_bytes());
        chunks_hex.insert(chunk_h, encode_hex(decl.raw_source.as_bytes()));
        for dep in &decl.deps {
            if let Some(dh) = by_name.get(dep) {
                queue.push_back(dh.clone());
            }
        }
        definitions.insert(h, decl.clone());
    }

    let mut bundle = AspenClosureBundle {
        schema: "aspen-closure/v1".to_string(),
        root_fq_name: root_fq_name.to_string(),
        root_closure_hash: root_hash,
        definitions,
        chunks_hex,
        bundle_blake3: String::new(),
    };
    bundle.bundle_blake3 = bundle.compute_digest();
    Ok(bundle)
}

/// Receiver-side independent admission of an untrusted `aspen-closure/v1` bundle:
/// verifies bundle BLAKE3 root, every chunk BLAKE3 digest, `Data`-only & effect-free
/// eligibility, and caches admitted definitions by `closure_hash`.
pub fn admit_bundle(
    store: &mut dyn CodebaseStore,
    bundle: &AspenClosureBundle,
) -> Result<AdmitOutcome, String> {
    if bundle.schema != "aspen-closure/v1" {
        return Err(format!("unsupported bundle schema `{}`", bundle.schema));
    }
    let actual_root = bundle.compute_digest();
    if actual_root != bundle.bundle_blake3 {
        return Err(format!(
            "tampered bundle_blake3: expected {}, got {actual_root}",
            bundle.bundle_blake3
        ));
    }
    let mut verified_chunks = 0usize;
    for (expected_h, hex_data) in &bundle.chunks_hex {
        let bytes = decode_hex(hex_data)?;
        let actual_h = blake3_hex("aspen-chunk/v1", &bytes);
        if &actual_h != expected_h {
            return Err(format!(
                "tampered chunk hash: expected {expected_h}, got {actual_h}"
            ));
        }
        verified_chunks += 1;
    }
    for decl in bundle.definitions.values() {
        if !decl.is_data_only || !decl.effects.is_empty() {
            return Err(format!(
                "admission-refused: `{}` is not pure Data-only",
                decl.fq_name()
            ));
        }
        let expected_chunk = blake3_hex("aspen-chunk/v1", decl.raw_source.as_bytes());
        if !bundle.chunks_hex.contains_key(&expected_chunk) {
            return Err(format!(
                "admission-refused: missing verified chunk for `{}`",
                decl.fq_name()
            ));
        }
    }

    let already_cached = store.get_decl_by_hash(&bundle.root_closure_hash)?.is_some();
    if !already_cached {
        for hex_data in bundle.chunks_hex.values() {
            let bytes = decode_hex(hex_data)?;
            store.put_chunk(&bytes)?;
        }
        for decl in bundle.definitions.values() {
            store.put_decl(decl)?;
        }
        store.append_log(&format!("admit_bundle:{}", bundle.bundle_blake3))?;
    }

    Ok(AdmitOutcome {
        backend: store.backend_name().to_string(),
        root_fq_name: bundle.root_fq_name.clone(),
        root_closure_hash: bundle.root_closure_hash.clone(),
        admitted: true,
        already_cached,
        definitions_count: bundle.definitions.len(),
        chunks_verified: verified_chunks,
    })
}
