//! Native Content-Addressed Noble Store (`noble-store-core`) Publisher & Hostile-Store Verifier
//! for the Universal 3-Target (SPIR-V 1.5 + Metal 3.1 + Blackwell PTX 8.8) `.npkg` v3 Bundle.
//!
//! Uses `noble_store_core::mantle_adapter::MantleFsStore` (`MantleStoreBackend::Snix`) with
//! zero TCB growth (zero modifications to `noble-store-core`):
//! - Every binary artifact (`.npkg` v3, 3× `NFAT` v3, LMS pubkey/sig, meaning pins, Lean 4.35 GPU
//!   VC certificate) is stored as an exact 2-entry hardened castore envelope at
//!   `mantle/castore/<64-hex>/{content, node.postcard}`.
//! - The Lean 4.35 `base_checkpoint.ndjson` is stored via `put_chunked_blob_verified` as
//!   newline-aligned 64 KiB deduplicated castore chunks + manifest root.
//! - The root manifest `noble_store_manifest.json` is self-authenticated by a domain-separated
//!   `manifest_blake3` digest over every pinned artifact root and byte length.
//!
//! Security boundary: Storage in the Noble Store NEVER grants execution admission; consumers
//! MUST treat the store as hostile, verify every castore envelope from scratch, and replay full
//! Lean 4.35 CIC + SP 800-208 LMS + `NFAT` v3 digest admission on the reassembled bytes.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend,
};
use serde::{Deserialize, Serialize};

/// Schema tag for the Universal 3-Target GPU Noble Store manifest.
pub const NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V1: &str =
    "noble-universal-gpu-store-manifest/v1";
/// Domain separator for `NobleUniversalGpuStoreManifest::manifest_blake3`.
const NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_DOMAIN: &str =
    "noble-universal-gpu-store-manifest-digest/v1";
/// Default logical prefix inside `MantleFsStore`.
pub const NOBLE_UNIVERSAL_GPU_LOGICAL_PREFIX: &str = "/noble/universal-gpu/v3";
/// Default trust policy ID inside `MantleFsStore`.
pub const NOBLE_UNIVERSAL_GPU_TRUST_POLICY_ID: &str = "noble-hostile-store-reverify-v1";
/// Default owner scope inside `MantleFsStore`.
pub const NOBLE_UNIVERSAL_GPU_OWNER_SCOPE: &str = "noble-universal-gpu-publisher";

/// All raw artifact payloads to publish into a content-addressed Noble Store.
#[derive(Debug, Clone)]
pub struct UniversalGpuNobleStorePayload<'a> {
    pub npkg_v3_bytes: &'a [u8],
    pub spirv_nfat_v3_bytes: &'a [u8],
    pub metal_nfat_v3_bytes: &'a [u8],
    pub ptx_nfat_v3_bytes: &'a [u8],
    pub base_checkpoint_bytes: &'a [u8],
    pub lms_pubkey_bytes: &'a [u8],
    pub lms_sig_bytes: &'a [u8],
    pub lut_meaning_pin_bytes: &'a [u8],
    pub xnor_meaning_pin_bytes: &'a [u8],
    pub gpu_vcgen_lean_cert_bytes: &'a [u8],
    pub spirv_slice_count: usize,
    pub metal_slice_count: usize,
    pub ptx_slice_count: usize,
}

/// Content-addressed artifact pointer inside `noble_store_manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleStoreArtifactRef {
    pub name: String,
    pub castore_root: String,
    pub payload_blake3: String,
    pub byte_len: u64,
    pub chunked: bool,
    pub chunks_total: usize,
    pub payload_kind_tag: u8,
}

/// Self-authenticating root manifest written at `<store_dir>/noble_store_manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleUniversalGpuStoreManifest {
    pub schema: String,
    pub backend: String,
    pub logical_prefix: String,
    pub trust_policy_id: String,
    pub spirv_slice_count: usize,
    pub metal_slice_count: usize,
    pub ptx_slice_count: usize,
    pub npkg_blake3: String,
    pub spirv_nfat_blake3: String,
    pub metal_nfat_blake3: String,
    pub ptx_nfat_blake3: String,
    pub gpu_vcgen_lean_cert_blake3: String,
    pub base_checkpoint_blake3: String,
    pub artifacts: BTreeMap<String, NobleStoreArtifactRef>,
    pub manifest_blake3: String,
}

/// Receipt returned after publishing a Universal 3-Target GPU bundle into a Noble Store.
#[derive(Debug, Clone)]
pub struct NobleStorePublishReport {
    pub store_dir: PathBuf,
    pub manifest_path: PathBuf,
    pub manifest: NobleUniversalGpuStoreManifest,
    pub base_checkpoint_chunks_total: usize,
    pub base_checkpoint_chunks_written: usize,
    pub total_logical_bytes: u64,
}

/// Hostile-store roundtrip verification receipt returning all re-verified artifact bytes.
#[derive(Debug, Clone)]
pub struct NobleStoreRoundtripReport {
    pub manifest: NobleUniversalGpuStoreManifest,
    pub artifacts: BTreeMap<String, Vec<u8>>,
}

fn hash_str_field(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

impl NobleUniversalGpuStoreManifest {
    /// Recompute the domain-separated BLAKE3 digest covering every manifest field.
    #[must_use]
    pub fn recompute_manifest_blake3(&self) -> String {
        let Self {
            schema,
            backend,
            logical_prefix,
            trust_policy_id,
            spirv_slice_count,
            metal_slice_count,
            ptx_slice_count,
            npkg_blake3,
            spirv_nfat_blake3,
            metal_nfat_blake3,
            ptx_nfat_blake3,
            gpu_vcgen_lean_cert_blake3,
            base_checkpoint_blake3,
            artifacts,
            manifest_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        hash_str_field(&mut h, schema);
        hash_str_field(&mut h, backend);
        hash_str_field(&mut h, logical_prefix);
        hash_str_field(&mut h, trust_policy_id);
        h.update(&(u64::try_from(*spirv_slice_count).unwrap_or(u64::MAX)).to_le_bytes());
        h.update(&(u64::try_from(*metal_slice_count).unwrap_or(u64::MAX)).to_le_bytes());
        h.update(&(u64::try_from(*ptx_slice_count).unwrap_or(u64::MAX)).to_le_bytes());
        hash_str_field(&mut h, npkg_blake3);
        hash_str_field(&mut h, spirv_nfat_blake3);
        hash_str_field(&mut h, metal_nfat_blake3);
        hash_str_field(&mut h, ptx_nfat_blake3);
        hash_str_field(&mut h, gpu_vcgen_lean_cert_blake3);
        hash_str_field(&mut h, base_checkpoint_blake3);
        h.update(&(u64::try_from(artifacts.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for (key, entry) in artifacts {
            hash_str_field(&mut h, key);
            let NobleStoreArtifactRef {
                name,
                castore_root,
                payload_blake3,
                byte_len,
                chunked,
                chunks_total,
                payload_kind_tag,
            } = entry;
            hash_str_field(&mut h, name);
            hash_str_field(&mut h, castore_root);
            hash_str_field(&mut h, payload_blake3);
            h.update(&byte_len.to_le_bytes());
            h.update(&[u8::from(*chunked)]);
            h.update(&(u64::try_from(*chunks_total).unwrap_or(u64::MAX)).to_le_bytes());
            h.update(&[*payload_kind_tag]);
        }
        h.finalize().to_hex().to_string()
    }

    /// Validate schema tag, required artifacts, and self-authenticating `manifest_blake3`.
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V1 {
            return Err(format!(
                "unexpected noble store manifest schema `{}` != `{NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V1}`",
                self.schema
            ));
        }
        let recomputed = self.recompute_manifest_blake3();
        if recomputed != self.manifest_blake3 {
            return Err(format!(
                "noble store manifest_blake3 mismatch: declared `{}`, recomputed `{recomputed}`",
                self.manifest_blake3
            ));
        }
        for req in [
            "noble_qwen3_m2_ultra.npkg",
            "noble_qwen3_borealis.nfat3",
            "noble_apple_metal_msl31.nfat3",
            "noble_blackwell_ptx88_sm121a.nfat3",
            "base_checkpoint.ndjson",
            "lms_pubkey.bin",
            "lms_sig.bin",
            "lut_meaning_pin.bin",
            "xnor_meaning_pin.bin",
            "nssa_gpu_vc_cert.lean",
        ] {
            if !self.artifacts.contains_key(req) {
                return Err(format!("noble store manifest missing required artifact `{req}`"));
            }
        }
        Ok(())
    }
}

fn default_store_config(store_dir: &Path) -> MantleStoreConfig {
    MantleStoreConfig {
        state_dir: store_dir.to_path_buf(),
        backend: MantleStoreBackend::Snix,
        logical_prefix: NOBLE_UNIVERSAL_GPU_LOGICAL_PREFIX.to_string(),
        trust_policy_id: NOBLE_UNIVERSAL_GPU_TRUST_POLICY_ID.to_string(),
        owner_scope: NOBLE_UNIVERSAL_GPU_OWNER_SCOPE.to_string(),
    }
}

fn publish_single_blob(
    store: &MantleFsStore,
    name: &str,
    bytes: &[u8],
    kind: MantlePayloadKind,
) -> Result<NobleStoreArtifactRef, String> {
    let payload_digest = Blake3Hex32::of_bytes(bytes);
    let byte_len = u64::try_from(bytes.len())
        .map_err(|_| format!("artifact `{name}` length overflows u64"))?;
    let node = MantleCastoreNode {
        payload_blake3: payload_digest.clone(),
        size: byte_len,
        executable: false,
        kind,
    };
    let (castore_root, _root_digest, _reused) = store
        .publish_castore_envelope(&node, bytes)
        .map_err(|err| format!("publish castore envelope `{name}`: {err}"))?;
    Ok(NobleStoreArtifactRef {
        name: name.to_string(),
        castore_root,
        payload_blake3: payload_digest.to_hex(),
        byte_len,
        chunked: false,
        chunks_total: 1,
        payload_kind_tag: kind.to_tag(),
    })
}

/// Publish the complete Universal 3-Target GPU `.npkg` v3 artifact graph into a native
/// content-addressed `MantleFsStore` directory (`noble-store-core`).
pub fn publish_universal_gpu_to_noble_store(
    store_dir: &Path,
    payload: &UniversalGpuNobleStorePayload<'_>,
) -> Result<NobleStorePublishReport, String> {
    let mut store = MantleFsStore::open(default_store_config(store_dir))
        .map_err(|err| format!("open MantleFsStore at `{}`: {err}", store_dir.display()))?;

    let mut artifacts: BTreeMap<String, NobleStoreArtifactRef> = BTreeMap::new();
    let single_items: [(&str, &[u8], MantlePayloadKind); 9] = [
        (
            "noble_qwen3_m2_ultra.npkg",
            payload.npkg_v3_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "noble_qwen3_borealis.nfat3",
            payload.spirv_nfat_v3_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "noble_apple_metal_msl31.nfat3",
            payload.metal_nfat_v3_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "noble_blackwell_ptx88_sm121a.nfat3",
            payload.ptx_nfat_v3_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "lms_pubkey.bin",
            payload.lms_pubkey_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "lms_sig.bin",
            payload.lms_sig_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "lut_meaning_pin.bin",
            payload.lut_meaning_pin_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "xnor_meaning_pin.bin",
            payload.xnor_meaning_pin_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
        (
            "nssa_gpu_vc_cert.lean",
            payload.gpu_vcgen_lean_cert_bytes,
            MantlePayloadKind::ArtifactBytes,
        ),
    ];

    let mut total_logical_bytes: u64 = 0;
    for (name, bytes, kind) in single_items {
        let entry = publish_single_blob(&store, name, bytes, kind)?;
        total_logical_bytes = total_logical_bytes.saturating_add(entry.byte_len);
        artifacts.insert(name.to_string(), entry);
    }

    // Store Lean 4.35 base_checkpoint.ndjson via newline-aligned deduplicated castore chunks.
    let base_digest = Blake3Hex32::of_bytes(payload.base_checkpoint_bytes);
    let chunk_report = store
        .put_chunked_blob_verified(
            &base_digest,
            payload.base_checkpoint_bytes,
            MantlePayloadKind::ProofBaseChunk,
        )
        .map_err(|err| format!("publish chunked base_checkpoint.ndjson: {err}"))?;
    total_logical_bytes = total_logical_bytes.saturating_add(chunk_report.logical_bytes);
    artifacts.insert(
        "base_checkpoint.ndjson".to_string(),
        NobleStoreArtifactRef {
            name: "base_checkpoint.ndjson".to_string(),
            castore_root: chunk_report.manifest_root.clone(),
            payload_blake3: base_digest.to_hex(),
            byte_len: chunk_report.logical_bytes,
            chunked: true,
            chunks_total: chunk_report.chunks_total,
            payload_kind_tag: MantlePayloadKind::ProofBaseChunk.to_tag(),
        },
    );

    let mut manifest = NobleUniversalGpuStoreManifest {
        schema: NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V1.to_string(),
        backend: MantleStoreBackend::Snix.as_str().to_string(),
        logical_prefix: NOBLE_UNIVERSAL_GPU_LOGICAL_PREFIX.to_string(),
        trust_policy_id: NOBLE_UNIVERSAL_GPU_TRUST_POLICY_ID.to_string(),
        spirv_slice_count: payload.spirv_slice_count,
        metal_slice_count: payload.metal_slice_count,
        ptx_slice_count: payload.ptx_slice_count,
        npkg_blake3: Blake3Hex32::of_bytes(payload.npkg_v3_bytes).to_hex(),
        spirv_nfat_blake3: Blake3Hex32::of_bytes(payload.spirv_nfat_v3_bytes).to_hex(),
        metal_nfat_blake3: Blake3Hex32::of_bytes(payload.metal_nfat_v3_bytes).to_hex(),
        ptx_nfat_blake3: Blake3Hex32::of_bytes(payload.ptx_nfat_v3_bytes).to_hex(),
        gpu_vcgen_lean_cert_blake3: Blake3Hex32::of_bytes(payload.gpu_vcgen_lean_cert_bytes)
            .to_hex(),
        base_checkpoint_blake3: base_digest.to_hex(),
        artifacts,
        manifest_blake3: String::new(),
    };
    manifest.manifest_blake3 = manifest.recompute_manifest_blake3();
    manifest.validate()?;

    let manifest_path = store_dir.join("noble_store_manifest.json");
    let manifest_json = serde_json::to_string_pretty(&manifest)
        .map_err(|err| format!("serialize noble_store_manifest.json: {err}"))?;
    fs::write(&manifest_path, manifest_json.as_bytes())
        .map_err(|err| format!("write `{}`: {err}", manifest_path.display()))?;

    Ok(NobleStorePublishReport {
        store_dir: store_dir.to_path_buf(),
        manifest_path,
        manifest,
        base_checkpoint_chunks_total: chunk_report.chunks_total,
        base_checkpoint_chunks_written: chunk_report.chunks_written,
        total_logical_bytes,
    })
}

/// Open a Noble Store from disk under a hostile-store threat model, re-verifying
/// `noble_store_manifest.json`, every `mantle/castore/<64-hex>/{content, node.postcard}` envelope,
/// and every chunked `base_checkpoint.ndjson` blob from scratch.
pub fn verify_noble_store_hostile_roundtrip(
    store_dir: &Path,
) -> Result<NobleStoreRoundtripReport, String> {
    let store = MantleFsStore::open(default_store_config(store_dir))
        .map_err(|err| format!("open MantleFsStore at `{}`: {err}", store_dir.display()))?;

    let manifest_path = store_dir.join("noble_store_manifest.json");
    let raw_manifest = fs::read(&manifest_path)
        .map_err(|err| format!("read `{}`: {err}", manifest_path.display()))?;
    let manifest: NobleUniversalGpuStoreManifest = serde_json::from_slice(&raw_manifest)
        .map_err(|err| format!("parse `{}`: {err}", manifest_path.display()))?;
    manifest.validate()?;

    let mut artifacts: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for (name, entry) in &manifest.artifacts {
        let bytes = if entry.chunked {
            let expected_digest = Blake3Hex32::parse_hex(&entry.payload_blake3)
                .map_err(|err| format!("invalid payload_blake3 for `{name}`: {err}"))?;
            store
                .get_chunked_blob(&expected_digest)
                .map_err(|err| format!("verify chunked blob `{name}`: {err}"))?
                .ok_or_else(|| format!("chunked blob `{name}` missing from store"))?
        } else {
            let (node, content) = store
                .read_castore_envelope_by_name(&entry.castore_root)
                .map_err(|err| format!("verify castore envelope `{name}`: {err}"))?;
            if node.kind.to_tag() != entry.payload_kind_tag {
                return Err(format!(
                    "castore kind tag mismatch for `{name}`: envelope={}, manifest={}",
                    node.kind.to_tag(),
                    entry.payload_kind_tag
                ));
            }
            content
        };

        let actual_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        if actual_len != entry.byte_len {
            return Err(format!(
                "artifact `{name}` byte length mismatch: actual={actual_len}, manifest={}",
                entry.byte_len
            ));
        }
        let actual_digest = Blake3Hex32::of_bytes(&bytes).to_hex();
        if actual_digest != entry.payload_blake3 {
            return Err(format!(
                "artifact `{name}` BLAKE3 mismatch: actual={actual_digest}, manifest={}",
                entry.payload_blake3
            ));
        }
        artifacts.insert(name.clone(), bytes);
    }

    Ok(NobleStoreRoundtripReport {
        manifest,
        artifacts,
    })
}
