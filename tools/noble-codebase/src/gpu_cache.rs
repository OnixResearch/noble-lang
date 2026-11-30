use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::identity::blake3_hex;
use crate::store::CodebaseStore;

const META_GPU_CACHE: &str = "noble.gpu.certified_cache/v1";

/// Input specification for `gpu-cache-put` ingesting compiled target artifacts and
/// independent equivalence/error certificates into the content-addressed codebase store.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct GpuCachePutSpec {
    pub profile: String,
    pub source_blake3: String,
    pub tcb_manifest_blake3: String,
    /// Logical target name -> file path on disk (e.g. `nvptx_ptx`, `amdgpu_isa`, `mlir`, `mlx_py`).
    pub target_files: BTreeMap<String, String>,
    /// Logical certificate name -> file path on disk (e.g. `lean_proof`, `alive2_report`, `ngraph_err01`).
    pub certificate_files: BTreeMap<String, String>,
    #[serde(default)]
    pub hardware_verdicts: BTreeMap<String, String>,
}

/// Content-addressed certified GPU artifact bundle stored inside `redb`/`sqlite` and
/// replicated losslessly via `AspenSnapshot` (`aspen-codebase-snapshot/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct CertifiedGpuBundle {
    pub schema: String,
    pub kernel_name: String,
    pub profile: String,
    pub source_blake3: String,
    pub tcb_manifest_blake3: String,
    /// Target name -> `aspen-chunk/v1` BLAKE3 hash of the compiled artifact bytes.
    pub target_chunks: BTreeMap<String, String>,
    /// Target name -> byte size.
    pub target_sizes: BTreeMap<String, usize>,
    /// Certificate name -> `aspen-chunk/v1` BLAKE3 hash of the certificate bytes.
    pub certificate_chunks: BTreeMap<String, String>,
    /// Certificate name -> byte size.
    pub certificate_sizes: BTreeMap<String, usize>,
    pub hardware_verdicts: BTreeMap<String, String>,
    pub bundle_blake3: String,
}

impl CertifiedGpuBundle {
    pub fn compute_bundle_blake3(&self) -> String {
        let mut h = blake3::Hasher::new();
        h.update(b"noble-certified-gpu-bundle/v1\0");
        h.update(self.kernel_name.as_bytes());
        h.update(b"\0");
        h.update(self.profile.as_bytes());
        h.update(b"\0");
        h.update(self.source_blake3.as_bytes());
        h.update(b"\0");
        h.update(self.tcb_manifest_blake3.as_bytes());
        h.update(b"\0");
        for (k, v) in &self.target_chunks {
            h.update(b"target:");
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.certificate_chunks {
            h.update(b"cert:");
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.hardware_verdicts {
            h.update(b"hw:");
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        h.finalize().to_hex().to_string()
    }
}

pub fn load_gpu_cache(
    store: &dyn CodebaseStore,
) -> Result<BTreeMap<String, CertifiedGpuBundle>, String> {
    match store.get_meta(META_GPU_CACHE)? {
        Some(raw) => serde_json::from_str(&raw).map_err(|e| format!("corrupt gpu cache meta: {e}")),
        None => Ok(BTreeMap::new()),
    }
}

fn save_gpu_cache(
    store: &mut dyn CodebaseStore,
    map: &BTreeMap<String, CertifiedGpuBundle>,
) -> Result<(), String> {
    let raw = serde_json::to_string(map).map_err(|e| e.to_string())?;
    store.put_meta(META_GPU_CACHE, &raw)
}

/// Fail-closed ingestion of compiled GPU artifacts + independent equivalence/error certificates.
pub fn put_gpu_bundle(
    store: &mut dyn CodebaseStore,
    kernel_name: &str,
    spec: &GpuCachePutSpec,
) -> Result<CertifiedGpuBundle, String> {
    if kernel_name.trim().is_empty() {
        return Err("gpu-cache-put refusal: empty kernel_name".to_string());
    }
    if spec.source_blake3.trim().len() < 16 {
        return Err("gpu-cache-put refusal: missing valid source_blake3".to_string());
    }
    if spec.tcb_manifest_blake3.trim().len() < 16 {
        return Err("gpu-cache-put refusal: missing valid tcb_manifest_blake3".to_string());
    }
    if spec.target_files.is_empty() {
        return Err(format!(
            "gpu-cache-put refusal for `{kernel_name}`: at least one target artifact is required"
        ));
    }
    if spec.certificate_files.is_empty() {
        return Err(format!(
            "gpu-cache-put refusal for `{kernel_name}`: uncertified GPU bundle (at least one formal/hardware certificate is required)"
        ));
    }

    let mut target_chunks = BTreeMap::new();
    let mut target_sizes = BTreeMap::new();
    for (target, file_path) in &spec.target_files {
        let bytes = std::fs::read(file_path)
            .map_err(|e| format!("failed reading target `{target}` at `{file_path}`: {e}"))?;
        if bytes.is_empty() {
            return Err(format!(
                "gpu-cache-put refusal: target `{target}` file `{file_path}` is empty"
            ));
        }
        let hash = store.put_chunk(&bytes)?;
        target_sizes.insert(target.clone(), bytes.len());
        target_chunks.insert(target.clone(), hash);
    }

    let mut certificate_chunks = BTreeMap::new();
    let mut certificate_sizes = BTreeMap::new();
    for (cert_name, file_path) in &spec.certificate_files {
        let bytes = std::fs::read(file_path)
            .map_err(|e| format!("failed reading cert `{cert_name}` at `{file_path}`: {e}"))?;
        if bytes.is_empty() {
            return Err(format!(
                "gpu-cache-put refusal: certificate `{cert_name}` file `{file_path}` is empty"
            ));
        }
        let hash = store.put_chunk(&bytes)?;
        certificate_sizes.insert(cert_name.clone(), bytes.len());
        certificate_chunks.insert(cert_name.clone(), hash);
    }

    let mut bundle = CertifiedGpuBundle {
        schema: "noble-certified-gpu-bundle/v1".to_string(),
        kernel_name: kernel_name.to_string(),
        profile: spec.profile.clone(),
        source_blake3: spec.source_blake3.clone(),
        tcb_manifest_blake3: spec.tcb_manifest_blake3.clone(),
        target_chunks,
        target_sizes,
        certificate_chunks,
        certificate_sizes,
        hardware_verdicts: spec.hardware_verdicts.clone(),
        bundle_blake3: String::new(),
    };
    bundle.bundle_blake3 = bundle.compute_bundle_blake3();

    let mut cache = load_gpu_cache(store)?;
    cache.insert(kernel_name.to_string(), bundle.clone());
    save_gpu_cache(store, &cache)?;
    store.append_log(&format!(
        "gpu_cache_put:{kernel_name}:{}",
        bundle.bundle_blake3
    ))?;
    Ok(bundle)
}

#[derive(Clone, Debug, Serialize)]
pub struct VerifiedGpuBundleReport {
    pub kernel_name: String,
    pub bundle: CertifiedGpuBundle,
    pub chunks_verified: usize,
    pub total_bytes_verified: usize,
    pub exported_files: BTreeMap<String, String>,
}

/// Verifies every chunk hash (`aspen-chunk/v1`) and `bundle_blake3` for `kernel_name`,
/// optionally materializing all verified target artifacts and certificates to `export_dir`.
pub fn get_and_verify_gpu_bundle(
    store: &dyn CodebaseStore,
    kernel_name: &str,
    export_dir: Option<&Path>,
) -> Result<VerifiedGpuBundleReport, String> {
    let cache = load_gpu_cache(store)?;
    let bundle = cache
        .get(kernel_name)
        .ok_or_else(|| format!("gpu bundle `{kernel_name}` not found in codebase cache"))?
        .clone();

    if bundle.schema != "noble-certified-gpu-bundle/v1" {
        return Err(format!("unsupported gpu bundle schema `{}`", bundle.schema));
    }
    if bundle.certificate_chunks.is_empty() {
        return Err(format!(
            "gpu bundle `{kernel_name}` has no certificates (refused fail-closed)"
        ));
    }
    let expected_b3 = bundle.compute_bundle_blake3();
    if expected_b3 != bundle.bundle_blake3 {
        return Err(format!(
            "tampered gpu bundle `{kernel_name}`: expected bundle_blake3 {expected_b3}, got {}",
            bundle.bundle_blake3
        ));
    }

    if let Some(dir) = export_dir {
        std::fs::create_dir_all(dir)
            .map_err(|e| format!("failed creating export dir `{}`: {e}", dir.display()))?;
    }

    let mut chunks_verified = 0usize;
    let mut total_bytes_verified = 0usize;
    let mut exported_files = BTreeMap::new();

    for (kind, entries) in [
        ("target", &bundle.target_chunks),
        ("cert", &bundle.certificate_chunks),
    ] {
        for (name, hash) in entries {
            let bytes = store.get_chunk(hash)?.ok_or_else(|| {
                format!("missing chunk `{hash}` for {kind} `{name}` in bundle `{kernel_name}`")
            })?;
            let actual = blake3_hex("aspen-chunk/v1", &bytes);
            if &actual != hash {
                return Err(format!(
                    "chunk hash mismatch for {kind} `{name}`: expected {hash}, got {actual}"
                ));
            }
            chunks_verified += 1;
            total_bytes_verified += bytes.len();

            if let Some(dir) = export_dir {
                let safe_name: String = name
                    .chars()
                    .map(|c| {
                        if c.is_ascii_alphanumeric() || c == '_' || c == '-' || c == '.' {
                            c
                        } else {
                            '_'
                        }
                    })
                    .collect();
                let out_path: PathBuf = dir.join(format!("{kind}_{safe_name}.bin"));
                std::fs::write(&out_path, &bytes).map_err(|e| {
                    format!(
                        "failed exporting {kind} `{name}` to `{}`: {e}",
                        out_path.display()
                    )
                })?;
                exported_files.insert(format!("{kind}:{name}"), out_path.display().to_string());
            }
        }
    }

    Ok(VerifiedGpuBundleReport {
        kernel_name: kernel_name.to_string(),
        bundle,
        chunks_verified,
        total_bytes_verified,
        exported_files,
    })
}
