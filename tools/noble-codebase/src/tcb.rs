use std::collections::BTreeMap;
use std::path::Path;

use serde::{Deserialize, Serialize};

/// Cryptographic TCB Manifest pinning every trusted component (`CORP-GODEL-01`).
///
/// Bound into every Tier 0 / Tier 1 promotion receipt and evidence key so any change
/// to `noble-kernel`, `noble-contracts`, pinned Lean 4.35, `egglog-worker`, or host-leaf
/// ABI automatically invalidates stale receipts.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct TcbManifest {
    pub schema: String,
    pub noble_kernel_blake3: String,
    pub noble_contracts_blake3: String,
    pub lean_version: String,
    pub egglog_worker_version: String,
    pub host_leaf_digest: String,
    pub manifest_blake3: String,
}

fn hash_rust_tree(dir: &Path) -> Result<String, String> {
    let mut files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    collect_rs(dir, dir, &mut files)?;
    if files.is_empty() {
        return Err(format!("no .rs files found under {}", dir.display()));
    }
    let mut h = blake3::Hasher::new();
    h.update(b"noble-tcb-tree/v1\0");
    for (rel, bytes) in files {
        h.update(rel.as_bytes());
        h.update(b"\0");
        h.update(&(bytes.len() as u64).to_be_bytes());
        h.update(&bytes);
        h.update(b"\n");
    }
    Ok(h.finalize().to_hex().to_string())
}

fn collect_rs(base: &Path, cur: &Path, out: &mut BTreeMap<String, Vec<u8>>) -> Result<(), String> {
    let entries =
        std::fs::read_dir(cur).map_err(|e| format!("cannot read dir {}: {e}", cur.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| e.to_string())?;
        let p = entry.path();
        if p.is_dir() {
            collect_rs(base, &p, out)?;
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            let rel = p
                .strip_prefix(base)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            let data =
                std::fs::read(&p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
            out.insert(rel, data);
        }
    }
    Ok(())
}

impl TcbManifest {
    pub fn compute_from_workspace(
        workspace_root: &Path,
        lean_version: &str,
        egglog_worker_version: &str,
        host_leaf_abi: &str,
    ) -> Result<Self, String> {
        let kernel_dir = workspace_root.join("crates/noble-kernel/src");
        let contracts_dir = workspace_root.join("crates/noble-contracts/src");
        let noble_kernel_blake3 = hash_rust_tree(&kernel_dir)?;
        let noble_contracts_blake3 = hash_rust_tree(&contracts_dir)?;

        let mut hl = blake3::Hasher::new();
        hl.update(b"noble-host-leaf-abi/v1\0");
        hl.update(host_leaf_abi.as_bytes());
        let host_leaf_digest = hl.finalize().to_hex().to_string();

        let mut m = Self {
            schema: "noble-tcb-manifest/v1".to_string(),
            noble_kernel_blake3,
            noble_contracts_blake3,
            lean_version: lean_version.to_string(),
            egglog_worker_version: egglog_worker_version.to_string(),
            host_leaf_digest,
            manifest_blake3: String::new(),
        };
        m.manifest_blake3 = m.compute_digest();
        Ok(m)
    }

    pub fn compute_digest(&self) -> String {
        let mut h = blake3::Hasher::new();
        h.update(b"noble-tcb-manifest/v1\0");
        h.update(self.noble_kernel_blake3.as_bytes());
        h.update(b"|");
        h.update(self.noble_contracts_blake3.as_bytes());
        h.update(b"|");
        h.update(self.lean_version.as_bytes());
        h.update(b"|");
        h.update(self.egglog_worker_version.as_bytes());
        h.update(b"|");
        h.update(self.host_leaf_digest.as_bytes());
        h.finalize().to_hex().to_string()
    }

    pub fn verify(&self) -> Result<(), String> {
        if self.schema != "noble-tcb-manifest/v1" {
            return Err(format!("invalid TcbManifest schema `{}`", self.schema));
        }
        let actual = self.compute_digest();
        if actual != self.manifest_blake3 {
            return Err(format!(
                "TcbManifest digest mismatch: expected {}, got {actual}",
                self.manifest_blake3
            ));
        }
        Ok(())
    }
}
