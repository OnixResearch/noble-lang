#![forbid(unsafe_code)]
//! 4-Layer Content-Addressed Store Bridge (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`)
//! for Proved Pure `.nssa` SQLite `.npkg` v3 Artifacts (`ca_store_bridge`).
//!
//! Built directly on Noble's `noble-store-core` 4-layer identity types (`SpecId`, `ContractId`,
//! `AbiId`, `Blake3Hex32`), `noble-verify-core::recipe` alpha-normalized semantic early-cutoff,
//! and `noble-witness-check` live `#![no_std]` `NoStdLeanKernel` CIC replay:
//! 1. **Pinned `(spec_id, contract_id, abi_id)` Lookup & Admission:** Resolves artifacts strictly
//!    by 4-layer cryptographic identity, never mutable package names, re-verifying raw blob
//!    BLAKE3 + `verify_npkg_v3_with_lms_bound` on admission.
//! 2. **Early-Cutoff Cache Hit:** Alpha-renaming or reformatting a `.nssa` callee preserves its
//!    `compute_alpha_canonical_ssa_blake3` -> `(spec_id, contract_id, abi_id)` and resolves
//!    directly from the CA store (`recompiled = false, reproved = false`).
//! 3. **Verified Hot-Swap:** Upgrades an active slot to a faster verified `.npkg` v3 candidate
//!    under identical `(spec_id, contract_id, abi_id)` and non-widening stack bound, rejecting
//!    spoofed `spec_id`, mismatched `contract_id`/`abi_id`, widened stack, or 1-bit tampered
//!    bytes fail-closed.
//! 4. **`noble-content-store/v1` Static-Mirror Export:** Emits `<out_dir>/store/index.json`,
//!    `<out_dir>/store/objects/<artifact_blake3>.json`, and `<out_dir>/store/<artifact_blake3>`
//!    compatible with `https://noble-lang.org/explorer/`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_pack::format::hex_encode;
use noble_store_core::core::{AbiId, Blake3Hex32, ContractId, SpecId};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::recipe::{
    compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff, RecipeLayerIdentity,
    SemanticCutoffDecision,
};
use noble_verify_core::{BaseEnvCheckpoint, OptionBNoStdExprAst};
use serde::{Deserialize, Serialize};

use crate::npkg_vfs_runner::{load_and_verify_npkg_v3_bytes, VerifiedSqliteNpkgV3Handle};
use crate::NpkgSqliteError;

/// Canonical `store/index.json` schema compatible with `tools/site.mjs` and `/explorer/`.
pub const NOBLE_CONTENT_STORE_SCHEMA_V1: &str = "noble-content-store/v1";
/// Canonical per-object schema compatible with `noble-iroh-store export-store-bridge`.
pub const NOBLE_CONTENT_STORE_OBJECT_SCHEMA_V1: &str = "noble-content-store-object/v1";
/// Canonical entry lookup schema compatible with `tools/site.mjs` `/store/<hash>`.
pub const NOBLE_CONTENT_STORE_ENTRY_SCHEMA_V1: &str = "noble-content-store-entry/v1";

pub const E_CA_STORE_SPEC_ID_MISMATCH: &str = "E_CA_STORE_SPEC_ID_MISMATCH";
pub const E_CA_STORE_CONTRACT_OR_ABI_MISMATCH: &str = "E_CA_STORE_CONTRACT_OR_ABI_MISMATCH";
pub const E_CA_STORE_STACK_WIDENED: &str = "E_CA_STORE_STACK_WIDENED";
pub const E_CA_STORE_NOT_IMPROVING: &str = "E_CA_STORE_NOT_IMPROVING";
pub const E_CA_STORE_TAMPERED_BLOB: &str = "E_CA_STORE_TAMPERED_BLOB";
pub const E_CA_STORE_NOT_FOUND: &str = "E_CA_STORE_NOT_FOUND";
pub const E_CA_STORE_UNADMITTED: &str = "E_CA_STORE_UNADMITTED";

fn ca_err(code: &'static str, msg: impl Into<String>) -> NpkgSqliteError {
    NpkgSqliteError::CaStore {
        code,
        message: msg.into(),
    }
}

/// Validated 4-layer store key `(SpecId, ContractId, AbiId)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FourLayerSlotKey {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
}

impl FourLayerSlotKey {
    pub fn parse_hex(
        spec_hex: &str,
        contract_hex: &str,
        abi_hex: &str,
    ) -> Result<Self, NpkgSqliteError> {
        let spec_id = SpecId::parse_hex(spec_hex)
            .map_err(|e| ca_err(E_CA_STORE_SPEC_ID_MISMATCH, format!("invalid spec_id: {e}")))?;
        let contract_id = ContractId::parse_hex(contract_hex).map_err(|e| {
            ca_err(
                E_CA_STORE_CONTRACT_OR_ABI_MISMATCH,
                format!("invalid contract_id: {e}"),
            )
        })?;
        let abi_id = AbiId::parse_hex(abi_hex).map_err(|e| {
            ca_err(
                E_CA_STORE_CONTRACT_OR_ABI_MISMATCH,
                format!("invalid abi_id: {e}"),
            )
        })?;
        Ok(Self {
            spec_id,
            contract_id,
            abi_id,
        })
    }

    fn map_key(&self) -> String {
        format!(
            "{}:{}:{}",
            self.spec_id.to_hex(),
            self.contract_id.to_hex(),
            self.abi_id.to_hex()
        )
    }
}

/// Committed slot entry stored in the local 4-layer CA store.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaStoreSlotEntry {
    pub program_id: String,
    pub export_name: String,
    pub kernel_file: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_blake3: String,
    pub proof_table_blake3: String,
    pub base_closure_blake3: String,
    pub bundle_hash: String,
    pub canonical_ssa_blake3: String,
    pub raw_source_blake3: String,
    pub artifact_len: usize,
    pub stack_bytes: u32,
    pub step_bound: u64,
    pub measured_latency_ns: u64,
    pub verification_tier: String,
    pub spec_verified: bool,
    pub independent_kernel_verified: bool,
    pub provenance_verified: bool,
    pub generation: u64,
    pub previous_artifacts: Vec<String>,
}

/// Metadata attached when publishing a verified `.npkg` v3 artifact into the 4-layer CA store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaPublishMetadata {
    pub program_id: String,
    pub export_name: String,
    pub kernel_file: String,
    pub canonical_ssa_blake3: String,
    pub raw_source_blake3: String,
    pub stack_bytes: u32,
    pub step_bound: u64,
    pub measured_latency_ns: u64,
}

/// Result of early-cutoff resolution against the CA store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CaResolutionOutcome {
    EarlyCutoffCacheHit {
        entry: CaStoreSlotEntry,
        alpha_canonical_blake3: String,
        recompiled: bool,
        reproved: bool,
    },
    CompiledAndAdmitted {
        entry: CaStoreSlotEntry,
        alpha_canonical_blake3: String,
        recompiled: bool,
        reproved: bool,
    },
}

/// Sealed receipt returned after a verified hot-swap upgrades an active CA store slot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HotSwapReceipt {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub previous_artifact_blake3: String,
    pub new_artifact_blake3: String,
    pub previous_latency_ns: u64,
    pub new_latency_ns: u64,
    pub previous_stack_bytes: u32,
    pub new_stack_bytes: u32,
    pub generation: u64,
    pub spec_verified: bool,
    pub independent_kernel_verified: bool,
}

/// Summary returned after exporting a `noble-content-store/v1` directory compatible with `/explorer/`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportedContentStoreSummary {
    pub schema: String,
    pub item_count: usize,
    pub index_path: PathBuf,
    pub index_blake3: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct CaStoreIndexFile {
    schema: String,
    slots: BTreeMap<String, CaStoreSlotEntry>,
}

/// Local 4-layer Content-Addressed Store keyed by `(spec_id, contract_id, abi_id, artifact_blake3)`.
pub struct SqliteCaStore {
    root_dir: PathBuf,
    blobs_dir: PathBuf,
    index_path: PathBuf,
    index: CaStoreIndexFile,
}

impl SqliteCaStore {
    /// Open or initialize a local 4-layer CA store directory.
    pub fn open(root_dir: &Path) -> Result<Self, NpkgSqliteError> {
        let blobs_dir = root_dir.join("blobs");
        let slots_dir = root_dir.join("slots");
        fs::create_dir_all(&blobs_dir).map_err(|e| {
            NpkgSqliteError::Io(format!("create CA blobs dir `{}`: {e}", blobs_dir.display()))
        })?;
        fs::create_dir_all(&slots_dir).map_err(|e| {
            NpkgSqliteError::Io(format!("create CA slots dir `{}`: {e}", slots_dir.display()))
        })?;
        let index_path = slots_dir.join("index.json");
        let index = if index_path.is_file() {
            let raw = fs::read_to_string(&index_path).map_err(|e| {
                NpkgSqliteError::Io(format!("read CA index `{}`: {e}", index_path.display()))
            })?;
            serde_json::from_str(&raw).map_err(|e| {
                ca_err(
                    E_CA_STORE_TAMPERED_BLOB,
                    format!("invalid CA store index JSON: {e}"),
                )
            })?
        } else {
            CaStoreIndexFile {
                schema: "noble-sqlite-ca-store-index/v1".to_string(),
                slots: BTreeMap::new(),
            }
        };
        Ok(Self {
            root_dir: root_dir.to_path_buf(),
            blobs_dir,
            index_path,
            index,
        })
    }

    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }

    pub fn slot_count(&self) -> usize {
        self.index.slots.len()
    }

    fn persist_index(&self) -> Result<(), NpkgSqliteError> {
        let tmp_path = self.index_path.with_extension("json.tmp");
        let bytes = serde_json::to_vec_pretty(&self.index)
            .map_err(|e| NpkgSqliteError::Io(format!("serialize CA index: {e}")))?;
        fs::write(&tmp_path, bytes)
            .map_err(|e| NpkgSqliteError::Io(format!("write CA index tmp: {e}")))?;
        fs::rename(&tmp_path, &self.index_path)
            .map_err(|e| NpkgSqliteError::Io(format!("atomic rename CA index: {e}")))?;
        Ok(())
    }

    fn blob_path(&self, artifact_blake3: &str) -> PathBuf {
        self.blobs_dir.join(format!("{artifact_blake3}.npkg"))
    }

    /// Publish a live `NoStdLeanKernel`-verified `.npkg` v3 artifact into the 4-layer CA store.
    pub fn publish_verified_npkg_v3(
        &mut self,
        npkg_bytes: &[u8],
        handle: &VerifiedSqliteNpkgV3Handle,
        meta: &CaPublishMetadata,
    ) -> Result<CaStoreSlotEntry, NpkgSqliteError> {
        if !handle.statement_bound() || !handle.witness().live_replayed() {
            return Err(ca_err(
                E_CA_STORE_UNADMITTED,
                "cannot publish an artifact without statement-bound live replay into the 4-layer CA store",
            ));
        }
        let actual_npkg_b3 = Blake3Hex32::of_bytes(npkg_bytes);
        let actual_npkg_hex = actual_npkg_b3.to_hex();
        if actual_npkg_hex != handle.npkg_blake3() {
            return Err(ca_err(
                E_CA_STORE_TAMPERED_BLOB,
                format!(
                    "raw .npkg bytes digest `{actual_npkg_hex}` != verified handle digest `{}`",
                    handle.npkg_blake3()
                ),
            ));
        }

        let key = FourLayerSlotKey::parse_hex(
            handle.spec_id(),
            handle.contract_id(),
            handle.abi_id(),
        )?;

        let blob_path = self.blob_path(&actual_npkg_hex);
        let tmp_blob = blob_path.with_extension("npkg.tmp");
        fs::write(&tmp_blob, npkg_bytes)
            .map_err(|e| NpkgSqliteError::Io(format!("write CA blob: {e}")))?;
        fs::rename(&tmp_blob, &blob_path)
            .map_err(|e| NpkgSqliteError::Io(format!("atomic rename CA blob: {e}")))?;

        let bundle_hash = compute_bundle_hash(
            &key,
            &actual_npkg_hex,
            handle.proof_table_blake3(),
            handle.base_closure_blake3(),
        );

        let entry = CaStoreSlotEntry {
            program_id: meta.program_id.clone(),
            export_name: meta.export_name.clone(),
            kernel_file: meta.kernel_file.clone(),
            spec_id: key.spec_id.to_hex(),
            contract_id: key.contract_id.to_hex(),
            abi_id: key.abi_id.to_hex(),
            artifact_blake3: actual_npkg_hex,
            exec_text_blake3: handle.exec_text_blake3().to_string(),
            proof_table_blake3: handle.proof_table_blake3().to_string(),
            base_closure_blake3: handle.base_closure_blake3().to_string(),
            bundle_hash,
            canonical_ssa_blake3: meta.canonical_ssa_blake3.clone(),
            raw_source_blake3: meta.raw_source_blake3.clone(),
            artifact_len: npkg_bytes.len(),
            stack_bytes: meta.stack_bytes,
            step_bound: meta.step_bound,
            measured_latency_ns: meta.measured_latency_ns,
            verification_tier: "T1_NATIVE_BYTES".to_string(),
            spec_verified: handle.spec_verified(),
            independent_kernel_verified: handle.independent_kernel_verified(),
            provenance_verified: true,
            generation: 1,
            previous_artifacts: Vec::new(),
        };

        self.index.slots.insert(key.map_key(), entry.clone());
        self.persist_index()?;
        Ok(entry)
    }

    /// Look up a slot strictly by pinned `(spec_id, contract_id, abi_id)`, single-read the
    /// content-addressed `.npkg` v3 blob, check its BLAKE3, and re-verify it through
    /// `verify_npkg_v3_with_lms_bound` (`NoStdLeanKernel` CIC replay)!
    pub fn resolve_pinned_and_verify(
        &self,
        key: &FourLayerSlotKey,
        lms_pubkey: &LmsPublicKey,
        lms_signature: &LmsSignature,
        base_checkpoint: &BaseEnvCheckpoint,
        expected_statements: Option<&BTreeMap<(String, String), OptionBNoStdExprAst>>,
    ) -> Result<(CaStoreSlotEntry, VerifiedSqliteNpkgV3Handle), NpkgSqliteError> {
        let Some(entry) = self.index.slots.get(&key.map_key()) else {
            return Err(ca_err(
                E_CA_STORE_NOT_FOUND,
                format!(
                    "no admitted slot for (spec_id={}, contract_id={}, abi_id={})",
                    key.spec_id.to_hex(),
                    key.contract_id.to_hex(),
                    key.abi_id.to_hex()
                ),
            ));
        };

        // Single-read snapshot from disk (Invariant #12: zero TOCTOU double-read!).
        let blob_path = self.blob_path(&entry.artifact_blake3);
        let raw_bytes = fs::read(&blob_path).map_err(|e| {
            ca_err(
                E_CA_STORE_TAMPERED_BLOB,
                format!("missing CA blob `{}`: {e}", blob_path.display()),
            )
        })?;
        let actual_hex = hex_encode(blake3::hash(&raw_bytes).as_bytes());
        if actual_hex != entry.artifact_blake3 {
            return Err(ca_err(
                E_CA_STORE_TAMPERED_BLOB,
                format!(
                    "CA blob `{}` digest mismatch (expected {}, actual {})",
                    blob_path.display(),
                    entry.artifact_blake3,
                    actual_hex
                ),
            ));
        }

        let handle = load_and_verify_npkg_v3_bytes(
            &raw_bytes,
            lms_pubkey,
            lms_signature,
            base_checkpoint,
            expected_statements,
        )?;
        if handle.spec_id() != key.spec_id.to_hex() {
            return Err(ca_err(
                E_CA_STORE_SPEC_ID_MISMATCH,
                format!(
                    "resolved artifact spec_id `{}` != pinned `{}`",
                    handle.spec_id(),
                    key.spec_id.to_hex()
                ),
            ));
        }
        if handle.contract_id() != key.contract_id.to_hex()
            || handle.abi_id() != key.abi_id.to_hex()
        {
            return Err(ca_err(
                E_CA_STORE_CONTRACT_OR_ABI_MISMATCH,
                "resolved artifact contract_id or abi_id disagrees with pinned key",
            ));
        }
        Ok((entry.clone(), handle))
    }

    /// Resolve an `.nssa` source using Noble's alpha-normalized semantic early-cutoff
    /// (`compute_alpha_canonical_ssa_blake3` + `evaluate_semantic_early_cutoff`).
    ///
    /// If an unchanged or alpha-renamed `.nssa` source produces the exact same
    /// `(spec_id, contract_id, abi_id)` already admitted in this CA store, returns
    /// `EarlyCutoffCacheHit { recompiled: false, reproved: false }` without calling `build_fn`!
    pub fn resolve_or_build_with_early_cutoff<F>(
        &mut self,
        nssa_source: &str,
        derive_ids: impl Fn(&str) -> (String, String, String),
        build_fn: F,
    ) -> Result<CaResolutionOutcome, NpkgSqliteError>
    where
        F: FnOnce(&str) -> Result<(Vec<u8>, VerifiedSqliteNpkgV3Handle, CaPublishMetadata), NpkgSqliteError>,
    {
        let alpha_canonical = compute_alpha_canonical_ssa_blake3(nssa_source);
        let (spec_id, contract_id, abi_id) = derive_ids(&alpha_canonical);
        let key = FourLayerSlotKey::parse_hex(&spec_id, &contract_id, &abi_id)?;

        if let Some(existing) = self.index.slots.get(&key.map_key()).cloned() {
            let old_layer = RecipeLayerIdentity {
                canonical_ssa_blake3: existing.canonical_ssa_blake3.clone(),
                contract_id: existing.contract_id.clone(),
                abi_id: existing.abi_id.clone(),
            };
            let new_layer = RecipeLayerIdentity {
                canonical_ssa_blake3: alpha_canonical.clone(),
                contract_id: key.contract_id.to_hex(),
                abi_id: key.abi_id.to_hex(),
            };
            let decision = evaluate_semantic_early_cutoff(&old_layer, &new_layer).map_err(|e| {
                ca_err(
                    E_CA_STORE_CONTRACT_OR_ABI_MISMATCH,
                    format!("early-cutoff evaluation failed: {e}"),
                )
            })?;
            let is_alpha_skip_all = match decision {
                SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
                    canonical_ssa_blake3: _,
                } => true,
                SemanticCutoffDecision::ContractPreservedReuseCallers {
                    contract_id: _,
                    abi_id: _,
                }
                | SemanticCutoffDecision::ContractPreservedNewAbi {
                    contract_id: _,
                    old_abi_id: _,
                    new_abi_id: _,
                }
                | SemanticCutoffDecision::FullReverifyRequired { reason: _ } => false,
            };
            if is_alpha_skip_all {
                // Verify on-disk blob integrity before serving the cache hit!
                let blob_path = self.blob_path(&existing.artifact_blake3);
                let raw = fs::read(&blob_path).map_err(|e| {
                    ca_err(
                        E_CA_STORE_TAMPERED_BLOB,
                        format!("cached blob missing: {e}"),
                    )
                })?;
                if hex_encode(blake3::hash(&raw).as_bytes()) != existing.artifact_blake3 {
                    return Err(ca_err(
                        E_CA_STORE_TAMPERED_BLOB,
                        "cached blob BLAKE3 corrupted on disk",
                    ));
                }
                return Ok(CaResolutionOutcome::EarlyCutoffCacheHit {
                    entry: existing,
                    alpha_canonical_blake3: alpha_canonical,
                    recompiled: false,
                    reproved: false,
                });
            }
        }

        let (npkg_bytes, handle, meta) = build_fn(&alpha_canonical)?;
        let entry = self.publish_verified_npkg_v3(&npkg_bytes, &handle, &meta)?;
        Ok(CaResolutionOutcome::CompiledAndAdmitted {
            entry,
            alpha_canonical_blake3: alpha_canonical,
            recompiled: true,
            reproved: true,
        })
    }
}

/// Input bundle for a verified hot-swap candidate under a pinned `(spec_id, contract_id, abi_id)`.
pub struct HotSwapCandidateRequest<'a> {
    pub pinned_spec_id: &'a str,
    pub pinned_contract_id: &'a str,
    pub pinned_abi_id: &'a str,
    pub candidate_npkg_bytes: &'a [u8],
    pub lms_pubkey: &'a LmsPublicKey,
    pub lms_signature: &'a LmsSignature,
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_statements: Option<&'a BTreeMap<(String, String), OptionBNoStdExprAst>>,
    pub candidate_stack_bytes: u32,
    pub candidate_latency_ns: u64,
}

impl SqliteCaStore {
    /// Verified hot-swap of an active CA store slot with a faster verified `.npkg` v3 candidate
    /// sharing the EXACT same `(spec_id, contract_id, abi_id)` and non-widening stack bound.
    ///
    /// Fails closed on:
    /// - tampered candidate bytes, invalid NLD1, invalid LMS signature, or unbound statement;
    /// - spoofed `spec_id` (`E_CA_STORE_SPEC_ID_MISMATCH`);
    /// - mismatched `contract_id` or `abi_id` (`E_CA_STORE_CONTRACT_OR_ABI_MISMATCH`);
    /// - widened stack bound (`E_CA_STORE_STACK_WIDENED`);
    /// - non-improving candidate (`E_CA_STORE_NOT_IMPROVING`).
    pub fn hot_swap_verified_candidate(
        &mut self,
        req: &HotSwapCandidateRequest<'_>,
    ) -> Result<HotSwapReceipt, NpkgSqliteError> {
        let HotSwapCandidateRequest {
            pinned_spec_id,
            pinned_contract_id,
            pinned_abi_id,
            candidate_npkg_bytes,
            lms_pubkey,
            lms_signature,
            base_checkpoint,
            expected_statements,
            candidate_stack_bytes,
            candidate_latency_ns,
        } = *req;
        let key = FourLayerSlotKey::parse_hex(pinned_spec_id, pinned_contract_id, pinned_abi_id)?;
        let Some(incumbent) = self.index.slots.get(&key.map_key()).cloned() else {
            return Err(ca_err(
                E_CA_STORE_NOT_FOUND,
                "cannot hot-swap non-existent CA store slot",
            ));
        };

        // 1. Live `#![no_std]` NoStdLeanKernel CIC replay + SP 800-208 LMS authentication FIRST!
        let cand_handle = load_and_verify_npkg_v3_bytes(
            candidate_npkg_bytes,
            lms_pubkey,
            lms_signature,
            base_checkpoint,
            expected_statements,
        )?;

        // 2. Enforce exact 4-layer identity parity (reject spoofed spec_id/contract_id/abi_id!).
        if cand_handle.spec_id() != incumbent.spec_id {
            return Err(ca_err(
                E_CA_STORE_SPEC_ID_MISMATCH,
                format!(
                    "hot-swap candidate spec_id `{}` != incumbent `{}`",
                    cand_handle.spec_id(),
                    incumbent.spec_id
                ),
            ));
        }
        if cand_handle.contract_id() != incumbent.contract_id
            || cand_handle.abi_id() != incumbent.abi_id
        {
            return Err(ca_err(
                E_CA_STORE_CONTRACT_OR_ABI_MISMATCH,
                "hot-swap candidate contract_id or abi_id disagrees with incumbent",
            ));
        }

        // 3. Enforce non-widening stack bound (monotone caller preservation).
        if candidate_stack_bytes > incumbent.stack_bytes {
            return Err(ca_err(
                E_CA_STORE_STACK_WIDENED,
                format!(
                    "hot-swap candidate stack {} B exceeds incumbent {} B",
                    candidate_stack_bytes, incumbent.stack_bytes
                ),
            ));
        }

        // 4. Require strictly better measured latency or smaller artifact size.
        let faster = candidate_latency_ns < incumbent.measured_latency_ns;
        let smaller = candidate_npkg_bytes.len() < incumbent.artifact_len;
        if !faster && !smaller {
            return Err(ca_err(
                E_CA_STORE_NOT_IMPROVING,
                format!(
                    "hot-swap candidate ({} ns, {} B) does not strictly improve on incumbent ({} ns, {} B)",
                    candidate_latency_ns,
                    candidate_npkg_bytes.len(),
                    incumbent.measured_latency_ns,
                    incumbent.artifact_len
                ),
            ));
        }

        // 5. Persist new content-addressed blob atomically and advance monotonic generation.
        let new_art_b3 = cand_handle.npkg_blake3().to_string();
        let blob_path = self.blob_path(&new_art_b3);
        let tmp_blob = blob_path.with_extension("npkg.tmp");
        fs::write(&tmp_blob, candidate_npkg_bytes)
            .map_err(|e| NpkgSqliteError::Io(format!("write hot-swap CA blob: {e}")))?;
        fs::rename(&tmp_blob, &blob_path)
            .map_err(|e| NpkgSqliteError::Io(format!("atomic rename hot-swap CA blob: {e}")))?;

        let new_gen = incumbent.generation.saturating_add(1);
        let mut prev_hist = incumbent.previous_artifacts.clone();
        prev_hist.push(incumbent.artifact_blake3.clone());

        let new_bundle_hash = compute_bundle_hash(
            &key,
            &new_art_b3,
            cand_handle.proof_table_blake3(),
            cand_handle.base_closure_blake3(),
        );

        let promoted = CaStoreSlotEntry {
            program_id: incumbent.program_id,
            export_name: incumbent.export_name,
            kernel_file: incumbent.kernel_file,
            spec_id: incumbent.spec_id.clone(),
            contract_id: incumbent.contract_id.clone(),
            abi_id: incumbent.abi_id.clone(),
            artifact_blake3: new_art_b3.clone(),
            exec_text_blake3: cand_handle.exec_text_blake3().to_string(),
            proof_table_blake3: cand_handle.proof_table_blake3().to_string(),
            base_closure_blake3: cand_handle.base_closure_blake3().to_string(),
            bundle_hash: new_bundle_hash,
            canonical_ssa_blake3: incumbent.canonical_ssa_blake3,
            raw_source_blake3: incumbent.raw_source_blake3,
            artifact_len: candidate_npkg_bytes.len(),
            stack_bytes: candidate_stack_bytes,
            step_bound: incumbent.step_bound,
            measured_latency_ns: candidate_latency_ns,
            verification_tier: "T1_NATIVE_BYTES".to_string(),
            spec_verified: cand_handle.spec_verified(),
            independent_kernel_verified: cand_handle.independent_kernel_verified(),
            provenance_verified: true,
            generation: new_gen,
            previous_artifacts: prev_hist,
        };

        self.index.slots.insert(key.map_key(), promoted);
        self.persist_index()?;

        Ok(HotSwapReceipt {
            spec_id: incumbent.spec_id,
            contract_id: incumbent.contract_id,
            abi_id: incumbent.abi_id,
            previous_artifact_blake3: incumbent.artifact_blake3,
            new_artifact_blake3: new_art_b3,
            previous_latency_ns: incumbent.measured_latency_ns,
            new_latency_ns: candidate_latency_ns,
            previous_stack_bytes: incumbent.stack_bytes,
            new_stack_bytes: candidate_stack_bytes,
            generation: new_gen,
            spec_verified: cand_handle.spec_verified(),
            independent_kernel_verified: cand_handle.independent_kernel_verified(),
        })
    }

    /// Export a deterministic `noble-content-store/v1` static-mirror directory
    /// (`<out_dir>/store/index.json`, `<out_dir>/store/objects/<artifact_blake3>.json`,
    /// `<out_dir>/store/<artifact_blake3>`) compatible with `https://noble-lang.org/explorer/`.
    ///
    /// Recomputes EVERY blob's BLAKE3 from disk BEFORE writing a single output file,
    /// failing closed with `E_CA_STORE_TAMPERED_BLOB` on any corruption!
    pub fn export_noble_content_store_v1(
        &self,
        out_dir: &Path,
    ) -> Result<ExportedContentStoreSummary, NpkgSqliteError> {
        let mut sorted_entries: Vec<&CaStoreSlotEntry> = self.index.slots.values().collect();
        sorted_entries.sort_by(|a, b| {
            (
                a.spec_id.as_str(),
                a.contract_id.as_str(),
                a.abi_id.as_str(),
                a.artifact_blake3.as_str(),
            )
                .cmp(&(
                    b.spec_id.as_str(),
                    b.contract_id.as_str(),
                    b.abi_id.as_str(),
                    b.artifact_blake3.as_str(),
                ))
        });

        // Pre-verify 100% of on-disk blobs BEFORE writing any export files!
        for entry in &sorted_entries {
            // Slots enter only through the statement-bound live-replay gate
            // (`provenance_verified`); `spec_verified` is exported as recorded (audit C1/C2).
            if !entry.provenance_verified {
                return Err(ca_err(
                    E_CA_STORE_UNADMITTED,
                    format!(
                        "refusing to export unreplayed slot `{}` into noble-content-store/v1",
                        entry.artifact_blake3
                    ),
                ));
            }
            let blob_path = self.blob_path(&entry.artifact_blake3);
            let raw = fs::read(&blob_path).map_err(|e| {
                ca_err(
                    E_CA_STORE_TAMPERED_BLOB,
                    format!("missing blob `{}` during export: {e}", blob_path.display()),
                )
            })?;
            let actual = hex_encode(blake3::hash(&raw).as_bytes());
            if actual != entry.artifact_blake3 {
                return Err(ca_err(
                    E_CA_STORE_TAMPERED_BLOB,
                    format!(
                        "blob `{}` tampered on disk (expected {}, actual {})",
                        blob_path.display(),
                        entry.artifact_blake3,
                        actual
                    ),
                ));
            }
        }

        let store_dir = out_dir.join("store");
        let objects_dir = store_dir.join("objects");
        fs::create_dir_all(&objects_dir).map_err(|e| {
            NpkgSqliteError::Io(format!(
                "create store objects dir `{}`: {e}",
                objects_dir.display()
            ))
        })?;

        let mut items = Vec::with_capacity(sorted_entries.len());
        for entry in &sorted_entries {
            let CaStoreSlotEntry {
                program_id,
                export_name,
                kernel_file,
                spec_id,
                contract_id,
                abi_id,
                artifact_blake3,
                exec_text_blake3,
                proof_table_blake3,
                base_closure_blake3,
                bundle_hash,
                canonical_ssa_blake3,
                raw_source_blake3,
                artifact_len,
                stack_bytes,
                step_bound,
                measured_latency_ns,
                verification_tier,
                spec_verified,
                independent_kernel_verified,
                provenance_verified,
                generation,
                previous_artifacts,
            } = *entry;

            let obj_json = serde_json::json!({
                "schema": NOBLE_CONTENT_STORE_OBJECT_SCHEMA_V1,
                "programId": program_id,
                "exportName": export_name,
                "kernelFile": kernel_file,
                "spec_id": spec_id,
                "contract_id": contract_id,
                "abi_id": abi_id,
                "artifact_blake3": artifact_blake3,
                "exec_text_blake3": exec_text_blake3,
                "proof_table_blake3": proof_table_blake3,
                "base_closure_blake3": base_closure_blake3,
                "bundle_hash": bundle_hash,
                "canonicalBlake3": canonical_ssa_blake3,
                "rawSourceBlake3": raw_source_blake3,
                "artifact_len": artifact_len,
                "stack_bytes": stack_bytes,
                "step_bound": step_bound,
                "measured_latency_ns": measured_latency_ns,
                "verification_tier": verification_tier,
                "spec_verified": spec_verified,
                "independent_kernel_verified": independent_kernel_verified,
                "provenance_verified": provenance_verified,
                "generation": generation,
                "previous_artifacts": previous_artifacts,
            });
            let obj_bytes = serde_json::to_vec_pretty(&obj_json)
                .map_err(|e| NpkgSqliteError::Io(format!("serialize object JSON: {e}")))?;
            fs::write(objects_dir.join(format!("{artifact_blake3}.json")), &obj_bytes)
                .map_err(|e| NpkgSqliteError::Io(format!("write store object JSON: {e}")))?;

            let entry_json = serde_json::json!({
                "schema": NOBLE_CONTENT_STORE_ENTRY_SCHEMA_V1,
                "hash": artifact_blake3,
                "matchKind": "artifact_npkg_v3",
                "programId": program_id,
                "kernelFile": kernel_file,
                "exportName": export_name,
                "canonicalBlake3": canonical_ssa_blake3,
                "rawSourceBlake3": raw_source_blake3,
                "spec_id": spec_id,
                "contract_id": contract_id,
                "abi_id": abi_id,
                "artifact_blake3": artifact_blake3,
                "bundle_hash": bundle_hash,
                "artifact_len": artifact_len,
                "stack_bytes": stack_bytes,
                "step_bound": step_bound,
                "verification_tier": verification_tier,
                "spec_verified": spec_verified,
                "independent_kernel_verified": independent_kernel_verified,
                "provenance_verified": provenance_verified,
            });
            let entry_bytes = serde_json::to_vec_pretty(&entry_json)
                .map_err(|e| NpkgSqliteError::Io(format!("serialize store entry JSON: {e}")))?;
            fs::write(store_dir.join(artifact_blake3), &entry_bytes)
                .map_err(|e| NpkgSqliteError::Io(format!("write store/<hash> JSON: {e}")))?;

            items.push(serde_json::json!({
                "programId": program_id,
                "kernelFile": kernel_file,
                "exportName": export_name,
                "canonicalBlake3": canonical_ssa_blake3,
                "rawSourceBlake3": raw_source_blake3,
                "spec_id": spec_id,
                "contract_id": contract_id,
                "abi_id": abi_id,
                "artifact_blake3": artifact_blake3,
                "bundle_hash": bundle_hash,
                "artifact_len": artifact_len,
                "stack_bytes": stack_bytes,
                "step_bound": step_bound,
                "verification_tier": verification_tier,
                "spec_verified": spec_verified,
                "independent_kernel_verified": independent_kernel_verified,
                "provenance_verified": provenance_verified,
                "generation": generation,
            }));
        }

        let index_json = serde_json::json!({
            "schema": NOBLE_CONTENT_STORE_SCHEMA_V1,
            "count": items.len(),
            "items": items,
        });
        let index_bytes = serde_json::to_vec_pretty(&index_json)
            .map_err(|e| NpkgSqliteError::Io(format!("serialize store/index.json: {e}")))?;
        let index_path = store_dir.join("index.json");
        fs::write(&index_path, &index_bytes)
            .map_err(|e| NpkgSqliteError::Io(format!("write store/index.json: {e}")))?;

        Ok(ExportedContentStoreSummary {
            schema: NOBLE_CONTENT_STORE_SCHEMA_V1.to_string(),
            item_count: sorted_entries.len(),
            index_path,
            index_blake3: hex_encode(blake3::hash(&index_bytes).as_bytes()),
        })
    }
}

fn compute_bundle_hash(
    key: &FourLayerSlotKey,
    artifact_blake3: &str,
    proof_table_blake3: &str,
    base_closure_blake3: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-sqlite-ca-bundle/v1\0");
    let spec_hex = key.spec_id.to_hex();
    let contract_hex = key.contract_id.to_hex();
    let abi_hex = key.abi_id.to_hex();
    for s in [
        spec_hex.as_str(),
        contract_hex.as_str(),
        abi_hex.as_str(),
        artifact_blake3,
        proof_table_blake3,
        base_closure_blake3,
    ] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    hex_encode(h.finalize().as_bytes())
}
