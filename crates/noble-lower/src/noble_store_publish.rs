//! Native Content-Addressed Noble Store (`noble-store-core`) Publisher, Composable
//! Hash-Chained Function DAG Builder & Hostile-Store Verifier for the Universal 3-Target
//! (SPIR-V 1.5 + Metal 3.1 + Blackwell PTX 8.8) `.npkg` v3 Bundle.
//!
//! Uses `noble_store_core::mantle_adapter::MantleFsStore` (`MantleStoreBackend::Snix`) with
//! zero TCB growth (zero modifications to `noble-store-core`):
//! - Every bundle artifact (`.npkg` v3, 3× `NFAT` v3, LMS pubkey/sig, meaning pins, Lean 4.35 GPU
//!   VC certificate) is stored as an exact 2-entry hardened castore envelope at
//!   `mantle/castore/<64-hex>/{content, node.postcard}`.
//! - The Lean 4.35 `base_checkpoint.ndjson` is stored via `put_chunked_blob_verified` as
//!   newline-aligned 64 KiB deduplicated castore chunks + manifest root.
//! - **Per-Function Content-Addressed Store Objects (`fn_catalog`):** every individual compiled
//!   GPU kernel (`53` SPIR-V + `53` Metal 3.1 + `53` Blackwell PTX 8.8 = `159` functions) is
//!   published as its own standalone `mantle/castore/<64-hex>` envelope with a stable
//!   `contract_blake3` interface digest, enabling per-function deduplication across waves/models
//!   and single-kernel leaf hot-swap without re-storing unchanged kernels.
//! - **Composable Hash-Chained Function DAGs (`fn_chains`):** canonical execution pipelines
//!   (`decode_step`, `batch_decode_step`, `stream_prefill_chunk`, `mla_disagg_step`) per target
//!   compose individual store function hashes into a step-by-step domain-separated BLAKE3 hash
//!   chain (`H_0 -> H_1 -> ... -> H_N = chain_tip_blake3`), published as content-addressed
//!   castore DAG objects and re-verified from scratch on every hostile-store load.
//! - The root manifest `noble_store_manifest.json` (`v2`) is self-authenticated by a
//!   domain-separated `manifest_blake3` digest over every artifact, function node, and chain ref.
//!
//! Security boundary: Storage in the Noble Store NEVER grants execution admission; consumers
//! MUST treat the store as hostile, verify every castore envelope + function node + hash chain
//! from scratch, and replay full Lean 4.35 CIC + SP 800-208 LMS + `NFAT` v3 digest admission.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend,
};
use serde::{Deserialize, Serialize};

/// Schema tag for the Universal 3-Target GPU Noble Store manifest (`v2`: artifacts + 159
/// per-function castore nodes + 12 composable hash-chained function DAGs).
pub const NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V2: &str =
    "noble-universal-gpu-store-manifest/v2";
/// Legacy schema tag kept for reference.
pub const NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V1: &str =
    "noble-universal-gpu-store-manifest/v1";
/// Domain separator for `NobleUniversalGpuStoreManifest::manifest_blake3` (`v2`).
const NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_DOMAIN_V2: &str =
    "noble-universal-gpu-store-manifest-digest/v2";
/// Domain separator for stable per-function interface contract hash (`c_new ⊑ c_old` hot-swap key).
const NOBLE_STORE_FN_CONTRACT_DOMAIN_V1: &str = "noble-store-fn-contract/v1";
/// Schema tag for a serialized content-addressed composable hash-chained function DAG object.
pub const NOBLE_STORE_FN_CHAIN_SCHEMA_V2: &str = "noble-store-fn-chain/v2";
/// Domain separator for hash-chain genesis digest `H_0`.
const NOBLE_STORE_FN_CHAIN_GENESIS_DOMAIN_V2: &str = "noble-store-fn-chain-genesis/v2";
/// Domain separator for each hash-chain link `H_{k+1}`.
const NOBLE_STORE_FN_CHAIN_STEP_DOMAIN_V2: &str = "noble-store-fn-chain-step/v2";
/// Domain separator for NSSA-IR compositional fusion provenance key `BLAKE3(f_hash || g_hash)`.
const NOBLE_STORE_FN_FUSION_DOMAIN_V1: &str = "noble-nssa-fusion/v1";
/// Default logical prefix inside `MantleFsStore`.
pub const NOBLE_UNIVERSAL_GPU_LOGICAL_PREFIX: &str = "/noble/universal-gpu/v3";
/// Default trust policy ID inside `MantleFsStore`.
pub const NOBLE_UNIVERSAL_GPU_TRUST_POLICY_ID: &str = "noble-hostile-store-reverify-v1";
/// Default owner scope inside `MantleFsStore`.
pub const NOBLE_UNIVERSAL_GPU_OWNER_SCOPE: &str = "noble-universal-gpu-publisher";

pub const NOBLE_INDEX_CONTRACT_SCHEMA_V1: &str = "noble-index-contract/v1";
pub const NOBLE_INDEX_BY_KEY_SCHEMA_V1: &str = "noble-index-by-key/v1";
pub const NOBLE_INDEX_RECIPE_SCHEMA_V1: &str = "noble-index-recipe/v1";
pub const NOBLE_INDEX_SLOT_SCHEMA_V1: &str = "noble-index-slot/v1";
pub const NOBLE_MANTLE_OUTPUT_SCHEMA_V1: &str = "noble-mantle-output/v1";
pub const UNIVERSAL_GPU_SLOT_ID: &str = "universal-gpu-v3";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleIndexContractRecord {
    pub schema: String,
    pub contract_blake3: String,
    pub fn_id: String,
    pub target: String,
    pub arch_id: u32,
    pub spirv_arch_id: u32,
    pub entry_name: String,
    pub castore_root: String,
    pub fn_blake3: String,
    pub byte_len: u64,
    pub record_blake3: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleIndexByKeyRecord {
    pub schema: String,
    pub key: String,
    pub fn_id: String,
    pub contract_blake3: String,
    pub castore_root: String,
    pub fn_blake3: String,
    pub record_blake3: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleIndexRecipeRecord {
    pub schema: String,
    pub recipe_id: String,
    pub manifest_blake3: String,
    pub npkg_blake3: String,
    pub spirv_nfat_blake3: String,
    pub metal_nfat_blake3: String,
    pub ptx_nfat_blake3: String,
    pub gpu_vcgen_lean_cert_blake3: String,
    pub fn_nodes_total: usize,
    pub fn_chains_total: usize,
    pub fn_fusions_total: usize,
    pub recipe_blake3: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleIndexSlotRecord {
    pub schema: String,
    pub slot_id: String,
    pub manifest_blake3: String,
    pub recipe_blake3: String,
    pub npkg_blake3: String,
    pub spirv_nfat_blake3: String,
    pub metal_nfat_blake3: String,
    pub ptx_nfat_blake3: String,
    pub slot_blake3: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleMantleOutputRecord {
    pub schema: String,
    pub output_id: String,
    pub manifest_blake3: String,
    pub recipe_blake3: String,
    pub slot_blake3: String,
    pub total_logical_bytes: u64,
    pub output_blake3: String,
}

fn write_atomic_json(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("mkdir `{}`: {e}", parent.display()))?;
    }
    let tmp = path.with_extension("json.tmp");
    fs::write(&tmp, bytes).map_err(|e| format!("write `{}`: {e}", tmp.display()))?;
    fs::rename(&tmp, path).map_err(|e| format!("rename `{}` -> `{}`: {e}", tmp.display(), path.display()))
}

fn compute_index_contract_blake3(r: &NobleIndexContractRecord) -> String {
    let mut h = blake3::Hasher::new();
    hash_str_field(&mut h, NOBLE_INDEX_CONTRACT_SCHEMA_V1);
    hash_str_field(&mut h, &r.contract_blake3);
    hash_str_field(&mut h, &r.fn_id);
    hash_str_field(&mut h, &r.target);
    h.update(&r.arch_id.to_le_bytes());
    h.update(&r.spirv_arch_id.to_le_bytes());
    hash_str_field(&mut h, &r.entry_name);
    hash_str_field(&mut h, &r.castore_root);
    hash_str_field(&mut h, &r.fn_blake3);
    h.update(&r.byte_len.to_le_bytes());
    h.finalize().to_hex().to_string()
}

fn compute_index_by_key_blake3(r: &NobleIndexByKeyRecord) -> String {
    let mut h = blake3::Hasher::new();
    hash_str_field(&mut h, NOBLE_INDEX_BY_KEY_SCHEMA_V1);
    hash_str_field(&mut h, &r.key);
    hash_str_field(&mut h, &r.fn_id);
    hash_str_field(&mut h, &r.contract_blake3);
    hash_str_field(&mut h, &r.castore_root);
    hash_str_field(&mut h, &r.fn_blake3);
    h.finalize().to_hex().to_string()
}

fn compute_index_recipe_blake3(r: &NobleIndexRecipeRecord) -> String {
    let mut h = blake3::Hasher::new();
    hash_str_field(&mut h, NOBLE_INDEX_RECIPE_SCHEMA_V1);
    hash_str_field(&mut h, &r.recipe_id);
    hash_str_field(&mut h, &r.manifest_blake3);
    hash_str_field(&mut h, &r.npkg_blake3);
    hash_str_field(&mut h, &r.spirv_nfat_blake3);
    hash_str_field(&mut h, &r.metal_nfat_blake3);
    hash_str_field(&mut h, &r.ptx_nfat_blake3);
    hash_str_field(&mut h, &r.gpu_vcgen_lean_cert_blake3);
    h.update(&(r.fn_nodes_total as u64).to_le_bytes());
    h.update(&(r.fn_chains_total as u64).to_le_bytes());
    h.update(&(r.fn_fusions_total as u64).to_le_bytes());
    h.finalize().to_hex().to_string()
}

fn compute_index_slot_blake3(r: &NobleIndexSlotRecord) -> String {
    let mut h = blake3::Hasher::new();
    hash_str_field(&mut h, NOBLE_INDEX_SLOT_SCHEMA_V1);
    hash_str_field(&mut h, &r.slot_id);
    hash_str_field(&mut h, &r.manifest_blake3);
    hash_str_field(&mut h, &r.recipe_blake3);
    hash_str_field(&mut h, &r.npkg_blake3);
    hash_str_field(&mut h, &r.spirv_nfat_blake3);
    hash_str_field(&mut h, &r.metal_nfat_blake3);
    hash_str_field(&mut h, &r.ptx_nfat_blake3);
    h.finalize().to_hex().to_string()
}

fn compute_mantle_output_blake3(r: &NobleMantleOutputRecord) -> String {
    let mut h = blake3::Hasher::new();
    hash_str_field(&mut h, NOBLE_MANTLE_OUTPUT_SCHEMA_V1);
    hash_str_field(&mut h, &r.output_id);
    hash_str_field(&mut h, &r.manifest_blake3);
    hash_str_field(&mut h, &r.recipe_blake3);
    hash_str_field(&mut h, &r.slot_blake3);
    h.update(&r.total_logical_bytes.to_le_bytes());
    h.finalize().to_hex().to_string()
}

fn publish_noble_index_entries(
    store_dir: &Path,
    manifest: &NobleUniversalGpuStoreManifest,
    total_logical_bytes: u64,
) -> Result<(), String> {
    let contracts_dir = store_dir.join("noble-index/contracts");
    let by_key_dir = store_dir.join("noble-index/by-key");
    let recipes_dir = store_dir.join("noble-index/recipes");
    let slots_dir = store_dir.join("noble-index/slots");
    let active_meta_dir = store_dir.join("noble-index/active-meta");
    let outputs_dir = store_dir.join("mantle/outputs");

    for fnode in manifest.fn_catalog.values() {
        let mut crecord = NobleIndexContractRecord {
            schema: NOBLE_INDEX_CONTRACT_SCHEMA_V1.to_string(),
            contract_blake3: fnode.contract_blake3.clone(),
            fn_id: fnode.fn_id.clone(),
            target: fnode.target.clone(),
            arch_id: fnode.arch_id,
            spirv_arch_id: fnode.spirv_arch_id,
            entry_name: fnode.entry_name.clone(),
            castore_root: fnode.castore_root.clone(),
            fn_blake3: fnode.fn_blake3.clone(),
            byte_len: fnode.byte_len,
            record_blake3: String::new(),
        };
        crecord.record_blake3 = compute_index_contract_blake3(&crecord);
        let cbytes = serde_json::to_vec_pretty(&crecord)
            .map_err(|e| format!("serialize contract `{}`: {e}", crecord.contract_blake3))?;
        write_atomic_json(&contracts_dir.join(format!("{}.json", crecord.contract_blake3)), &cbytes)?;

        let key = format!("fn::{}::arch{}", fnode.target, fnode.arch_id);
        let mut krecord = NobleIndexByKeyRecord {
            schema: NOBLE_INDEX_BY_KEY_SCHEMA_V1.to_string(),
            key,
            fn_id: fnode.fn_id.clone(),
            contract_blake3: fnode.contract_blake3.clone(),
            castore_root: fnode.castore_root.clone(),
            fn_blake3: fnode.fn_blake3.clone(),
            record_blake3: String::new(),
        };
        krecord.record_blake3 = compute_index_by_key_blake3(&krecord);
        let kbytes = serde_json::to_vec_pretty(&krecord)
            .map_err(|e| format!("serialize by-key `{}`: {e}", krecord.key))?;
        write_atomic_json(
            &by_key_dir.join(format!("fn__{}__arch{}.json", fnode.target, fnode.arch_id)),
            &kbytes,
        )?;
    }

    let mut recipe = NobleIndexRecipeRecord {
        schema: NOBLE_INDEX_RECIPE_SCHEMA_V1.to_string(),
        recipe_id: UNIVERSAL_GPU_SLOT_ID.to_string(),
        manifest_blake3: manifest.manifest_blake3.clone(),
        npkg_blake3: manifest.npkg_blake3.clone(),
        spirv_nfat_blake3: manifest.spirv_nfat_blake3.clone(),
        metal_nfat_blake3: manifest.metal_nfat_blake3.clone(),
        ptx_nfat_blake3: manifest.ptx_nfat_blake3.clone(),
        gpu_vcgen_lean_cert_blake3: manifest.gpu_vcgen_lean_cert_blake3.clone(),
        fn_nodes_total: manifest.fn_catalog.len(),
        fn_chains_total: manifest.fn_chains.len(),
        fn_fusions_total: manifest.fn_fusions.len(),
        recipe_blake3: String::new(),
    };
    recipe.recipe_blake3 = compute_index_recipe_blake3(&recipe);
    let rbytes = serde_json::to_vec_pretty(&recipe)
        .map_err(|e| format!("serialize recipe: {e}"))?;
    write_atomic_json(&recipes_dir.join(format!("{UNIVERSAL_GPU_SLOT_ID}.json")), &rbytes)?;

    let mut slot = NobleIndexSlotRecord {
        schema: NOBLE_INDEX_SLOT_SCHEMA_V1.to_string(),
        slot_id: UNIVERSAL_GPU_SLOT_ID.to_string(),
        manifest_blake3: manifest.manifest_blake3.clone(),
        recipe_blake3: recipe.recipe_blake3.clone(),
        npkg_blake3: manifest.npkg_blake3.clone(),
        spirv_nfat_blake3: manifest.spirv_nfat_blake3.clone(),
        metal_nfat_blake3: manifest.metal_nfat_blake3.clone(),
        ptx_nfat_blake3: manifest.ptx_nfat_blake3.clone(),
        slot_blake3: String::new(),
    };
    slot.slot_blake3 = compute_index_slot_blake3(&slot);
    let sbytes = serde_json::to_vec_pretty(&slot)
        .map_err(|e| format!("serialize slot: {e}"))?;
    write_atomic_json(&slots_dir.join(format!("{UNIVERSAL_GPU_SLOT_ID}.json")), &sbytes)?;
    write_atomic_json(&active_meta_dir.join(format!("{UNIVERSAL_GPU_SLOT_ID}.json")), &sbytes)?;

    let mut output = NobleMantleOutputRecord {
        schema: NOBLE_MANTLE_OUTPUT_SCHEMA_V1.to_string(),
        output_id: UNIVERSAL_GPU_SLOT_ID.to_string(),
        manifest_blake3: manifest.manifest_blake3.clone(),
        recipe_blake3: recipe.recipe_blake3,
        slot_blake3: slot.slot_blake3,
        total_logical_bytes,
        output_blake3: String::new(),
    };
    output.output_blake3 = compute_mantle_output_blake3(&output);
    let obytes = serde_json::to_vec_pretty(&output)
        .map_err(|e| format!("serialize mantle output: {e}"))?;
    write_atomic_json(&outputs_dir.join(format!("{UNIVERSAL_GPU_SLOT_ID}.json")), &obytes)?;
    Ok(())
}

fn verify_noble_index_entries(
    store_dir: &Path,
    manifest: &NobleUniversalGpuStoreManifest,
) -> Result<(), String> {
    let contracts_dir = store_dir.join("noble-index/contracts");
    let by_key_dir = store_dir.join("noble-index/by-key");
    let recipe_path = store_dir.join(format!("noble-index/recipes/{UNIVERSAL_GPU_SLOT_ID}.json"));
    let slot_path = store_dir.join(format!("noble-index/slots/{UNIVERSAL_GPU_SLOT_ID}.json"));
    let active_meta_path =
        store_dir.join(format!("noble-index/active-meta/{UNIVERSAL_GPU_SLOT_ID}.json"));
    let output_path = store_dir.join(format!("mantle/outputs/{UNIVERSAL_GPU_SLOT_ID}.json"));

    for fnode in manifest.fn_catalog.values() {
        let cpath = contracts_dir.join(format!("{}.json", fnode.contract_blake3));
        let craw = fs::read(&cpath)
            .map_err(|e| format!("FAIL-CLOSED read contract `{}`: {e}", cpath.display()))?;
        let crecord: NobleIndexContractRecord = serde_json::from_slice(&craw)
            .map_err(|e| format!("FAIL-CLOSED parse contract `{}`: {e}", cpath.display()))?;
        if crecord.schema != NOBLE_INDEX_CONTRACT_SCHEMA_V1
            || crecord.record_blake3 != compute_index_contract_blake3(&crecord)
            || crecord.fn_id != fnode.fn_id
            || crecord.castore_root != fnode.castore_root
            || crecord.fn_blake3 != fnode.fn_blake3
            || crecord.contract_blake3 != fnode.contract_blake3
        {
            return Err(format!(
                "FAIL-CLOSED noble-index contract `{}` digest/binding mismatch",
                fnode.contract_blake3
            ));
        }

        let kpath = by_key_dir.join(format!("fn__{}__arch{}.json", fnode.target, fnode.arch_id));
        let kraw = fs::read(&kpath)
            .map_err(|e| format!("FAIL-CLOSED read by-key `{}`: {e}", kpath.display()))?;
        let krecord: NobleIndexByKeyRecord = serde_json::from_slice(&kraw)
            .map_err(|e| format!("FAIL-CLOSED parse by-key `{}`: {e}", kpath.display()))?;
        let expected_key = format!("fn::{}::arch{}", fnode.target, fnode.arch_id);
        if krecord.schema != NOBLE_INDEX_BY_KEY_SCHEMA_V1
            || krecord.record_blake3 != compute_index_by_key_blake3(&krecord)
            || krecord.key != expected_key
            || krecord.fn_id != fnode.fn_id
            || krecord.castore_root != fnode.castore_root
            || krecord.fn_blake3 != fnode.fn_blake3
            || krecord.contract_blake3 != fnode.contract_blake3
        {
            return Err(format!(
                "FAIL-CLOSED noble-index by-key `{expected_key}` digest/binding mismatch"
            ));
        }
    }

    let rraw = fs::read(&recipe_path)
        .map_err(|e| format!("FAIL-CLOSED read recipe `{}`: {e}", recipe_path.display()))?;
    let recipe: NobleIndexRecipeRecord = serde_json::from_slice(&rraw)
        .map_err(|e| format!("FAIL-CLOSED parse recipe: {e}"))?;
    if recipe.schema != NOBLE_INDEX_RECIPE_SCHEMA_V1
        || recipe.recipe_blake3 != compute_index_recipe_blake3(&recipe)
        || recipe.manifest_blake3 != manifest.manifest_blake3
        || recipe.npkg_blake3 != manifest.npkg_blake3
        || recipe.spirv_nfat_blake3 != manifest.spirv_nfat_blake3
        || recipe.metal_nfat_blake3 != manifest.metal_nfat_blake3
        || recipe.ptx_nfat_blake3 != manifest.ptx_nfat_blake3
        || recipe.fn_nodes_total != manifest.fn_catalog.len()
    {
        return Err("FAIL-CLOSED noble-index recipe digest/binding mismatch".to_string());
    }

    for (label, path) in [("slot", &slot_path), ("active-meta", &active_meta_path)] {
        let sraw = fs::read(path)
            .map_err(|e| format!("FAIL-CLOSED read {label} `{}`: {e}", path.display()))?;
        let slot: NobleIndexSlotRecord = serde_json::from_slice(&sraw)
            .map_err(|e| format!("FAIL-CLOSED parse {label}: {e}"))?;
        if slot.schema != NOBLE_INDEX_SLOT_SCHEMA_V1
            || slot.slot_blake3 != compute_index_slot_blake3(&slot)
            || slot.manifest_blake3 != manifest.manifest_blake3
            || slot.recipe_blake3 != recipe.recipe_blake3
            || slot.npkg_blake3 != manifest.npkg_blake3
        {
            return Err(format!("FAIL-CLOSED noble-index {label} digest/binding mismatch"));
        }
    }

    let oraw = fs::read(&output_path)
        .map_err(|e| format!("FAIL-CLOSED read output `{}`: {e}", output_path.display()))?;
    let output: NobleMantleOutputRecord = serde_json::from_slice(&oraw)
        .map_err(|e| format!("FAIL-CLOSED parse output: {e}"))?;
    let slot: NobleIndexSlotRecord = serde_json::from_slice(
        &fs::read(&slot_path).map_err(|e| format!("re-read slot: {e}"))?,
    )
    .map_err(|e| format!("re-parse slot: {e}"))?;
    if output.schema != NOBLE_MANTLE_OUTPUT_SCHEMA_V1
        || output.output_blake3 != compute_mantle_output_blake3(&output)
        || output.manifest_blake3 != manifest.manifest_blake3
        || output.recipe_blake3 != recipe.recipe_blake3
        || output.slot_blake3 != slot.slot_blake3
    {
        return Err("FAIL-CLOSED mantle/outputs digest/binding mismatch".to_string());
    }
    Ok(())
}

/// Standalone per-function payload to store as an individual content-addressed castore node.
#[derive(Debug, Clone)]
pub struct NobleStoreFnInput<'a> {
    pub target: &'a str,
    pub arch_id: u32,
    pub spirv_arch_id: u32,
    pub entry_name: &'a str,
    pub bytes: &'a [u8],
}

/// All raw artifact + per-function payloads to publish into a content-addressed Noble Store.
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
    pub fn_inputs: Vec<NobleStoreFnInput<'a>>,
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

/// Content-addressed standalone GPU function node stored in `mantle/castore/<64-hex>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleStoreFnNode {
    pub fn_id: String,
    pub target: String,
    pub arch_id: u32,
    pub spirv_arch_id: u32,
    pub entry_name: String,
    pub castore_root: String,
    pub fn_blake3: String,
    pub contract_blake3: String,
    pub byte_len: u64,
    pub payload_kind_tag: u8,
}

/// One hash-chained link inside a [`ComposedFnChainSpec`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComposedFnChainStage {
    pub stage_index: u32,
    pub stage_name: String,
    pub fn_id: String,
    pub arch_id: u32,
    pub spirv_arch_id: u32,
    pub fn_castore_root: String,
    pub fn_blake3: String,
    pub contract_blake3: String,
    pub prev_chain_blake3: String,
    pub step_chain_blake3: String,
}

/// Content-addressed composable hash-chained execution DAG serialized into the Noble Store.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComposedFnChainSpec {
    pub schema: String,
    pub chain_id: String,
    pub pipeline_name: String,
    pub target: String,
    pub npkg_blake3: String,
    pub genesis_blake3: String,
    pub stages: Vec<ComposedFnChainStage>,
    pub chain_tip_blake3: String,
}

/// Manifest pointer to one published [`ComposedFnChainSpec`] castore object.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleStoreFnChainRef {
    pub chain_id: String,
    pub pipeline_name: String,
    pub target: String,
    pub stage_count: usize,
    pub castore_root: String,
    pub payload_blake3: String,
    pub byte_len: u64,
    pub chain_tip_blake3: String,
    pub payload_kind_tag: u8,
}

/// Provenance record for an NSSA-IR compositional fusion (`f ∘ g -> fused`) published as a
/// standalone Noble Store `v2` castore object and keyed by `BLAKE3("noble-nssa-fusion/v1\0" || f_b3 || g_b3)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NobleStoreFnFusionNode {
    pub fusion_id: String,
    pub target: String,
    pub fused_fn_id: String,
    pub fused_arch_id: u32,
    pub fused_spirv_arch_id: u32,
    pub fused_castore_root: String,
    pub fused_fn_blake3: String,
    pub fused_contract_blake3: String,
    pub source_fn_ids: Vec<String>,
    pub source_fn_blake3s: Vec<String>,
    pub composition_key_blake3: String,
    pub dispatches_eliminated_per_layer: u32,
    pub barriers_eliminated_per_layer: u32,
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
    pub fn_catalog: BTreeMap<String, NobleStoreFnNode>,
    pub fn_chains: BTreeMap<String, NobleStoreFnChainRef>,
    pub fn_fusions: BTreeMap<String, NobleStoreFnFusionNode>,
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
    pub fn_nodes_total: usize,
    pub fn_nodes_reused: usize,
    pub fn_chains_total: usize,
    pub total_logical_bytes: u64,
}

/// Hostile-store roundtrip verification receipt returning all re-verified artifacts,
/// standalone function blobs, and composable hash-chained DAG specs.
#[derive(Debug, Clone)]
pub struct NobleStoreRoundtripReport {
    pub manifest: NobleUniversalGpuStoreManifest,
    pub artifacts: BTreeMap<String, Vec<u8>>,
    pub fn_blobs: BTreeMap<String, Vec<u8>>,
    pub composed_chains: BTreeMap<String, ComposedFnChainSpec>,
}

fn hash_str_field(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

/// Canonical per-function identifier inside the Noble Store.
#[must_use]
pub fn canonical_fn_id(target: &str, arch_id: u32, entry_name: &str) -> String {
    format!("{target}::arch{arch_id}::{entry_name}")
}

/// Domain-separated stable interface contract digest for a GPU function node.
/// Preserved across monotone leaf hot-swaps (`c_new ⊑ c_old`) that improve the
/// implementation bytes while keeping the exact ABI/contract intact.
#[must_use]
pub fn compute_fn_contract_blake3(
    target: &str,
    arch_id: u32,
    spirv_arch_id: u32,
    entry_name: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(NOBLE_STORE_FN_CONTRACT_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    hash_str_field(&mut h, target);
    h.update(&arch_id.to_le_bytes());
    h.update(&spirv_arch_id.to_le_bytes());
    hash_str_field(&mut h, entry_name);
    h.finalize().to_hex().to_string()
}

/// Compute hash-chain genesis digest `H_0`.
#[must_use]
pub fn compute_fn_chain_genesis_blake3(
    chain_id: &str,
    target: &str,
    npkg_blake3: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(NOBLE_STORE_FN_CHAIN_GENESIS_DOMAIN_V2.as_bytes());
    h.update(&[0u8]);
    hash_str_field(&mut h, chain_id);
    hash_str_field(&mut h, target);
    hash_str_field(&mut h, npkg_blake3);
    h.finalize().to_hex().to_string()
}

/// Inputs to one hash-chain link digest `H_{k+1}`.
pub struct FnChainStepInput<'a> {
    pub prev_chain_blake3: &'a str,
    pub stage_index: u32,
    pub stage_name: &'a str,
    pub fn_id: &'a str,
    pub fn_castore_root: &'a str,
    pub fn_blake3: &'a str,
    pub contract_blake3: &'a str,
}

/// Compute hash-chain link digest `H_{k+1}` binding previous chain state `H_k` to stage `k`'s
/// exact Noble Store function castore root, function BLAKE3, and contract BLAKE3.
#[must_use]
pub fn compute_fn_chain_step_blake3(inp: &FnChainStepInput<'_>) -> String {
    let mut h = blake3::Hasher::new();
    h.update(NOBLE_STORE_FN_CHAIN_STEP_DOMAIN_V2.as_bytes());
    h.update(&[0u8]);
    hash_str_field(&mut h, inp.prev_chain_blake3);
    h.update(&inp.stage_index.to_le_bytes());
    hash_str_field(&mut h, inp.stage_name);
    hash_str_field(&mut h, inp.fn_id);
    hash_str_field(&mut h, inp.fn_castore_root);
    hash_str_field(&mut h, inp.fn_blake3);
    hash_str_field(&mut h, inp.contract_blake3);
    h.finalize().to_hex().to_string()
}

/// Compose an ordered pipeline of standalone Noble Store function nodes into a
/// cryptographically hash-chained [`ComposedFnChainSpec`].
pub fn compose_fn_chain(
    pipeline_name: &str,
    target: &str,
    npkg_blake3: &str,
    fn_catalog: &BTreeMap<String, NobleStoreFnNode>,
    stage_specs: &[(&str, u32)],
) -> Result<ComposedFnChainSpec, String> {
    if stage_specs.is_empty() {
        return Err(format!("cannot compose empty function chain `{pipeline_name}`"));
    }
    let chain_id = format!("{target}::{pipeline_name}");
    let genesis_blake3 = compute_fn_chain_genesis_blake3(&chain_id, target, npkg_blake3);
    let mut prev = genesis_blake3.clone();
    let mut stages = Vec::with_capacity(stage_specs.len());

    for (idx, (stage_name, spirv_arch_id)) in stage_specs.iter().enumerate() {
        let node = fn_catalog
            .values()
            .find(|n| n.target == target && n.spirv_arch_id == *spirv_arch_id)
            .ok_or_else(|| {
                format!(
                    "compose_fn_chain `{chain_id}` stage `{stage_name}` missing store fn for target={target} spirv_arch_id={spirv_arch_id}"
                )
            })?;
        let stage_index = u32::try_from(idx).map_err(|_| "stage_index u32 overflow".to_string())?;
        let step_chain_blake3 = compute_fn_chain_step_blake3(&FnChainStepInput {
            prev_chain_blake3: &prev,
            stage_index,
            stage_name,
            fn_id: &node.fn_id,
            fn_castore_root: &node.castore_root,
            fn_blake3: &node.fn_blake3,
            contract_blake3: &node.contract_blake3,
        });
        stages.push(ComposedFnChainStage {
            stage_index,
            stage_name: (*stage_name).to_string(),
            fn_id: node.fn_id.clone(),
            arch_id: node.arch_id,
            spirv_arch_id: node.spirv_arch_id,
            fn_castore_root: node.castore_root.clone(),
            fn_blake3: node.fn_blake3.clone(),
            contract_blake3: node.contract_blake3.clone(),
            prev_chain_blake3: prev,
            step_chain_blake3: step_chain_blake3.clone(),
        });
        prev = step_chain_blake3;
    }

    Ok(ComposedFnChainSpec {
        schema: NOBLE_STORE_FN_CHAIN_SCHEMA_V2.to_string(),
        chain_id,
        pipeline_name: pipeline_name.to_string(),
        target: target.to_string(),
        npkg_blake3: npkg_blake3.to_string(),
        genesis_blake3,
        stages,
        chain_tip_blake3: prev,
    })
}

/// Fail-closed verification of a [`ComposedFnChainSpec`] against an admitted `npkg_blake3` and
/// the standalone content-addressed `fn_catalog` from the Noble Store.
pub fn verify_composed_fn_chain(
    chain: &ComposedFnChainSpec,
    expected_npkg_blake3: &str,
    fn_catalog: &BTreeMap<String, NobleStoreFnNode>,
) -> Result<(), String> {
    if chain.schema != NOBLE_STORE_FN_CHAIN_SCHEMA_V2 {
        return Err(format!(
            "FAIL-CLOSED unexpected fn-chain schema `{}` != `{NOBLE_STORE_FN_CHAIN_SCHEMA_V2}`",
            chain.schema
        ));
    }
    if chain.stages.is_empty() {
        return Err(format!("FAIL-CLOSED empty fn-chain `{}`", chain.chain_id));
    }
    if chain.npkg_blake3 != expected_npkg_blake3 {
        return Err(format!(
            "FAIL-CLOSED fn-chain `{}` npkg_blake3 mismatch",
            chain.chain_id
        ));
    }
    let expected_genesis =
        compute_fn_chain_genesis_blake3(&chain.chain_id, &chain.target, expected_npkg_blake3);
    if chain.genesis_blake3 != expected_genesis {
        return Err(format!(
            "FAIL-CLOSED fn-chain `{}` genesis_blake3 mismatch",
            chain.chain_id
        ));
    }
    let mut prev = expected_genesis;
    for (idx, st) in chain.stages.iter().enumerate() {
        let expected_idx = u32::try_from(idx).map_err(|_| "stage_index overflow".to_string())?;
        if st.stage_index != expected_idx {
            return Err(format!(
                "FAIL-CLOSED fn-chain `{}` stage index mismatch at {idx}",
                chain.chain_id
            ));
        }
        if st.prev_chain_blake3 != prev {
            return Err(format!(
                "FAIL-CLOSED fn-chain `{}` broken hash link at stage {idx} (`{}`)",
                chain.chain_id, st.stage_name
            ));
        }
        let node = fn_catalog.get(&st.fn_id).ok_or_else(|| {
            format!(
                "FAIL-CLOSED fn-chain `{}` references unknown store fn `{}`",
                chain.chain_id, st.fn_id
            )
        })?;
        if node.target != chain.target
            || node.arch_id != st.arch_id
            || node.spirv_arch_id != st.spirv_arch_id
            || node.castore_root != st.fn_castore_root
            || node.fn_blake3 != st.fn_blake3
            || node.contract_blake3 != st.contract_blake3
        {
            return Err(format!(
                "FAIL-CLOSED fn-chain `{}` stage `{}` binding mismatch against store fn `{}`",
                chain.chain_id, st.stage_name, st.fn_id
            ));
        }
        let recomputed_step = compute_fn_chain_step_blake3(&FnChainStepInput {
            prev_chain_blake3: &prev,
            stage_index: st.stage_index,
            stage_name: &st.stage_name,
            fn_id: &st.fn_id,
            fn_castore_root: &st.fn_castore_root,
            fn_blake3: &st.fn_blake3,
            contract_blake3: &st.contract_blake3,
        });
        if st.step_chain_blake3 != recomputed_step {
            return Err(format!(
                "FAIL-CLOSED fn-chain `{}` step_chain_blake3 mismatch at stage {idx} (`{}`)",
                chain.chain_id, st.stage_name
            ));
        }
        prev = recomputed_step;
    }
    if chain.chain_tip_blake3 != prev {
        return Err(format!(
            "FAIL-CLOSED fn-chain `{}` chain_tip_blake3 mismatch",
            chain.chain_id
        ));
    }
    Ok(())
}

/// Compute domain-separated compositional fusion key `BLAKE3("noble-nssa-fusion/v1\0" || target || f_hash || g_hash)`.
#[must_use]
pub fn compute_fn_fusion_composition_key(target: &str, source_fn_blake3s: &[String]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(NOBLE_STORE_FN_FUSION_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    hash_str_field(&mut h, target);
    h.update(&(u64::try_from(source_fn_blake3s.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for b3 in source_fn_blake3s {
        hash_str_field(&mut h, b3);
    }
    h.finalize().to_hex().to_string()
}

/// Build canonical NSSA-IR compositional fusion provenance entries (`f ∘ g -> fused`)
/// across all targets present in `fn_catalog`.
pub fn build_canonical_gpu_fn_fusions(
    fn_catalog: &BTreeMap<String, NobleStoreFnNode>,
) -> Result<BTreeMap<String, NobleStoreFnFusionNode>, String> {
    let mut out = BTreeMap::new();
    if fn_catalog.is_empty() {
        return Ok(out);
    }
    // (fusion_name, fused_spirv_arch_id, source_spirv_arch_ids, dispatches_saved, barriers_saved)
    let specs: [(&str, u32, &[u32], u32, u32); 2] = [
        ("k_norm_rope_q4_write_fused", 59, &[11, 37], 1, 1),
        ("residual_rmsnorm_fused", 58, &[10, 19], 1, 1),
    ];
    for target in ["spirv", "metal", "ptx"] {
        if !fn_catalog.values().any(|n| n.target == target) {
            continue;
        }
        for (fusion_name, fused_spirv_arch, sources, disp_saved, bar_saved) in specs {
            let fused = fn_catalog
                .values()
                .find(|n| n.target == target && n.spirv_arch_id == fused_spirv_arch)
                .ok_or_else(|| {
                    format!(
                        "build_canonical_gpu_fn_fusions missing fused fn target={target} spirv_arch_id={fused_spirv_arch}"
                    )
                })?;
            let mut source_fn_ids = Vec::with_capacity(sources.len());
            let mut source_fn_blake3s = Vec::with_capacity(sources.len());
            for &src_arch in sources {
                let snode = fn_catalog
                    .values()
                    .find(|n| n.target == target && n.spirv_arch_id == src_arch)
                    .ok_or_else(|| {
                        format!(
                            "build_canonical_gpu_fn_fusions missing source fn target={target} spirv_arch_id={src_arch}"
                        )
                    })?;
                source_fn_ids.push(snode.fn_id.clone());
                source_fn_blake3s.push(snode.fn_blake3.clone());
            }
            let composition_key_blake3 =
                compute_fn_fusion_composition_key(target, &source_fn_blake3s);
            let fusion_id = format!("{target}::{fusion_name}");
            out.insert(
                fusion_id.clone(),
                NobleStoreFnFusionNode {
                    fusion_id,
                    target: target.to_string(),
                    fused_fn_id: fused.fn_id.clone(),
                    fused_arch_id: fused.arch_id,
                    fused_spirv_arch_id: fused.spirv_arch_id,
                    fused_castore_root: fused.castore_root.clone(),
                    fused_fn_blake3: fused.fn_blake3.clone(),
                    fused_contract_blake3: fused.contract_blake3.clone(),
                    source_fn_ids,
                    source_fn_blake3s,
                    composition_key_blake3,
                    dispatches_eliminated_per_layer: disp_saved,
                    barriers_eliminated_per_layer: bar_saved,
                },
            );
        }
    }
    Ok(out)
}

/// Build the 12 canonical composable hash-chained inference DAGs (`4` pipelines × `3` targets).
pub fn build_canonical_gpu_fn_chains(
    npkg_blake3: &str,
    fn_catalog: &BTreeMap<String, NobleStoreFnNode>,
) -> Result<Vec<ComposedFnChainSpec>, String> {
    if fn_catalog.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for target in ["spirv", "metal", "ptx"] {
        let has_target = fn_catalog.values().any(|n| n.target == target);
        if !has_target {
            continue;
        }
        // Wave 15B: arch 53 / 1053 / 2053 is the primary hardware matrix-tile GEMM on ALL 3 targets!
        let batch_gemm_arch = 53;
        let specs: [(&str, Vec<(&str, u32)>); 4] = [
            (
                "decode_step",
                vec![
                    ("embed_q4", 14),
                    ("attn_rmsnorm", 26),
                    ("qkv_gemv", 29),
                    ("q_norm_rope", 11),
                    ("k_norm_rope_q4_write_fused", 59),
                    ("v_quant_q4_write", 37),
                    ("gqa_attn_flash8_q4kv", 38),
                    ("o_proj_gemv", 29),
                    ("residual_ffn_rmsnorm", 58),
                    ("fused_gate_up_swiglu", 28),
                    ("down_proj_gemv", 29),
                    ("argmax_vec4", 23),
                ],
            ),
            (
                "batch_decode_step",
                vec![
                    ("embed_q4_batch", 14),
                    ("attn_rmsnorm_batch", 44),
                    ("qkv_gemm_batch", batch_gemm_arch),
                    ("q_norm_rope_batch", 11),
                    ("k_norm_rope_q4_write_fused", 59),
                    ("v_quant_q4_batch", 37),
                    ("gqa_attn_q4kv_batch", 45),
                    ("o_proj_gemm_batch", batch_gemm_arch),
                    ("ffn_rmsnorm_batch", 44),
                    ("gate_up_gemm_batch", batch_gemm_arch),
                    ("swiglu_batch", 13),
                    ("down_gemm_batch", batch_gemm_arch),
                    ("argmax_vec4", 23),
                ],
            ),
            (
                "stream_prefill_chunk",
                vec![
                    ("embed_q4_ind2_batch", 14),
                    ("attn_rmsnorm_batch", 44),
                    ("qkv_gemm_stream", batch_gemm_arch),
                    ("q_norm_rope_batch", 11),
                    ("k_norm_rope_q4_ring_fused", 59),
                    ("v_ring_quant_write", 37),
                    ("kv_q4_promote_landmark", 60),
                    ("gqa_attn_o1_ring_batch", 45),
                    ("o_proj_gemm_stream", batch_gemm_arch),
                    ("ffn_rmsnorm_batch", 44),
                    ("gate_up_gemm_stream", batch_gemm_arch),
                    ("swiglu_stream", 13),
                    ("down_gemm_stream", batch_gemm_arch),
                ],
            ),
            (
                "mla_disagg_step",
                vec![
                    ("embed_q4", 14),
                    ("attn_rmsnorm", 26),
                    ("mla_kv_latent_write", 54),
                    ("mla_q_absorb_rope", 55),
                    ("mla_latent_attn_d576", 56),
                    ("mla_v_absorb_bf16", 57),
                    ("o_proj_gemv", 29),
                    ("moe_topk_router", 31),
                    ("moe_fused_gate_up_q4", 41),
                    ("moe_fused_down_q4", 42),
                    ("argmax_vec4", 23),
                ],
            ),
        ];
        for (pipeline_name, stages) in specs {
            out.push(compose_fn_chain(
                pipeline_name,
                target,
                npkg_blake3,
                fn_catalog,
                &stages,
            )?);
        }
    }
    Ok(out)
}

impl NobleUniversalGpuStoreManifest {
    /// Recompute the domain-separated BLAKE3 digest covering every manifest field,
    /// including all standalone function castore nodes and composable hash-chained DAG refs.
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
            fn_catalog,
            fn_chains,
            fn_fusions,
            manifest_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_DOMAIN_V2.as_bytes());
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
        h.update(&(u64::try_from(fn_catalog.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for (key, node) in fn_catalog {
            hash_str_field(&mut h, key);
            let NobleStoreFnNode {
                fn_id,
                target,
                arch_id,
                spirv_arch_id,
                entry_name,
                castore_root,
                fn_blake3,
                contract_blake3,
                byte_len,
                payload_kind_tag,
            } = node;
            hash_str_field(&mut h, fn_id);
            hash_str_field(&mut h, target);
            h.update(&arch_id.to_le_bytes());
            h.update(&spirv_arch_id.to_le_bytes());
            hash_str_field(&mut h, entry_name);
            hash_str_field(&mut h, castore_root);
            hash_str_field(&mut h, fn_blake3);
            hash_str_field(&mut h, contract_blake3);
            h.update(&byte_len.to_le_bytes());
            h.update(&[*payload_kind_tag]);
        }
        h.update(&(u64::try_from(fn_chains.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for (key, cref) in fn_chains {
            hash_str_field(&mut h, key);
            let NobleStoreFnChainRef {
                chain_id,
                pipeline_name,
                target,
                stage_count,
                castore_root,
                payload_blake3,
                byte_len,
                chain_tip_blake3,
                payload_kind_tag,
            } = cref;
            hash_str_field(&mut h, chain_id);
            hash_str_field(&mut h, pipeline_name);
            hash_str_field(&mut h, target);
            h.update(&(u64::try_from(*stage_count).unwrap_or(u64::MAX)).to_le_bytes());
            hash_str_field(&mut h, castore_root);
            hash_str_field(&mut h, payload_blake3);
            h.update(&byte_len.to_le_bytes());
            hash_str_field(&mut h, chain_tip_blake3);
            h.update(&[*payload_kind_tag]);
        }
        h.update(&(u64::try_from(fn_fusions.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for (key, fnode) in fn_fusions {
            hash_str_field(&mut h, key);
            let NobleStoreFnFusionNode {
                fusion_id,
                target,
                fused_fn_id,
                fused_arch_id,
                fused_spirv_arch_id,
                fused_castore_root,
                fused_fn_blake3,
                fused_contract_blake3,
                source_fn_ids,
                source_fn_blake3s,
                composition_key_blake3,
                dispatches_eliminated_per_layer,
                barriers_eliminated_per_layer,
            } = fnode;
            hash_str_field(&mut h, fusion_id);
            hash_str_field(&mut h, target);
            hash_str_field(&mut h, fused_fn_id);
            h.update(&fused_arch_id.to_le_bytes());
            h.update(&fused_spirv_arch_id.to_le_bytes());
            hash_str_field(&mut h, fused_castore_root);
            hash_str_field(&mut h, fused_fn_blake3);
            hash_str_field(&mut h, fused_contract_blake3);
            h.update(&(u64::try_from(source_fn_ids.len()).unwrap_or(u64::MAX)).to_le_bytes());
            for s in source_fn_ids {
                hash_str_field(&mut h, s);
            }
            h.update(&(u64::try_from(source_fn_blake3s.len()).unwrap_or(u64::MAX)).to_le_bytes());
            for s in source_fn_blake3s {
                hash_str_field(&mut h, s);
            }
            hash_str_field(&mut h, composition_key_blake3);
            h.update(&dispatches_eliminated_per_layer.to_le_bytes());
            h.update(&barriers_eliminated_per_layer.to_le_bytes());
        }
        h.finalize().to_hex().to_string()
    }

    /// Validate schema tag, required artifacts, and self-authenticating `manifest_blake3`.
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V2 {
            return Err(format!(
                "unexpected noble store manifest schema `{}` != `{NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V2}`",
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
                return Err(format!(
                    "noble store manifest missing required artifact `{req}`"
                ));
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
) -> Result<(NobleStoreArtifactRef, bool), String> {
    let payload_digest = Blake3Hex32::of_bytes(bytes);
    let byte_len = u64::try_from(bytes.len())
        .map_err(|_| format!("artifact `{name}` length overflows u64"))?;
    let node = MantleCastoreNode {
        payload_blake3: payload_digest.clone(),
        size: byte_len,
        executable: false,
        kind,
    };
    let (castore_root, _root_digest, reused) = store
        .publish_castore_envelope(&node, bytes)
        .map_err(|err| format!("publish castore envelope `{name}`: {err}"))?;
    Ok((
        NobleStoreArtifactRef {
            name: name.to_string(),
            castore_root,
            payload_blake3: payload_digest.to_hex(),
            byte_len,
            chunked: false,
            chunks_total: 1,
            payload_kind_tag: kind.to_tag(),
        },
        reused,
    ))
}

/// Publish the complete Universal 3-Target GPU `.npkg` v3 artifact graph, all standalone
/// per-function content-addressed castore nodes (`53×3 = 159`), and all composable hash-chained
/// function DAGs (`12` canonical pipelines) into a native `MantleFsStore` directory.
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
        let (entry, _reused) = publish_single_blob(&store, name, bytes, kind)?;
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

    // Publish each individual compiled GPU function as its own standalone content-addressed
    // castore object (`mantle/castore/<64-hex>`) with a stable `contract_blake3`.
    let mut fn_catalog: BTreeMap<String, NobleStoreFnNode> = BTreeMap::new();
    let mut fn_nodes_reused = 0usize;
    for f in &payload.fn_inputs {
        let fn_id = canonical_fn_id(f.target, f.arch_id, f.entry_name);
        let (aref, reused) =
            publish_single_blob(&store, &fn_id, f.bytes, MantlePayloadKind::ArtifactBytes)?;
        if reused {
            fn_nodes_reused += 1;
        }
        total_logical_bytes = total_logical_bytes.saturating_add(aref.byte_len);
        let contract_blake3 =
            compute_fn_contract_blake3(f.target, f.arch_id, f.spirv_arch_id, f.entry_name);
        fn_catalog.insert(
            fn_id.clone(),
            NobleStoreFnNode {
                fn_id,
                target: f.target.to_string(),
                arch_id: f.arch_id,
                spirv_arch_id: f.spirv_arch_id,
                entry_name: f.entry_name.to_string(),
                castore_root: aref.castore_root,
                fn_blake3: aref.payload_blake3,
                contract_blake3,
                byte_len: aref.byte_len,
                payload_kind_tag: aref.payload_kind_tag,
            },
        );
    }

    // Compose and publish all canonical hash-chained execution DAGs as content-addressed
    // castore objects referencing the standalone function castore roots.
    let npkg_blake3 = Blake3Hex32::of_bytes(payload.npkg_v3_bytes).to_hex();
    let chains = build_canonical_gpu_fn_chains(&npkg_blake3, &fn_catalog)?;
    let mut fn_chains: BTreeMap<String, NobleStoreFnChainRef> = BTreeMap::new();
    for chain in chains {
        verify_composed_fn_chain(&chain, &npkg_blake3, &fn_catalog)?;
        let chain_bytes = serde_json::to_vec_pretty(&chain)
            .map_err(|err| format!("serialize fn-chain `{}`: {err}", chain.chain_id))?;
        let (aref, _reused) = publish_single_blob(
            &store,
            &chain.chain_id,
            &chain_bytes,
            MantlePayloadKind::ProofManifest,
        )?;
        total_logical_bytes = total_logical_bytes.saturating_add(aref.byte_len);
        fn_chains.insert(
            chain.chain_id.clone(),
            NobleStoreFnChainRef {
                chain_id: chain.chain_id,
                pipeline_name: chain.pipeline_name,
                target: chain.target,
                stage_count: chain.stages.len(),
                castore_root: aref.castore_root,
                payload_blake3: aref.payload_blake3,
                byte_len: aref.byte_len,
                chain_tip_blake3: chain.chain_tip_blake3,
                payload_kind_tag: aref.payload_kind_tag,
            },
        );
    }

    let fn_fusions = build_canonical_gpu_fn_fusions(&fn_catalog)?;

    let fn_nodes_total = fn_catalog.len();
    let fn_chains_total = fn_chains.len();
    let mut manifest = NobleUniversalGpuStoreManifest {
        schema: NOBLE_UNIVERSAL_GPU_STORE_MANIFEST_SCHEMA_V2.to_string(),
        backend: MantleStoreBackend::Snix.as_str().to_string(),
        logical_prefix: NOBLE_UNIVERSAL_GPU_LOGICAL_PREFIX.to_string(),
        trust_policy_id: NOBLE_UNIVERSAL_GPU_TRUST_POLICY_ID.to_string(),
        spirv_slice_count: payload.spirv_slice_count,
        metal_slice_count: payload.metal_slice_count,
        ptx_slice_count: payload.ptx_slice_count,
        npkg_blake3,
        spirv_nfat_blake3: Blake3Hex32::of_bytes(payload.spirv_nfat_v3_bytes).to_hex(),
        metal_nfat_blake3: Blake3Hex32::of_bytes(payload.metal_nfat_v3_bytes).to_hex(),
        ptx_nfat_blake3: Blake3Hex32::of_bytes(payload.ptx_nfat_v3_bytes).to_hex(),
        gpu_vcgen_lean_cert_blake3: Blake3Hex32::of_bytes(payload.gpu_vcgen_lean_cert_bytes)
            .to_hex(),
        base_checkpoint_blake3: base_digest.to_hex(),
        artifacts,
        fn_catalog,
        fn_chains,
        fn_fusions,
        manifest_blake3: String::new(),
    };
    manifest.manifest_blake3 = manifest.recompute_manifest_blake3();
    manifest.validate()?;

    let manifest_path = store_dir.join("noble_store_manifest.json");
    let manifest_json = serde_json::to_string_pretty(&manifest)
        .map_err(|err| format!("serialize noble_store_manifest.json: {err}"))?;
    write_atomic_json(&manifest_path, manifest_json.as_bytes())?;
    publish_noble_index_entries(store_dir, &manifest, total_logical_bytes)?;

    Ok(NobleStorePublishReport {
        store_dir: store_dir.to_path_buf(),
        manifest_path,
        manifest,
        base_checkpoint_chunks_total: chunk_report.chunks_total,
        base_checkpoint_chunks_written: chunk_report.chunks_written,
        fn_nodes_total,
        fn_nodes_reused,
        fn_chains_total,
        total_logical_bytes,
    })
}

/// Open a Noble Store from disk under a hostile-store threat model, re-verifying
/// `noble_store_manifest.json` (`v2`), every `mantle/castore/<64-hex>/{content, node.postcard}`
/// envelope, every chunked `base_checkpoint.ndjson` blob, every standalone function node in
/// `fn_catalog`, and every composable hash-chained DAG in `fn_chains` from scratch.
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

    // Hostile-store re-verification of EVERY standalone content-addressed function node
    let mut fn_blobs: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for (fn_id, fnode) in &manifest.fn_catalog {
        if fn_id != &fnode.fn_id {
            return Err(format!("fn_catalog key mismatch `{fn_id}` != `{}`", fnode.fn_id));
        }
        let expected_contract = compute_fn_contract_blake3(
            &fnode.target,
            fnode.arch_id,
            fnode.spirv_arch_id,
            &fnode.entry_name,
        );
        if fnode.contract_blake3 != expected_contract {
            return Err(format!("fn `{fn_id}` contract_blake3 mismatch"));
        }
        let (node, content) = store
            .read_castore_envelope_by_name(&fnode.castore_root)
            .map_err(|err| format!("verify fn castore `{fn_id}`: {err}"))?;
        if node.kind.to_tag() != fnode.payload_kind_tag {
            return Err(format!("fn `{fn_id}` kind tag mismatch"));
        }
        let actual_len = u64::try_from(content.len()).unwrap_or(u64::MAX);
        if actual_len != fnode.byte_len {
            return Err(format!("fn `{fn_id}` byte_len mismatch"));
        }
        let actual_b3 = Blake3Hex32::of_bytes(&content).to_hex();
        if actual_b3 != fnode.fn_blake3 {
            return Err(format!("fn `{fn_id}` fn_blake3 mismatch"));
        }
        fn_blobs.insert(fn_id.clone(), content);
    }

    // Hostile-store re-verification of EVERY composable hash-chained function DAG
    let mut composed_chains: BTreeMap<String, ComposedFnChainSpec> = BTreeMap::new();
    for (chain_id, cref) in &manifest.fn_chains {
        if chain_id != &cref.chain_id {
            return Err(format!("fn_chains key mismatch `{chain_id}` != `{}`", cref.chain_id));
        }
        let (node, content) = store
            .read_castore_envelope_by_name(&cref.castore_root)
            .map_err(|err| format!("verify fn-chain castore `{chain_id}`: {err}"))?;
        if node.kind.to_tag() != cref.payload_kind_tag {
            return Err(format!("fn-chain `{chain_id}` kind tag mismatch"));
        }
        let actual_len = u64::try_from(content.len()).unwrap_or(u64::MAX);
        if actual_len != cref.byte_len {
            return Err(format!("fn-chain `{chain_id}` byte_len mismatch"));
        }
        let actual_b3 = Blake3Hex32::of_bytes(&content).to_hex();
        if actual_b3 != cref.payload_blake3 {
            return Err(format!("fn-chain `{chain_id}` payload_blake3 mismatch"));
        }
        let spec: ComposedFnChainSpec = serde_json::from_slice(&content)
            .map_err(|err| format!("parse fn-chain `{chain_id}`: {err}"))?;
        if spec.chain_id != *chain_id
            || spec.pipeline_name != cref.pipeline_name
            || spec.target != cref.target
            || spec.stages.len() != cref.stage_count
            || spec.chain_tip_blake3 != cref.chain_tip_blake3
        {
            return Err(format!(
                "FAIL-CLOSED fn-chain `{chain_id}` manifest summary disagrees with castore payload"
            ));
        }
        verify_composed_fn_chain(&spec, &manifest.npkg_blake3, &manifest.fn_catalog)?;
        composed_chains.insert(chain_id.clone(), spec);
    }

    // Hostile-store re-verification of EVERY NSSA-IR compositional fusion provenance record
    for (fusion_id, fnode) in &manifest.fn_fusions {
        if fusion_id != &fnode.fusion_id {
            return Err(format!("fn_fusions key mismatch `{fusion_id}` != `{}`", fnode.fusion_id));
        }
        let fused_cat = manifest.fn_catalog.get(&fnode.fused_fn_id).ok_or_else(|| {
            format!("FAIL-CLOSED fn_fusion `{fusion_id}` missing fused fn `{}`", fnode.fused_fn_id)
        })?;
        if fused_cat.target != fnode.target
            || fused_cat.arch_id != fnode.fused_arch_id
            || fused_cat.spirv_arch_id != fnode.fused_spirv_arch_id
            || fused_cat.castore_root != fnode.fused_castore_root
            || fused_cat.fn_blake3 != fnode.fused_fn_blake3
            || fused_cat.contract_blake3 != fnode.fused_contract_blake3
        {
            return Err(format!(
                "FAIL-CLOSED fn_fusion `{fusion_id}` disagrees with standalone castore node `{}`",
                fnode.fused_fn_id
            ));
        }
        if fnode.source_fn_ids.len() != fnode.source_fn_blake3s.len()
            || fnode.source_fn_ids.len() < 2
        {
            return Err(format!("FAIL-CLOSED fn_fusion `{fusion_id}` invalid source fn list"));
        }
        for (src_id, src_b3) in fnode.source_fn_ids.iter().zip(fnode.source_fn_blake3s.iter()) {
            let snode = manifest.fn_catalog.get(src_id).ok_or_else(|| {
                format!("FAIL-CLOSED fn_fusion `{fusion_id}` missing source fn `{src_id}`")
            })?;
            if snode.target != fnode.target || &snode.fn_blake3 != src_b3 {
                return Err(format!(
                    "FAIL-CLOSED fn_fusion `{fusion_id}` source fn `{src_id}` hash mismatch"
                ));
            }
        }
        let expected_comp_key =
            compute_fn_fusion_composition_key(&fnode.target, &fnode.source_fn_blake3s);
        if fnode.composition_key_blake3 != expected_comp_key {
            return Err(format!(
                "FAIL-CLOSED fn_fusion `{fusion_id}` composition_key_blake3 mismatch"
            ));
        }
    }

    verify_noble_index_entries(store_dir, &manifest)?;

    Ok(NobleStoreRoundtripReport {
        manifest,
        artifacts,
        fn_blobs,
        composed_chains,
    })
}
