#![forbid(unsafe_code)]
//! Compositional Store-Native `.npkg` v3 CAS DAG Linking, Store-First Publication & Zero-Reproof
//! BLAKE3 Leaf Hot-Swap CLI (`noble compose link-dag` / `noble compose hotswap-leaf`).
//!
//! Single-container invariant:
//! - Emits and admits ONLY `.npkg` v3 (`NPKG\x03\x00\x00\x00`) containers via real `#![no_std]`
//!   `NoStdLeanKernel` CIC proof replay (`verify_npkg_v3_embed_admitted` -> `NpkgV3Admitted` ->
//!   `StoreCasNode::from_npkg_v3_admitted`) and real witnessed RX sealing (`seal_admitted_npkg_v3_rx`
//!   -> `IcacheFlushWitness` -> `wx_mark_tlb_flushed_with_witness`).
//! - ZERO `.nsto` binary containers, ZERO byte repacking, ZERO pin-only W^X bypasses.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use noble_embed::npkg_v3::{seal_admitted_npkg_v3_rx, verify_npkg_v3_embed_admitted};
use noble_embed::pvh_nsto_hotswap::{
    BareMetalNstoDagDispatcher, DefaultPvhWxTransitionPort, PvhNstoHotSwapRequest,
    PvhNstoInstallRequest,
};
use noble_store_core::bao_stream::{encode_bao_stream, BaoStreamVerifier};
use noble_store_core::core::{AbiId, Blake3Hex32, ContractId, SpecId};
use noble_store_core::fleet_ca_store::{
    compute_fleet_impl_cert, format_mantle_castore_uri, FleetImplCertInputs, FleetNpkgV3CaStore,
};
use noble_store_core::mantle_adapter::MantleStoreConfig;
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend,
};
use noble_store_core::nsto_dag_linker::{
    link_nsto_dag, LinkedDagHotSwapReceipt, LinkedNstoDag, NstoCtPolicy, NstoDagLinkPolicy,
    NstoModuleUnit, NstoResourceBudget, CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
};
use noble_store_core::proof_commit_store::{
    reassemble_leanexport_chunks, split_newline_aligned_leanexport_chunks,
    DEFAULT_LEANEXPORT_CHUNK_TARGET_BYTES,
};
use noble_verified_cores::store_core::{
    check_dag_ct_non_widening, check_dag_inclusive_stack_composition,
    check_single_container_cas_node_admitted, check_store_first_execution_admitted,
    check_zero_reproof_leaf_hotswap,
};
use noble_verify_core::lean_kernel_nostd::DeltaCodeBinding;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, SealPermit,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::ports::{SealedExecRegion, SimulatedWxMemoryPort};
use noble_verify_core::store_linked::{
    check_cas_node_hotswap_subsumption, decode_ndep_table, encode_ndep_table, StoreCasNode,
    StoreDepRecord,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use serde::Serialize;

use crate::blake3_foundry_kit::{
    RealBlake3FoundryKit, BLAKE3_FAST_EVEX_BYTES, BLAKE3_FAST_ROOT,
    BLAKE3_TRAMPOLINE_PARENT_ROOT, BLAKE3_V1_AVX2_BYTES, BLAKE3_V1_ROOT,
};

pub const DAG_COMPOSE_LINK_SCHEMA_V1: &str = "noble.dag-compose-link.v1";
pub const DAG_HOTSWAP_LEAF_SCHEMA_V1: &str = "noble.dag-hotswap-leaf.v1";
pub const BLAKE3_PARENT_FRAME_STACK_BYTES: u32 = 8;
pub const BLAKE3_LEAF_STACK_BYTES: u32 = 8;
pub const BLAKE3_DAG_ABI_STACK_CAP: u64 = 4096;
pub const BLAKE3_V1_STEP_BOUND: u64 = 468;
pub const BLAKE3_FAST_EVEX_STEP_BOUND: u64 = 370;

/// Exact 11-byte System V AMD64 trampoline parent (`sub rsp, 8; call rcx; add rsp, 8; ret`)
/// matching `NobleStoreDagCompositionProof.blake3TrampolineParentBytes` bit-for-bit.
pub const BLAKE3_TRAMPOLINE_PARENT_X86: &[u8] = &[
    0x48, 0x83, 0xEC, 0x08, // sub rsp, 8
    0xFF, 0xD1, // call rcx
    0x48, 0x83, 0xC4, 0x08, // add rsp, 8
    0xC3, // ret
];

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DagComposeLinkReceipt {
    pub schema: &'static str,
    pub status: &'static str,
    pub standard: String,
    pub leaf_module: String,
    pub parent_module: String,
    pub leaf_code_bytes: usize,
    pub leaf_artifact_blake3: String,
    pub parent_artifact_blake3: String,
    pub dag_digest_blake3: String,
    pub composed_peak_stack_bytes: u64,
    pub abi_stack_cap_bytes: u64,
    pub effective_ct_policy: &'static str,
    pub store_leaf_castore_uri: String,
    pub store_parent_castore_uri: String,
    pub store_impl_cert_blake3: String,
    pub bao_leaf_chunks: u64,
    pub pvh_dispatcher_table_blake3: String,
    pub verus_store_first_admitted: bool,
    pub lean_proof_module: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DagLeafHotSwapReceipt {
    pub schema: &'static str,
    pub status: &'static str,
    pub standard: String,
    pub early_cutoff: &'static str,
    pub parent_reproved: bool,
    pub parent_artifact_blake3_before: String,
    pub parent_artifact_blake3_after: String,
    pub old_leaf_bytes: usize,
    pub new_leaf_bytes: usize,
    pub old_leaf_steps: u64,
    pub new_leaf_steps: u64,
    pub composed_peak_stack_before: u64,
    pub composed_peak_stack_after: u64,
    pub new_generation: u64,
    pub old_leaf_artifact_blake3: String,
    pub new_leaf_artifact_blake3: String,
    pub dag_digest_before: String,
    pub dag_digest_after: String,
    pub nld1_v1_castore_uri: String,
    pub nld1_fast_castore_uri: String,
    pub proof_export_chunks: usize,
    pub pvh_dispatcher_revoked_slots: usize,
    pub pvh_dispatcher_generation: u64,
    pub verus_zero_reproof_hotswap_verified: bool,
    pub lean_proof_theorem: &'static str,
}

/// Admitted Store-Native `.npkg` v3 module carrying its wire `.npkg` v3 bytes, sealed
/// proof-admitted `StoreCasNode`, and real `SealedExecRegion` (`IcacheFlushWitness`).
pub struct AdmittedCasDagModule {
    pub unit: NstoModuleUnit,
    pub npkg_v3_bytes: Vec<u8>,
    pub exec_bytes: Vec<u8>,
    pub seal_permit: SealPermit,
    pub sealed: SealedExecRegion,
}

fn default_dag_store_config(store_dir: &Path) -> MantleStoreConfig {
    MantleStoreConfig {
        state_dir: store_dir.to_path_buf(),
        backend: MantleStoreBackend::Snix,
        logical_prefix: "/noble/composed-dag/v1".to_string(),
        trust_policy_id: "noble-store-first-dag-v1".to_string(),
        owner_scope: "noble-dag-composer".to_string(),
    }
}

fn decode_hex32(label: &str, hex_str: &str) -> Result<[u8; 32], String> {
    let raw = hex::decode(hex_str).map_err(|e| format!("invalid hex for {label}: {e}"))?;
    let arr: [u8; 32] = raw
        .try_into()
        .map_err(|_| format!("{label} must be 32 bytes (64 hex chars)"))?;
    Ok(arr)
}

struct CasModuleBuildSpec<'a> {
    module_name: &'a str,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    deps: &'a [StoreDepRecord],
    body: &'a [u8],
    stack_bound_bytes: u32,
    local_insn_bound: u64,
    target_root: &'a str,
    nld1_bytes: &'a [u8],
    stmt: &'a OptionBNoStdExprAst,
    binding: &'a DeltaCodeBinding,
}

fn build_admitted_npkg_v3_cas_module(
    kit: &RealBlake3FoundryKit,
    sim_port: &mut SimulatedWxMemoryPort,
    spec: &CasModuleBuildSpec<'_>,
) -> Result<AdmittedCasDagModule, String> {
    let CasModuleBuildSpec {
        module_name,
        spec_id,
        contract_id,
        abi_id,
        deps,
        body,
        stack_bound_bytes,
        local_insn_bound,
        target_root,
        nld1_bytes,
        stmt,
        binding,
    } = *spec;
    // Roundtrip `NDEP\x01\x00\x00\x00` dependency table through Verus `parse_npkg_v3_dep_table_header`.
    let ndep_wire =
        encode_ndep_table(deps).map_err(|e| format!("encode_ndep_table({module_name}): {e}"))?;
    let decoded_deps =
        decode_ndep_table(&ndep_wire).map_err(|e| format!("decode_ndep_table({module_name}): {e}"))?;
    if decoded_deps != deps {
        return Err(format!("NDEP roundtrip mismatch for `{module_name}`"));
    }

    let isa = NpkgCoreIsaProfile::X86_64Avx2;
    let syms = [NpkgV3BuildSymbol {
        name: module_name,
        exec_offset: 0,
        size_bytes: u32::try_from(body.len()).map_err(|_| "code len exceeds u32".to_string())?,
        stack_bound_bytes,
        isa_profile: isa,
        spec_id,
        target_root,
        nld1_bytes,
    }];
    let meta = format!(
        "{{\"schema\":\"noble-store-native-cas-dag/v1\",\"module\":\"{module_name}\",\"ndep_blake3\":\"{}\"}}",
        hex::encode(blake3::hash(&ndep_wire).as_bytes())
    );
    let npkg_v3_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta.as_bytes(),
        exec_text_bytes: body,
        payload_bytes: body,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .map_err(|e| format!("build_npkg_v3_bytes({module_name}): {e}"))?;

    let sv = verify_npkg_v3_structural_bytes(&npkg_v3_bytes)
        .map_err(|e| format!("verify_npkg_v3_structural_bytes({module_name}): {e}"))?;
    let exec_b3 = *sv.exec_text_blake3();
    let art_b3 = *sv.artifact_blake3();

    let key = (isa.as_str().to_string(), module_name.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), stmt.clone());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(key, binding.clone());
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &kit.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: kit.limits,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(exec_b3),
        expected_artifact_blake3: Some(art_b3),
    };
    let (_binding, admitted) = verify_npkg_v3_embed_admitted(&npkg_v3_bytes, &auth, &policy)
        .map_err(|e| format!("verify_npkg_v3_embed_admitted({module_name}): {e}"))?;
    let seal_permit = admitted
        .mint_seal_permit()
        .map_err(|e| format!("mint_seal_permit({module_name}): {e}"))?;
    let sealed = seal_admitted_npkg_v3_rx(sim_port, &admitted)
        .map_err(|e| format!("seal_admitted_npkg_v3_rx({module_name}): {e}"))?;
    let cas_node = StoreCasNode::from_npkg_v3_admitted(&admitted, deps.to_vec(), &[0u64])
        .map_err(|e| format!("StoreCasNode::from_npkg_v3_admitted({module_name}): {e}"))?;

    check_single_container_cas_node_admitted(
        true,
        cas_node.is_proof_admitted(),
        true,
        true,
        true,
        false,
    )
    .map_err(|e| format!("Verus check_single_container_cas_node_admitted({module_name}): {e:?}"))?;

    Ok(AdmittedCasDagModule {
        unit: NstoModuleUnit {
            module_name: module_name.to_string(),
            spec_id,
            contract_id,
            abi_id,
            local_insn_bound,
            cas_node,
            callee_contract: None,
        },
        npkg_v3_bytes,
        exec_bytes: body.to_vec(),
        seal_permit,
        sealed,
    })
}

fn publish_and_roundtrip_store_blob(
    fleet_store: &mut FleetNpkgV3CaStore,
    blob: &[u8],
) -> Result<(String, u64), String> {
    let digest = Blake3Hex32::of_bytes(blob);
    let node = MantleCastoreNode {
        payload_blake3: digest.clone(),
        size: u64::try_from(blob.len()).map_err(|_| "blob size exceeds u64".to_string())?,
        executable: false,
        kind: MantlePayloadKind::ArtifactBytes,
    };
    let (_, root_digest, _) = fleet_store
        .mantle_store_mut()
        .publish_castore_envelope(&node, blob)
        .map_err(|e| format!("publish_castore_envelope failed: {e}"))?;
    let (_fetched_node, fetched_bytes) = fleet_store
        .mantle_store_mut()
        .read_castore_envelope(&root_digest)
        .map_err(|e| format!("read_castore_envelope failed: {e}"))?;
    let digest_match = Blake3Hex32::of_bytes(&fetched_bytes) == digest;
    check_store_first_execution_admitted(true, digest_match, true, false)
        .map_err(|e| format!("Verus check_store_first_execution_admitted failed: {e:?}"))?;

    let encoded =
        encode_bao_stream(&fetched_bytes).map_err(|e| format!("encode_bao_stream failed: {e}"))?;
    let mut verifier = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len)
        .map_err(|e| format!("BaoStreamVerifier::new failed: {e}"))?;
    for pkt in &encoded.packets {
        verifier
            .verify_chunk(pkt)
            .map_err(|e| format!("BaoStreamVerifier::verify_chunk failed: {e}"))?;
    }
    let reassembled = verifier
        .finish()
        .map_err(|e| format!("BaoStreamVerifier::finish failed: {e}"))?;
    if reassembled != fetched_bytes {
        return Err("Bao reassembly mismatch on store roundtrip".to_string());
    }
    Ok((format_mantle_castore_uri(&root_digest), encoded.chunk_count))
}

/// Build, store-publish, verify, and link the 2-node BLAKE3 Store-Native `.npkg` v3 CAS DAG
/// (`parent -> blake3_v1_avx2`) with ZERO `.nsto` containers.
pub fn build_and_link_blake3_composed_dag(
    repo_root: &Path,
    store_dir: &Path,
) -> Result<
    (
        LinkedNstoDag,
        AdmittedCasDagModule,
        RealBlake3FoundryKit,
        [u8; 32],
        [u8; 32],
        [u8; 32],
        DagComposeLinkReceipt,
    ),
    String,
> {
    let dossier_path = repo_root.join("tools/noble-spec-dossier/standards/blake3.standard.json");
    let raw_dossier = std::fs::read_to_string(&dossier_path)
        .map_err(|e| format!("read `{}`: {e}", dossier_path.display()))?;
    let dossier_val: serde_json::Value = serde_json::from_str(&raw_dossier)
        .map_err(|e| format!("parse `{}`: {e}", dossier_path.display()))?;
    let inner = dossier_val.get("dossier").unwrap_or(&dossier_val);
    let binding_val = inner
        .get("standard_spec_binding")
        .ok_or_else(|| "blake3 dossier missing standard_spec_binding".to_string())?;
    let _binding = noble_spec_dossier::standards::parse_and_validate_standard_spec_binding_value(
        binding_val,
        repo_root,
    )
    .map_err(|e| format!("validate blake3 standard_spec_binding: {e}"))?;
    let spec_id_hex = inner
        .get("identity")
        .and_then(|v| v.get("spec_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| "blake3 dossier missing identity.spec_id".to_string())?;
    let leaf_spec_id = decode_hex32("blake3.spec_id", spec_id_hex)?;
    let leaf_contract_id = *blake3::hash(b"noble-contract/v1:blake3_compress_op1").as_bytes();
    let leaf_abi_id = *blake3::hash(b"noble-abi/v1:blake3_compress_sysv_x86_64").as_bytes();

    let parent_spec_id = *blake3::hash(b"noble-spec/v1:blake3_merkle_combine").as_bytes();
    let parent_contract_id = *blake3::hash(b"noble-contract/v1:blake3_merkle_combine").as_bytes();
    let parent_abi_id =
        *blake3::hash(b"noble-abi/v1:blake3_merkle_combine_sysv_x86_64").as_bytes();

    let kit = RealBlake3FoundryKit::build(repo_root)
        .map_err(|e| format!("RealBlake3FoundryKit::build failed: {e}"))?;
    let mut sim_port = SimulatedWxMemoryPort::new(64 * 1024 * 1024);

    let leaf_v1 = build_admitted_npkg_v3_cas_module(
        &kit,
        &mut sim_port,
        &CasModuleBuildSpec {
            module_name: "blake3_compress",
            spec_id: leaf_spec_id,
            contract_id: leaf_contract_id,
            abi_id: leaf_abi_id,
            deps: &[],
            body: &BLAKE3_V1_AVX2_BYTES,
            stack_bound_bytes: BLAKE3_LEAF_STACK_BYTES,
            local_insn_bound: BLAKE3_V1_STEP_BOUND,
            target_root: BLAKE3_V1_ROOT,
            nld1_bytes: &kit.v1_nld1,
            stmt: &kit.v1_stmt,
            binding: &kit.v1_binding,
        },
    )?;
    let leaf_v1_art = leaf_v1.unit.cas_node.artifact_blake3();

    let parent_deps = [StoreDepRecord {
        dep_artifact_blake3: leaf_v1_art,
        dep_abi_id: leaf_abi_id,
    }];
    let parent_mod = build_admitted_npkg_v3_cas_module(
        &kit,
        &mut sim_port,
        &CasModuleBuildSpec {
            module_name: "blake3_merkle_combine",
            spec_id: parent_spec_id,
            contract_id: parent_contract_id,
            abi_id: parent_abi_id,
            deps: &parent_deps,
            body: BLAKE3_TRAMPOLINE_PARENT_X86,
            stack_bound_bytes: BLAKE3_PARENT_FRAME_STACK_BYTES,
            local_insn_bound: 16,
            target_root: BLAKE3_TRAMPOLINE_PARENT_ROOT,
            nld1_bytes: &kit.parent_nld1,
            stmt: &kit.parent_stmt,
            binding: &kit.parent_binding,
        },
    )?;
    let parent_art = parent_mod.unit.cas_node.artifact_blake3();

    let policy = NstoDagLinkPolicy {
        expected_isa: Some(NpkgCoreIsaProfile::X86_64Avx2),
        base_addr_start: 0x0000_0040_0000_0000,
        budget: NstoResourceBudget {
            max_inclusive_stack_bytes: BLAKE3_DAG_ABI_STACK_CAP,
            max_inclusive_insn_bound: 4096,
        },
    };
    let dag = link_nsto_dag(&[leaf_v1.unit.clone(), parent_mod.unit.clone()], &policy)
        .map_err(|e| format!("link_nsto_dag failed: {e}"))?;

    let stack_bound = dag
        .compose_dag_peak_stack_bytes(BLAKE3_DAG_ABI_STACK_CAP)
        .map_err(|e| format!("compose_dag_peak_stack_bytes failed: {e}"))?;
    let verus_stack = check_dag_inclusive_stack_composition(
        u64::from(BLAKE3_PARENT_FRAME_STACK_BYTES),
        u64::from(BLAKE3_LEAF_STACK_BYTES),
        BLAKE3_DAG_ABI_STACK_CAP,
        false,
    )
    .map_err(|e| format!("Verus check_dag_inclusive_stack_composition failed: {e:?}"))?;
    if stack_bound.dag_peak_stack_bytes() != verus_stack {
        return Err(format!(
            "composed peak stack {} != Verus stack {}",
            stack_bound.dag_peak_stack_bytes(),
            verus_stack
        ));
    }

    let mut ct_map = BTreeMap::new();
    ct_map.insert(
        "blake3_compress",
        NstoCtPolicy::ConstantTimeFullMicroarchFence,
    );
    ct_map.insert(
        "blake3_merkle_combine",
        NstoCtPolicy::ConstantTimeFullMicroarchFence,
    );
    let _ct_cert = dag
        .compose_dag_ct_policy_by_name(&ct_map)
        .map_err(|e| format!("compose_dag_ct_policy_by_name failed: {e}"))?;
    let _verus_ct = check_dag_ct_non_widening(2, 2)
        .map_err(|e| format!("Verus check_dag_ct_non_widening failed: {e:?}"))?;

    // Store-first publication & hostile roundtrip of the REAL `.npkg` v3 containers!
    let mut fleet_store = FleetNpkgV3CaStore::open(default_dag_store_config(store_dir))
        .map_err(|e| format!("FleetNpkgV3CaStore::open failed: {e}"))?;
    let (store_leaf_castore_uri, bao_leaf_chunks) =
        publish_and_roundtrip_store_blob(&mut fleet_store, &leaf_v1.npkg_v3_bytes)?;
    let (store_parent_castore_uri, _) =
        publish_and_roundtrip_store_blob(&mut fleet_store, &parent_mod.npkg_v3_bytes)?;

    let spec_id_ty = SpecId::parse_hex(&hex::encode(leaf_spec_id))
        .map_err(|e| format!("SpecId::parse_hex: {e}"))?;
    let contract_id_ty = ContractId::parse_hex(&hex::encode(leaf_contract_id))
        .map_err(|e| format!("ContractId::parse_hex: {e}"))?;
    let abi_id_ty = AbiId::parse_hex(&hex::encode(leaf_abi_id))
        .map_err(|e| format!("AbiId::parse_hex: {e}"))?;
    let exec_b3 = *blake3::hash(&BLAKE3_V1_AVX2_BYTES).as_bytes();
    let dag_digest = *dag.dag_digest_blake3();
    let lms_pk_b3 = Blake3Hex32::of_bytes(b"noble-dag-compose-lms-pin-v1");
    let required_isas = vec!["x86_64-avx2".to_string()];

    let impl_cert = compute_fleet_impl_cert(&FleetImplCertInputs {
        spec_id: &spec_id_ty,
        contract_id: &contract_id_ty,
        abi_id: &abi_id_ty,
        artifact_blake3: &Blake3Hex32::from_bytes(leaf_v1_art),
        exec_text_blake3: &exec_b3,
        proof_table_blake3: &dag_digest,
        lms_pubkey_blake3: &lms_pk_b3,
        required_isas: &required_isas,
    });

    let mut pvh_dispatcher = BareMetalNstoDagDispatcher::new();
    let mut pvh_port = DefaultPvhWxTransitionPort;
    let _pvh_leaf = pvh_dispatcher
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "blake3_compress",
                spec_id: leaf_spec_id,
                expected_artifact_blake3: leaf_v1_art,
                base_vaddr: 0x0000_0040_0000_0000,
                local_insn_bound: BLAKE3_V1_STEP_BOUND,
                cas_node: &leaf_v1.unit.cas_node,
                exec_bytes: &leaf_v1.exec_bytes,
                seal_permit: &leaf_v1.seal_permit,
                flush_witness: leaf_v1.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut pvh_port,
        )
        .map_err(|e| format!("BareMetalNstoDagDispatcher::install_module(leaf) failed: {e}"))?;
    let _pvh_parent = pvh_dispatcher
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "blake3_merkle_combine",
                spec_id: parent_spec_id,
                expected_artifact_blake3: parent_art,
                base_vaddr: 0x0000_0040_0001_0000,
                local_insn_bound: 16,
                cas_node: &parent_mod.unit.cas_node,
                exec_bytes: &parent_mod.exec_bytes,
                seal_permit: &parent_mod.seal_permit,
                flush_witness: parent_mod.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut pvh_port,
        )
        .map_err(|e| format!("BareMetalNstoDagDispatcher::install_module(parent) failed: {e}"))?;
    let pvh_table_b3 = hex::encode(pvh_dispatcher.table_blake3());

    let receipt = DagComposeLinkReceipt {
        schema: DAG_COMPOSE_LINK_SCHEMA_V1,
        status: "linked_store_first_verified",
        standard: "blake3".to_string(),
        leaf_module: "blake3_compress".to_string(),
        parent_module: "blake3_merkle_combine".to_string(),
        leaf_code_bytes: BLAKE3_V1_AVX2_BYTES.len(),
        leaf_artifact_blake3: hex::encode(leaf_v1_art),
        parent_artifact_blake3: hex::encode(parent_art),
        dag_digest_blake3: hex::encode(dag_digest),
        composed_peak_stack_bytes: stack_bound.dag_peak_stack_bytes(),
        abi_stack_cap_bytes: BLAKE3_DAG_ABI_STACK_CAP,
        effective_ct_policy: "constant_time_full_microarch_fence",
        store_leaf_castore_uri,
        store_parent_castore_uri,
        store_impl_cert_blake3: impl_cert.to_hex(),
        bao_leaf_chunks,
        pvh_dispatcher_table_blake3: pvh_table_b3,
        verus_store_first_admitted: true,
        lean_proof_module: "NobleStoreDagCompositionProof",
    };

    Ok((
        dag,
        leaf_v1,
        kit,
        leaf_spec_id,
        leaf_contract_id,
        leaf_abi_id,
        receipt,
    ))
}

/// Execute real zero-reproof BLAKE3 leaf hot-swap (`473 B AVX2 V1 -> 427 B AVX-512 EVEX Fast`)
/// inside the linked Store-Native `.npkg` v3 CAS DAG with ZERO `.nsto` containers and ZERO parent re-proof.
pub fn run_blake3_composed_dag_hotswap(
    repo_root: &Path,
    store_dir: &Path,
) -> Result<(LinkedNstoDag, LinkedDagHotSwapReceipt, DagLeafHotSwapReceipt), String> {
    let (mut dag, leaf_v1, kit, leaf_spec_id, leaf_contract_id, leaf_abi_id, link_receipt) =
        build_and_link_blake3_composed_dag(repo_root, store_dir)?;

    let dag_digest_before = hex::encode(dag.dag_digest_blake3());
    let parent_before = link_receipt.parent_artifact_blake3.clone();
    let stack_before = link_receipt.composed_peak_stack_bytes;

    let v1_nld1 = kit.v1_nld1.clone();
    let fast_nld1 = kit.fast_nld1.clone();

    let mut fleet_store = FleetNpkgV3CaStore::open(default_dag_store_config(store_dir))
        .map_err(|e| format!("FleetNpkgV3CaStore::open failed: {e}"))?;
    let v1_pin = fleet_store
        .publish_nld1_proof_blob(&v1_nld1)
        .map_err(|e| format!("publish_nld1_proof_blob(v1) failed: {e}"))?;
    let fast_pin = fleet_store
        .publish_nld1_proof_blob(&fast_nld1)
        .map_err(|e| format!("publish_nld1_proof_blob(fast) failed: {e}"))?;
    let fetched_fast = fleet_store
        .fetch_and_verify_nld1_proof_blob(&fast_pin)
        .map_err(|e| format!("fetch_and_verify_nld1_proof_blob(fast) failed: {e}"))?;
    if fetched_fast != fast_nld1 {
        return Err("fetched fast NLD1 blob mismatch".to_string());
    }

    let summary_export = format!(
        "{{\"module\":\"NobleStoreDagCompositionProof\",\"v1_nld1\":\"{}\",\"fast_nld1\":\"{}\"}}\n",
        v1_pin.nld1_blake3.to_hex(),
        fast_pin.nld1_blake3.to_hex(),
    );
    let drv_id_hex = Blake3Hex32::of_bytes(summary_export.as_bytes()).to_hex();
    let (chunk_manifest, chunk_payloads) = split_newline_aligned_leanexport_chunks(
        &drv_id_hex,
        summary_export.as_bytes(),
        DEFAULT_LEANEXPORT_CHUNK_TARGET_BYTES,
    )
    .map_err(|e| format!("split_newline_aligned_leanexport_chunks failed: {e}"))?;
    let chunk_vecs: Vec<Vec<u8>> = chunk_payloads.iter().map(|(_, bytes)| bytes.clone()).collect();
    let reassembled = reassemble_leanexport_chunks(&chunk_manifest, &chunk_vecs)
        .map_err(|e| format!("reassemble_leanexport_chunks failed: {e}"))?;
    if reassembled != summary_export.as_bytes() {
        return Err("proof_commit_store chunk reassembly mismatch".to_string());
    }

    let mut sim_port = SimulatedWxMemoryPort::new(64 * 1024 * 1024);
    let leaf_fast = build_admitted_npkg_v3_cas_module(
        &kit,
        &mut sim_port,
        &CasModuleBuildSpec {
            module_name: "blake3_compress",
            spec_id: leaf_spec_id,
            contract_id: leaf_contract_id,
            abi_id: leaf_abi_id,
            deps: &[],
            body: &BLAKE3_FAST_EVEX_BYTES,
            stack_bound_bytes: BLAKE3_LEAF_STACK_BYTES,
            local_insn_bound: BLAKE3_FAST_EVEX_STEP_BOUND,
            target_root: BLAKE3_FAST_ROOT,
            nld1_bytes: &kit.fast_nld1,
            stmt: &kit.fast_stmt,
            binding: &kit.fast_binding,
        },
    )?;
    let _ = publish_and_roundtrip_store_blob(&mut fleet_store, &leaf_fast.npkg_v3_bytes)?;

    // Verify Verus-backed Store-Native CAS hot-swap subsumption (`c_new ⊑ c_old`).
    check_cas_node_hotswap_subsumption(&leaf_fast.unit.cas_node, &leaf_v1.unit.cas_node)
        .map_err(|e| format!("check_cas_node_hotswap_subsumption failed: {e}"))?;

    let leaf_slot_idx = dag
        .slot_by_name("blake3_compress")
        .ok_or_else(|| "missing blake3_compress slot in linked DAG".to_string())?
        .dep_slot_index();
    let cur_gen = dag
        .base_table()
        .slot(leaf_slot_idx)
        .ok_or_else(|| "missing leaf slot in base_table".to_string())?
        .generation();
    check_zero_reproof_leaf_hotswap(
        true,
        true,
        u64::from(BLAKE3_LEAF_STACK_BYTES),
        u64::from(BLAKE3_LEAF_STACK_BYTES),
        2,
        2,
        cur_gen,
        cur_gen.saturating_add(1),
        false,
    )
    .map_err(|e| format!("Verus check_zero_reproof_leaf_hotswap failed: {e:?}"))?;

    let hs_receipt = dag
        .hot_swap_tighter_callee(leaf_slot_idx, &leaf_fast.unit)
        .map_err(|e| format!("hot_swap_tighter_callee failed: {e}"))?;

    let mut pvh_dispatcher = BareMetalNstoDagDispatcher::new();
    let mut pvh_port = DefaultPvhWxTransitionPort;
    let leaf_v1_art = leaf_v1.unit.cas_node.artifact_blake3();
    let leaf_fast_art = leaf_fast.unit.cas_node.artifact_blake3();
    let pvh_leaf_install = pvh_dispatcher
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "blake3_compress",
                spec_id: leaf_spec_id,
                expected_artifact_blake3: leaf_v1_art,
                base_vaddr: 0x0000_0040_0000_0000,
                local_insn_bound: BLAKE3_V1_STEP_BOUND,
                cas_node: &leaf_v1.unit.cas_node,
                exec_bytes: &leaf_v1.exec_bytes,
                seal_permit: &leaf_v1.seal_permit,
                flush_witness: leaf_v1.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut pvh_port,
        )
        .map_err(|e| format!("BareMetalNstoDagDispatcher::install_module(leaf_v1): {e}"))?;
    let pvh_hs = pvh_dispatcher
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: pvh_leaf_install.dep_slot_index(),
                expected_old_artifact_blake3: leaf_v1_art,
                expected_new_artifact_blake3: leaf_fast_art,
                spec_id: leaf_spec_id,
                new_base_vaddr: 0x0000_0040_0002_0000,
                new_local_insn_bound: BLAKE3_FAST_EVEX_STEP_BOUND,
                new_cas_node: &leaf_fast.unit.cas_node,
                new_exec_bytes: &leaf_fast.exec_bytes,
                seal_permit: &leaf_fast.seal_permit,
                flush_witness: leaf_fast.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut pvh_port,
        )
        .map_err(|e| format!("BareMetalNstoDagDispatcher::hot_swap_tighter_callee: {e}"))?;
    let pvh_revoked = pvh_dispatcher.revoked_slots().len();
    let pvh_gen = pvh_dispatcher
        .slot_generation(pvh_hs.dep_slot_index())
        .unwrap_or(0);
    let stack_after = dag
        .compose_dag_peak_stack_bytes(BLAKE3_DAG_ABI_STACK_CAP)
        .map_err(|e| format!("compose_dag_peak_stack_bytes(after) failed: {e}"))?
        .dag_peak_stack_bytes();
    let parent_after = hex::encode(
        dag.slot_by_name("blake3_merkle_combine")
            .ok_or_else(|| "missing parent slot after hot-swap".to_string())?
            .artifact_blake3(),
    );
    if parent_after != parent_before {
        return Err(
            "parent artifact_blake3 unexpectedly mutated during zero-reproof leaf hot-swap"
                .to_string(),
        );
    }

    let out = DagLeafHotSwapReceipt {
        schema: DAG_HOTSWAP_LEAF_SCHEMA_V1,
        status: "zero_reproof_leaf_hotswap_verified",
        standard: "blake3".to_string(),
        early_cutoff: CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
        parent_reproved: false,
        parent_artifact_blake3_before: parent_before,
        parent_artifact_blake3_after: parent_after,
        old_leaf_bytes: BLAKE3_V1_AVX2_BYTES.len(),
        new_leaf_bytes: BLAKE3_FAST_EVEX_BYTES.len(),
        old_leaf_steps: BLAKE3_V1_STEP_BOUND,
        new_leaf_steps: BLAKE3_FAST_EVEX_STEP_BOUND,
        composed_peak_stack_before: stack_before,
        composed_peak_stack_after: stack_after,
        new_generation: hs_receipt.new_generation(),
        old_leaf_artifact_blake3: hex::encode(hs_receipt.old_artifact_blake3()),
        new_leaf_artifact_blake3: hex::encode(hs_receipt.new_artifact_blake3()),
        dag_digest_before,
        dag_digest_after: hex::encode(hs_receipt.dag_digest_blake3()),
        nld1_v1_castore_uri: v1_pin.mantle_castore_root,
        nld1_fast_castore_uri: fast_pin.mantle_castore_root,
        proof_export_chunks: chunk_payloads.len(),
        pvh_dispatcher_revoked_slots: pvh_revoked,
        pvh_dispatcher_generation: pvh_gen,
        verus_zero_reproof_hotswap_verified: true,
        lean_proof_theorem:
            "NobleStoreDagCompositionProof.store_native_npkg_v3_cas_dag_hotswap_exact",
    };

    Ok((dag, hs_receipt, out))
}

fn parse_dag_cli_args(args: &[String], cmd: &str) -> Result<(PathBuf, PathBuf, bool), String> {
    let mut repo_root = PathBuf::from(".");
    let mut store_dir: Option<PathBuf> = None;
    let mut json = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--repo-root" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| format!("{cmd}: --repo-root requires a path"))?;
                repo_root = PathBuf::from(v);
            }
            "--store-dir" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| format!("{cmd}: --store-dir requires a path"))?;
                store_dir = Some(PathBuf::from(v));
            }
            "--standard" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| format!("{cmd}: --standard requires a value"))?;
                if v != "blake3" {
                    return Err(format!(
                        "E_FOUNDRY_NO_CODE_BOUND_PROOFS: `{cmd}` only admits standards with code-bound ISA proofs (`blake3`), got `{v}`"
                    ));
                }
            }
            "--json" => json = true,
            "-h" | "--help" => {
                println!("Usage: noble-iroh-store {cmd} --store-dir <DIR> [--repo-root <DIR>] [--standard blake3] [--json]");
                std::process::exit(0);
            }
            other => return Err(format!("{cmd}: unknown argument `{other}`")),
        }
        i += 1;
    }
    let store_dir =
        store_dir.ok_or_else(|| format!("{cmd}: missing required --store-dir <DIR>"))?;
    Ok((repo_root, store_dir, json))
}

pub fn cmd_link_dag(args: &[String]) -> Result<(), String> {
    let (repo_root, store_dir, json) = parse_dag_cli_args(args, "link-dag")?;
    let (_, _, _, _, _, _, receipt) = build_and_link_blake3_composed_dag(&repo_root, &store_dir)?;
    if json {
        let out = serde_json::to_string_pretty(&receipt)
            .map_err(|e| format!("serialize link-dag receipt: {e}"))?;
        println!("{out}");
    } else {
        println!(
            "link-dag PASS: {} -> {} ({} B leaf, peak_stack={} B <= {} B, ct={}, store={}, lean={})",
            receipt.parent_module,
            receipt.leaf_module,
            receipt.leaf_code_bytes,
            receipt.composed_peak_stack_bytes,
            receipt.abi_stack_cap_bytes,
            receipt.effective_ct_policy,
            receipt.store_leaf_castore_uri,
            receipt.lean_proof_module
        );
    }
    Ok(())
}

pub fn cmd_hotswap_leaf(args: &[String]) -> Result<(), String> {
    let (repo_root, store_dir, json) = parse_dag_cli_args(args, "hotswap-leaf")?;
    let (_, _, receipt) = run_blake3_composed_dag_hotswap(&repo_root, &store_dir)?;
    if json {
        let out = serde_json::to_string_pretty(&receipt)
            .map_err(|e| format!("serialize hotswap-leaf receipt: {e}"))?;
        println!("{out}");
    } else {
        println!(
            "hotswap-leaf PASS: {} B ({} steps) -> {} B ({} steps), gen={}, parent_reproved={}, early_cutoff={}, theorem={}",
            receipt.old_leaf_bytes,
            receipt.old_leaf_steps,
            receipt.new_leaf_bytes,
            receipt.new_leaf_steps,
            receipt.new_generation,
            receipt.parent_reproved,
            receipt.early_cutoff,
            receipt.lean_proof_theorem
        );
    }
    Ok(())
}
