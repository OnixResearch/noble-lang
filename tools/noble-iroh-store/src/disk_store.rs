#![forbid(unsafe_code)]
//! Network-adapter persistence (`DiskPeerBook` + `load_or_create_node_secret_key`) for
//! `noble-iroh-store`, re-exporting all offline local persistence (`DataDirLayout`,
//! `DiskBlobStore`, `DiskDocIndex`, `gc_unreferenced_blobs`, `write_file_atomic_nofollow`)
//! from `noble-store-core::local_disk`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};
use std::path::PathBuf;
use std::sync::atomic::{compiler_fence, Ordering};

use iroh::{EndpointAddr, EndpointId, SecretKey};
use serde::{Deserialize, Serialize};

pub use noble_store_core::local_disk::{
    gc_unreferenced_blobs, write_file_atomic_nofollow, DataDirLayout, DiskBlobStore, DiskDocIndex,
    GcReport, LocalOfflineStore, MAX_DISK_BLOBS, MAX_DISK_DOC_ENTRIES, MAX_DOC_RECORD_BYTES,
};

use crate::core::{reject_duplicate_json_keys, Blake3Hex32, CoreError};
use crate::fs_slot::{
    atomic_write_via_nofollow_temp, atomic_write_via_nofollow_temp_mode, next_atomic_write_seq,
    read_regular_file_nofollow, verify_existing_dir_no_symlinks,
};
use noble_store_core::local_disk::{map_read_err, reject_symlink_dest};

/// Hard capacity cap on persisted remote peers in `DiskPeerBook`.
pub const MAX_PERSISTED_PEERS: usize = 256;
/// Reserved slots in `DiskPeerBook` protected for configured seed peers (never evicted by gossip).
pub const MAX_RESERVED_SEED_PEERS: usize = 64;
/// Hard capacity cap on gossip seen/quarantine inventory entries.
pub const MAX_GOSSIP_INV_ENTRIES: usize = 1024;
/// Hard cap on `peers.json` file size (512 KiB).
pub const MAX_PEER_BOOK_BYTES: usize = 512 * 1024;
/// Owner-only Unix file mode for `node.key`.
pub const NODE_KEY_FILE_MODE: u32 = 0o600;

const MAX_NODE_KEY_FILE_BYTES: usize = 128;
const PEER_BOOK_SCHEMA: &str = "noble-world-peer-book/v1";

struct ZeroizingBytes(Vec<u8>);

impl Drop for ZeroizingBytes {
    fn drop(&mut self) {
        for b in &mut self.0 {
            *b = 0;
        }
        let _ = std::hint::black_box(self.0.as_slice());
        compiler_fence(Ordering::SeqCst);
    }
}

struct ZeroizingKey([u8; 32]);

impl Drop for ZeroizingKey {
    fn drop(&mut self) {
        for b in &mut self.0 {
            *b = 0;
        }
        let _ = std::hint::black_box(&self.0);
        compiler_fence(Ordering::SeqCst);
    }
}

fn open_node_key_nofollow(key_path: &std::path::Path) -> Result<fs::File, std::io::Error> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(crate::fs_slot::o_nofollow_flag());
    }
    opts.open(key_path)
}

fn verify_node_key_fd_metadata(
    file: &fs::File,
    key_path: &std::path::Path,
) -> Result<fs::Metadata, CoreError> {
    let meta = file.metadata().map_err(|e| {
        CoreError::Transport(format!("fstat node.key `{}`: {e}", key_path.display()))
    })?;
    if !meta.is_file() {
        return Err(CoreError::Transport(format!(
            "node.key `{}` must be a regular file",
            key_path.display()
        )));
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode() & 0o777;
        if (mode & 0o077) != 0 {
            return Err(CoreError::Transport(format!(
                "node.key `{}` has insecure permissions 0o{:03o} (group/other access forbidden; expected 0o600)",
                key_path.display(),
                mode
            )));
        }
    }
    Ok(meta)
}

/// Load the persistent `0o600` node identity key from `<data_dir>/node.key`,
/// or create it atomically if absent so `EndpointId` is stable across restarts.
pub fn load_or_create_node_secret_key(layout: &DataDirLayout) -> Result<SecretKey, CoreError> {
    verify_existing_dir_no_symlinks(layout.root_dir())?;
    let key_path = layout.node_key_path();
    match open_node_key_nofollow(key_path) {
        Ok(file) => {
            let meta = verify_node_key_fd_metadata(&file, key_path)?;
            if meta.len() > MAX_NODE_KEY_FILE_BYTES as u64 {
                return Err(CoreError::Transport(format!(
                    "node.key `{}` size {} exceeds cap {MAX_NODE_KEY_FILE_BYTES}",
                    key_path.display(),
                    meta.len()
                )));
            }
            let mut raw = ZeroizingBytes(Vec::with_capacity(
                usize::try_from(meta.len()).unwrap_or(MAX_NODE_KEY_FILE_BYTES),
            ));
            let cap = (MAX_NODE_KEY_FILE_BYTES as u64).saturating_add(1);
            file.take(cap).read_to_end(&mut raw.0).map_err(|e| {
                CoreError::Transport(format!("read node.key `{}`: {e}", key_path.display()))
            })?;
            if raw.0.len() > MAX_NODE_KEY_FILE_BYTES {
                return Err(CoreError::Transport(format!(
                    "node.key `{}` grew past {MAX_NODE_KEY_FILE_BYTES} bytes",
                    key_path.display()
                )));
            }
            let text = std::str::from_utf8(&raw.0)
                .map_err(|e| CoreError::Transport(format!("node.key invalid UTF-8: {e}")))?
                .trim();
            let parsed = Blake3Hex32::parse_hex(text)
                .map_err(|e| CoreError::Transport(format!("node.key invalid hex: {e}")))?;
            let key_bytes = ZeroizingKey(*parsed.as_bytes());
            Ok(SecretKey::from_bytes(&key_bytes.0))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let key = SecretKey::generate();
            let raw_key = ZeroizingKey(key.to_bytes());
            let mut encoded_str = hex::encode(raw_key.0);
            encoded_str.push('\n');
            let encoded = ZeroizingBytes(encoded_str.into_bytes());
            let seq = next_atomic_write_seq();
            let tmp_path = layout
                .root_dir()
                .join(format!(".node.key.tmp.{}.{seq}", std::process::id()));
            atomic_write_via_nofollow_temp_mode(
                &tmp_path,
                key_path,
                &encoded.0,
                Some(NODE_KEY_FILE_MODE),
            )
            .map_err(CoreError::Transport)?;
            let created_fd = open_node_key_nofollow(key_path).map_err(|err| {
                CoreError::Transport(format!(
                    "re-open created node.key `{}`: {err}",
                    key_path.display()
                ))
            })?;
            let _ = verify_node_key_fd_metadata(&created_fd, key_path)?;
            Ok(key)
        }
        Err(e) => Err(CoreError::Transport(format!(
            "open node.key `{}` (O_NOFOLLOW): {e}",
            key_path.display()
        ))),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PeerBookWire {
    schema: String,
    peers: Vec<EndpointAddr>,
}

/// Bounded, crash-safe persistent peer book stored atomically in `<data_dir>/peers.json`.
#[derive(Debug, Clone)]
pub struct DiskPeerBook {
    peers_path: PathBuf,
    peers: BTreeMap<EndpointId, EndpointAddr>,
    seed_peers: BTreeSet<EndpointId>,
    non_seed_order: VecDeque<EndpointId>,
}

impl DiskPeerBook {
    pub fn open(peers_path: PathBuf) -> Result<Self, CoreError> {
        let parent = peers_path.parent().ok_or_else(|| {
            CoreError::Transport(format!("peers path `{}` has no parent", peers_path.display()))
        })?;
        verify_existing_dir_no_symlinks(parent)?;
        reject_symlink_dest(&peers_path)?;

        let mut peers = BTreeMap::new();
        let mut non_seed_order = VecDeque::new();
        match fs::symlink_metadata(&peers_path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CoreError::Transport(format!(
                        "peers.json `{}` must be a non-symlink regular file",
                        peers_path.display()
                    )));
                }
                let raw = read_regular_file_nofollow(&peers_path, MAX_PEER_BOOK_BYTES)
                    .map_err(|e| map_read_err(&peers_path, e))?;
                reject_duplicate_json_keys(&raw)?;
                let wire: PeerBookWire = serde_json::from_slice(&raw)
                    .map_err(|e| CoreError::MalformedJson(format!("peers.json: {e}")))?;
                let PeerBookWire {
                    schema,
                    peers: wire_peers,
                } = wire;
                if schema != PEER_BOOK_SCHEMA {
                    return Err(CoreError::MalformedJson(format!(
                        "unexpected peers.json schema `{schema}`"
                    )));
                }
                for addr in wire_peers {
                    if peers.len() >= MAX_PERSISTED_PEERS && !peers.contains_key(&addr.id) {
                        break;
                    }
                    let is_new = !peers.contains_key(&addr.id);
                    peers.insert(addr.id, addr.clone());
                    if is_new && non_seed_order.len() < MAX_PERSISTED_PEERS {
                        non_seed_order.push_back(addr.id);
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "stat peers.json `{}`: {e}",
                    peers_path.display()
                )));
            }
        }

        Ok(Self {
            peers_path,
            peers,
            seed_peers: BTreeSet::new(),
            non_seed_order,
        })
    }

    fn has_evictable_non_seed(&self) -> bool {
        self.non_seed_order
            .iter()
            .any(|id| !self.seed_peers.contains(id) && self.peers.contains_key(id))
    }

    pub fn register_seed_peer(&mut self, addr: EndpointAddr) -> bool {
        let policy = noble_pcc_core::gossip_peer_core::SeedPeerPolicy {
            max_persisted_peers: MAX_PERSISTED_PEERS,
            max_reserved_seed_peers: MAX_RESERVED_SEED_PEERS,
        };
        let snap = noble_pcc_core::gossip_peer_core::PeerTableSnapshot {
            total_peers: self.peers.len(),
            seed_peers: self.seed_peers.len(),
            target_is_seed: self.seed_peers.contains(&addr.id),
            target_exists: self.peers.contains_key(&addr.id),
            evictable_non_seed_available: self.has_evictable_non_seed(),
        };
        match noble_pcc_core::gossip_peer_core::decide_seed_peer_register(policy, snap) {
            noble_pcc_core::gossip_peer_core::PeerBookAction::RejectInvalidPolicy
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectSeedImmutable
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectCapacityFull => {
                return false;
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::EvictNonSeedThenInsert => {
                let mut evicted = false;
                while let Some(oldest) = self.non_seed_order.pop_front() {
                    if !self.seed_peers.contains(&oldest) && self.peers.remove(&oldest).is_some() {
                        evicted = true;
                        break;
                    }
                }
                if !evicted {
                    return false;
                }
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::UpdateExisting
            | noble_pcc_core::gossip_peer_core::PeerBookAction::InsertDirect => {}
        }
        self.non_seed_order.retain(|id| *id != addr.id);
        self.seed_peers.insert(addr.id);
        self.peers.insert(addr.id, addr);
        true
    }

    pub fn upsert_peer(&mut self, addr: EndpointAddr) -> bool {
        if let std::collections::btree_map::Entry::Occupied(mut e) = self.peers.entry(addr.id) {
            e.insert(addr);
            return true;
        }
        if self.peers.len() >= MAX_PERSISTED_PEERS {
            return false;
        }
        let id = addr.id;
        self.peers.insert(id, addr);
        if !self.seed_peers.contains(&id) && self.non_seed_order.len() < MAX_PERSISTED_PEERS {
            self.non_seed_order.push_back(id);
        }
        true
    }

    pub fn upsert_learned_peer(&mut self, addr: EndpointAddr) -> bool {
        // Configured/pinned seed peers are strictly immutable against untrusted gossip overwrites
        // (enforced by Verus-verified `gossip_peer_core::decide_learned_peer_upsert`).
        let policy = noble_pcc_core::gossip_peer_core::SeedPeerPolicy {
            max_persisted_peers: MAX_PERSISTED_PEERS,
            max_reserved_seed_peers: MAX_RESERVED_SEED_PEERS,
        };
        let snap = noble_pcc_core::gossip_peer_core::PeerTableSnapshot {
            total_peers: self.peers.len(),
            seed_peers: self.seed_peers.len(),
            target_is_seed: self.seed_peers.contains(&addr.id),
            target_exists: self.peers.contains_key(&addr.id),
            evictable_non_seed_available: self.has_evictable_non_seed(),
        };
        match noble_pcc_core::gossip_peer_core::decide_learned_peer_upsert(policy, snap) {
            noble_pcc_core::gossip_peer_core::PeerBookAction::RejectInvalidPolicy
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectSeedImmutable
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectCapacityFull => {
                return false;
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::UpdateExisting => {
                if let std::collections::btree_map::Entry::Occupied(mut e) =
                    self.peers.entry(addr.id)
                {
                    e.insert(addr);
                    return true;
                }
                return false;
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::EvictNonSeedThenInsert => {
                let mut evicted = false;
                while let Some(oldest) = self.non_seed_order.pop_front() {
                    if !self.seed_peers.contains(&oldest) && self.peers.remove(&oldest).is_some() {
                        evicted = true;
                        break;
                    }
                }
                if !evicted {
                    return false;
                }
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::InsertDirect => {}
        }
        let id = addr.id;
        self.peers.insert(id, addr);
        if self.non_seed_order.len() < MAX_PERSISTED_PEERS {
            self.non_seed_order.push_back(id);
        }
        true
    }

    pub fn evict_non_seed_peer(&mut self, id: &EndpointId) -> bool {
        if !noble_pcc_core::gossip_peer_core::decide_peer_eviction(
            self.seed_peers.contains(id),
            self.peers.contains_key(id),
        ) {
            return false;
        }
        if self.peers.remove(id).is_some() {
            self.non_seed_order.retain(|existing| existing != id);
            return true;
        }
        false
    }

    pub fn is_seed(&self, id: &EndpointId) -> bool {
        self.seed_peers.contains(id)
    }

    pub fn save(&self) -> Result<(), CoreError> {
        let parent = self.peers_path.parent().ok_or_else(|| {
            CoreError::Transport(format!(
                "peers path `{}` has no parent",
                self.peers_path.display()
            ))
        })?;
        verify_existing_dir_no_symlinks(parent)?;
        reject_symlink_dest(&self.peers_path)?;

        let wire = PeerBookWire {
            schema: PEER_BOOK_SCHEMA.to_string(),
            peers: self.peers.values().cloned().collect(),
        };
        let bytes = serde_json::to_vec_pretty(&wire)
            .map_err(|e| CoreError::MalformedJson(format!("serialize peers.json: {e}")))?;
        if bytes.len() > MAX_PEER_BOOK_BYTES {
            return Err(CoreError::Transport(format!(
                "peers.json size {} exceeds MAX_PEER_BOOK_BYTES ({MAX_PEER_BOOK_BYTES})",
                bytes.len()
            )));
        }

        let seq = next_atomic_write_seq();
        let tmp_path = parent.join(format!(".peers.json.tmp.{}.{seq}", std::process::id()));
        atomic_write_via_nofollow_temp(&tmp_path, &self.peers_path, &bytes)
            .map_err(CoreError::Transport)?;
        Ok(())
    }

    pub fn peers(&self) -> Vec<EndpointAddr> {
        self.peers.values().cloned().collect()
    }

    pub fn get(&self, id: &EndpointId) -> Option<EndpointAddr> {
        self.peers.get(id).cloned()
    }

    pub fn contains(&self, id: &EndpointId) -> bool {
        self.peers.contains_key(id)
    }

    pub fn len(&self) -> usize {
        self.peers.len()
    }

    pub fn is_empty(&self) -> bool {
        self.peers.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, BlobStorePort,
        CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractId,
        DocIndexEntry, DocIndexPort, ImplBundle, ImplBundleParams, IsaTarget, PeakStackBinding,
        SlotTablePort, SpecId, WorldStoreSyncEngine,
    };
    use crate::fs_slot::AtomicFsSlotTable;
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
    };
    use std::sync::atomic::{AtomicU64, Ordering};

    static DISK_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_data_dir(label: &str) -> PathBuf {
        let seq = DISK_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-iroh-disk-store-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn mint_test_receipt(bundle: &ImplBundle) -> AdmissionReceipt {
        let checker = *blake3::hash(b"disk-store-test-checker").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).unwrap();
        let dom = InputDomain::new("unit", BTreeMap::new()).unwrap();
        let step_b = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            BoundExpr::Const(bundle.claimed_step_bound()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "DiskTest.step",
        )
        .unwrap();
        let stack_b = ProvenBound::new(
            ResourceUnit::StackBytes,
            dom,
            BoundExpr::Const(bundle.claimed_stack_bytes()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "DiskTest.stack",
        )
        .unwrap();
        let thm = |n: &str| {
            TheoremRef::new("DiskTest", n, *blake3::hash(n.as_bytes()).as_bytes()).unwrap()
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let auth = policy
            .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
            .unwrap();
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "disk_test".to_string(),
                artifact_blake3: *bundle.artifact_blake3().as_bytes(),
                source_ssa_blake3: *blake3::hash(b"disk_ssa").as_bytes(),
                spec_id: Some(spec_bytes),
                checker_digest: checker,
                statement_authority: auth,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm("ret")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm("out")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
                    private_frame_extent: PropertyStatus::Established(thm("frame")),
                    stack_safety: PropertyStatus::Established(thm("ss")),
                    return_slot_integrity: PropertyStatus::Established(thm("rs")),
                    region_frame_disjointness: PropertyStatus::Established(thm("rd")),
                    stack_bound: PropertyStatus::Established(stack_b.clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: thm("spec"),
                }),
                termination: PropertyStatus::Established(thm("term")),
                execution_bound: ResourceEvidence::proven(step_b),
                access_safety: PropertyStatus::Established(thm("acc")),
                abi_restoration: PropertyStatus::Established(thm("abi")),
                leakage: None,
            },
        )
        .unwrap();
        let cap = policy.authorize(&ev, ReleaseProfile::CallableCallee).unwrap();
        let binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("peakStack", bundle.claimed_stack_bytes())
                .unwrap(),
            transitive_deps: Vec::new(),
        })
        .unwrap();
        AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_b,
                callee_binding: binding,
                checker_summary: "disk-test-ok".to_string(),
            },
        )
        .unwrap()
    }

    struct TestAcceptVerifier;
    impl AdmissionVerifierPort for TestAcceptVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            AdmissionVerdict::Verified(Box::new(mint_test_receipt(bundle)))
        }
    }

    #[test]
    fn disk_store_persists_node_key_blobs_docs_peers_and_gcs_only_orphans() {
        let dir = temp_data_dir("persist-gc");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let key1 = load_or_create_node_secret_key(&layout).unwrap();
        let key2 = load_or_create_node_secret_key(&layout).unwrap();
        assert_eq!(key1.public(), key2.public(), "EndpointId must be deterministic across reloads");

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(layout.node_key_path()).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600, "node.key must be 0o600");
        }

        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).unwrap();
        let docs = DiskDocIndex::open_from_layout(&layout).unwrap();
        let mut slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).unwrap();

        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"disk-abi"));
        let active_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-contract")),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 50,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "ok".to_string(),
        })
        .unwrap();
        let active_wire = active_bundle.to_wire_bytes().unwrap();
        let active_blob_hash = blobs.put_blob(&active_wire).unwrap();

        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());
        let verifier = TestAcceptVerifier;
        engine
            .verify_and_admit_bundle(active_bundle.clone(), &verifier, &mut slots)
            .unwrap();

        let doc_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-contract")),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 100,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "ok2".to_string(),
        })
        .unwrap();
        let doc_wire = doc_bundle.to_wire_bytes().unwrap();
        let doc_blob_hash = blobs.put_blob(&doc_wire).unwrap();
        docs.publish_entry(DocIndexEntry {
            key: doc_bundle.doc_key(),
            author: AuthorId::parse("peer-a").unwrap(),
            blob_hash: doc_blob_hash.clone(),
            claimed_len: doc_wire.len() as u64,
        })
        .unwrap();

        let orphan_bytes = b"orphan-unreferenced-blob-payload".to_vec();
        let orphan_hash = blobs.put_blob(&orphan_bytes).unwrap();
        let stale_tmp = layout.blobs_dir().join(".stale.blob.tmp.4194305.1");
        fs::write(&stale_tmp, b"partial-tmp").unwrap();

        let mut peer_book = DiskPeerBook::open(layout.peers_path().to_path_buf()).unwrap();
        let fake_peer = EndpointAddr::new(SecretKey::generate().public());
        assert!(peer_book.upsert_peer(fake_peer.clone()));
        peer_book.save().unwrap();

        drop(slots);
        let layout2 = DataDirLayout::open(dir.clone()).unwrap();
        let blobs2 = DiskBlobStore::open(layout2.blobs_dir().to_path_buf()).unwrap();
        let docs2 = DiskDocIndex::open_from_layout(&layout2).unwrap();
        let slots2 = AtomicFsSlotTable::new(layout2.slots_dir().to_path_buf()).unwrap();
        let peer_book2 = DiskPeerBook::open(layout2.peers_path().to_path_buf()).unwrap();

        assert_eq!(peer_book2.len(), 1);
        assert!(peer_book2.contains(&fake_peer.id));
        assert_eq!(docs2.list_impls_for_abi(&abi_id, 16).unwrap().len(), 1);

        let gc = gc_unreferenced_blobs(&layout2, &blobs2, &docs2, &slots2, &slots2.list_slots())
            .unwrap();
        assert_eq!(gc.retained_blobs, 2, "must retain slot-pinned + doc-pinned blobs");
        assert_eq!(gc.deleted_blobs, 1, "must delete only the orphan blob");
        assert_eq!(gc.stale_tmps_deleted, 1, "must delete stale tmp");
        assert_eq!(
            gc.reclaimed_bytes,
            (orphan_bytes.len() as u64) + (b"partial-tmp".len() as u64)
        );
        assert!(blobs2.contains_blob(&active_blob_hash).unwrap());
        assert!(blobs2.contains_blob(&doc_blob_hash).unwrap());
        assert!(!blobs2.contains_blob(&orphan_hash).unwrap());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_file_atomic_nofollow_and_peer_book_seed_reservation_hardening() {
        let dir = temp_data_dir("atomic-nofollow-seed-book");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let status_path = dir.join("status.json");
        write_file_atomic_nofollow(&status_path, br#"{"status":"ok"}"#).unwrap();
        assert_eq!(fs::read_to_string(&status_path).unwrap(), r#"{"status":"ok"}"#);

        let mut book = DiskPeerBook::open(layout.peers_path().to_path_buf()).unwrap();
        let seed_a = EndpointAddr::new(SecretKey::generate().public());
        let seed_b = EndpointAddr::new(SecretKey::generate().public());
        assert!(book.register_seed_peer(seed_a.clone()));
        assert!(book.register_seed_peer(seed_b.clone()));
        for _ in 0..300 {
            let learned = EndpointAddr::new(SecretKey::generate().public());
            assert!(book.upsert_learned_peer(learned));
        }
        assert!(book.contains(&seed_a.id), "seed A must survive non-seed flood");
        assert!(book.contains(&seed_b.id), "seed B must survive non-seed flood");
        assert!(book.is_seed(&seed_a.id));
        assert!(!book.evict_non_seed_peer(&seed_a.id), "seed peers must never be evicted");
        assert!(book.len() <= MAX_PERSISTED_PEERS);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gossip_learned_peer_cannot_overwrite_pinned_seed_peer_addr() {
        let dir = temp_data_dir("seed-peer-immutable");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let mut book = DiskPeerBook::open(layout.peers_path().to_path_buf()).unwrap();

        let seed_id = SecretKey::generate().public();
        let legit_sock: std::net::SocketAddr = "127.0.0.1:41001".parse().unwrap();
        let spoof_sock: std::net::SocketAddr = "198.51.100.77:9999".parse().unwrap();
        let pinned_seed = EndpointAddr::from_parts(seed_id, [iroh::TransportAddr::Ip(legit_sock)]);
        let spoofed_gossip =
            EndpointAddr::from_parts(seed_id, [iroh::TransportAddr::Ip(spoof_sock)]);

        assert!(book.register_seed_peer(pinned_seed.clone()));
        assert!(
            !book.upsert_learned_peer(spoofed_gossip),
            "untrusted gossip MUST NOT overwrite a pinned seed peer EndpointAddr"
        );
        assert_eq!(
            book.get(&seed_id),
            Some(pinned_seed.clone()),
            "pinned seed EndpointAddr must remain unchanged in memory"
        );

        book.save().unwrap();
        let reloaded = DiskPeerBook::open(layout.peers_path().to_path_buf()).unwrap();
        assert_eq!(
            reloaded.get(&seed_id),
            Some(pinned_seed),
            "pinned seed EndpointAddr must remain unchanged on disk"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn load_or_create_node_secret_key_rejects_world_or_group_readable_existing_key() {
        let dir = temp_data_dir("node-key-perms");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let _ = load_or_create_node_secret_key(&layout).unwrap();

        for bad_mode in [0o644u32, 0o640u32, 0o604u32] {
            fs::set_permissions(layout.node_key_path(), fs::Permissions::from_mode(bad_mode))
                .unwrap();
            let err = load_or_create_node_secret_key(&layout)
                .expect_err("insecure node.key permissions MUST fail closed");
            assert!(
                err.to_string().contains("insecure permissions"),
                "expected insecure permissions error for mode 0o{:03o}, got: {err}",
                bad_mode
            );
        }

        // Restoring 0o600 succeeds cleanly.
        fs::set_permissions(layout.node_key_path(), fs::Permissions::from_mode(0o600)).unwrap();
        let _ = load_or_create_node_secret_key(&layout).expect("0o600 key must load");

        let _ = fs::remove_dir_all(&dir);
    }
}
