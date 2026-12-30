#![forbid(unsafe_code)]
//! Live non-loopback LAN/Tailscale authenticated QUIC + zero-downtime key rotation,
//! `ExecdUnixSocketNativeBridge` (`noble-execd-rpc/v2`), `ucm-keygen`, and `ucm-health` E2E tests.

use std::collections::BTreeSet;
use std::fs;
use std::io::{Read as _, Write as _};
use std::net::{IpAddr, Ipv4Addr, SocketAddr, UdpSocket};
use std::os::unix::fs::{symlink, PermissionsExt as _};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointId, SecretKey};
use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};
use noble_embed::spec_hotswap::FrozenSpecId;
use noble_iroh_store::bao_stream_verify::encode_bao_stream;
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::iroh_transport::{
    generate_ed25519_secret_key_file, load_secret_key_file, query_execd_health, ExecdAdmitMode,
    ExecdUnixSocketNativeBridge, KeygenOverwriteMode, TransportBindProfile,
    EXECD_BACKEND_LIBRARY_ADMIT, EXECD_BACKEND_NATIVE_EXEC, EXECD_RPC_SCHEMA,
    E_TRANSPORT_AUTH_REQUIRED, E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::{LocalOfflineStore, ShardedDiskBlobStore};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_cache_sync::{
    sync_proof_cache_over_quic_bao_with_profile, ucm_cache_health_over_quic_with_profile,
    CacheSyncWireRequest, IrohUcmCacheSyncServer, UcmCacheServerMetricsSnapshot,
    CACHE_SYNC_REQ_KIND, NOBLE_UCM_CACHE_SYNC_ALPN, UCM_CACHE_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_namespace::{
    add_term, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_iroh_store::ucm_proof_cache::{
    put_proof_cache_entry, ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload,
};
use noble_iroh_store::ucm_remote_compute::{
    execute_deterministic_compute_steps, BaseCheckpointRef, ContinuationIsaTag,
    ExpectedComputeBackend, IrohUcmComputePeer, OwnedRemoteComputeAuth, OwnedRemoteComputePolicy,
    RemoteNativeExecBridge, UcmComputeWireRequest, COMPUTE_REQ_KIND_TELEPORT,
    E_COMPUTE_REMOTE_TAMPER, NOBLE_UCM_COMPUTE_ALPN,
};
use noble_iroh_store::ucm_sync::{
    ucm_health_over_quic_with_profile, ucm_pull_over_quic_bao_with_profile,
    ucm_push_over_quic_bao_with_profile, write_ucm_branch_head_cas, IrohUcmSyncServer,
    UcmBranchName, UcmPushPolicy, UcmSyncServerMetricsSnapshot, UcmWireRequest,
    NOBLE_UCM_SYNC_ALPN, UCM_HEALTH_SCHEMA, UCM_REQ_KIND_CONTROL,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

static OPS_TEST_SEQ: AtomicU64 = AtomicU64::new(1);
const COMPUTE_SYMBOL: &str = "noble_ops_compute_fn";
const TEST_MAC_KEY: [u8; 32] = [0x6c; 32];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = OPS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-ops-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700 temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn discover_non_loopback_ipv4() -> Ipv4Addr {
    let probed = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, 0))
        .ok()
        .and_then(|sock| {
            sock.connect((Ipv4Addr::new(192, 0, 2, 1), 80)).ok()?;
            match sock.local_addr().ok()?.ip() {
                IpAddr::V4(v4)
                    if !v4.is_loopback() && !v4.is_unspecified() && !v4.is_multicast() =>
                {
                    Some(v4)
                }
                _ => None,
            }
        });
    probed.unwrap_or(Ipv4Addr::LOCALHOST)
}

fn peer_set(ids: &[EndpointId]) -> BTreeSet<EndpointId> {
    ids.iter().copied().collect()
}

fn seed_ucm_branch_store(store_dir: &Path) -> Blake3Hex32 {
    const NSSA_SRC: &str = "\
fn ops_add(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(NSSA_SRC, &resolver).expect("parse nssa");
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower nfd1");
    let nfd1_wire = arena.encode_nfd1().expect("encode nfd1");
    let dag_blob = Blake3Hex32::of_bytes(&nfd1_wire);
    let dag_root = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());

    let mut store = LocalOfflineStore::open(store_dir.to_path_buf()).expect("open ucm store");
    store
        .put_blob_verified(&dag_blob, &nfd1_wire)
        .expect("put nfd1 blob");

    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut store, &snap0).expect("put gen0 snapshot");
    let binding = TermBinding {
        dag_blob,
        dag_root,
        signature_digest: Blake3Hex32::of_bytes(b"ops_add(i64,i64)->i64"),
        npkg_v3_blob: None,
        callee_roots: Vec::new(),
        spec_id: None,
        doc_summary: "ops_add test kernel".to_string(),
    };
    let path = UcmPath::parse("ops.add").expect("parse path");
    let snap1 = add_term(&snap0, &path, binding).expect("add term");
    let head = put_snapshot(&mut store, &snap1).expect("put snapshot");
    let branch = UcmBranchName::parse("main").expect("parse branch");
    write_ucm_branch_head_cas(store_dir, &branch, None, &head).expect("commit main head");
    head
}

fn seed_proof_cache_store(store_dir: &Path) -> Blake3Hex32 {
    let mut blobs = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open cache blobs");
    let entry = ProofCacheEntry::new(
        ProofCacheKey {
            kind: ProofCacheKind::PureTest,
            dag_root: Blake3Hex32::of_bytes(b"ops-test-dag-root"),
            spec_id: Blake3Hex32::of_bytes(b"ops-test-spec-id"),
            abi_id: Blake3Hex32::of_bytes(b"ops-test-abi-id"),
            isa_tag: "x86_64-baseline".to_string(),
            checker_id: "noble-pcc/4.35".to_string(),
        },
        ProofCachePayload::PureTest {
            input_digest: Blake3Hex32::of_bytes(b"ops-in-1"),
            output_digest: Blake3Hex32::of_bytes(b"ops-out-1"),
            passed: true,
            step_count: 25,
        },
    )
    .expect("construct NPC1 entry");
    let receipt = put_proof_cache_entry(&mut blobs, None, &entry).expect("insert NPC1 entry");
    let new_root = receipt.new_cache_root().clone();
    let lock = noble_iroh_store::local_disk::ProofCacheRootLock::acquire(store_dir)
        .expect("acquire cache root lock");
    lock.write_root(&new_root).expect("write cache root");
    new_root
}

fn build_bound_x86_64_elf64(exec_text: &[u8], ro_end: usize, payload_tag: u8) -> Vec<u8> {
    let mut buf = vec![0u8; ro_end + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[256..ro_end].fill(payload_tag);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[ro_end..ro_end + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_static_x86_64_linux_print_elf64(msg: &[u8]) -> (Vec<u8>, Vec<u8>) {
    assert!(msg.len() <= 255);
    const BASE_VADDR: u64 = 0x40_0000;
    const MSG_OFF: usize = 0x100;
    const RO_END: usize = 0x1000;
    let msg_vaddr = u32::try_from(BASE_VADDR + (MSG_OFF as u64)).expect("msg vaddr fits u32");
    let msg_len = u32::try_from(msg.len()).expect("msg len fits u32");

    // Static x86_64 Linux syscall sequence:
    //   mov eax, 1 (SYS_write); mov edi, 1 (stdout); mov esi, msg_vaddr; mov edx, msg_len; syscall
    //   mov eax, 60 (SYS_exit); xor edi, edi; syscall; nop
    let mut exec_text = Vec::with_capacity(32);
    exec_text.push(0xb8);
    exec_text.extend_from_slice(&1u32.to_le_bytes());
    exec_text.push(0xbf);
    exec_text.extend_from_slice(&1u32.to_le_bytes());
    exec_text.push(0xbe);
    exec_text.extend_from_slice(&msg_vaddr.to_le_bytes());
    exec_text.push(0xba);
    exec_text.extend_from_slice(&msg_len.to_le_bytes());
    exec_text.extend_from_slice(&[0x0f, 0x05]);
    exec_text.push(0xb8);
    exec_text.extend_from_slice(&60u32.to_le_bytes());
    exec_text.extend_from_slice(&[0x31, 0xff, 0x0f, 0x05, 0x90]);
    assert_eq!(exec_text.len(), 32);

    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    let entry_vaddr = BASE_VADDR + (RO_END as u64);
    buf[24..32].copy_from_slice(&entry_vaddr.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    buf[p0 + 16..p0 + 24].copy_from_slice(&BASE_VADDR.to_le_bytes());
    buf[p0 + 24..p0 + 32].copy_from_slice(&BASE_VADDR.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[MSG_OFF..MSG_OFF + msg.len()].copy_from_slice(msg);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&entry_vaddr.to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&entry_vaddr.to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(&exec_text);
    (buf, exec_text)
}

fn build_code_bound_npkg_v3_with_payload(
    elf_kind: NpkgElfKind,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
    payload: &[u8],
    nld1_bytes: &[u8],
) -> Vec<u8> {
    let syms = [NpkgV3BuildSymbol {
        name: COMPUTE_SYMBOL,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: exec_text,
        payload_bytes: payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build code-bound .npkg v3")
}

fn build_code_bound_npkg_v3(
    fx: &CodeBindFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
) -> Vec<u8> {
    let payload = build_bound_x86_64_elf64(exec_text, 8192, 0x33);
    build_code_bound_npkg_v3_with_payload(
        NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        exec_text,
        &payload,
        &fx.proof_for(exec_text).nld1,
    )
}

#[derive(Clone, Debug)]
struct MockAdmitResponse {
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3: String,
    payload_cache_path: String,
    executable_entry_vaddr: Option<u64>,
}

impl MockAdmitResponse {
    fn from_npkg_bytes(
        npkg_bytes: &[u8],
        payload_cache_path: String,
        executable_entry_vaddr: Option<u64>,
    ) -> Self {
        let view = verify_npkg_v3_structural_bytes(npkg_bytes).expect("structural v3");
        Self {
            npkg_blake3: Blake3Hex32::of_bytes(npkg_bytes).to_hex(),
            header_blake3: Blake3Hex32::from_bytes(*view.header_blake3()).to_hex(),
            spec_id: Blake3Hex32::from_bytes(*view.spec_id()).to_hex(),
            contract_id: Blake3Hex32::from_bytes(*view.contract_id()).to_hex(),
            abi_id: Blake3Hex32::from_bytes(*view.abi_id()).to_hex(),
            artifact_blake3: Blake3Hex32::from_bytes(*view.artifact_blake3()).to_hex(),
            exec_text_off: view.exec_text_off(),
            exec_text_len: view.exec_text_len(),
            exec_text_blake3: Blake3Hex32::from_bytes(*view.exec_text_blake3()).to_hex(),
            payload_cache_path,
            executable_entry_vaddr,
        }
    }
}

#[derive(Clone, Debug)]
enum MockExecdBehavior {
    Admit(MockAdmitResponse),
    Denied {
        error_code: String,
        message: String,
    },
}

struct MockExecdServer {
    socket_path: PathBuf,
    behavior: Arc<Mutex<MockExecdBehavior>>,
    health_status: Arc<Mutex<String>>,
    stop: Arc<AtomicBool>,
    requests_handled: Arc<AtomicUsize>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl MockExecdServer {
    fn start(socket_path: PathBuf, initial: MockExecdBehavior) -> Self {
        let listener = UnixListener::bind(&socket_path).expect("bind mock execd UnixListener");
        fs::set_permissions(&socket_path, fs::Permissions::from_mode(0o600))
            .expect("chmod 0600 mock execd socket");
        listener
            .set_nonblocking(true)
            .expect("set mock execd listener nonblocking");
        let behavior = Arc::new(Mutex::new(initial));
        let health_status = Arc::new(Mutex::new("ok".to_string()));
        let stop = Arc::new(AtomicBool::new(false));
        let requests_handled = Arc::new(AtomicUsize::new(0));

        let beh_bg = Arc::clone(&behavior);
        let health_bg = Arc::clone(&health_status);
        let stop_bg = Arc::clone(&stop);
        let count_bg = Arc::clone(&requests_handled);
        let handle = std::thread::spawn(move || {
            while !stop_bg.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
                        handle_mock_execd_conn(&mut stream, &beh_bg, &health_bg);
                        count_bg.fetch_add(1, Ordering::AcqRel);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            socket_path,
            behavior,
            health_status,
            stop,
            requests_handled,
            handle: Some(handle),
        }
    }

    fn set_behavior(&self, next: MockExecdBehavior) {
        let mut guard = self.behavior.lock().expect("lock mock behavior");
        *guard = next;
    }

    fn set_health_status(&self, status: &str) {
        let mut guard = self.health_status.lock().expect("lock mock health");
        *guard = status.to_string();
    }

    fn socket_path(&self) -> &Path {
        &self.socket_path
    }
}

impl Drop for MockExecdServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        let _ = UnixStream::connect(&self.socket_path);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        let _ = fs::remove_file(&self.socket_path);
    }
}

fn handle_mock_execd_conn(
    stream: &mut UnixStream,
    behavior: &Mutex<MockExecdBehavior>,
    health_status: &Mutex<String>,
) {
    let mut len_buf = [0u8; 4];
    if stream.read_exact(&mut len_buf).is_err() {
        return;
    }
    let req_len = u32::from_be_bytes(len_buf) as usize;
    let mut req_body = vec![0u8; req_len];
    if stream.read_exact(&mut req_body).is_err() {
        return;
    }
    let req_val: serde_json::Value = match serde_json::from_slice(&req_body) {
        Ok(v) => v,
        Err(_) => return,
    };
    let action = req_val.get("action").and_then(|v| v.as_str()).unwrap_or("");
    let resp_val = if action == "health" {
        let status = health_status.lock().expect("lock health status").clone();
        serde_json::json!({
            "kind": "health",
            "schema": EXECD_RPC_SCHEMA,
            "status": status,
            "pubkey_blake3": Blake3Hex32::of_bytes(b"mock-execd-pubkey").to_hex(),
            "require_replayed": true,
            "fsverity_mode": "best_effort",
            "cache_verify_mode": "blake3_always"
        })
    } else {
        let npkg_path = req_val
            .get("npkg_path")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        assert!(
            Path::new(npkg_path).is_file(),
            "mock execd expected staged npkg file at `{npkg_path}`"
        );
        let beh = behavior.lock().expect("lock behavior").clone();
        match beh {
            MockExecdBehavior::Admit(resp) => serde_json::json!({
                "kind": "admitted",
                "schema": EXECD_RPC_SCHEMA,
                "authenticated": true,
                "execution_authorized": true,
                "live_replayed": true,
                "independent_kernel_verified": true,
                "cache_hit": false,
                "fsverity_enabled": false,
                "npkg_blake3": resp.npkg_blake3,
                "header_blake3": resp.header_blake3,
                "spec_id": resp.spec_id,
                "contract_id": resp.contract_id,
                "abi_id": resp.abi_id,
                "artifact_blake3": resp.artifact_blake3,
                "exec_text_off": resp.exec_text_off,
                "exec_text_len": resp.exec_text_len,
                "exec_text_blake3": resp.exec_text_blake3,
                "payload_cache_path": resp.payload_cache_path,
                "executable_entry_vaddr": resp.executable_entry_vaddr,
                "symtab_json": "[]",
                "symbols": []
            }),
            MockExecdBehavior::Denied {
                error_code,
                message,
            } => serde_json::json!({
                "kind": "denied",
                "schema": EXECD_RPC_SCHEMA,
                "error_code": error_code,
                "message": message
            }),
        }
    };

    let body = serde_json::to_vec(&resp_val).expect("serialize mock execd resp");
    let mut framed = Vec::with_capacity(4 + body.len());
    framed.extend_from_slice(&(body.len() as u32).to_be_bytes());
    framed.extend_from_slice(&body);
    let _ = stream.write_all(&framed);
    let _ = stream.flush();
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test1_live_non_loopback_lan_or_tailscale_authenticated_quic_and_key_rotation() {
    let host_ip = discover_non_loopback_ipv4();
    eprintln!("[test1] discovered host bind IPv4: {host_ip}");

    let tmp = TempDirGuard::create("lan-rot");
    let keys_dir = tmp.path().join("keys");
    let sync_srv_key_path = keys_dir.join("sync-server.key");
    let cache_srv_key_path = keys_dir.join("cache-server.key");
    let old_key_path = keys_dir.join("client-old.key");
    let new_key_path = keys_dir.join("client-new.key");

    let sync_srv_id =
        generate_ed25519_secret_key_file(&sync_srv_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen sync srv")
            .endpoint_id;
    let cache_srv_id =
        generate_ed25519_secret_key_file(&cache_srv_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen cache srv")
            .endpoint_id;
    let old_id =
        generate_ed25519_secret_key_file(&old_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen client old")
            .endpoint_id;
    let new_id =
        generate_ed25519_secret_key_file(&new_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen client new")
            .endpoint_id;

    let sync_srv_key = load_secret_key_file(&sync_srv_key_path).expect("load sync srv key");
    let cache_srv_key = load_secret_key_file(&cache_srv_key_path).expect("load cache srv key");
    let old_key = load_secret_key_file(&old_key_path).expect("load client old key");
    let new_key = load_secret_key_file(&new_key_path).expect("load client new key");

    // 1) Push-enabled UCM sync server over real non-loopback IP.
    let push_src_dir = tmp.path().join("push-src");
    let sync_srv_dir = tmp.path().join("sync-srv");
    let pull_dst_dir = tmp.path().join("pull-dst");
    let expected_head = seed_ucm_branch_store(&push_src_dir);

    let bind_addr = SocketAddr::from((host_ip, 0));
    let sync_server = IrohUcmSyncServer::bind_with_profile(
        sync_srv_dir.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[old_id])),
        Some(sync_srv_key.clone()),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id]),
        },
    )
    .await
    .expect("bind authenticated IrohUcmSyncServer on host IP");
    assert_eq!(sync_server.endpoint_id(), sync_srv_id);
    let sync_addr = sync_server.endpoint_addr();
    let sync_bound_ips: Vec<SocketAddr> = sync_addr.ip_addrs().copied().collect();
    assert!(
        sync_bound_ips.iter().any(|sa| sa.ip() == IpAddr::V4(host_ip)),
        "expected sync server bound on {host_ip}, got {sync_bound_ips:?}"
    );
    let sync_loop = sync_server.spawn_accept_loop();

    let client_sync_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: peer_set(&[sync_srv_id]),
    };

    let push_report = ucm_push_over_quic_bao_with_profile(
        &push_src_dir,
        sync_addr.clone(),
        "main",
        Some(old_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("authenticated non-loopback ucm_push");
    assert_eq!(push_report.new_head, expected_head);
    assert!(push_report.blobs_transferred >= 2);
    assert!(push_report.bao_verified);

    let pull_report = ucm_pull_over_quic_bao_with_profile(
        &pull_dst_dir,
        sync_addr.clone(),
        "main",
        Some(old_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("authenticated non-loopback ucm_pull");
    assert_eq!(pull_report.new_head, expected_head);
    assert!(pull_report.blobs_transferred >= 2);

    let sync_health = ucm_health_over_quic_with_profile(
        sync_addr.clone(),
        Some(old_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("authenticated ucm-sync GetHealth");
    assert_eq!(sync_health.schema, UCM_HEALTH_SCHEMA);
    assert_eq!(sync_health.service, "ucm-sync");
    assert_eq!(sync_health.bind_mode, "authenticated_bind");
    assert_eq!(sync_health.push_policy, "allow_authorized_peers");
    assert_eq!(sync_health.allowed_peer_count, 1);
    assert!(sync_health.served_requests > 0);
    assert!(sync_health.blobs_served > 0);
    assert!(sync_health.bytes_served > 0);

    // Dropping a peer still referenced in AllowAuthorizedPeers must fail closed!
    let err_drop_push_peer = sync_server
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect_err("dropping push-authorized peer must fail closed");
    assert!(err_drop_push_peer.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));

    // Adding new_id alongside old_id succeeds with zero downtime and updates live bind_profile().
    sync_server
        .reload_allowed_peers(peer_set(&[old_id, new_id]))
        .expect("widen sync_server allowlist");
    assert_eq!(
        sync_server.bind_profile(),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id, new_id]),
        }
    );
    let health_after_widen = ucm_health_over_quic_with_profile(
        sync_addr.clone(),
        Some(new_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("new_key authorized after widen");
    assert_eq!(health_after_widen.allowed_peer_count, 2);

    // Atomic reload_access_policy rotates BOTH allowed_peers and AllowAuthorizedPeers push policy!
    let err_bad_push = sync_server
        .reload_access_policy(peer_set(&[new_id]), UcmPushPolicy::AllowLoopbackFastForward)
        .expect_err("AuthenticatedBind reload_access_policy must forbid AllowLoopbackFastForward");
    assert!(err_bad_push.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));
    sync_server
        .reload_access_policy(
            peer_set(&[new_id]),
            UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[new_id])),
        )
        .expect("atomic reload_access_policy to new_id");
    assert_eq!(
        sync_server.push_policy(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[new_id]))
    );
    let push_new = ucm_push_over_quic_bao_with_profile(
        &push_src_dir,
        sync_addr.clone(),
        "main",
        Some(new_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("new_key push succeeds after atomic reload_access_policy");
    assert_eq!(push_new.new_head, expected_head);
    let err_old_after_rot = ucm_health_over_quic_with_profile(
        sync_addr.clone(),
        Some(old_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect_err("old_key rejected after atomic reload_access_policy");
    assert!(err_old_after_rot.contains(E_TRANSPORT_PEER_UNAUTHORIZED));

    sync_loop.abort();
    sync_server.close().await;

    // 2) Full zero-downtime key rotation on BOTH ReadOnly IrohUcmSyncServer and IrohUcmCacheSyncServer.
    let ro_sync_server = IrohUcmSyncServer::bind_with_profile(
        sync_srv_dir,
        UcmPushPolicy::ReadOnly,
        Some(sync_srv_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id]),
        },
    )
    .await
    .expect("bind RO authenticated sync server");
    let ro_sync_addr = ro_sync_server.endpoint_addr();
    let ro_sync_loop = ro_sync_server.spawn_accept_loop();

    let cache_srv_dir = tmp.path().join("cache-srv");
    let cache_dst_dir = tmp.path().join("cache-dst");
    let expected_cache_root = seed_proof_cache_store(&cache_srv_dir);
    let cache_server = IrohUcmCacheSyncServer::bind_with_profile(
        cache_srv_dir,
        Some(cache_srv_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id]),
        },
    )
    .await
    .expect("bind authenticated IrohUcmCacheSyncServer on host IP");
    assert_eq!(cache_server.endpoint_id(), cache_srv_id);
    let cache_addr = cache_server.endpoint_addr();
    let cache_loop = cache_server.spawn_accept_loop();

    let client_cache_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: peer_set(&[cache_srv_id]),
    };

    // Phase 1: old_key succeeds on both servers.
    let cache_report = sync_proof_cache_over_quic_bao_with_profile(
        &cache_dst_dir,
        cache_addr.clone(),
        Some(old_key.clone()),
        &client_cache_profile,
    )
    .await
    .expect("authenticated non-loopback cache sync");
    assert_eq!(cache_report.new_cache_root, Some(expected_cache_root));
    assert!(cache_report.blobs_transferred > 0);

    let cache_health_1 = ucm_cache_health_over_quic_with_profile(
        cache_addr.clone(),
        Some(old_key.clone()),
        &client_cache_profile,
    )
    .await
    .expect("cache GetHealth with old_key");
    assert_eq!(cache_health_1.schema, UCM_CACHE_HEALTH_SCHEMA);
    assert_eq!(cache_health_1.service, "ucm-cache-sync");
    assert_eq!(cache_health_1.bind_mode, "authenticated_bind");
    assert_eq!(cache_health_1.allowed_peer_count, 1);
    assert!(cache_health_1.served_requests > 0);
    assert!(cache_health_1.blobs_served > 0);
    assert!(cache_health_1.bytes_served > 0);

    let _ = ucm_health_over_quic_with_profile(
        ro_sync_addr.clone(),
        Some(old_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("RO sync GetHealth with old_key");

    // Phase 2: reload_allowed_peers({old_id, new_id}) -> BOTH old_key and new_key succeed!
    ro_sync_server
        .reload_allowed_peers(peer_set(&[old_id, new_id]))
        .expect("reload RO sync allowlist {old, new}");
    cache_server
        .reload_allowed_peers(peer_set(&[old_id, new_id]))
        .expect("reload cache allowlist {old, new}");

    for k in [&old_key, &new_key] {
        let h_sync = ucm_health_over_quic_with_profile(
            ro_sync_addr.clone(),
            Some(k.clone()),
            &client_sync_profile,
        )
        .await
        .expect("sync GetHealth during overlap");
        assert_eq!(h_sync.allowed_peer_count, 2);

        let h_cache = ucm_cache_health_over_quic_with_profile(
            cache_addr.clone(),
            Some(k.clone()),
            &client_cache_profile,
        )
        .await
        .expect("cache GetHealth during overlap");
        assert_eq!(h_cache.allowed_peer_count, 2);
    }

    // Phase 3: reload_allowed_peers({new_id}) -> new_key succeeds, old_key IMMEDIATELY rejected!
    ro_sync_server
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect("rotate RO sync allowlist to {new}");
    cache_server
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect("rotate cache allowlist to {new}");

    let err_old_sync = ucm_health_over_quic_with_profile(
        ro_sync_addr.clone(),
        Some(old_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect_err("revoked old_key must be rejected by RO sync server");
    assert!(
        err_old_sync.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_old_sync}"
    );

    let err_old_cache = ucm_cache_health_over_quic_with_profile(
        cache_addr.clone(),
        Some(old_key.clone()),
        &client_cache_profile,
    )
    .await
    .expect_err("revoked old_key must be rejected by cache server");
    assert!(
        err_old_cache.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_old_cache}"
    );

    let h_sync_post = ucm_health_over_quic_with_profile(
        ro_sync_addr.clone(),
        Some(new_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("new_key succeeds after rotation on sync server");
    assert_eq!(h_sync_post.allowed_peer_count, 1);
    assert!(h_sync_post.rejected_unauthorized_peers >= 1);

    let h_cache_post = ucm_cache_health_over_quic_with_profile(
        cache_addr.clone(),
        Some(new_key.clone()),
        &client_cache_profile,
    )
    .await
    .expect("new_key succeeds after rotation on cache server");
    assert_eq!(h_cache_post.allowed_peer_count, 1);
    assert!(h_cache_post.rejected_unauthorized_peers >= 1);

    // Phase 4: reload_allowed_peers(empty) fails closed leaving {new_id} intact!
    let err_empty_sync = ro_sync_server
        .reload_allowed_peers(BTreeSet::new())
        .expect_err("empty allowlist must fail closed on sync server");
    assert!(err_empty_sync.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));
    let err_empty_cache = cache_server
        .reload_allowed_peers(BTreeSet::new())
        .expect_err("empty allowlist must fail closed on cache server");
    assert!(err_empty_cache.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));

    let h_sync_intact = ucm_health_over_quic_with_profile(
        ro_sync_addr,
        Some(new_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("new_key must remain authorized after rejected empty reload");
    assert_eq!(h_sync_intact.allowed_peer_count, 1);

    let h_cache_intact = ucm_cache_health_over_quic_with_profile(
        cache_addr,
        Some(new_key),
        &client_cache_profile,
    )
    .await
    .expect("new_key must remain authorized on cache server after empty reload");
    assert_eq!(h_cache_intact.allowed_peer_count, 1);

    // LoopbackOnly server must reject reload_allowed_peers fail-closed.
    let lo_srv = IrohUcmCacheSyncServer::bind_loopback(tmp.path().join("lo-cache"))
        .await
        .expect("bind loopback cache server");
    let err_lo = lo_srv
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect_err("loopback server must refuse reload_allowed_peers");
    assert!(err_lo.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));
    lo_srv.close().await;

    ro_sync_loop.abort();
    ro_sync_server.close().await;
    cache_loop.abort();
    cache_server.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test2_live_execd_unix_socket_native_bridge_and_tamper_refusal() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x51; 32]);
    let contract_id = [0x62; 32];
    let abi_id = [0x73; 32];
    let dag_root = [0x84; 32];

    let code = x86_nop_padded(32);
    let elf_payload = build_bound_x86_64_elf64(&code, 8192, 0x33);
    let npkg_bytes = build_code_bound_npkg_v3_with_payload(
        NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        &code,
        &elf_payload,
        &fx.proof_for(&code).nld1,
    );
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let artifact_hex = Blake3Hex32::from_bytes(*view.artifact_blake3()).to_hex();

    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode Bao stream");
    let bao_json = serde_json::to_string(&bao_stream).expect("serialize Bao JSON");

    let tmp = TempDirGuard::create("execd-bridge");
    let sock_dir = tmp.path().join("sock");
    fs::create_dir_all(&sock_dir).expect("create sock dir");
    fs::set_permissions(&sock_dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700 sock dir");
    let sock_path = sock_dir.join("execd.sock");

    let cache_root = tmp.path().join("cache");
    fs::create_dir_all(&cache_root).expect("create cache root");
    fs::set_permissions(&cache_root, fs::Permissions::from_mode(0o700))
        .expect("chmod 0700 cache root");
    let cache_elf = cache_root.join(format!("{artifact_hex}.elf"));
    fs::write(&cache_elf, &elf_payload).expect("write matching cache elf");
    fs::set_permissions(&cache_elf, fs::Permissions::from_mode(0o400))
        .expect("chmod 0400 cache elf");

    let staging_dir = tmp.path().join("staging");
    let valid_resp = MockAdmitResponse::from_npkg_bytes(
        &npkg_bytes,
        cache_elf.display().to_string(),
        Some(8192),
    );
    let mock_server = MockExecdServer::start(
        sock_path.clone(),
        MockExecdBehavior::Admit(valid_resp.clone()),
    );

    // Health RPC over Unix socket succeeds for status == "ok" and fails closed for status != "ok".
    let health = query_execd_health(mock_server.socket_path()).expect("query_execd_health");
    assert_eq!(health["schema"], EXECD_RPC_SCHEMA);
    assert_eq!(health["status"], "ok");
    mock_server.set_health_status("degraded");
    let err_degraded = query_execd_health(mock_server.socket_path())
        .expect_err("query_execd_health must reject status != ok");
    assert!(err_degraded.to_string().contains("degraded"));
    mock_server.set_health_status("ok");

    let bridge = Arc::new(
        ExecdUnixSocketNativeBridge::new(
            sock_path.clone(),
            cache_root.clone(),
            staging_dir.clone(),
            ExecdAdmitMode::LibraryAdmit,
        )
        .expect("build ExecdUnixSocketNativeBridge"),
    );
    // B-P0-2: LibraryAdmit honestly reports is_native_os_rx() == false!
    assert!(!bridge.is_native_os_rx());
    assert_eq!(bridge.wx_backend_id(), EXECD_BACKEND_LIBRARY_ADMIT);

    let key_a = iroh::SecretKey::from_bytes(&[0x2a; 32]);
    let peer_a_id = key_a.public();
    let (expected_statements, symbol_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), COMPUTE_SYMBOL)]);
    let callee_contract = RefinementCalleeContract {
        param_types: vec![
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000").expect("in"),
        ],
        return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000")
            .expect("out"),
        max_stack_bytes: 128,
        max_insn_bound: 1000,
    };

    let policy = OwnedRemoteComputePolicy {
        expected_spec_id: spec_id,
        expected_contract_id: contract_id,
        expected_abi_id: abi_id,
        expected_dag_root: dag_root,
        expected_bao_root: bao_stream.root_hash,
        expected_branch: "main".to_string(),
        expected_term_path: "compute.execd".to_string(),
        cont_mac_key: TEST_MAC_KEY,
        allowed_source_peers: peer_set(&[peer_a_id]),
        auth: OwnedRemoteComputeAuth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*view.spec_id()),
            expected_exec_text_blake3: Some(*view.exec_text_blake3()),
            expected_artifact_blake3: Some(*view.artifact_blake3()),
        },
        base_checkpoint: BaseCheckpointRef::Static(&fx.checkpoint),
        expected_symbol_spec_ids: None,
        expected_statements,
        symbol_bindings,
        limits: fx.limits,
        callee_contract,
        fuel_bound: 1000,
        max_stack_bytes: 128,
        expected_backend: ExpectedComputeBackend::DaemonAdmitOnly {
            backend_id: EXECD_BACKEND_LIBRARY_ADMIT.to_string(),
        },
    };

    let peer_a = IrohUcmComputePeer::bind_loopback_with_key(policy.clone(), Some(key_a.clone()))
        .await
        .expect("bind peer_a");
    let mut strict_native_policy = policy.clone();
    strict_native_policy.expected_backend = ExpectedComputeBackend::NativeRx {
        backend_id: EXECD_BACKEND_LIBRARY_ADMIT.to_string(),
    };
    let peer_a_strict_native =
        IrohUcmComputePeer::bind_loopback_with_key(strict_native_policy, Some(key_a))
            .await
            .expect("bind peer_a_strict_native");
    let peer_b = IrohUcmComputePeer::bind_loopback(policy)
        .await
        .expect("bind peer_b")
        .with_native_exec_bridge(Arc::clone(&bridge) as Arc<dyn RemoteNativeExecBridge>);
    let server_b = peer_b.spawn_accept_loop_bounded(Some(4));

    // Reference execution 0..8 and split 0..3 -> 3..8.
    let (ref0, ref1) =
        execute_deterministic_compute_steps(spec_id.as_bytes(), &dag_root, 0, 8, 11, 22, 1000)
            .expect("ref 0..8");
    let (mid0, mid1) =
        execute_deterministic_compute_steps(spec_id.as_bytes(), &dag_root, 0, 3, 11, 22, 1000)
            .expect("ref 0..3");

    // 1) Happy path: DaemonAdmitOnly succeeds with honest native_rx_invoked == false!
    let tok1 = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 3, mid0, mid1, 501)
        .expect("suspend tok1");
    let ack = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.execd",
            tok1,
            &bao_json,
            8,
        )
        .await
        .expect("live QUIC teleport through LibraryAdmit DaemonAdmitOnly bridge");
    assert!(ack.gate17_admitted);
    assert!(!ack.native_rx_invoked);
    assert_eq!(ack.wx_backend, EXECD_BACKEND_LIBRARY_ADMIT);
    assert!(ack.native_execution_digest_hex.is_some());
    assert_eq!((ack.final_acc0, ack.final_acc1), (ref0, ref1));

    // 1b) Consumer expecting NativeRx for LibraryAdmit MUST FAIL CLOSED!
    let tok_strict = peer_a_strict_native
        .suspend_local(ContinuationIsaTag::X86_64, 3, mid0, mid1, 504)
        .expect("suspend tok_strict");
    let err_native_expect = peer_a_strict_native
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.execd",
            tok_strict,
            &bao_json,
            8,
        )
        .await
        .expect_err("ExpectedComputeBackend::NativeRx must reject LibraryAdmit");
    assert!(
        err_native_expect.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_native_expect}"
    );

    // 2) Flip 1 bit in daemon-returned exec_text_blake3 -> fail closed E_COMPUTE_REMOTE_TAMPER!
    let mut tampered_bytes = *view.exec_text_blake3();
    tampered_bytes[0] ^= 0x01;
    let mut tampered_resp = valid_resp;
    tampered_resp.exec_text_blake3 = Blake3Hex32::from_bytes(tampered_bytes).to_hex();
    mock_server.set_behavior(MockExecdBehavior::Admit(tampered_resp));
    let tok2 = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 3, mid0, mid1, 502)
        .expect("suspend tok2");
    let err_tamper = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.execd",
            tok2,
            &bao_json,
            8,
        )
        .await
        .expect_err("tampered exec_text_blake3 from daemon must fail closed");
    assert!(
        err_tamper.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_tamper}"
    );

    // 3) Daemon returns Response::Denied -> fail closed!
    mock_server.set_behavior(MockExecdBehavior::Denied {
        error_code: "E_EXECD_POLICY_DENIED".to_string(),
        message: "operator denied test package".to_string(),
    });
    let tok3 = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 3, mid0, mid1, 503)
        .expect("suspend tok3");
    let err_denied = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.execd",
            tok3,
            &bao_json,
            8,
        )
        .await
        .expect_err("daemon Response::Denied must fail closed");
    assert!(
        err_denied.contains("E_EXECD_POLICY_DENIED"),
        "expected E_EXECD_POLICY_DENIED, got: {err_denied}"
    );

    server_b.await.expect("join peer_b");
    assert_eq!(peer_b.admitted_count(), 2);
    assert_eq!(peer_b.rejected_count(), 2);
    assert!(mock_server.requests_handled.load(Ordering::Acquire) >= 6);
    peer_a.close().await;
    peer_a_strict_native.close().await;
    peer_b.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test3_ucm_keygen_and_ucm_health_cli_e2e() {
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let tmp = TempDirGuard::create("cli-ops");
    let key_path = tmp.path().join("operator.key");

    // 1) ucm-keygen creates 0600 64-hex key.
    let out1 = Command::new(bin)
        .args(["ucm-keygen", "--out", key_path.to_str().expect("utf8"), "--json"])
        .output()
        .expect("run ucm-keygen");
    assert!(
        out1.status.success(),
        "ucm-keygen failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let json1: serde_json::Value =
        serde_json::from_slice(&out1.stdout).expect("parse ucm-keygen json");
    assert_eq!(json1["status"], "ucm_keygen_created");
    assert_eq!(json1["mode"], "0600");
    assert_eq!(json1["overwritten"], false);
    let ep1 = json1["endpoint_id"].as_str().expect("endpoint_id").to_string();

    let meta = fs::symlink_metadata(&key_path).expect("stat key file");
    assert_eq!(meta.permissions().mode() & 0o777, 0o600);
    let content1 = fs::read_to_string(&key_path).expect("read key file");
    assert_eq!(content1.len(), 65);
    assert!(content1.ends_with('\n'));
    assert!(content1.trim().bytes().all(|b| b.is_ascii_hexdigit()));
    let loaded1 = load_secret_key_file(&key_path).expect("load generated key");
    assert_eq!(loaded1.public().to_string(), ep1);

    // 2) Overwrite refused without --force.
    let out_refuse = Command::new(bin)
        .args(["ucm-keygen", "--out", key_path.to_str().expect("utf8"), "--json"])
        .output()
        .expect("run ucm-keygen overwrite without --force");
    assert!(!out_refuse.status.success(), "overwrite without --force must fail");
    assert_eq!(fs::read_to_string(&key_path).expect("re-read"), content1);

    // 3) --force rotates key atomically with 0600 mode.
    let out_force = Command::new(bin)
        .args([
            "ucm-keygen",
            "--out",
            key_path.to_str().expect("utf8"),
            "--force",
            "--json",
        ])
        .output()
        .expect("run ucm-keygen --force");
    assert!(
        out_force.status.success(),
        "ucm-keygen --force failed: {}",
        String::from_utf8_lossy(&out_force.stderr)
    );
    let json2: serde_json::Value =
        serde_json::from_slice(&out_force.stdout).expect("parse forced keygen json");
    assert_eq!(json2["overwritten"], true);
    let ep2 = json2["endpoint_id"].as_str().expect("endpoint_id 2").to_string();
    assert_ne!(ep1, ep2);
    let meta2 = fs::symlink_metadata(&key_path).expect("stat rotated key");
    assert_eq!(meta2.permissions().mode() & 0o777, 0o600);

    // 3b) --force on a brand-new path accurately reports overwritten == false (B-P3-2).
    let fresh_force_key = tmp.path().join("fresh-force.key");
    let out_fresh_force = Command::new(bin)
        .args([
            "ucm-keygen",
            "--out",
            fresh_force_key.to_str().expect("utf8"),
            "--force",
            "--json",
        ])
        .output()
        .expect("run ucm-keygen --force on fresh path");
    assert!(out_fresh_force.status.success());
    let json_fresh: serde_json::Value =
        serde_json::from_slice(&out_fresh_force.stdout).expect("parse fresh force json");
    assert_eq!(json_fresh["overwritten"], false);

    // 4) ucm-health CLI against live UCM sync server & live cache server.
    let sync_store = tmp.path().join("sync-store");
    let _ = seed_ucm_branch_store(&sync_store);
    let sync_srv = IrohUcmSyncServer::bind_loopback(sync_store)
        .await
        .expect("bind loopback sync server");
    let sync_addr_path = tmp.path().join("sync-addr.json");
    fs::write(
        &sync_addr_path,
        serde_json::to_vec(&sync_srv.endpoint_addr()).expect("serialize sync addr"),
    )
    .expect("write sync addr");
    let sync_loop = sync_srv.spawn_accept_loop_bounded(Some(1));

    let sync_addr_arg = sync_addr_path.to_str().expect("utf8").to_string();
    let bin_sync = bin.to_string();
    let out_sync_health = tokio::task::spawn_blocking(move || {
        Command::new(&bin_sync)
            .args(["ucm-health", "--peer-addr-json", &sync_addr_arg, "--json"])
            .output()
            .expect("run ucm-health sync")
    })
    .await
    .expect("join ucm-health sync");
    assert!(
        out_sync_health.status.success(),
        "ucm-health sync failed: {}",
        String::from_utf8_lossy(&out_sync_health.stderr)
    );
    let sync_snap: UcmSyncServerMetricsSnapshot =
        serde_json::from_slice(&out_sync_health.stdout).expect("parse sync health snapshot");
    assert_eq!(sync_snap.schema, UCM_HEALTH_SCHEMA);
    assert_eq!(sync_snap.service, "ucm-sync");
    assert_eq!(sync_snap.endpoint_id, sync_srv.endpoint_id().to_string());
    assert_eq!(sync_snap.bind_mode, "loopback_only");
    sync_loop.await.expect("join sync loop");
    sync_srv.close().await;

    let cache_store = tmp.path().join("cache-store");
    let _ = seed_proof_cache_store(&cache_store);
    let cache_srv = IrohUcmCacheSyncServer::bind_loopback(cache_store)
        .await
        .expect("bind loopback cache server");
    let cache_addr_path = tmp.path().join("cache-addr.json");
    fs::write(
        &cache_addr_path,
        serde_json::to_vec(&cache_srv.endpoint_addr()).expect("serialize cache addr"),
    )
    .expect("write cache addr");
    let cache_loop = cache_srv.spawn_accept_loop_bounded(Some(1));

    let cache_addr_arg = cache_addr_path.to_str().expect("utf8").to_string();
    let bin_cache = bin.to_string();
    let out_cache_health = tokio::task::spawn_blocking(move || {
        Command::new(&bin_cache)
            .args([
                "ucm-health",
                "--peer-addr-json",
                &cache_addr_arg,
                "--cache-server",
                "--json",
            ])
            .output()
            .expect("run ucm-health cache")
    })
    .await
    .expect("join ucm-health cache");
    assert!(
        out_cache_health.status.success(),
        "ucm-health cache failed: {}",
        String::from_utf8_lossy(&out_cache_health.stderr)
    );
    let cache_snap: UcmCacheServerMetricsSnapshot =
        serde_json::from_slice(&out_cache_health.stdout).expect("parse cache health snapshot");
    assert_eq!(cache_snap.schema, UCM_CACHE_HEALTH_SCHEMA);
    assert_eq!(cache_snap.service, "ucm-cache-sync");
    assert_eq!(cache_snap.endpoint_id, cache_srv.endpoint_id().to_string());
    assert_eq!(cache_snap.bind_mode, "loopback_only");
    cache_loop.await.expect("join cache loop");
    cache_srv.close().await;
}

#[test]
fn test4_execd_bridge_exec_admit_and_run_real_elf_confined_and_negative_controls() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x61; 32]);
    let contract_id = [0x62; 32];
    let abi_id = [0x63; 32];

    let expected_stdout = b"noble-execd-native-ok\n";
    let (real_elf, exec_text) = build_static_x86_64_linux_print_elf64(expected_stdout);
    let npkg_bytes = build_code_bound_npkg_v3_with_payload(
        NpkgElfKind::Exec,
        spec_id,
        contract_id,
        abi_id,
        &exec_text,
        &real_elf,
        &fx.proof_for(&x86_nop_padded(32)).nld1,
    );
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let expected_exec_bytes = *view.exec_text_blake3();
    let artifact_hex = Blake3Hex32::from_bytes(*view.artifact_blake3()).to_hex();

    let tmp = TempDirGuard::create("execd-run");
    let sock_dir = tmp.path().join("sock");
    fs::create_dir_all(&sock_dir).expect("create sock dir");
    fs::set_permissions(&sock_dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700 sock");
    let sock_path = sock_dir.join("execd.sock");

    let cache_root = tmp.path().join("cache");
    fs::create_dir_all(&cache_root).expect("create cache root");
    fs::set_permissions(&cache_root, fs::Permissions::from_mode(0o700)).expect("chmod 0700 cache");
    let staging_dir = tmp.path().join("staging");

    let cache_exec = cache_root.join(format!("{artifact_hex}.elf"));
    fs::write(&cache_exec, &real_elf).expect("write 0500 real static ELF64");
    fs::set_permissions(&cache_exec, fs::Permissions::from_mode(0o500)).expect("chmod 0500");

    let valid_resp = MockAdmitResponse::from_npkg_bytes(
        &npkg_bytes,
        cache_exec.display().to_string(),
        Some(0x40_1000),
    );
    let mock_server = MockExecdServer::start(
        sock_path.clone(),
        MockExecdBehavior::Admit(valid_resp.clone()),
    );

    let bridge = ExecdUnixSocketNativeBridge::new(
        sock_path.clone(),
        cache_root.clone(),
        staging_dir.clone(),
        ExecdAdmitMode::ExecAdmitAndRun,
    )
    .expect("construct ExecAdmitAndRun bridge");
    assert_eq!(bridge.wx_backend_id(), EXECD_BACKEND_NATIVE_EXEC);
    assert!(bridge.is_native_os_rx());

    let staging_meta = fs::symlink_metadata(&staging_dir).expect("stat staging dir");
    assert_eq!(staging_meta.permissions().mode() & 0o777, 0o700);

    // 1) Success path executes the real 0o500 ELF64 binary and leaves 0 temp files in staging_dir.
    let outcome = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect("ExecAdmitAndRun succeeds on real static ELF64");
    assert_eq!(outcome.observed_exec_text_blake3, expected_exec_bytes);
    assert_eq!(outcome.steps_executed, 7);
    assert_eq!(
        outcome.execution_digest_hex,
        Blake3Hex32::of_bytes(expected_stdout).to_hex()
    );
    assert!(fs::read_dir(&staging_dir).expect("read staging").next().is_none());

    // 2) Negative control: daemon returning `/bin/sh` MUST be rejected fail-closed!
    let mut bin_sh_resp = valid_resp.clone();
    bin_sh_resp.payload_cache_path = "/bin/sh".to_string();
    mock_server.set_behavior(MockExecdBehavior::Admit(bin_sh_resp));
    let err_sh = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("/bin/sh outside cache_root must be rejected");
    assert!(err_sh.to_string().contains(E_COMPUTE_REMOTE_TAMPER));

    // 3) Negative control: wrong directory with matching filename MUST be rejected!
    let other_dir = tmp.path().join("other-cache");
    fs::create_dir_all(&other_dir).expect("create other dir");
    fs::set_permissions(&other_dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700 other");
    let other_elf = other_dir.join(format!("{artifact_hex}.elf"));
    fs::write(&other_elf, &real_elf).expect("write other elf");
    fs::set_permissions(&other_elf, fs::Permissions::from_mode(0o500)).expect("chmod 0500 other");
    let mut wrong_dir_resp = valid_resp.clone();
    wrong_dir_resp.payload_cache_path = other_elf.display().to_string();
    mock_server.set_behavior(MockExecdBehavior::Admit(wrong_dir_resp));
    let err_wrong_dir = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("wrong-dir cached ELF must be rejected");
    assert!(err_wrong_dir.to_string().contains(E_COMPUTE_REMOTE_TAMPER));

    // 4) Negative control: writable 0o755 binary in cache_root MUST be rejected!
    fs::set_permissions(&cache_exec, fs::Permissions::from_mode(0o755)).expect("chmod 0755");
    mock_server.set_behavior(MockExecdBehavior::Admit(valid_resp.clone()));
    let err_writable = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("writable 0o755 binary must be rejected");
    assert!(err_writable.to_string().contains(E_COMPUTE_REMOTE_TAMPER));
    fs::set_permissions(&cache_exec, fs::Permissions::from_mode(0o500)).expect("restore 0500");

    // 5) Negative control: symlink at <artifact_blake3>.elf MUST be rejected!
    let real_backup = tmp.path().join("backup.elf");
    fs::rename(&cache_exec, &real_backup).expect("move real elf aside");
    symlink(&real_backup, &cache_exec).expect("symlink at cache_exec");
    let err_sym_elf = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("symlinked cached ELF must be rejected");
    assert!(err_sym_elf.to_string().contains("symlink"));
    fs::remove_file(&cache_exec).expect("remove symlink");

    // 6) Negative control: BLAKE3 mismatch on 0o500 <artifact_blake3>.elf MUST be rejected!
    let mut corrupt_elf = real_elf.clone();
    corrupt_elf[0x100] ^= 0xff;
    fs::write(&cache_exec, &corrupt_elf).expect("write corrupt elf");
    fs::set_permissions(&cache_exec, fs::Permissions::from_mode(0o500)).expect("chmod 0500");
    let err_b3 = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("BLAKE3 mismatch on cached ELF must be rejected");
    assert!(err_b3.to_string().contains(E_COMPUTE_REMOTE_TAMPER));
    fs::remove_file(&cache_exec).expect("remove corrupt elf");
    fs::rename(&real_backup, &cache_exec).expect("restore real elf");

    // 7) Negative control: missing executable_entry_vaddr in ExecAdmitAndRun MUST be rejected!
    let mut no_entry_resp = valid_resp.clone();
    no_entry_resp.executable_entry_vaddr = None;
    mock_server.set_behavior(MockExecdBehavior::Admit(no_entry_resp));
    let err_no_entry = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("missing executable_entry_vaddr must be rejected");
    assert!(err_no_entry.to_string().contains(E_COMPUTE_REMOTE_TAMPER));

    // 8) Negative control: mismatched spec_id from daemon MUST be rejected!
    let mut wrong_spec_resp = valid_resp;
    wrong_spec_resp.spec_id = Blake3Hex32::of_bytes(b"wrong-spec").to_hex();
    mock_server.set_behavior(MockExecdBehavior::Admit(wrong_spec_resp));
    let err_spec = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("mismatched spec_id from daemon must be rejected");
    assert!(err_spec.to_string().contains(E_COMPUTE_REMOTE_TAMPER));

    // 9) Failure path (daemon Denied) also unconditionally cleans up staging_dir via Drop guard!
    mock_server.set_behavior(MockExecdBehavior::Denied {
        error_code: "E_EXECD_DENIED_TEST".to_string(),
        message: "cleanup check".to_string(),
    });
    let err_denied = bridge
        .execute_admitted_npkg(&npkg_bytes, &expected_exec_bytes, 7)
        .expect_err("denied ExecAdmit must fail closed");
    assert!(err_denied.to_string().contains("E_EXECD_DENIED_TEST"));
    assert!(fs::read_dir(&staging_dir).expect("read staging after err").next().is_none());

    // 10) Symlinked socket path & group-writable cache_root rejected fail-closed!
    let symlink_sock = sock_dir.join("execd-symlink.sock");
    symlink(&sock_path, &symlink_sock).expect("create symlinked socket path");
    let err_ctor = ExecdUnixSocketNativeBridge::new(
        symlink_sock.clone(),
        cache_root.clone(),
        staging_dir.clone(),
        ExecdAdmitMode::LibraryAdmit,
    )
    .expect_err("symlinked socket path must be rejected in constructor");
    assert!(err_ctor.to_string().contains("symlink"));
    let err_health = query_execd_health(&symlink_sock)
        .expect_err("query_execd_health must reject symlinked socket path");
    assert!(err_health.to_string().contains("symlink"));

    let open_cache_dir = tmp.path().join("open-cache");
    fs::create_dir_all(&open_cache_dir).expect("create open cache dir");
    fs::set_permissions(&open_cache_dir, fs::Permissions::from_mode(0o770))
        .expect("chmod 0770 open cache");
    let err_open_cache = ExecdUnixSocketNativeBridge::new(
        sock_path,
        open_cache_dir,
        staging_dir,
        ExecdAdmitMode::LibraryAdmit,
    )
    .expect_err("group-writable cache_root must be rejected");
    assert!(err_open_cache.to_string().contains("group- or world-writable"));
}

async fn send_raw_frame_on_conn(
    conn: &iroh::endpoint::Connection,
    kind: u8,
    payload: &[u8],
) -> Result<(u8, Vec<u8>), String> {
    let (mut send, mut recv) = conn
        .open_bi()
        .await
        .map_err(|e| format!("open_bi failed: {e:?}"))?;
    let mut frame = Vec::with_capacity(5 + payload.len());
    frame.push(kind);
    frame.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    frame.extend_from_slice(payload);
    send.write_all(&frame)
        .await
        .map_err(|e| format!("write frame failed: {e:?}"))?;
    send.finish().map_err(|e| format!("finish failed: {e:?}"))?;
    let raw = recv
        .read_to_end(128 * 1024)
        .await
        .map_err(|e| format!("read response failed: {e:?}"))?;
    if raw.len() < 5 {
        return Err(format!("short frame ({} bytes)", raw.len()));
    }
    Ok((raw[0], raw[5..].to_vec()))
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test5_persistent_quic_connection_revocation_and_compute_peer_live_rotation() {
    let tmp = TempDirGuard::create("persist-revoke");
    let bind_addr = SocketAddr::from((Ipv4Addr::LOCALHOST, 0));

    let srv_key = SecretKey::from_bytes(&[0x31; 32]);
    let old_key = SecretKey::from_bytes(&[0x32; 32]);
    let new_key = SecretKey::from_bytes(&[0x33; 32]);
    let old_id = old_key.public();
    let new_id = new_key.public();

    // 1) Persistent connection revocation on IrohUcmSyncServer (max_requests == 2 NOT burned!).
    let sync_dir = tmp.path().join("sync");
    let _ = seed_ucm_branch_store(&sync_dir);
    let sync_srv = IrohUcmSyncServer::bind_with_profile(
        sync_dir,
        UcmPushPolicy::ReadOnly,
        Some(srv_key.clone()),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id]),
        },
    )
    .await
    .expect("bind sync srv");
    let sync_loop = sync_srv.spawn_accept_loop_bounded(Some(2));

    let old_ep = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(bind_addr)
        .expect("bind old client")
        .secret_key(old_key.clone())
        .bind()
        .await
        .expect("bind old ep");
    let persistent_sync_conn = old_ep
        .connect(sync_srv.endpoint_addr(), NOBLE_UCM_SYNC_ALPN)
        .await
        .expect("connect persistent sync conn");
    let health_req = serde_json::to_vec(&UcmWireRequest::GetHealth).expect("encode GetHealth");
    let (st1, _) = send_raw_frame_on_conn(&persistent_sync_conn, UCM_REQ_KIND_CONTROL, &health_req)
        .await
        .expect("1st RPC on persistent sync conn");
    assert_eq!(st1, 0);
    assert_eq!(sync_srv.served_requests(), 1);

    // Revoke old_id while persistent_sync_conn stays open!
    sync_srv
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect("revoke old_id on sync srv");
    let err_revoked_sync =
        send_raw_frame_on_conn(&persistent_sync_conn, UCM_REQ_KIND_CONTROL, &health_req)
            .await
            .expect_err("2nd RPC on revoked persistent sync conn must close immediately");
    assert!(
        err_revoked_sync.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_revoked_sync}"
    );
    // Revocation must NOT inflate served_requests or burn max_requests (slot #2 still available)!
    assert_eq!(sync_srv.served_requests(), 1);
    let client_sync_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: peer_set(&[sync_srv.endpoint_id()]),
    };
    let h_new = ucm_health_over_quic_with_profile(
        sync_srv.endpoint_addr(),
        Some(new_key.clone()),
        &client_sync_profile,
    )
    .await
    .expect("new_key still has slot #2 available after revoked peer attempt");
    assert_eq!(h_new.allowed_peer_count, 1);
    sync_loop.await.expect("join bounded sync loop");
    assert_eq!(sync_srv.served_requests(), 2);
    sync_srv.close().await;

    // 2) Persistent connection revocation on IrohUcmCacheSyncServer!
    let cache_dir = tmp.path().join("cache");
    let _ = seed_proof_cache_store(&cache_dir);
    let cache_srv = IrohUcmCacheSyncServer::bind_with_profile(
        cache_dir,
        Some(srv_key.clone()),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id]),
        },
    )
    .await
    .expect("bind cache srv");
    let cache_loop = cache_srv.spawn_accept_loop_bounded(Some(2));
    let persistent_cache_conn = old_ep
        .connect(cache_srv.endpoint_addr(), NOBLE_UCM_CACHE_SYNC_ALPN)
        .await
        .expect("connect persistent cache conn");
    let cache_health_req =
        serde_json::to_vec(&CacheSyncWireRequest::GetHealth).expect("encode cache GetHealth");
    let (cst1, _) =
        send_raw_frame_on_conn(&persistent_cache_conn, CACHE_SYNC_REQ_KIND, &cache_health_req)
            .await
            .expect("1st RPC on persistent cache conn");
    assert_eq!(cst1, 0);
    assert_eq!(cache_srv.served_requests(), 1);

    cache_srv
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect("revoke old_id on cache srv");
    assert_eq!(
        cache_srv.bind_profile(),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[new_id]),
        }
    );
    let err_revoked_cache =
        send_raw_frame_on_conn(&persistent_cache_conn, CACHE_SYNC_REQ_KIND, &cache_health_req)
            .await
            .expect_err("2nd RPC on revoked persistent cache conn must close immediately");
    assert!(
        err_revoked_cache.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_revoked_cache}"
    );
    assert_eq!(cache_srv.served_requests(), 1);
    let client_cache_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: peer_set(&[cache_srv.endpoint_id()]),
    };
    let _ = ucm_cache_health_over_quic_with_profile(
        cache_srv.endpoint_addr(),
        Some(new_key.clone()),
        &client_cache_profile,
    )
    .await
    .expect("new_key uses slot #2 on cache srv");
    cache_loop.await.expect("join bounded cache loop");
    assert_eq!(cache_srv.served_requests(), 2);
    cache_srv.close().await;

    // 3) Atomic zero-downtime rotation of IrohUcmComputePeer (allowed_peers + live_source_peers)
    //    AND persistent connection revocation on IrohUcmComputePeer!
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x71; 32]);
    let contract_id = [0x72; 32];
    let abi_id = [0x73; 32];
    let dag_root = [0x74; 32];
    let code = x86_nop_padded(32);
    let npkg_bytes = build_code_bound_npkg_v3(fx, spec_id, contract_id, abi_id, &code);
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let bao_stream = encode_bao_stream(&npkg_bytes).expect("encode bao");
    let bao_json = serde_json::to_string(&bao_stream).expect("bao json");
    let (expected_statements, symbol_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), COMPUTE_SYMBOL)]);
    let callee_contract = RefinementCalleeContract {
        param_types: vec![
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000").expect("in"),
        ],
        return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000")
            .expect("out"),
        max_stack_bytes: 128,
        max_insn_bound: 1000,
    };
    let policy = OwnedRemoteComputePolicy {
        expected_spec_id: spec_id,
        expected_contract_id: contract_id,
        expected_abi_id: abi_id,
        expected_dag_root: dag_root,
        expected_bao_root: bao_stream.root_hash,
        expected_branch: "main".to_string(),
        expected_term_path: "compute.rot".to_string(),
        cont_mac_key: TEST_MAC_KEY,
        allowed_source_peers: peer_set(&[old_id]),
        auth: OwnedRemoteComputeAuth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*view.spec_id()),
            expected_exec_text_blake3: Some(*view.exec_text_blake3()),
            expected_artifact_blake3: Some(*view.artifact_blake3()),
        },
        base_checkpoint: BaseCheckpointRef::Static(&fx.checkpoint),
        expected_symbol_spec_ids: None,
        expected_statements,
        symbol_bindings,
        limits: fx.limits,
        callee_contract,
        fuel_bound: 1000,
        max_stack_bytes: 128,
        expected_backend: ExpectedComputeBackend::SimulatedOnly,
    };
    let compute_srv = IrohUcmComputePeer::bind_with_profile(
        policy.clone(),
        Some(srv_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[old_id]),
        },
    )
    .await
    .expect("bind compute srv");
    let compute_loop = compute_srv.spawn_accept_loop_bounded(Some(2));

    let persistent_compute_conn = old_ep
        .connect(compute_srv.endpoint_addr(), NOBLE_UCM_COMPUTE_ALPN)
        .await
        .expect("connect persistent compute conn");
    let tok_old = compute_srv
        .suspend_local(ContinuationIsaTag::X86_64, 1, 5, 6, 901)
        .expect("mint tok_old");
    // Use a separate client policy to mint tok_old cleanly without mutating server's table:
    drop(tok_old);
    let peer_old = IrohUcmComputePeer::bind_with_profile(
        policy.clone(),
        Some(old_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[compute_srv.endpoint_id()]),
        },
    )
    .await
    .expect("bind peer_old");
    let tok1 = peer_old
        .suspend_local(ContinuationIsaTag::X86_64, 1, 5, 6, 902)
        .expect("suspend tok1");
    let req1 = UcmComputeWireRequest::TeleportContinuation {
        branch: "main".to_string(),
        term_path: "compute.rot".to_string(),
        token_hex: tok1.to_hex(),
        npkg_bao_json: bao_json.clone(),
        target_steps: 4,
    };
    let req1_bytes = serde_json::to_vec(&req1).expect("encode compute req1");
    let (comp_st1, _) =
        send_raw_frame_on_conn(&persistent_compute_conn, COMPUTE_REQ_KIND_TELEPORT, &req1_bytes)
            .await
            .expect("1st teleport on persistent compute conn");
    assert_eq!(comp_st1, 0);
    assert_eq!(compute_srv.served_requests(), 1);

    // Rotate compute_srv atomically to brand-new key `new_id` (updates BOTH transport + source peers)!
    compute_srv
        .reload_allowed_peers(peer_set(&[new_id]))
        .expect("rotate compute_srv to new_id");
    assert_eq!(
        compute_srv.bind_profile(),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[new_id]),
        }
    );

    // Revoked old persistent compute connection is closed immediately WITHOUT burning slot #2!
    let err_revoked_compute =
        send_raw_frame_on_conn(&persistent_compute_conn, COMPUTE_REQ_KIND_TELEPORT, &req1_bytes)
            .await
            .expect_err("revoked persistent compute conn must close immediately");
    assert!(
        err_revoked_compute.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_revoked_compute}"
    );
    assert_eq!(compute_srv.served_requests(), 1);

    // Brand-new peer `new_key` succeeds live over QUIC after atomic rotation!
    let peer_new = IrohUcmComputePeer::bind_with_profile(
        policy,
        Some(new_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[compute_srv.endpoint_id()]),
        },
    )
    .await
    .expect("bind peer_new");
    let tok2 = peer_new
        .suspend_local(ContinuationIsaTag::X86_64, 1, 5, 6, 903)
        .expect("suspend tok2");
    let ack2 = peer_new
        .teleport_continuation_to_peer(
            compute_srv.endpoint_addr(),
            "main",
            "compute.rot",
            tok2,
            &bao_json,
            4,
        )
        .await
        .expect("new_key compute teleport succeeds after atomic reload_allowed_peers");
    assert!(ack2.gate17_admitted);
    compute_loop.await.expect("join bounded compute loop");
    assert_eq!(compute_srv.served_requests(), 2);

    old_ep.close().await;
    peer_old.close().await;
    peer_new.close().await;
    compute_srv.close().await;
}
