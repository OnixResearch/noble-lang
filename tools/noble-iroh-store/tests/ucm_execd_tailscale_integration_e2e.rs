#![forbid(unsafe_code)]
//! Live end-to-end integration test for the full production UCM + Execd chain:
//! 1. Independent `0o600` Ed25519 keys (`server.key`, `client.key`, `rogue.key`).
//! 2. Real static Linux x86-64 ELF64 executable packaged inside `.npkg` v3
//!    (`NPKG\x03\x00\x00\x00`) and bound into a UCM `main` branch snapshot.
//! 3. Authenticated read-only `IrohUcmSyncServer` under `TransportBindProfile::AuthenticatedBind`.
//! 4. Live QUIC health verification (`authenticated_bind`, `read_only`) + rogue peer
//!    rejection (`E_TRANSPORT_PEER_UNAUTHORIZED`) incrementing `rejected_unauthorized_peers`.
//! 5. Live QUIC + 4 KiB Bao branch pull (`ucm_pull_over_quic_bao_with_profile`) into `client_store`.
//! 6. Live Unix-socket `noble-execd-rpc/v2` server (hardened `0o700` socket dir & `cache_root`)
//!    with `ExecdUnixSocketNativeBridge` in BOTH `LibraryAdmit` (`is_native_os_rx() == false`)
//!    AND `ExecAdmitAndRun` (executing the pulled `.npkg` v3 static ELF64 natively!).
//! 7. Negative controls: 1-bit tamper in cached ELF payload AND 1-bit tamper in pulled `.npkg` v3
//!    both rejected fail-closed BEFORE any execution!

use std::collections::BTreeSet;
use std::fs;
use std::io::{Read as _, Write as _};
use std::net::{IpAddr, Ipv4Addr, SocketAddr, UdpSocket};
use std::os::unix::fs::PermissionsExt as _;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use iroh::EndpointId;
use noble_embed::spec_hotswap::FrozenSpecId;
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::iroh_transport::{
    generate_ed25519_secret_key_file, load_secret_key_file, query_execd_health, ExecdAdmitMode,
    ExecdUnixSocketNativeBridge, KeygenOverwriteMode, TransportBindProfile,
    EXECD_BACKEND_LIBRARY_ADMIT, EXECD_BACKEND_NATIVE_EXEC, EXECD_RPC_SCHEMA,
    E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::LocalOfflineStore;
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_iroh_store::ucm_remote_compute::{RemoteNativeExecBridge, E_COMPUTE_REMOTE_TAMPER};
use noble_iroh_store::ucm_sync::{
    ucm_health_over_quic_with_profile, ucm_pull_over_quic_bao_with_profile,
    write_ucm_branch_head_cas, IrohUcmSyncServer, UcmBranchName, UcmPushPolicy, UCM_HEALTH_SCHEMA,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_verify_core::binary_delta_export::compute_base_closure_blake3;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::option_b_dag::ExportDag;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);
const EXEC_SYMBOL: &str = "noble_ucm_execd_e2e_main";
const TARGET_ROOT: &str = "NobleExecdE2eMainSpec";
const EXPECTED_STDOUT: &[u8] = b"noble-ucm-execd-tailscale-e2e-ok\n";
const ELF_ENTRY_VADDR: u64 = 0x40_1000;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-execd-ts-{label}-{}-{seq}",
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
    buf[24..32].copy_from_slice(&ELF_ENTRY_VADDR.to_le_bytes());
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
    buf[p1 + 16..p1 + 24].copy_from_slice(&ELF_ENTRY_VADDR.to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&ELF_ENTRY_VADDR.to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(&exec_text);
    (buf, exec_text)
}

fn build_pure_rust_nld1_proof(target_root: &str) -> Vec<u8> {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleSpecPred\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"NobleSpecMk\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":3,\"type\":0}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":4,\"name\":3,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":5}}\n",
        "{\"ie\":6,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":7,\"app\":{\"arg\":1,\"fn\":6}}\n",
        "{\"ie\":8,\"forallE\":{\"binderInfo\":\"default\",\"body\":7,\"name\":3,\"type\":0}}\n",
        "{\"ie\":9,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n",
        "{\"ie\":10,\"lam\":{\"binderInfo\":\"default\",\"body\":9,\"name\":3,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":8,\"value\":10}}\n"
    );
    let base_dag = ExportDag::parse_ndjson(base_ndjson.as_bytes(), 1024 * 1024)
        .expect("parse pure-rust base NDJSON");
    let base_names: BTreeSet<String> =
        BTreeSet::from(["NobleSpecPred".to_string(), "NobleSpecMk".to_string()]);
    let base_closure =
        compute_base_closure_blake3(&base_dag, &base_names).expect("compute base closure");
    let full = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"{target_root}\"}}}}\n\
{{\"ie\":11,\"forallE\":{{\"binderInfo\":\"default\",\"body\":4,\"name\":3,\"type\":0}}}}\n\
{{\"ie\":12,\"app\":{{\"arg\":11,\"fn\":6}}}}\n\
{{\"ie\":13,\"const\":{{\"name\":2,\"us\":[]}}}}\n\
{{\"ie\":14,\"app\":{{\"arg\":11,\"fn\":13}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":12,\"value\":14}}}}\n"
    );
    encode_delta_from_text_export(&full, &base_names, base_closure).expect("encode NLD1 proof")
}

fn build_real_exec_npkg_v3(
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    msg: &[u8],
) -> (Vec<u8>, Vec<u8>) {
    let (real_elf, exec_text) = build_static_x86_64_linux_print_elf64(msg);
    let nld1_bytes = build_pure_rust_nld1_proof(TARGET_ROOT);
    let syms = [NpkgV3BuildSymbol {
        name: EXEC_SYMBOL,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: TARGET_ROOT,
        nld1_bytes: &nld1_bytes,
    }];
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Exec,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: &exec_text,
        payload_bytes: &real_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build real static ELF64 .npkg v3");
    assert_eq!(&npkg_bytes[0..8], b"NPKG\x03\x00\x00\x00");
    (npkg_bytes, real_elf)
}

fn seed_ucm_store_with_npkg_v3(
    store_dir: &Path,
    spec_id: FrozenSpecId,
    npkg_bytes: &[u8],
) -> (Blake3Hex32, Blake3Hex32) {
    const NSSA_SRC: &str = "\
fn execd_hello(%a: i64, %b: i64) -> i64 {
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
    let npkg_blob = Blake3Hex32::of_bytes(npkg_bytes);

    let mut store = LocalOfflineStore::open(store_dir.to_path_buf()).expect("open server store");
    store
        .put_blob_verified(&dag_blob, &nfd1_wire)
        .expect("put nfd1 blob");
    store
        .put_blob_verified(&npkg_blob, npkg_bytes)
        .expect("put npkg v3 blob");

    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut store, &snap0).expect("put gen0 snapshot");
    let binding = TermBinding {
        dag_blob,
        dag_root,
        signature_digest: Blake3Hex32::of_bytes(b"execd_hello(i64,i64)->i64"),
        npkg_v3_blob: Some(npkg_blob.clone()),
        callee_roots: Vec::new(),
        spec_id: Some(Blake3Hex32::from_bytes(*spec_id.as_bytes())),
        doc_summary: "static x86_64 ELF64 bound inside .npkg v3".to_string(),
    };
    let path = UcmPath::parse("ops.execd_bin").expect("parse ucm path");
    let snap1 = add_term(&snap0, &path, binding).expect("add term with npkg_v3_blob");
    let head = put_snapshot(&mut store, &snap1).expect("put snapshot");
    let branch = UcmBranchName::parse("main").expect("parse main branch");
    write_ucm_branch_head_cas(store_dir, &branch, None, &head).expect("commit main branch head");
    (head, npkg_blob)
}

/// Live Unix-socket `noble-execd-rpc/v2` server that validates staged `.npkg` v3 files
/// structurally on every request and serves matching cached `0o500` payloads from `cache_root`.
struct LiveExecdRpcServer {
    socket_path: PathBuf,
    stop: Arc<AtomicBool>,
    requests_handled: Arc<AtomicUsize>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl LiveExecdRpcServer {
    fn start(socket_path: PathBuf, cache_root: PathBuf, entry_vaddr: u64) -> Self {
        let listener = UnixListener::bind(&socket_path).expect("bind execd UnixListener");
        fs::set_permissions(&socket_path, fs::Permissions::from_mode(0o600))
            .expect("chmod 0600 execd socket");
        listener
            .set_nonblocking(true)
            .expect("set execd listener nonblocking");

        let stop = Arc::new(AtomicBool::new(false));
        let requests_handled = Arc::new(AtomicUsize::new(0));
        let stop_bg = Arc::clone(&stop);
        let count_bg = Arc::clone(&requests_handled);

        let handle = std::thread::spawn(move || {
            while !stop_bg.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
                        handle_execd_rpc_conn(&mut stream, &cache_root, entry_vaddr);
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
            stop,
            requests_handled,
            handle: Some(handle),
        }
    }

    fn socket_path(&self) -> &Path {
        &self.socket_path
    }
}

impl Drop for LiveExecdRpcServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        let _ = UnixStream::connect(&self.socket_path);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        let _ = fs::remove_file(&self.socket_path);
    }
}

fn handle_execd_rpc_conn(stream: &mut UnixStream, cache_root: &Path, entry_vaddr: u64) {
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
        serde_json::json!({
            "kind": "health",
            "schema": EXECD_RPC_SCHEMA,
            "status": "ok",
            "pubkey_blake3": Blake3Hex32::of_bytes(b"prod-ceremony-execd-pubkey").to_hex(),
            "require_replayed": true,
            "fsverity_mode": "best_effort",
            "cache_verify_mode": "blake3_always"
        })
    } else {
        let npkg_path = req_val
            .get("npkg_path")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        match fs::read(npkg_path) {
            Ok(staged_bytes) => match verify_npkg_v3_structural_bytes(&staged_bytes) {
                Ok(view) => {
                    let artifact_hex = Blake3Hex32::from_bytes(*view.artifact_blake3()).to_hex();
                    let payload_cache_path = cache_root.join(format!("{artifact_hex}.elf"));
                    serde_json::json!({
                        "kind": "admitted",
                        "schema": EXECD_RPC_SCHEMA,
                        "authenticated": true,
                        "execution_authorized": true,
                        "live_replayed": true,
                        "independent_kernel_verified": true,
                        "cache_hit": payload_cache_path.is_file(),
                        "fsverity_enabled": false,
                        "npkg_blake3": Blake3Hex32::of_bytes(&staged_bytes).to_hex(),
                        "header_blake3": Blake3Hex32::from_bytes(*view.header_blake3()).to_hex(),
                        "spec_id": Blake3Hex32::from_bytes(*view.spec_id()).to_hex(),
                        "contract_id": Blake3Hex32::from_bytes(*view.contract_id()).to_hex(),
                        "abi_id": Blake3Hex32::from_bytes(*view.abi_id()).to_hex(),
                        "artifact_blake3": artifact_hex,
                        "exec_text_off": view.exec_text_off(),
                        "exec_text_len": view.exec_text_len(),
                        "exec_text_blake3": Blake3Hex32::from_bytes(*view.exec_text_blake3()).to_hex(),
                        "payload_cache_path": payload_cache_path.display().to_string(),
                        "executable_entry_vaddr": Some(entry_vaddr),
                        "symtab_json": "[]",
                        "symbols": []
                    })
                }
                Err(err) => serde_json::json!({
                    "kind": "denied",
                    "schema": EXECD_RPC_SCHEMA,
                    "error_code": "E_EXECD_NPKG_STRUCTURAL_INVALID",
                    "message": format!("staged .npkg v3 failed structural check: {err}")
                }),
            },
            Err(err) => serde_json::json!({
                "kind": "denied",
                "schema": EXECD_RPC_SCHEMA,
                "error_code": "E_EXECD_IO",
                "message": format!("failed reading staged .npkg `{npkg_path}`: {err}")
            }),
        }
    };

    let body = serde_json::to_vec(&resp_val).expect("serialize execd response");
    let mut framed = Vec::with_capacity(4 + body.len());
    framed.extend_from_slice(&(body.len() as u32).to_be_bytes());
    framed.extend_from_slice(&body);
    let _ = stream.write_all(&framed);
    let _ = stream.flush();
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_authenticated_ucm_quic_pull_to_confined_execd_native_execution_and_tamper_refusal() {
    let tmp = TempDirGuard::create("full-chain");
    let keys_dir = tmp.path().join("keys");
    let server_key_path = keys_dir.join("server.key");
    let client_key_path = keys_dir.join("client.key");
    let rogue_key_path = keys_dir.join("rogue.key");

    // 1. Generate 2 independent 0o600 Ed25519 keys (server, client) + 1 unauthorized rogue key.
    let server_id =
        generate_ed25519_secret_key_file(&server_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen server.key")
            .endpoint_id;
    let client_id =
        generate_ed25519_secret_key_file(&client_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen client.key")
            .endpoint_id;
    let rogue_id =
        generate_ed25519_secret_key_file(&rogue_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("keygen rogue.key")
            .endpoint_id;
    assert_ne!(server_id, client_id);
    assert_ne!(server_id, rogue_id);
    assert_ne!(client_id, rogue_id);
    for key_file in [&server_key_path, &client_key_path, &rogue_key_path] {
        let mode = fs::symlink_metadata(key_file)
            .expect("stat key file")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(
            mode,
            0o600,
            "key file must be 0o600: {}",
            key_file.display()
        );
    }

    let server_key = load_secret_key_file(&server_key_path).expect("load server.key");
    let client_key = load_secret_key_file(&client_key_path).expect("load client.key");
    let rogue_key = load_secret_key_file(&rogue_key_path).expect("load rogue.key");

    // 2. Populate UCM server store with a real .npkg v3 containing a real static x86-64 ELF64
    //    executable bound into the `main` branch snapshot.
    let spec_id = FrozenSpecId::from_bytes([0x41; 32]);
    let contract_id = [0x42; 32];
    let abi_id = [0x43; 32];
    let (npkg_bytes, real_elf_bytes) =
        build_real_exec_npkg_v3(spec_id, contract_id, abi_id, EXPECTED_STDOUT);

    let server_store_dir = tmp.path().join("server-store");
    let client_store_dir = tmp.path().join("client-store");
    let (expected_head, expected_npkg_blob) =
        seed_ucm_store_with_npkg_v3(&server_store_dir, spec_id, &npkg_bytes);

    // 3. Bind IrohUcmSyncServer under AuthenticatedBind allowing ONLY `client` (ReadOnly).
    let host_ip = discover_non_loopback_ipv4();
    let bind_addr = SocketAddr::from((host_ip, 0));
    let sync_server = IrohUcmSyncServer::bind_with_profile(
        server_store_dir,
        UcmPushPolicy::ReadOnly,
        Some(server_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: peer_set(&[client_id]),
        },
    )
    .await
    .expect("bind authenticated read-only IrohUcmSyncServer");
    assert_eq!(sync_server.endpoint_id(), server_id);
    let sync_addr = sync_server.endpoint_addr();
    let accept_loop = sync_server.spawn_accept_loop();

    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: peer_set(&[server_id]),
    };

    // 4. Verify ucm_health_over_quic_with_profile reports authenticated_bind + read_only.
    let health_before = ucm_health_over_quic_with_profile(
        sync_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("client GetHealth succeeds");
    assert_eq!(health_before.schema, UCM_HEALTH_SCHEMA);
    assert_eq!(health_before.service, "ucm-sync");
    assert_eq!(health_before.bind_mode, "authenticated_bind");
    assert_eq!(health_before.push_policy, "read_only");
    assert_eq!(health_before.allowed_peer_count, 1);
    assert_eq!(health_before.rejected_unauthorized_peers, 0);

    // 5. Verify rogue is rejected fail-closed (E_TRANSPORT_PEER_UNAUTHORIZED) and increments
    //    rejected_unauthorized_peers.
    let rogue_health_err = ucm_health_over_quic_with_profile(
        sync_addr.clone(),
        Some(rogue_key.clone()),
        &client_profile,
    )
    .await
    .expect_err("rogue GetHealth must fail closed");
    assert!(
        rogue_health_err.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {rogue_health_err}"
    );

    let rogue_store_dir = tmp.path().join("rogue-store");
    let rogue_pull_err = ucm_pull_over_quic_bao_with_profile(
        &rogue_store_dir,
        sync_addr.clone(),
        "main",
        Some(rogue_key),
        &client_profile,
    )
    .await
    .expect_err("rogue ucm_pull must fail closed");
    assert!(
        rogue_pull_err.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {rogue_pull_err}"
    );

    let health_after_rogue = ucm_health_over_quic_with_profile(
        sync_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("client GetHealth after rogue attempts");
    assert!(
        health_after_rogue.rejected_unauthorized_peers >= 2,
        "expected rejected_unauthorized_peers >= 2, got {}",
        health_after_rogue.rejected_unauthorized_peers
    );

    // 6. Pull `main` over live QUIC + 4 KiB Bao into `client_store` and retrieve the `.npkg` v3.
    let pull_report = ucm_pull_over_quic_bao_with_profile(
        &client_store_dir,
        sync_addr,
        "main",
        Some(client_key),
        &client_profile,
    )
    .await
    .expect("authenticated client ucm_pull over QUIC + Bao");
    assert_eq!(pull_report.new_head, expected_head);
    assert!(pull_report.bao_verified);
    assert!(
        pull_report.blobs_transferred >= 3,
        "expected snapshot + nfd1 + npkg_v3 blobs transferred, got {}",
        pull_report.blobs_transferred
    );

    let client_store = LocalOfflineStore::open(client_store_dir).expect("open pulled client_store");
    let pulled_snap =
        get_snapshot(&client_store, &pull_report.new_head).expect("load pulled snapshot");
    let term_path = UcmPath::parse("ops.execd_bin").expect("parse term path");
    let pulled_binding = pulled_snap
        .terms
        .get(term_path.as_str())
        .expect("pulled snapshot must contain ops.execd_bin");
    let pulled_npkg_digest = pulled_binding
        .npkg_v3_blob
        .as_ref()
        .expect("pulled term must carry npkg_v3_blob");
    assert_eq!(pulled_npkg_digest, &expected_npkg_blob);
    let pulled_npkg_bytes = client_store
        .get_blob(pulled_npkg_digest)
        .expect("read verified npkg_v3_blob from client_store")
        .expect("npkg_v3_blob present in client_store");
    assert_eq!(pulled_npkg_bytes, npkg_bytes);

    let pulled_view =
        verify_npkg_v3_structural_bytes(&pulled_npkg_bytes).expect("pulled .npkg v3 structural");
    let expected_exec_blake3 = *pulled_view.exec_text_blake3();
    let artifact_hex = Blake3Hex32::from_bytes(*pulled_view.artifact_blake3()).to_hex();
    assert_eq!(pulled_view.payload_slice(), real_elf_bytes.as_slice());

    // 7. Boot real Unix-socket noble-execd-rpc/v2 server with hardened 0o700 socket dir &
    //    cache_root and run ExecdUnixSocketNativeBridge in BOTH LibraryAdmit AND ExecAdmitAndRun.
    let sock_dir = tmp.path().join("execd-sock");
    fs::create_dir_all(&sock_dir).expect("create execd sock dir");
    fs::set_permissions(&sock_dir, fs::Permissions::from_mode(0o700))
        .expect("chmod 0700 execd sock dir");
    let sock_path = sock_dir.join("execd.sock");

    let cache_root = tmp.path().join("execd-cache");
    fs::create_dir_all(&cache_root).expect("create execd cache root");
    fs::set_permissions(&cache_root, fs::Permissions::from_mode(0o700))
        .expect("chmod 0700 execd cache root");

    let cached_elf_path = cache_root.join(format!("{artifact_hex}.elf"));
    fs::write(&cached_elf_path, pulled_view.payload_slice()).expect("write 0500 cached ELF64");
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o500))
        .expect("chmod 0500 cached ELF64");

    let staging_dir = tmp.path().join("execd-staging");
    let execd_server =
        LiveExecdRpcServer::start(sock_path.clone(), cache_root.clone(), ELF_ENTRY_VADDR);

    let execd_health = query_execd_health(execd_server.socket_path()).expect("execd Health RPC");
    assert_eq!(execd_health["schema"], EXECD_RPC_SCHEMA);
    assert_eq!(execd_health["status"], "ok");

    // 7a. LibraryAdmit mode: proves is_native_os_rx() == false and daemon admission succeeds.
    let lib_bridge = ExecdUnixSocketNativeBridge::new(
        sock_path.clone(),
        cache_root.clone(),
        staging_dir.clone(),
        ExecdAdmitMode::LibraryAdmit,
    )
    .expect("construct LibraryAdmit bridge");
    assert!(!lib_bridge.is_native_os_rx());
    assert_eq!(lib_bridge.wx_backend_id(), EXECD_BACKEND_LIBRARY_ADMIT);
    let lib_outcome = lib_bridge
        .execute_admitted_npkg(&pulled_npkg_bytes, &expected_exec_blake3, 7)
        .expect("LibraryAdmit succeeds on pulled .npkg v3");
    assert_eq!(lib_outcome.observed_exec_text_blake3, expected_exec_blake3);
    assert_eq!(lib_outcome.steps_executed, 7);
    assert!(
        fs::read_dir(&staging_dir)
            .expect("read staging dir after LibraryAdmit")
            .next()
            .is_none(),
        "staging_dir must be empty after LibraryAdmit"
    );

    // 7b. ExecAdmitAndRun mode: proves is_native_os_rx() == true and executes the real pulled
    //     static Linux x86-64 ELF64 binary natively!
    let exec_bridge = ExecdUnixSocketNativeBridge::new(
        sock_path,
        cache_root,
        staging_dir.clone(),
        ExecdAdmitMode::ExecAdmitAndRun,
    )
    .expect("construct ExecAdmitAndRun bridge");
    assert!(exec_bridge.is_native_os_rx());
    assert_eq!(exec_bridge.wx_backend_id(), EXECD_BACKEND_NATIVE_EXEC);
    let exec_outcome = exec_bridge
        .execute_admitted_npkg(&pulled_npkg_bytes, &expected_exec_blake3, 7)
        .expect("ExecAdmitAndRun executes pulled static ELF64 natively");
    assert_eq!(exec_outcome.observed_exec_text_blake3, expected_exec_blake3);
    assert_eq!(exec_outcome.steps_executed, 7);
    assert_eq!(
        exec_outcome.execution_digest_hex,
        Blake3Hex32::of_bytes(EXPECTED_STDOUT).to_hex()
    );
    assert!(
        fs::read_dir(&staging_dir)
            .expect("read staging dir after ExecAdmitAndRun")
            .next()
            .is_none(),
        "staging_dir must be empty after ExecAdmitAndRun"
    );

    // 8a. Negative control: flip 1 bit in cached ELF payload -> rejected fail-closed BEFORE exec!
    let mut tampered_elf = real_elf_bytes.clone();
    tampered_elf[0x100] ^= 0x01;
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o600))
        .expect("chmod 0600 for tamper test");
    fs::write(&cached_elf_path, &tampered_elf).expect("write 1-bit tampered cached ELF");
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o500))
        .expect("chmod 0500 tampered cached ELF");

    let err_cached_tamper = exec_bridge
        .execute_admitted_npkg(&pulled_npkg_bytes, &expected_exec_blake3, 7)
        .expect_err("1-bit tampered cached ELF must fail closed BEFORE execution");
    assert!(
        err_cached_tamper
            .to_string()
            .contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_cached_tamper}"
    );

    // Restore clean cached ELF, then test 8b: flip 1 bit in pulled `.npkg` v3 payload!
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o600))
        .expect("chmod 0600 to restore cached ELF");
    fs::write(&cached_elf_path, &real_elf_bytes).expect("restore clean cached ELF");
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o500))
        .expect("chmod 0500 clean cached ELF");

    let mut tampered_npkg = pulled_npkg_bytes.clone();
    let tamper_idx =
        usize::try_from(pulled_view.exec_text_off()).expect("exec_text_off fits usize");
    tampered_npkg[tamper_idx] ^= 0x01;
    let err_npkg_tamper = exec_bridge
        .execute_admitted_npkg(&tampered_npkg, &expected_exec_blake3, 7)
        .expect_err("1-bit tampered .npkg v3 must fail closed BEFORE execution");
    assert!(
        err_npkg_tamper
            .to_string()
            .contains("E_EXECD_NPKG_STRUCTURAL_INVALID"),
        "expected E_EXECD_NPKG_STRUCTURAL_INVALID, got: {err_npkg_tamper}"
    );
    assert!(
        fs::read_dir(&staging_dir)
            .expect("read staging dir after negative controls")
            .next()
            .is_none(),
        "staging_dir must remain empty after failed ExecAdmitAndRun"
    );

    assert!(execd_server.requests_handled.load(Ordering::Acquire) >= 5);
    accept_loop.abort();
    sync_server.close().await;
}
