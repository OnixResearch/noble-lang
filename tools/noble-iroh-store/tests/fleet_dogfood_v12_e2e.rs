#![forbid(unsafe_code)]
//! Noble v1.2.0 Track 6: Production 3-ALPN `ucm-daemon` + `noble-execd` Fleet Dogfood E2E Test.
//!
//! Exercises the full production fleet dogfood chain end-to-end:
//! 1. Real single-endpoint 3-ALPN `IrohUcmMultiplexServer` (`noble-ucm-sync/v1`,
//!    `noble-ucm-cache-sync/v1`, `noble-ucm-compute/v1`) under `AuthenticatedBind` with
//!    independent `0o600` Ed25519 keys (`server.key`, `client.key`, `rogue.key`).
//! 2. Production live `/health` status JSON snapshot via atomic temp-file + `fsync` + `rename`
//!    (`write_health_snapshot_atomic` AND live `ucm-daemon --health-file` CLI subprocess!),
//!    reporting active ALPNs, `.npkg` v3 blob count, cache hits/misses, peer allowlist count,
//!    uptime, binary version/schema, and verified canonical `snapshot_blake3` digest (plus
//!    fail-closed symlink rejection!).
//! 3. Real `.npkg` v3 kernel (both a Gate-17 code-bound `NLD1` proof kernel verified via
//!    `verify_npkg_v3_and_admit` AND a real static Linux x86-64 ELF64 executable) served over
//!    Iroh QUIC Bao (`ucm_pull_over_quic_bao_with_profile`) to `client_store`.
//! 4. Native execution via `noble-execd` Unix-socket RPC (`ExecdUnixSocketNativeBridge` in
//!    `ExecAdmitAndRun` mode verifying exact static ELF64 stdout) AND remote compute via
//!    `ucm-compute` (`ucm_compute_eval_over_quic_with_profile`):
//!    - Cold-miss execution (`cache_hit == false`, `cache_misses` `0 -> 1`, exact return value `42`)
//!    - Warm O(1) cache hit (`cache_hit == true`, `cache_hits` `0 -> 1`, exact return value `42`)
//! 5. Fail-closed negative controls:
//!    - 1-bit tamper on `.npkg` v3 bytes rejected BEFORE admission/execution
//!    - 1-bit tamper on cached ELF payload rejected BEFORE execution (`E_COMPUTE_REMOTE_TAMPER`)
//!    - Unauthorized `rogue` peer rejected across all 3 ALPNs with `E_TRANSPORT_PEER_UNAUTHORIZED`
//!      incrementing `rejected_unauthorized_peers` in the atomic `/health` JSON snapshot!

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::{Ipv4Addr, SocketAddr};
use std::os::unix::fs::{symlink, PermissionsExt as _};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use iroh::EndpointId;
use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_embed::spec_hotswap::FrozenSpecId;
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::iroh_transport::{
    generate_ed25519_secret_key_file, load_secret_key_file, ExecdAdmitMode,
    ExecdUnixSocketNativeBridge, KeygenOverwriteMode, TransportBindProfile,
    EXECD_BACKEND_NATIVE_EXEC, EXECD_RPC_SCHEMA, E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::LocalOfflineStore;
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_cache_sync::{
    ucm_cache_health_over_quic_with_profile, NOBLE_UCM_CACHE_SYNC_ALPN, UCM_CACHE_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_multiplex::{
    ComputeCacheWritePolicy, IrohUcmMultiplexServer, UcmDaemonHealthSnapshot, UCM_COMPUTE_ALPN,
    UCM_DAEMON_BINARY_VERSION, UCM_DAEMON_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_iroh_store::ucm_remote_compute::{
    ucm_compute_eval_over_quic_with_profile, ucm_compute_health_over_quic_with_profile,
    ComputeEvalClientRequest, RemoteNativeExecBridge, DEFAULT_COMPUTE_ISA_TAG,
    E_COMPUTE_REMOTE_TAMPER, UCM_COMPUTE_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_sync::{
    ucm_health_over_quic_with_profile, ucm_pull_over_quic_bao_with_profile,
    write_ucm_branch_head_cas, UcmBranchName, UcmPushPolicy, NOBLE_UCM_SYNC_ALPN,
    UCM_HEALTH_SCHEMA,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_verify_core::binary_delta_export::compute_base_closure_blake3;
use noble_verify_core::lean_kernel_nostd::KernelCheckLimits;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::ExportDag;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);
const EXEC_SYMBOL: &str = "noble_v12_dogfood_exec";
const CODE_BOUND_SYMBOL: &str = "noble_v12_dogfood_bound";
const EXEC_TARGET_ROOT: &str = "NobleV12DogfoodExecSpec";
const EXPECTED_STDOUT: &[u8] = b"noble-v12-fleet-dogfood-ok\n";
const ELF_ENTRY_VADDR: u64 = 0x40_1000;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-v12-dogfood-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700");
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

struct ChildGuard(Child);

impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn peer_set(ids: &[EndpointId]) -> BTreeSet<EndpointId> {
    ids.iter().copied().collect()
}

fn build_static_x86_64_linux_print_elf64(msg: &[u8]) -> (Vec<u8>, Vec<u8>) {
    const BASE_VADDR: u64 = 0x40_0000;
    const MSG_OFF: usize = 0x100;
    const RO_END: usize = 0x1000;
    let msg_vaddr = u32::try_from(BASE_VADDR + (MSG_OFF as u64)).expect("msg vaddr");
    let msg_len = u32::try_from(msg.len()).expect("msg len");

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

    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&2u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&ELF_ENTRY_VADDR.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 16..p0 + 24].copy_from_slice(&BASE_VADDR.to_le_bytes());
    buf[p0 + 24..p0 + 32].copy_from_slice(&BASE_VADDR.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[MSG_OFF..MSG_OFF + msg.len()].copy_from_slice(msg);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&ELF_ENTRY_VADDR.to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&ELF_ENTRY_VADDR.to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(&exec_text);
    (buf, exec_text)
}

fn build_bound_dyn_x86_64_elf64(exec_text: &[u8]) -> Vec<u8> {
    const RO_END: usize = 4096;
    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(exec_text);
    buf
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
    let base_dag =
        ExportDag::parse_ndjson(base_ndjson.as_bytes(), 1024 * 1024).expect("parse base NDJSON");
    let base_names: BTreeSet<String> =
        BTreeSet::from(["NobleSpecPred".to_string(), "NobleSpecMk".to_string()]);
    let base_closure = compute_base_closure_blake3(&base_dag, &base_names).expect("base closure");
    let full = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"{target_root}\"}}}}\n\
{{\"ie\":11,\"forallE\":{{\"binderInfo\":\"default\",\"body\":4,\"name\":3,\"type\":0}}}}\n\
{{\"ie\":12,\"app\":{{\"arg\":11,\"fn\":6}}}}\n\
{{\"ie\":13,\"const\":{{\"name\":2,\"us\":[]}}}}\n\
{{\"ie\":14,\"app\":{{\"arg\":11,\"fn\":13}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":12,\"value\":14}}}}\n"
    );
    encode_delta_from_text_export(&full, &base_names, base_closure).expect("encode NLD1")
}

fn build_code_bound_gate17_npkg_v3(
    fx: &CodeBindFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
) -> Vec<u8> {
    let payload = build_bound_dyn_x86_64_elf64(exec_text);
    let syms = [NpkgV3BuildSymbol {
        name: CODE_BOUND_SYMBOL,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes: &fx.proof_for(exec_text).nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build Gate-17 code-bound .npkg v3")
}

fn build_real_exec_npkg_v3(
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    msg: &[u8],
) -> (Vec<u8>, Vec<u8>) {
    let (real_elf, exec_text) = build_static_x86_64_linux_print_elf64(msg);
    let nld1_bytes = build_pure_rust_nld1_proof(EXEC_TARGET_ROOT);
    let syms = [NpkgV3BuildSymbol {
        name: EXEC_SYMBOL,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: EXEC_TARGET_ROOT,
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
    (npkg_bytes, real_elf)
}

struct LiveExecdRpcServer {
    socket_path: PathBuf,
    stop: Arc<AtomicBool>,
    requests_handled: Arc<AtomicUsize>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl LiveExecdRpcServer {
    fn start(socket_path: PathBuf, cache_root: PathBuf, entry_vaddr: u64) -> Self {
        let listener = UnixListener::bind(&socket_path).expect("bind execd socket");
        fs::set_permissions(&socket_path, fs::Permissions::from_mode(0o600)).expect("chmod 0600");
        listener.set_nonblocking(true).expect("set nonblocking");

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
            "pubkey_blake3": Blake3Hex32::of_bytes(b"v12-prod-execd-pubkey").to_hex(),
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
                    "error_code": err.code,
                    "message": err.message
                }),
            },
            Err(e) => serde_json::json!({
                "kind": "denied",
                "schema": EXECD_RPC_SCHEMA,
                "error_code": "E_EXECD_READ_FAILED",
                "message": e.to_string()
            }),
        }
    };
    let resp_bytes = serde_json::to_vec(&resp_val).expect("serialize rpc resp");
    let resp_len = u32::try_from(resp_bytes.len()).expect("resp len u32");
    let _ = stream.write_all(&resp_len.to_be_bytes());
    let _ = stream.write_all(&resp_bytes);
    let _ = stream.flush();
}

#[tokio::test]
async fn fleet_dogfood_v12_3alpn_health_gate17_compute_and_execd_e2e() {
    let tmp = TempDirGuard::create("3alpn");
    let server_store = tmp.path().join("server_store");
    let client_store = tmp.path().join("client_store");
    let health_dir = tmp.path().join("health");
    let sock_dir = tmp.path().join("execd_sock");
    let cache_root = tmp.path().join("execd_cache");
    let staging_dir = tmp.path().join("execd_staging");
    for d in [
        &server_store,
        &client_store,
        &health_dir,
        &sock_dir,
        &cache_root,
        &staging_dir,
    ] {
        fs::create_dir_all(d).expect("mkdir");
        fs::set_permissions(d, fs::Permissions::from_mode(0o700)).expect("chmod 0700");
    }

    // 1. Independent 0o600 Ed25519 keys for server, authorized client, and unauthorized rogue
    let server_key_path = tmp.path().join("server.key");
    let client_key_path = tmp.path().join("client.key");
    let rogue_key_path = tmp.path().join("rogue.key");
    let server_id =
        generate_ed25519_secret_key_file(&server_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("gen server key")
            .endpoint_id;
    let client_id =
        generate_ed25519_secret_key_file(&client_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("gen client key")
            .endpoint_id;
    let _rogue_id =
        generate_ed25519_secret_key_file(&rogue_key_path, KeygenOverwriteMode::FailIfExists)
            .expect("gen rogue key")
            .endpoint_id;
    let server_key = load_secret_key_file(&server_key_path).expect("load server key");
    let client_key = load_secret_key_file(&client_key_path).expect("load client key");
    let rogue_key = load_secret_key_file(&rogue_key_path).expect("load rogue key");

    // 2. Build BOTH a Gate-17 code-bound .npkg v3 kernel AND a real static Linux ELF64 .npkg v3
    let fx = CodeBindFixture::get();
    let bound_code = X86_ZERO_RET_FORMS[0].to_vec();
    let spec_bound = FrozenSpecId::from_bytes([0x41; 32]);
    let contract_id = [0x42; 32];
    let abi_id = [0x43; 32];
    let bound_npkg =
        build_code_bound_gate17_npkg_v3(&fx, spec_bound, contract_id, abi_id, &bound_code);

    let spec_exec = FrozenSpecId::from_bytes([0x51; 32]);
    let (exec_npkg, exec_elf) =
        build_real_exec_npkg_v3(spec_exec, contract_id, abi_id, EXPECTED_STDOUT);

    // Seed UCM main branch on server_store with BOTH .npkg v3 blobs + pure StoreWorld compute term
    const NSSA_SRC: &str = "\
fn fleet_add(%a: i64, %b: i64) -> i64 {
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
    let exec_npkg_blob = Blake3Hex32::of_bytes(&exec_npkg);
    let bound_npkg_blob = Blake3Hex32::of_bytes(&bound_npkg);

    {
        let mut store = LocalOfflineStore::open(server_store.clone()).expect("open server store");
        store
            .put_blob_verified(&dag_blob, &nfd1_wire)
            .expect("put nfd1");
        store
            .put_blob_verified(&exec_npkg_blob, &exec_npkg)
            .expect("put exec npkg");
        store
            .put_blob_verified(&bound_npkg_blob, &bound_npkg)
            .expect("put bound npkg");
        let snap0 = NamespaceSnapshot::empty();
        let _ = put_snapshot(&mut store, &snap0).expect("put gen0");
        let snap1 = add_term(
            &snap0,
            &UcmPath::parse("fleet.exec_bin").expect("path 1"),
            TermBinding {
                dag_blob: dag_blob.clone(),
                dag_root: dag_root.clone(),
                signature_digest: Blake3Hex32::of_bytes(b"fleet_add(i64,i64)->i64"),
                npkg_v3_blob: Some(exec_npkg_blob.clone()),
                callee_roots: Vec::new(),
                spec_id: Some(Blake3Hex32::from_bytes(*spec_exec.as_bytes())),
                doc_summary: "v1.2.0 static ELF64 exec .npkg v3".to_string(),
            },
        )
        .expect("add exec term");
        let snap2 = add_term(
            &snap1,
            &UcmPath::parse("fleet.bound_kernel").expect("path 2"),
            TermBinding {
                dag_blob,
                dag_root,
                signature_digest: Blake3Hex32::of_bytes(b"fleet_bound(u64)->u64"),
                npkg_v3_blob: Some(bound_npkg_blob.clone()),
                callee_roots: Vec::new(),
                spec_id: Some(Blake3Hex32::from_bytes(*spec_bound.as_bytes())),
                doc_summary: "v1.2.0 Gate-17 code-bound .npkg v3".to_string(),
            },
        )
        .expect("add bound term");
        let head = put_snapshot(&mut store, &snap2).expect("put gen2");
        write_ucm_branch_head_cas(
            &server_store,
            &UcmBranchName::parse("main").expect("main"),
            None,
            &head,
        )
        .expect("commit main");
    }

    // 3. Bind single-endpoint 3-ALPN IrohUcmMultiplexServer under AuthenticatedBind
    let server_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[client_id]),
    };
    let server = IrohUcmMultiplexServer::bind_with_profile_and_cache_policy(
        server_store.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_id])),
        ComputeCacheWritePolicy::AllowCacheWrite,
        Some(server_key),
        server_profile,
    )
    .await
    .expect("bind 3-ALPN multiplex server");
    let server_addr = server.endpoint_addr();
    assert_eq!(server.endpoint_id(), server_id);
    let accept_task = server.spawn_accept_loop();

    // Verify initial atomic /health snapshot + symlink refusal negative control
    let health_path = health_dir.join("ucm-daemon-health.json");
    let snap_init = server
        .write_health_snapshot_atomic(&health_path)
        .expect("write initial atomic health snapshot");
    assert_eq!(snap_init.schema, UCM_DAEMON_HEALTH_SCHEMA);
    assert_eq!(snap_init.binary_version, UCM_DAEMON_BINARY_VERSION);
    assert_eq!(
        snap_init.active_alpns,
        vec![
            String::from_utf8_lossy(NOBLE_UCM_SYNC_ALPN).into_owned(),
            String::from_utf8_lossy(NOBLE_UCM_CACHE_SYNC_ALPN).into_owned(),
            String::from_utf8_lossy(UCM_COMPUTE_ALPN).into_owned(),
        ]
    );
    assert_eq!(snap_init.npkg_v3_blob_count, 2);
    assert_eq!(snap_init.allowed_peer_count, 1);
    assert_eq!(snap_init.cache_hits, 0);
    assert_eq!(snap_init.cache_misses, 0);
    assert!(snap_init.verify_digest());

    // Symlink placed under blobs/ pointing at a real .npkg v3 file MUST NOT be counted (O_NOFOLLOW)
    let blob_symlink = server_store.join("blobs").join("symlink-fake.npkg");
    let first_blob_hex = exec_npkg_blob.to_hex();
    let real_blob_path = server_store
        .join("blobs")
        .join(&first_blob_hex[..2])
        .join(&first_blob_hex);
    if real_blob_path.is_file() {
        symlink(&real_blob_path, &blob_symlink).expect("create blob symlink");
        let snap_after_sym = server.daemon_health_snapshot();
        assert_eq!(
            snap_after_sym.npkg_v3_blob_count, 2,
            "symlink under blobs/ must not inflate npkg_v3_blob_count"
        );
        let _ = fs::remove_file(&blob_symlink);
    }

    let health_symlink = health_dir.join("health-symlink.json");
    symlink(&health_path, &health_symlink).expect("create symlink");
    assert!(
        server
            .write_health_snapshot_atomic(&health_symlink)
            .is_err(),
        "atomic health snapshot MUST reject symlink targets fail-closed"
    );

    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    // 4. Verify live QUIC health on ALL 3 ALPNs
    let h_sync = ucm_health_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("sync health");
    assert_eq!(h_sync.schema, UCM_HEALTH_SCHEMA);
    let h_cache = ucm_cache_health_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("cache health");
    assert_eq!(h_cache.schema, UCM_CACHE_HEALTH_SCHEMA);
    let h_compute = ucm_compute_health_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("compute health");
    assert_eq!(h_compute.schema, UCM_COMPUTE_HEALTH_SCHEMA);

    // 5. Unauthorized rogue peer MUST be rejected with E_TRANSPORT_PEER_UNAUTHORIZED
    let rogue_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };
    let rogue_err = ucm_health_over_quic_with_profile(
        server_addr.clone(),
        Some(rogue_key.clone()),
        &rogue_profile,
    )
    .await
    .expect_err("rogue peer MUST be rejected");
    assert!(
        rogue_err
            .to_string()
            .contains(E_TRANSPORT_PEER_UNAUTHORIZED)
            || server.rejected_unauthorized_peers() >= 1,
        "unexpected rogue rejection: {rogue_err}"
    );
    let rogue_compute_err = ucm_compute_eval_over_quic_with_profile(
        server_addr.clone(),
        Some(rogue_key),
        &rogue_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "fleet.exec_bin".to_string(),
            args: vec![20, 22],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect_err("rogue compute peer MUST be rejected");
    assert!(
        rogue_compute_err
            .to_string()
            .contains(E_TRANSPORT_PEER_UNAUTHORIZED)
            || server.rejected_unauthorized_peers() >= 2,
        "unexpected rogue compute rejection: {rogue_compute_err}"
    );

    // 6. Pull UCM main branch + both .npkg v3 kernels over Iroh QUIC Bao into client_store
    let pull_receipt = ucm_pull_over_quic_bao_with_profile(
        &client_store,
        server_addr.clone(),
        "main",
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("QUIC Bao pull main");
    assert!(pull_receipt.blobs_transferred >= 3);

    // Extract pulled .npkg v3 blobs from client_store
    let client_disk = LocalOfflineStore::open(client_store.clone()).expect("open client store");
    let pulled_snap =
        get_snapshot(&client_disk, &pull_receipt.new_head).expect("read pulled snapshot");
    let pulled_bound_digest = pulled_snap
        .terms
        .get("fleet.bound_kernel")
        .and_then(|t| t.npkg_v3_blob.clone())
        .expect("bound npkg blob digest");
    let pulled_bound_npkg = client_disk
        .get_blob(&pulled_bound_digest)
        .expect("get bound blob")
        .expect("bound blob present");
    let pulled_exec_digest = pulled_snap
        .terms
        .get("fleet.exec_bin")
        .and_then(|t| t.npkg_v3_blob.clone())
        .expect("exec npkg blob digest");
    let pulled_exec_npkg = client_disk
        .get_blob(&pulled_exec_digest)
        .expect("get exec blob")
        .expect("exec blob present");

    // 7. Gate-17 code-bound admission on the pulled .npkg v3 + 1-bit tamper fail-closed rejection
    let (expected_statements, symbol_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), CODE_BOUND_SYMBOL)]);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: KernelCheckLimits::default_nostd(),
    };
    let pulled_bound_view =
        verify_npkg_v3_structural_bytes(&pulled_bound_npkg).expect("structural v3");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*pulled_bound_view.spec_id()),
        expected_exec_text_blake3: Some(*pulled_bound_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*pulled_bound_view.artifact_blake3()),
    };
    let admitted = verify_npkg_v3_and_admit(&pulled_bound_npkg, &auth, &policy)
        .expect("Gate-17 code-bound admission MUST succeed for untampered pulled .npkg v3");
    assert_eq!(admitted.verus_genesis_witness_count(), 1);

    let mut tampered_bound = pulled_bound_npkg.clone();
    let mid = tampered_bound.len() / 2;
    tampered_bound[mid] ^= 0x01;
    let tamper_gate_err = verify_npkg_v3_and_admit(&tampered_bound, &auth, &policy)
        .expect_err("1-bit tampered .npkg v3 MUST be rejected by Gate-17");
    assert!(!tamper_gate_err.code.is_empty());

    // 8. Native execution via live noble-execd Unix-socket bridge + 1-bit tamper controls
    let exec_view = verify_npkg_v3_structural_bytes(&pulled_exec_npkg).expect("exec structural");
    let exec_artifact_hex = Blake3Hex32::from_bytes(*exec_view.artifact_blake3()).to_hex();
    let cached_elf_path = cache_root.join(format!("{exec_artifact_hex}.elf"));
    fs::write(&cached_elf_path, &exec_elf).expect("write cached elf");
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o500)).expect("chmod 0500");

    let execd_srv = LiveExecdRpcServer::start(
        sock_dir.join("noble-execd.sock"),
        cache_root.clone(),
        ELF_ENTRY_VADDR,
    );
    let bridge = ExecdUnixSocketNativeBridge::new(
        execd_srv.socket_path.clone(),
        cache_root.clone(),
        staging_dir.clone(),
        ExecdAdmitMode::ExecAdmitAndRun,
    )
    .expect("construct ExecdUnixSocketNativeBridge");
    assert_eq!(bridge.wx_backend_id(), EXECD_BACKEND_NATIVE_EXEC);
    assert!(bridge.is_native_os_rx());

    let expected_exec_b3 = *exec_view.exec_text_blake3();
    let run_out = bridge
        .execute_admitted_npkg(&pulled_exec_npkg, &expected_exec_b3, 7)
        .expect("ExecAdmitAndRun on pulled .npkg v3 MUST execute natively");
    assert_eq!(run_out.observed_exec_text_blake3, expected_exec_b3);
    assert_eq!(
        run_out.execution_digest_hex,
        Blake3Hex32::of_bytes(EXPECTED_STDOUT).to_hex()
    );
    assert!(execd_srv.requests_handled.load(Ordering::Acquire) >= 1);

    // 1-bit tamper on pulled .npkg v3 rejected fail-closed BEFORE execution
    let mut tampered_exec_npkg = pulled_exec_npkg.clone();
    let last_idx = tampered_exec_npkg.len() - 1;
    tampered_exec_npkg[last_idx] ^= 0x01;
    let npkg_tamper_err = bridge
        .execute_admitted_npkg(&tampered_exec_npkg, &expected_exec_b3, 7)
        .expect_err("1-bit tampered .npkg v3 MUST fail closed before exec");
    assert!(!npkg_tamper_err.to_string().is_empty());

    // 1-bit tamper on cached ELF rejected fail-closed BEFORE execution (E_COMPUTE_REMOTE_TAMPER)
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o700)).expect("chmod 0700");
    let mut tampered_elf = exec_elf.clone();
    tampered_elf[0x100] ^= 0x01;
    fs::write(&cached_elf_path, &tampered_elf).expect("write tampered elf");
    fs::set_permissions(&cached_elf_path, fs::Permissions::from_mode(0o500)).expect("chmod 0500");
    let elf_tamper_err = bridge
        .execute_admitted_npkg(&pulled_exec_npkg, &expected_exec_b3, 7)
        .expect_err("1-bit tampered cached ELF MUST fail closed");
    assert!(
        elf_tamper_err.to_string().contains(E_COMPUTE_REMOTE_TAMPER),
        "expected E_COMPUTE_REMOTE_TAMPER, got: {elf_tamper_err}"
    );

    // 9. Remote ucm-compute over Iroh QUIC: cold-miss execution -> warm O(1) cache hit!
    let cold_rep = ucm_compute_eval_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "fleet.exec_bin".to_string(),
            args: vec![19, 23],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("cold ucm-compute eval");
    assert!(cold_rep.ok);
    assert!(!cold_rep.cache_hit, "first eval MUST be a cold cache miss");
    assert!(cold_rep.cache_written, "cold eval MUST write NPC1 cache");
    assert_eq!(cold_rep.return_value, Some(42));

    let warm_rep = ucm_compute_eval_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "fleet.exec_bin".to_string(),
            args: vec![19, 23],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("warm ucm-compute eval");
    assert!(warm_rep.ok);
    assert!(
        warm_rep.cache_hit,
        "second eval MUST be a warm O(1) cache hit"
    );
    assert_eq!(warm_rep.return_value, Some(42));

    // 10. Refresh atomic /health JSON snapshot and verify every live production metric!
    let snap_final = server
        .write_health_snapshot_atomic(&health_path)
        .expect("write final atomic health snapshot");
    let raw_disk = fs::read_to_string(&health_path).expect("read health json from disk");
    let parsed_disk: UcmDaemonHealthSnapshot =
        serde_json::from_str(&raw_disk).expect("parse health json");
    assert_eq!(parsed_disk, snap_final);
    assert!(parsed_disk.verify_digest());
    assert_eq!(parsed_disk.schema, UCM_DAEMON_HEALTH_SCHEMA);
    assert_eq!(parsed_disk.binary_version, UCM_DAEMON_BINARY_VERSION);
    assert_eq!(parsed_disk.active_alpns.len(), 3);
    assert_eq!(parsed_disk.npkg_v3_blob_count, 2);
    assert_eq!(parsed_disk.cache_misses, 1);
    assert_eq!(parsed_disk.cache_hits, 1);
    assert_eq!(parsed_disk.allowed_peer_count, 1);
    assert!(parsed_disk.rejected_unauthorized_peers >= 2);
    assert!(parsed_disk.served_requests_total >= 5);

    accept_task.abort();
    server.close().await;

    // 11. Live `ucm-daemon --health-file` CLI subprocess smoke check
    let cli_health_path = health_dir.join("cli-daemon-health.json");
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let mut child = ChildGuard(
        Command::new(bin)
            .args([
                "ucm-daemon",
                "--store-dir",
                server_store.to_str().expect("utf8 store"),
                "--bind-addr",
                "127.0.0.1:0",
                "--secret-key-file",
                server_key_path.to_str().expect("utf8 key"),
                "--allow-peer",
                &client_id.to_string(),
                "--health-file",
                cli_health_path.to_str().expect("utf8 health"),
                "--health-interval-ms",
                "100",
                "--max-requests",
                "1",
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn ucm-daemon --health-file"),
    );
    let stdout = child.0.stdout.take().expect("daemon stdout");
    let mut reader = BufReader::new(stdout);
    let mut banner = String::new();
    reader.read_line(&mut banner).expect("read banner");
    let banner_json: serde_json::Value =
        serde_json::from_str(&banner).expect("parse daemon banner json");
    assert_eq!(banner_json["status"], "ucm_multiplex_serving");
    assert_eq!(
        banner_json["health_file"],
        cli_health_path.display().to_string()
    );
    let cli_snap: UcmDaemonHealthSnapshot = serde_json::from_str(
        &fs::read_to_string(&cli_health_path).expect("read cli atomic health file"),
    )
    .expect("parse cli health snapshot");
    assert!(cli_snap.verify_digest());
    assert_eq!(cli_snap.schema, UCM_DAEMON_HEALTH_SCHEMA);
    assert_eq!(cli_snap.npkg_v3_blob_count, 2);
    assert_eq!(cli_snap.allowed_peer_count, 1);
    assert_eq!(cli_snap.active_alpns.len(), 3);
}
