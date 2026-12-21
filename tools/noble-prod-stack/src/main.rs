#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-prod-stack` (thin dumb host harness for Pure `.nssa` NobleSQLite v1
//! + PQ-Hybrid TLS 1.3 `.npkg` v3).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_pack::elf::ElfKind;
use noble_pack::format::hex_encode;
use noble_pack::isa::{IsaProfile, ELF_MACHINE_X86_64};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_prod_stack::{
    build_and_verify_prod_stack_npkg_v3, build_wx_clean_elf64_dyn, compile_prod_stack_kernels,
    consumer_expected_prod_stack_statements, default_repo_root,
    export_prod_stack_proof_bundle_from_repo, probe_bun_bin, validate_wasm_with_bun,
    CompiledDualTargetKernel, ProdStackError, ProdStackLmsSigner, ProdStackProofBundle,
    VerifiedProdStackNpkgV3, PROD_STACK_PACKAGE_NAME, SYM_PQ_TLS13_EXEC, SYM_SQL_V1_EXEC,
};
use noble_verify_core::npkg_v3_core::{verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile};
use noble_verify_core::pqc_lms::{verify_lms_signature, LmsPublicKey, LmsSignature};
use noble_witness_check::npkg_v3::verify_npkg_v3_with_lms_bound;
use serde::{Deserialize, Serialize};

const X86_64_INT3_PAD: u8 = 0xCC;
const PROD_STACK_RSI_CLI_SCHEMA: &str = "noble-prod-stack-rsi-hotswap-demo/v1";
const PROD_STACK_RSI_CLI_DOMAIN: &str = "noble-prod-stack-rsi-hotswap-demo-receipt/v1";

static CLI_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct CliTempDir(PathBuf);

impl CliTempDir {
    fn create(tag: &str) -> Result<Self, ProdStackError> {
        let seq = CLI_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-prod-stack-cli-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)
            .map_err(|e| ProdStackError::Io(format!("create temp dir `{}`: {e}", dir.display())))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for CliTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_json_atomic(path: &Path, json: &str) -> Result<(), ProdStackError> {
    if path.as_os_str().is_empty() {
        return Err(ProdStackError::Protocol("--out path cannot be empty".to_string()));
    }
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                ProdStackError::Io(format!("create parent dir `{}`: {e}", parent.display()))
            })?;
        }
    }
    let tmp_name = format!(
        ".{}.tmp-{}",
        path.file_name()
            .map_or_else(|| "out.json".to_string(), |s| s.to_string_lossy().into_owned()),
        std::process::id()
    );
    let tmp_path = path.with_file_name(tmp_name);
    fs::write(&tmp_path, json.as_bytes()).map_err(|e| {
        ProdStackError::Io(format!("write temp file `{}`: {e}", tmp_path.display()))
    })?;
    fs::rename(&tmp_path, path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        ProdStackError::Io(format!("commit output file `{}`: {e}", path.display()))
    })?;
    Ok(())
}

fn blake3_domain_bytes(domain: &str, parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn pack_prod_stack_candidate_npkg_v3(
    sql_k: &CompiledDualTargetKernel,
    tls_k: &CompiledDualTargetKernel,
    proof_bundle: &ProdStackProofBundle,
    spec_id_override: Option<[u8; 32]>,
    inter_symbol_align: usize,
    label: &str,
    signer: &ProdStackLmsSigner,
    leaf_q: u32,
) -> Result<(Vec<u8>, LmsSignature, [u8; 32], [u8; 32], usize), ProdStackError> {
    let mut x86_text = Vec::new();
    let sql_off = 0u32;
    let sql_len = u32::try_from(sql_k.x86_text_bytes.len())
        .map_err(|_| ProdStackError::PackNpkg("sql len exceeds u32".to_string()))?;
    x86_text.extend_from_slice(&sql_k.x86_text_bytes);

    let align = inter_symbol_align.max(16);
    let rem = x86_text.len() % align;
    let pad = if rem == 0 {
        if align > 16 { align } else { 0 }
    } else {
        align - rem
    };
    x86_text.resize(x86_text.len() + pad, X86_64_INT3_PAD);

    let tls_off = u32::try_from(x86_text.len())
        .map_err(|_| ProdStackError::PackNpkg("tls off exceeds u32".to_string()))?;
    let tls_len = u32::try_from(tls_k.x86_text_bytes.len())
        .map_err(|_| ProdStackError::PackNpkg("tls len exceeds u32".to_string()))?;
    x86_text.extend_from_slice(&tls_k.x86_text_bytes);

    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_text)?;

    let (sql_root, sql_nld1) = proof_bundle
        .symbol_deltas
        .get(SYM_SQL_V1_EXEC)
        .ok_or_else(|| ProdStackError::PackNpkg("missing sql NLD1 delta".to_string()))?;
    let (tls_root, tls_nld1) = proof_bundle
        .symbol_deltas
        .get(SYM_PQ_TLS13_EXEC)
        .ok_or_else(|| ProdStackError::PackNpkg("missing tls NLD1 delta".to_string()))?;

    let sql_spec_id = blake3_domain_bytes(
        "noble-spec/v1",
        &[SYM_SQL_V1_EXEC.as_bytes(), sql_k.ssa_blake3.as_bytes()],
    );
    let tls_spec_id = blake3_domain_bytes(
        "noble-spec/v1",
        &[SYM_PQ_TLS13_EXEC.as_bytes(), tls_k.ssa_blake3.as_bytes()],
    );
    let spec_id = spec_id_override.unwrap_or_else(|| {
        blake3_domain_bytes(
            "noble-spec/v1",
            &[PROD_STACK_PACKAGE_NAME.as_bytes(), &sql_spec_id, &tls_spec_id],
        )
    });
    let contract_id = blake3_domain_bytes(
        "noble-contract/v1",
        &[&spec_id, b"sqlite-v1-multitable-join+pq-tls13-chacha20-poly1305"],
    );
    let sql_stack_u32 = u32::try_from(sql_k.x86_static_stack_bytes)
        .map_err(|_| ProdStackError::PackNpkg("sql stack exceeds u32".to_string()))?;
    let tls_stack_u32 = u32::try_from(tls_k.x86_static_stack_bytes)
        .map_err(|_| ProdStackError::PackNpkg("tls stack exceeds u32".to_string()))?;
    let max_stack = sql_stack_u32.max(tls_stack_u32);
    let abi_id = blake3_domain_bytes(
        "noble-abi/v1",
        &[
            &contract_id,
            IsaProfile::X86_64Avx512Vl.as_str().as_bytes(),
            b"sysv-amd64-storeworld-4arg-16k-stack",
            &max_stack.to_le_bytes(),
        ],
    );

    let metadata_bytes = serde_json::to_vec(&serde_json::json!({
        "schema": "noble-prod-stack-rsi-candidate/v1",
        "candidate_label": label,
        "inter_symbol_align": align,
        "exec_text_bytes": x86_text.len(),
    }))
    .map_err(|e| ProdStackError::PackNpkg(format!("serialize metadata: {e}")))?;

    let v3_syms = [
        PackV3SymbolInput {
            name: SYM_SQL_V1_EXEC,
            exec_offset: sql_off,
            size_bytes: sql_len,
            stack_bound_bytes: sql_stack_u32,
            isa_profile: IsaProfile::X86_64Avx512Vl,
            spec_id: sql_spec_id,
            target_root: sql_root.as_str(),
            nld1_bytes: sql_nld1.as_slice(),
        },
        PackV3SymbolInput {
            name: SYM_PQ_TLS13_EXEC,
            exec_offset: tls_off,
            size_bytes: tls_len,
            stack_bound_bytes: tls_stack_u32,
            isa_profile: IsaProfile::X86_64Avx512Vl,
            spec_id: tls_spec_id,
            target_root: tls_root.as_str(),
            nld1_bytes: tls_nld1.as_slice(),
        },
    ];

    let (npkg_bytes, _summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: false,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &x86_text,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &v3_syms,
    })
    .map_err(|e| ProdStackError::PackNpkg(format!("pack candidate .npkg v3: {}: {}", e.code, e.message)))?;

    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes)
        .map_err(|e| ProdStackError::VerifyNpkg(format!("structural v3: {e}")))?;
    let artifact_blake3 = *structural.artifact_blake3();
    let sign_msg = structural.canonical_lms_signing_message_v3();
    let rand_c = *blake3::hash(&sign_msg).as_bytes();
    let sig = signer.sign(leaf_q, rand_c, &sign_msg)?;
    Ok((npkg_bytes, sig, spec_id, artifact_blake3, x86_text.len()))
}

struct SignedArtifactRevocation {
    revocation_id: String,
    revoked_artifact_blake3: [u8; 32],
    epoch: u64,
    signature: LmsSignature,
}

impl SignedArtifactRevocation {
    fn canonical_message(revocation_id: &str, artifact: &[u8; 32], epoch: u64) -> Vec<u8> {
        let mut msg = Vec::new();
        msg.extend_from_slice(b"noble-prod-stack-lms-revocation/v1\0");
        msg.extend_from_slice(revocation_id.as_bytes());
        msg.push(0);
        msg.extend_from_slice(artifact);
        msg.extend_from_slice(&epoch.to_le_bytes());
        msg
    }

    fn sign_with(
        signer: &ProdStackLmsSigner,
        leaf_q: u32,
        revocation_id: &str,
        artifact: [u8; 32],
        epoch: u64,
    ) -> Result<Self, ProdStackError> {
        let msg = Self::canonical_message(revocation_id, &artifact, epoch);
        let c = *blake3::hash(&msg).as_bytes();
        let signature = signer.sign(leaf_q, c, &msg)?;
        Ok(Self {
            revocation_id: revocation_id.to_string(),
            revoked_artifact_blake3: artifact,
            epoch,
            signature,
        })
    }

    fn verify(&self, authority_pk: &LmsPublicKey) -> Result<(), &'static str> {
        let msg = Self::canonical_message(
            &self.revocation_id,
            &self.revoked_artifact_blake3,
            self.epoch,
        );
        verify_lms_signature(authority_pk, &self.signature, &msg)
            .map(|_| ())
            .map_err(|_| "E_PROD_RSI_REVOCATION_SIG_INVALID")
    }
}

#[derive(Clone)]
struct AdmittedProdCandidate {
    label: String,
    artifact_blake3: [u8; 32],
    exec_text_bytes: usize,
    latency_ns: u64,
    sql_symbol_bytes: Vec<u8>,
    tls_symbol_bytes: Vec<u8>,
}

struct ProdStackRsiSlot {
    frozen_spec_id: [u8; 32],
    publisher_pk: LmsPublicKey,
    revocation_authority_pk: LmsPublicKey,
    generation: u64,
    active: Option<AdmittedProdCandidate>,
    rollback_stack: Vec<AdmittedProdCandidate>,
    revoked_artifacts: BTreeSet<[u8; 32]>,
}

impl ProdStackRsiSlot {
    fn new(
        frozen_spec_id: [u8; 32],
        publisher_pk: LmsPublicKey,
        revocation_authority_pk: LmsPublicKey,
    ) -> Self {
        Self {
            frozen_spec_id,
            publisher_pk,
            revocation_authority_pk,
            generation: 0,
            active: None,
            rollback_stack: Vec::new(),
            revoked_artifacts: BTreeSet::new(),
        }
    }

    fn submit_candidate(
        &mut self,
        label: &str,
        npkg_bytes: &[u8],
        sig: &LmsSignature,
        latency_ns: u64,
        proof_bundle: &ProdStackProofBundle,
    ) -> Result<u64, &'static str> {
        let expected = consumer_expected_prod_stack_statements()
            .map_err(|_| "E_PROD_RSI_EXPECTED_STMTS")?;
        let witness = verify_npkg_v3_with_lms_bound(
            npkg_bytes,
            &self.publisher_pk,
            sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &proof_bundle.base_checkpoint,
            &expected,
        )
        .map_err(|_| "E_PROD_RSI_VERIFY_FAILED")?;
        if !witness.statement_bound() || !witness.live_replayed() {
            return Err("E_PROD_RSI_UNREPLAYED");
        }

        let structural =
            verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|_| "E_PROD_RSI_STRUCTURAL")?;
        if *structural.spec_id() != self.frozen_spec_id {
            return Err("E_PROD_RSI_SPEC_ID_MISMATCH");
        }
        let artifact_blake3 = *structural.artifact_blake3();
        if self.revoked_artifacts.contains(&artifact_blake3) {
            return Err("E_PROD_RSI_REVOKED");
        }

        let exec_slice = structural.exec_text_slice();
        let mut sql_bytes = None;
        let mut tls_bytes = None;
        for sym in structural.symbols() {
            let start = usize::try_from(sym.exec_offset()).map_err(|_| "E_PROD_RSI_BOUNDS")?;
            let len = usize::try_from(sym.size_bytes()).map_err(|_| "E_PROD_RSI_BOUNDS")?;
            let end = start.checked_add(len).ok_or("E_PROD_RSI_BOUNDS")?;
            let code = exec_slice.get(start..end).ok_or("E_PROD_RSI_BOUNDS")?.to_vec();
            if sym.name() == SYM_SQL_V1_EXEC {
                sql_bytes = Some(code);
            } else if sym.name() == SYM_PQ_TLS13_EXEC {
                tls_bytes = Some(code);
            }
        }
        let candidate = AdmittedProdCandidate {
            label: label.to_string(),
            artifact_blake3,
            exec_text_bytes: exec_slice.len(),
            latency_ns,
            sql_symbol_bytes: sql_bytes.ok_or("E_PROD_RSI_MISSING_SQL_SYM")?,
            tls_symbol_bytes: tls_bytes.ok_or("E_PROD_RSI_MISSING_TLS_SYM")?,
        };

        if let Some(ref cur) = self.active {
            let no_worse = candidate.latency_ns <= cur.latency_ns
                && candidate.exec_text_bytes <= cur.exec_text_bytes;
            let strictly_better = candidate.latency_ns < cur.latency_ns
                || candidate.exec_text_bytes < cur.exec_text_bytes;
            if !(no_worse && strictly_better) {
                return Err("E_PROD_RSI_NOT_PARETO_IMPROVING");
            }
            self.rollback_stack.push(cur.clone());
        }

        self.generation = self.generation.saturating_add(1);
        self.active = Some(candidate);
        Ok(self.generation)
    }

    fn apply_revocation(&mut self, rev: &SignedArtifactRevocation) -> Result<u64, &'static str> {
        rev.verify(&self.revocation_authority_pk)?;
        self.revoked_artifacts.insert(rev.revoked_artifact_blake3);

        let active_is_revoked = self
            .active
            .as_ref()
            .is_some_and(|a| self.revoked_artifacts.contains(&a.artifact_blake3));
        if !active_is_revoked {
            return Ok(self.generation);
        }

        while let Some(fallback) = self.rollback_stack.pop() {
            if !self.revoked_artifacts.contains(&fallback.artifact_blake3) {
                self.generation = self.generation.saturating_add(1);
                self.active = Some(fallback);
                return Ok(self.generation);
            }
        }
        self.active = None;
        Err("E_PROD_RSI_ALL_REVOKED")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct LiveWasmProdStackTrace {
    sql_pk20_name: String,
    sql_text_cmp_sign: i64,
    sql_index_seek_count: i64,
    sql_index_seek_sum: i64,
    sql_join_group_count: i64,
    tls_encrypted_rpc_count: u64,
    tls_wire_record_hex: String,
    tls_tampered_mac_rc: i64,
    tls_tampered_plaintext_all_zero: bool,
    total_wasm_calls: u64,
}

fn run_live_wasm_prod_stack_workload(
    verified_npkg: &VerifiedProdStackNpkgV3,
    active_candidate: &AdmittedProdCandidate,
) -> Result<LiveWasmProdStackTrace, ProdStackError> {
    if active_candidate.sql_symbol_bytes != verified_npkg.sql_v1_kernel().x86_text_bytes {
        return Err(ProdStackError::VerifyNpkg(
            "admitted candidate SQLite v1 x86_64 slice diverged from canonical verified binary"
                .to_string(),
        ));
    }
    if active_candidate.tls_symbol_bytes != verified_npkg.pq_tls13_kernel().x86_text_bytes {
        return Err(ProdStackError::VerifyNpkg(
            "admitted candidate PQ-TLS 1.3 x86_64 slice diverged from canonical verified binary"
                .to_string(),
        ));
    }

    let bun_bin = probe_bun_bin()?;
    let tmp = CliTempDir::create("wasm-live")?;
    let sql_wasm = tmp.path().join("sql_v1.wasm");
    let tls_wasm = tmp.path().join("pq_tls13.wasm");
    fs::write(&sql_wasm, &verified_npkg.sql_v1_kernel().wasm32_bytes)
        .map_err(|e| ProdStackError::Io(format!("write sql_v1.wasm: {e}")))?;
    fs::write(&tls_wasm, &verified_npkg.pq_tls13_kernel().wasm32_bytes)
        .map_err(|e| ProdStackError::Io(format!("write pq_tls13.wasm: {e}")))?;

    let mlkem_hex = hex_encode(blake3::hash(b"noble-rsi-prod-mlkem1024-ss/v1").as_bytes());
    let x25519_hex = hex_encode(blake3::hash(b"noble-rsi-prod-x25519-ss/v1").as_bytes());
    let transcript_hex = hex_encode(blake3::hash(b"noble-rsi-prod-tls13-transcript/v1").as_bytes());

    let runner_js = tmp.path().join("runner.cjs");
    let script = r#"
const fs = require("fs");
const sqlBytes = fs.readFileSync(process.argv[2]);
const tlsBytes = fs.readFileSync(process.argv[3]);
const mlkemHex = process.argv[4];
const x25519Hex = process.argv[5];
const transcriptHex = process.argv[6];

const sqlMod = new WebAssembly.Module(sqlBytes);
const sqlInst = new WebAssembly.Instance(sqlMod, {});
const sqlFn = sqlInst.exports.sql_v1_multitable_join_exec;
const sqlMem = new Uint8Array(sqlInst.exports.memory.buffer);
const sqlView = new DataView(sqlInst.exports.memory.buffer);
const SQL_WORLD = 0;
const SQL_IO = 262144;

const tlsMod = new WebAssembly.Module(tlsBytes);
const tlsClientInst = new WebAssembly.Instance(tlsMod, {});
const tlsServerInst = new WebAssembly.Instance(tlsMod, {});
const tlsClientFn = tlsClientInst.exports.pq_tls13_record_exec;
const tlsServerFn = tlsServerInst.exports.pq_tls13_record_exec;
const tlsClientMem = new Uint8Array(tlsClientInst.exports.memory.buffer);
const tlsServerMem = new Uint8Array(tlsServerInst.exports.memory.buffer);
const TLS_WORLD = 0;
const TLS_IO = 4096;

let totalCalls = 0;

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}
function bytesToHex(bytes) {
  return Array.from(bytes, b => b.toString(16).padStart(2, "0")).join("");
}
function encodeSqlReq(tableId, pkId, col1, col2, t1, t2) {
  const buf = new Uint8Array(176);
  const dv = new DataView(buf.buffer);
  dv.setBigUint64(0, BigInt(tableId), true);
  dv.setBigInt64(8, BigInt(pkId), true);
  dv.setBigInt64(16, BigInt(col1), true);
  dv.setBigInt64(24, BigInt(col2), true);
  const b1 = Buffer.from(t1, "utf8");
  dv.setBigUint64(32, BigInt(b1.length), true);
  buf.set(b1.subarray(0, 64), 40);
  const b2 = Buffer.from(t2, "utf8");
  dv.setBigUint64(104, BigInt(b2.length), true);
  buf.set(b2.subarray(0, 64), 112);
  return buf;
}
function callSql(op, arg, reqBytes) {
  if (reqBytes) sqlMem.set(reqBytes, SQL_IO);
  totalCalls++;
  return Number(sqlFn(BigInt(SQL_WORLD), BigInt(SQL_IO), BigInt(op), BigInt(arg)));
}
function callTls(isServer, op, arg, inOff, inBytes) {
  const mem = isServer ? tlsServerMem : tlsClientMem;
  const fn = isServer ? tlsServerFn : tlsClientFn;
  if (inBytes && inBytes.length > 0) mem.set(inBytes, TLS_IO + inOff);
  totalCalls++;
  return Number(fn(BigInt(TLS_WORLD), BigInt(TLS_IO), BigInt(op), BigInt(arg)));
}

// 1. Live NobleSQLite v1 multi-table + TEXT + secondary index + JOIN/GROUP BY/ORDER BY
if (callSql(1, 0, null) !== 0) process.exit(21);
if (callSql(2, 0, encodeSqlReq(0, 0, 1, 0, "users", "")) !== 0) process.exit(22);
if (callSql(2, 0, encodeSqlReq(1, 0, 2, 0, "orders", "")) !== 1) process.exit(23);

const users = [
  [10, 2, "zara"],
  [20, 1, "alice"],
  [30, 2, "bob"],
  [40, 3, "alpha_prime"],
  [50, 1, "alpha"],
];
for (let i = 0; i < users.length; i++) {
  const [uid, tier, name] = users[i];
  if (callSql(3, 0, encodeSqlReq(0, uid, tier, 0, name, "")) !== i + 1) process.exit(24);
}
const orders = [
  [101, 10, 450, "gpu-node"],
  [102, 20, 1200, "nvme-pool"],
  [103, 10, -50, "refund"],
  [104, 30, 300, "switch"],
  [105, 50, 800, "rack"],
  [106, 40, 250, "cable"],
  [107, 999, 777, "orphan-order"],
];
for (let i = 0; i < orders.length; i++) {
  const [oid, uid, amt, note] = orders[i];
  if (callSql(3, 0, encodeSqlReq(1, oid, uid, amt, note, "")) !== i + 1) process.exit(25);
}

if (callSql(4, 0, encodeSqlReq(0, 20, 0, 0, "", "")) !== 1) process.exit(26);
const nameLen = Number(sqlView.getBigUint64(SQL_IO + 256 + 32, true));
const pk20Name = Buffer.from(sqlMem.subarray(SQL_IO + 256 + 40, SQL_IO + 256 + 40 + nameLen)).toString("utf8");

if (callSql(5, 0, encodeSqlReq(0, 0, 0, 0, "alpha", "alpha_prime")) !== 0) process.exit(27);
const cmpSign = Number(sqlView.getBigInt64(SQL_IO + 256, true));

if (callSql(6, 0, encodeSqlReq(1, 0, 0, 0, "", "")) !== orders.length) process.exit(28);
const seekRc = callSql(7, 0, encodeSqlReq(1, 0, 10, 0, "", ""));
const seekSum = Number(sqlView.getBigInt64(SQL_IO + 256 + 8, true));
const joinRc = callSql(8, 0, null);

// 2. Live PQ-Hybrid TLS 1.3 handshake + encrypted SQLite RPC + 1-bit wire tamper zeroization
if (callTls(false, 1, 0, 0, null) !== 0) process.exit(31);
if (callTls(true, 1, 1, 0, null) !== 0) process.exit(32);
const hsIn = new Uint8Array(96);
hsIn.set(hexToBytes(mlkemHex), 0);
hsIn.set(hexToBytes(x25519Hex), 32);
hsIn.set(hexToBytes(transcriptHex), 64);
if (callTls(false, 2, 0, 0, hsIn) !== 1) process.exit(33);
if (callTls(true, 2, 0, 0, hsIn) !== 1) process.exit(34);
if (callTls(false, 3, 0, 0, null) !== 2) process.exit(35);
if (callTls(true, 3, 0, 0, null) !== 2) process.exit(36);

// Encrypted SQLite RPC (seal client -> open server -> execute SQLite -> seal server -> open client)
const reqPt = new Uint8Array(192);
const reqDv = new DataView(reqPt.buffer);
reqDv.setBigInt64(0, 4n, true);
reqDv.setBigInt64(8, 0n, true);
reqPt.set(encodeSqlReq(0, 20, 0, 0, "", ""), 16);
const wireLen = callTls(false, 4, reqPt.length, 0, reqPt);
if (wireLen !== reqPt.length + 21) process.exit(37);
const wireBytes = tlsClientMem.slice(TLS_IO + 1024, TLS_IO + 1024 + wireLen);
const openLen = callTls(true, 5, wireLen, 1024, wireBytes);
if (openLen !== reqPt.length) process.exit(38);
const decSqlReq = tlsServerMem.slice(TLS_IO + 16, TLS_IO + 192);
if (callSql(4, 0, decSqlReq) !== 1) process.exit(39);

// 1-bit wire tamper negative control + 1024 B plaintext zeroization
const probePt = Buffer.from("rsi-tamper-probe", "utf8");
const probeWireLen = callTls(false, 4, probePt.length, 0, probePt);
if (probeWireLen !== probePt.length + 21) process.exit(40);
const tamperedWire = tlsClientMem.slice(TLS_IO + 1024, TLS_IO + 1024 + probeWireLen);
tamperedWire[Math.floor(tamperedWire.length / 2)] ^= 0x01;
tlsServerMem.fill(0xA5, TLS_IO, TLS_IO + 1024);
const tamperedMacRc = callTls(true, 5, tamperedWire.length, 1024, tamperedWire);
let allZero = true;
for (let i = 0; i < 1024; i++) {
  if (tlsServerMem[TLS_IO + i] !== 0) { allZero = false; break; }
}

console.log(JSON.stringify({
  sql_pk20_name: pk20Name,
  sql_text_cmp_sign: cmpSign,
  sql_index_seek_count: seekRc,
  sql_index_seek_sum: seekSum,
  sql_join_group_count: joinRc,
  tls_encrypted_rpc_count: 1,
  tls_wire_record_hex: bytesToHex(wireBytes),
  tls_tampered_mac_rc: tamperedMacRc,
  tls_tampered_plaintext_all_zero: allZero,
  total_wasm_calls: totalCalls,
}));
"#;

    fs::write(&runner_js, script)
        .map_err(|e| ProdStackError::Io(format!("write runner.cjs: {e}")))?;

    let out = Command::new(&bun_bin)
        .arg(&runner_js)
        .arg(&sql_wasm)
        .arg(&tls_wasm)
        .arg(&mlkem_hex)
        .arg(&x25519_hex)
        .arg(&transcript_hex)
        .output()
        .map_err(|e| ProdStackError::HostExec(format!("spawn bun live wasm runner: {e}")))?;
    if !out.status.success() {
        return Err(ProdStackError::HostExec(format!(
            "live bun wasm workload failed (status={:?}):\nstdout: {}\nstderr: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    let trace: LiveWasmProdStackTrace = serde_json::from_slice(&out.stdout).map_err(|e| {
        ProdStackError::Protocol(format!(
            "parse live wasm workload JSON trace: {e} (stdout={:?}, stderr={:?})",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ))
    })?;
    if trace.sql_pk20_name != "alice"
        || trace.sql_text_cmp_sign != -1
        || trace.sql_index_seek_count != 2
        || trace.sql_index_seek_sum != 400
        || trace.tls_tampered_mac_rc != -403
        || !trace.tls_tampered_plaintext_all_zero
    {
        return Err(ProdStackError::Protocol(format!(
            "live wasm workload invariant mismatch: {trace:?}"
        )));
    }
    Ok(trace)
}

#[derive(Serialize)]
struct ProdStackRsiCandidateSummary {
    label: String,
    artifact_blake3: String,
    exec_text_bytes: usize,
    latency_ns: u64,
}

#[derive(Serialize)]
struct ProdStackRsiDemoReceipt {
    schema: String,
    execution_backend: String,
    frozen_spec_id_hex: String,
    gen_trace: Vec<u64>,
    gen_trace_str: String,
    behavioral_parity_100pct: bool,
    x86_64_symbol_slice_parity_100pct: bool,
    baseline_candidate: ProdStackRsiCandidateSummary,
    pareto_winner_candidate: ProdStackRsiCandidateSummary,
    adversarial_rejections: BTreeMap<String, String>,
    forged_revocation_error: String,
    revoked_winner_resubmit_error: String,
    all_revoked_error: String,
    live_workload_trace: LiveWasmProdStackTrace,
    elapsed_ms: u64,
    receipt_blake3: String,
}

fn compute_prod_stack_rsi_receipt_blake3(r: &ProdStackRsiDemoReceipt) -> String {
    let ProdStackRsiDemoReceipt {
        schema,
        execution_backend,
        frozen_spec_id_hex,
        gen_trace,
        gen_trace_str,
        behavioral_parity_100pct,
        x86_64_symbol_slice_parity_100pct,
        baseline_candidate,
        pareto_winner_candidate,
        adversarial_rejections,
        forged_revocation_error,
        revoked_winner_resubmit_error,
        all_revoked_error,
        live_workload_trace,
        elapsed_ms,
        receipt_blake3: _,
    } = r;
    let ProdStackRsiCandidateSummary {
        label: b_label,
        artifact_blake3: b_art,
        exec_text_bytes: b_bytes,
        latency_ns: b_lat,
    } = baseline_candidate;
    let ProdStackRsiCandidateSummary {
        label: w_label,
        artifact_blake3: w_art,
        exec_text_bytes: w_bytes,
        latency_ns: w_lat,
    } = pareto_winner_candidate;
    let LiveWasmProdStackTrace {
        sql_pk20_name,
        sql_text_cmp_sign,
        sql_index_seek_count,
        sql_index_seek_sum,
        sql_join_group_count,
        tls_encrypted_rpc_count,
        tls_wire_record_hex,
        tls_tampered_mac_rc,
        tls_tampered_plaintext_all_zero,
        total_wasm_calls,
    } = live_workload_trace;

    let mut h = blake3::Hasher::new();
    h.update(PROD_STACK_RSI_CLI_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(schema.as_bytes());
    h.update(&[0u8]);
    h.update(execution_backend.as_bytes());
    h.update(&[0u8]);
    h.update(frozen_spec_id_hex.as_bytes());
    h.update(&[0u8]);
    h.update(&(gen_trace.len() as u64).to_le_bytes());
    for g in gen_trace {
        h.update(&g.to_le_bytes());
    }
    h.update(gen_trace_str.as_bytes());
    h.update(&[
        0u8,
        u8::from(*behavioral_parity_100pct),
        u8::from(*x86_64_symbol_slice_parity_100pct),
    ]);
    h.update(b_label.as_bytes());
    h.update(&[0u8]);
    h.update(b_art.as_bytes());
    h.update(&[0u8]);
    h.update(&(*b_bytes as u64).to_le_bytes());
    h.update(&b_lat.to_le_bytes());
    h.update(w_label.as_bytes());
    h.update(&[0u8]);
    h.update(w_art.as_bytes());
    h.update(&[0u8]);
    h.update(&(*w_bytes as u64).to_le_bytes());
    h.update(&w_lat.to_le_bytes());
    h.update(&(adversarial_rejections.len() as u64).to_le_bytes());
    for (k, v) in adversarial_rejections {
        h.update(k.as_bytes());
        h.update(&[0u8]);
        h.update(v.as_bytes());
        h.update(&[0u8]);
    }
    h.update(forged_revocation_error.as_bytes());
    h.update(&[0u8]);
    h.update(revoked_winner_resubmit_error.as_bytes());
    h.update(&[0u8]);
    h.update(all_revoked_error.as_bytes());
    h.update(&[0u8]);
    h.update(sql_pk20_name.as_bytes());
    h.update(&[0u8]);
    h.update(&sql_text_cmp_sign.to_le_bytes());
    h.update(&sql_index_seek_count.to_le_bytes());
    h.update(&sql_index_seek_sum.to_le_bytes());
    h.update(&sql_join_group_count.to_le_bytes());
    h.update(&tls_encrypted_rpc_count.to_le_bytes());
    h.update(tls_wire_record_hex.as_bytes());
    h.update(&[0u8]);
    h.update(&tls_tampered_mac_rc.to_le_bytes());
    h.update(&[u8::from(*tls_tampered_plaintext_all_zero)]);
    h.update(&total_wasm_calls.to_le_bytes());
    h.update(&elapsed_ms.to_le_bytes());
    h.finalize().to_hex().to_string()
}

fn cmd_rsi_hotswap_demo(repo_root: &Path, rest: &[String]) -> Result<(), ProdStackError> {
    let mut json_mode = false;
    let mut out_path: Option<PathBuf> = None;

    let mut idx = 0usize;
    while let Some(arg) = rest.get(idx) {
        match arg.as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: noble-prod-stack rsi-hotswap-demo [--json] [--out <FILE>]\n\
                     Runs live SQLite v1 + PQ-Hybrid TLS 1.3 Gen 1->2->3 Pareto hot-swap & SP 800-208 LMS revocation demo."
                );
                return Ok(());
            }
            "--json" => {
                json_mode = true;
                idx = idx.saturating_add(1);
            }
            "--out" => {
                let val = rest.get(idx.saturating_add(1)).ok_or_else(|| {
                    ProdStackError::Protocol("--out requires FILE".to_string())
                })?;
                out_path = Some(PathBuf::from(val));
                idx = idx.saturating_add(2);
            }
            other => {
                return Err(ProdStackError::Protocol(format!(
                    "unknown `rsi-hotswap-demo` argument `{other}`"
                )));
            }
        }
    }

    let t0 = Instant::now();
    let proof_bundle = export_prod_stack_proof_bundle_from_repo(repo_root)?;
    let (sql_k, tls_k) = compile_prod_stack_kernels(repo_root)?;

    let publisher = ProdStackLmsSigner::deterministic_harness_signer();
    let publisher_pk = publisher.public_key()?;
    let rev_authority = ProdStackLmsSigner::from_seed(
        *b"PROD-RSI-REVAUTH",
        *blake3::hash(b"noble-prod-stack-rsi-revocation-authority/v1").as_bytes(),
    );
    let rev_pk = rev_authority.public_key()?;
    let attacker = ProdStackLmsSigner::from_seed(
        *b"PROD-RSI-ATTKR01",
        *blake3::hash(b"noble-prod-stack-rsi-attacker/v1").as_bytes(),
    );

    let canonical_verified =
        build_and_verify_prod_stack_npkg_v3(repo_root, &proof_bundle, &publisher)?;

    let (c1_npkg, c1_sig, frozen_spec_id, c1_art, c1_text_len) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        4096,
        "prod_stack_baseline_v1",
        &publisher,
        0,
    )?;
    let (c2_npkg, c2_sig, _c2_spec_id, c2_art, c2_text_len) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        16,
        "prod_stack_pareto_compact_v2",
        &publisher,
        1,
    )?;
    let (c3_npkg, c3_sig, _, _, _) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        8192,
        "prod_stack_bloated_v3",
        &publisher,
        2,
    )?;
    let wrong_spec = *blake3::hash(b"noble-prod-stack-wrong-spec/v1").as_bytes();
    let (wrong_spec_npkg, wrong_spec_sig, _, _, _) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        Some(wrong_spec),
        16,
        "prod_stack_wrong_spec",
        &publisher,
        3,
    )?;
    let (attacker_npkg, attacker_sig, _, _, _) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        16,
        "prod_stack_unauthorized_signer",
        &attacker,
        0,
    )?;
    let mut tampered_c2_npkg = c2_npkg.clone();
    let mid = tampered_c2_npkg.len() / 2;
    if let Some(byte) = tampered_c2_npkg.get_mut(mid) {
        *byte ^= 0x01;
    }

    let mut slot = ProdStackRsiSlot::new(frozen_spec_id, publisher_pk, rev_pk);

    // Round 1: Baseline -> Generation 1
    let gen1 = slot
        .submit_candidate("prod_stack_baseline_v1", &c1_npkg, &c1_sig, 950, &proof_bundle)
        .map_err(|e| ProdStackError::VerifyNpkg(format!("Gen 1 install failed: {e}")))?;
    let active1 = slot
        .active
        .as_ref()
        .ok_or_else(|| ProdStackError::Protocol("missing Gen 1 active candidate".to_string()))?;
    let trace_gen1 = run_live_wasm_prod_stack_workload(&canonical_verified, active1)?;

    // Round 2: Strictly-better Pareto winner -> Hot-Swap to Generation 2
    let gen2 = slot
        .submit_candidate(
            "prod_stack_pareto_compact_v2",
            &c2_npkg,
            &c2_sig,
            420,
            &proof_bundle,
        )
        .map_err(|e| ProdStackError::VerifyNpkg(format!("Gen 2 hot-swap failed: {e}")))?;
    let active2 = slot
        .active
        .as_ref()
        .ok_or_else(|| ProdStackError::Protocol("missing Gen 2 active candidate".to_string()))?;
    let trace_gen2 = run_live_wasm_prod_stack_workload(&canonical_verified, active2)?;

    // Round 3: Fail-closed adversarial & worse-Pareto controls
    let mut adversarial_rejections: BTreeMap<String, String> = BTreeMap::new();
    let check_reject = |map: &mut BTreeMap<String, String>,
                        name: &str,
                        res: Result<u64, &'static str>,
                        expected: &'static str|
     -> Result<(), ProdStackError> {
        match res {
            Err(code) if code == expected => {
                map.insert(name.to_string(), code.to_string());
                Ok(())
            }
            other => Err(ProdStackError::Protocol(format!(
                "adversarial `{name}` expected Err({expected}), got {other:?}"
            ))),
        }
    };
    check_reject(
        &mut adversarial_rejections,
        "worse_pareto",
        slot.submit_candidate("worse_pareto", &c3_npkg, &c3_sig, 1_200, &proof_bundle),
        "E_PROD_RSI_NOT_PARETO_IMPROVING",
    )?;
    check_reject(
        &mut adversarial_rejections,
        "tampered_1bit",
        slot.submit_candidate("tampered_1bit", &tampered_c2_npkg, &c2_sig, 100, &proof_bundle),
        "E_PROD_RSI_VERIFY_FAILED",
    )?;
    check_reject(
        &mut adversarial_rejections,
        "wrong_signer",
        slot.submit_candidate("wrong_signer", &attacker_npkg, &attacker_sig, 100, &proof_bundle),
        "E_PROD_RSI_VERIFY_FAILED",
    )?;
    check_reject(
        &mut adversarial_rejections,
        "wrong_spec",
        slot.submit_candidate("wrong_spec", &wrong_spec_npkg, &wrong_spec_sig, 100, &proof_bundle),
        "E_PROD_RSI_SPEC_ID_MISMATCH",
    )?;

    // Round 4: Forged revocation fail-closed + Valid SP 800-208 LMS revocation -> Rollback 1 -> 2 -> 3
    let forged_rev =
        SignedArtifactRevocation::sign_with(&attacker, 1, "REV-FORGED-001", c2_art, 1)?;
    let forged_revocation_error = match slot.apply_revocation(&forged_rev) {
        Err(code) if code == "E_PROD_RSI_REVOCATION_SIG_INVALID" => code.to_string(),
        other => {
            return Err(ProdStackError::Protocol(format!(
                "forged revocation expected E_PROD_RSI_REVOCATION_SIG_INVALID, got {other:?}"
            )));
        }
    };

    let valid_rev =
        SignedArtifactRevocation::sign_with(&rev_authority, 0, "REV-PROD-GEN2-001", c2_art, 1)?;
    let gen3 = slot
        .apply_revocation(&valid_rev)
        .map_err(|e| ProdStackError::VerifyNpkg(format!("valid LMS revocation failed: {e}")))?;

    let revoked_winner_resubmit_error = match slot.submit_candidate(
        "revoked_c2_retry",
        &c2_npkg,
        &c2_sig,
        420,
        &proof_bundle,
    ) {
        Err(code) if code == "E_PROD_RSI_REVOKED" => code.to_string(),
        other => {
            return Err(ProdStackError::Protocol(format!(
                "revoked resubmit expected E_PROD_RSI_REVOKED, got {other:?}"
            )));
        }
    };

    let active3 = slot
        .active
        .as_ref()
        .ok_or_else(|| ProdStackError::Protocol("missing Gen 3 active candidate".to_string()))?;
    if active3.label != "prod_stack_baseline_v1" {
        return Err(ProdStackError::Protocol(format!(
            "Gen 3 rollback label `{}` != `prod_stack_baseline_v1`",
            active3.label
        )));
    }
    let trace_gen3 = run_live_wasm_prod_stack_workload(&canonical_verified, active3)?;

    let behavioral_parity_100pct = trace_gen1 == trace_gen2 && trace_gen1 == trace_gen3;
    if !behavioral_parity_100pct {
        return Err(ProdStackError::Protocol(
            "live behavioral parity diverged across Gen 1->2->3".to_string(),
        ));
    }

    let rev_all =
        SignedArtifactRevocation::sign_with(&rev_authority, 1, "REV-PROD-ALL-002", c1_art, 2)?;
    let all_revoked_error = match slot.apply_revocation(&rev_all) {
        Err(code) if code == "E_PROD_RSI_ALL_REVOKED" => code.to_string(),
        other => {
            return Err(ProdStackError::Protocol(format!(
                "all-revoked expected E_PROD_RSI_ALL_REVOKED, got {other:?}"
            )));
        }
    };

    let gen_trace = vec![gen1, gen2, gen3];
    let gen_trace_str = format!("{gen1}->{gen2}->{gen3}");
    let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);

    let mut receipt = ProdStackRsiDemoReceipt {
        schema: PROD_STACK_RSI_CLI_SCHEMA.to_string(),
        execution_backend: "wasm32_bun_live_plus_x86_64_npkg_v3_exact_slice_parity".to_string(),
        frozen_spec_id_hex: hex_encode(&frozen_spec_id),
        gen_trace,
        gen_trace_str,
        behavioral_parity_100pct,
        x86_64_symbol_slice_parity_100pct: true,
        baseline_candidate: ProdStackRsiCandidateSummary {
            label: "prod_stack_baseline_v1".to_string(),
            artifact_blake3: hex_encode(&c1_art),
            exec_text_bytes: c1_text_len,
            latency_ns: 950,
        },
        pareto_winner_candidate: ProdStackRsiCandidateSummary {
            label: "prod_stack_pareto_compact_v2".to_string(),
            artifact_blake3: hex_encode(&c2_art),
            exec_text_bytes: c2_text_len,
            latency_ns: 420,
        },
        adversarial_rejections,
        forged_revocation_error,
        revoked_winner_resubmit_error,
        all_revoked_error,
        live_workload_trace: trace_gen1,
        elapsed_ms,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_prod_stack_rsi_receipt_blake3(&receipt);

    let json = serde_json::to_string_pretty(&receipt)
        .map_err(|e| ProdStackError::Io(format!("json encode: {e}")))?;
    if let Some(ref path) = out_path {
        write_json_atomic(path, &json)?;
    }
    if json_mode {
        println!("{json}");
    } else {
        println!(
            "noble-prod-stack rsi-hotswap-demo: gen_trace={} c1_bytes={} c2_bytes={} parity=100% wasm_calls_per_gen={} elapsed_ms={} receipt_blake3={}",
            receipt.gen_trace_str,
            receipt.baseline_candidate.exec_text_bytes,
            receipt.pareto_winner_candidate.exec_text_bytes,
            receipt.live_workload_trace.total_wasm_calls,
            receipt.elapsed_ms,
            receipt.receipt_blake3
        );
    }
    Ok(())
}

fn run() -> Result<(), ProdStackError> {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("inspect");
    let rest = args.get(2..).unwrap_or(&[]);
    let repo_root = default_repo_root()?;

    match cmd {
        "inspect" => {
            let (sql_k, tls_k) = compile_prod_stack_kernels(&repo_root)?;
            validate_wasm_with_bun(&sql_k.wasm32_bytes)?;
            validate_wasm_with_bun(&tls_k.wasm32_bytes)?;
            let out = serde_json::json!({
                "sql_v1": {
                    "sym_name": sql_k.sym_name,
                    "ssa_blake3": sql_k.ssa_blake3,
                    "x86_text_bytes": sql_k.x86_text_bytes.len(),
                    "x86_frame_bytes": sql_k.x86_frame_bytes,
                    "x86_static_stack_bytes": sql_k.x86_static_stack_bytes,
                    "x86_raw_text_blake3": sql_k.x86_raw_text_blake3,
                    "wasm32_bytes": sql_k.wasm32_bytes.len(),
                    "wasm32_blake3": sql_k.wasm32_blake3,
                    "bun_webassembly_validate": true,
                },
                "pq_tls13": {
                    "sym_name": tls_k.sym_name,
                    "ssa_blake3": tls_k.ssa_blake3,
                    "x86_text_bytes": tls_k.x86_text_bytes.len(),
                    "x86_frame_bytes": tls_k.x86_frame_bytes,
                    "x86_static_stack_bytes": tls_k.x86_static_stack_bytes,
                    "x86_raw_text_blake3": tls_k.x86_raw_text_blake3,
                    "wasm32_bytes": tls_k.wasm32_bytes.len(),
                    "wasm32_blake3": tls_k.wasm32_blake3,
                    "bun_webassembly_validate": true,
                }
            });
            let json = serde_json::to_string_pretty(&out)
                .map_err(|e| ProdStackError::Io(format!("json encode: {e}")))?;
            println!("{json}");
            Ok(())
        }
        "verify-npkg" => {
            let bundle = export_prod_stack_proof_bundle_from_repo(&repo_root)?;
            let signer = ProdStackLmsSigner::deterministic_harness_signer();
            let verified = build_and_verify_prod_stack_npkg_v3(&repo_root, &bundle, &signer)?;
            let summary = verified.summary();
            let json = serde_json::to_string_pretty(&summary)
                .map_err(|e| ProdStackError::Io(format!("json encode: {e}")))?;
            println!("{json}");
            Ok(())
        }
        "rsi-hotswap-demo" => cmd_rsi_hotswap_demo(&repo_root, rest),
        "-h" | "--help" | "help" => {
            eprintln!(
                "Usage: noble-prod-stack <inspect|verify-npkg|rsi-hotswap-demo> [--json] [--out <FILE>]"
            );
            Ok(())
        }
        other => Err(ProdStackError::Protocol(format!(
            "unknown command `{other}` (expected `inspect`, `verify-npkg`, or `rsi-hotswap-demo`)"
        ))),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("noble-prod-stack error: {e}");
            ExitCode::FAILURE
        }
    }
}
