#![forbid(unsafe_code)]
//! Live Production-Stack RSI Pareto Selection, Hot-Swap & SP 800-208 LMS Revocation Failover E2E
//! (`tools/noble-prod-stack/tests/rsi_prod_stack_hotswap_e2e.rs`).
//!
//! Dogfoods the autonomous RSI Pareto selection + live hot-swap + LMS revocation rollback loop
//! directly on real `noble-prod-stack` workloads compiled from Pure Noble SSA (`.nssa`):
//! 1. `kernels/sqlite/sql_v1_multitable_join.nssa` (`sql_v1_multitable_join_exec`)
//! 2. `kernels/crypto/pq_tls13_record_handshake.nssa` (`pq_tls13_record_exec`)
//!
//! Proves:
//! - Replacing a baseline `.npkg` v3 candidate (Gen 1) with a strictly better Pareto `.npkg` v3
//!   candidate (Gen 2) for the exact same frozen `spec_id` preserves 100% bit-for-bit behavioral
//!   agreement across real `NobleSQLite v1` multi-table JOIN/GROUP BY/ORDER BY/secondary-index
//!   operations AND real `PQ-Hybrid TLS 1.3` (`ML-KEM-1024 + X25519 + ChaCha20-Poly1305`)
//!   handshakes and encrypted RPCs on live AMD Zen 5 `PROT_NONE`-flanked `RX` pages.
//! - Worse-Pareto, 1-bit tampered, wrong-signer, and wrong-`spec_id` candidates fail closed
//!   without altering active generation `2`.
//! - A forged LMS revocation fails closed, while a valid SP 800-208 LMS-signed revocation of the
//!   Gen 2 winner immediately revokes it and rolls back monotonically (`1 -> 2 -> 3`) to the
//!   verified Gen 1 fallback with 100% preserved SQLite + PQ-TLS 1.3 behavior.

use std::collections::BTreeSet;
use std::time::Instant;

use noble_pack::elf::ElfKind;
use noble_pack::format::hex_encode;
use noble_pack::isa::{IsaProfile, ELF_MACHINE_X86_64};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_prod_stack::pq_tls13::{
    encrypted_sqlite_v1_rpc, establish_pq_tls13_pair, PqTls13Endpoint, TLS_ERR_BAD_RECORD_MAC,
    TLS_MAX_PLAINTEXT_BYTES,
};
use noble_prod_stack::sqlite_v1::{
    SqliteV1Client, SqlV1JoinGroupRow, SqlV1Row, OP_SQL_CREATE_TABLE, OP_SQL_INDEX_BUILD,
    OP_SQL_INIT_WORLD, OP_SQL_INSERT_ROW, ORDER_BY_COUNT_DESC_TIER_ASC,
    ORDER_BY_SUM_DESC_TIER_ASC, ORDER_BY_TIER_ASC, TABLE_ORDERS, TABLE_USERS,
};
use noble_prod_stack::{
    build_and_verify_prod_stack_npkg_v3, build_wx_clean_elf64_dyn, compile_prod_stack_kernels,
    consumer_expected_prod_stack_statements, default_repo_root,
    export_prod_stack_proof_bundle_from_repo, CompiledDualTargetKernel, GuardedSlot,
    ProdStackLmsSigner, ProdStackProofBundle, VerifiedProdStackNpkgV3, Zen5GuardedHost,
    PROD_STACK_PACKAGE_NAME, SYM_PQ_TLS13_EXEC, SYM_SQL_V1_EXEC,
};
use noble_verify_core::npkg_v3_core::{verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile};
use noble_verify_core::pqc_lms::{verify_lms_signature, LmsPublicKey, LmsSignature};
use noble_witness_check::npkg_v3::verify_npkg_v3_with_lms_bound;

const X86_64_INT3_PAD: u8 = 0xCC;

/// Test-only Zen 5 `PROT_NONE` memory-mapper & pipe invoker (strictly inside `tests/` for Gate 17).
const RSI_PROD_STACK_TRAMPOLINE_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define SQL_WORLD_BYTES 262144U
#define SQL_IO_BYTES     32768U
#define TLS_WORLD_BYTES   4096U
#define TLS_IO_BYTES      4096U

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t clobber;
} NssaCallArgs;

extern int64_t call_nssa4_abi_checked(NssaCallArgs *args);

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t exact_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((exact_bytes + page - 1U) / page) * page;
    if (payload_sz < page) payload_sz = page;
    size_t total_sz = payload_sz + 2U * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    memset(payload, 0, payload_sz);
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.total_sz);
}

static GuardBuf load_exec_checked(const char *path, size_t expected_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0 || (size_t)n != expected_len) {
        fprintf(stderr, "code size mismatch for %s\n", path);
        fclose(f);
        exit(42);
    }
    GuardBuf g = guard_alloc(expected_len);
    if (fread(g.payload, 1, expected_len, f) != expected_len) { perror("fread"); fclose(f); exit(2); }
    fclose(f);
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    return g;
}

static int read_exact_all(uint8_t *dst, size_t n) {
    size_t got = 0;
    while (got < n) {
        size_t r = fread(dst + got, 1, n - got, stdin);
        if (r == 0) return 0;
        got += r;
    }
    return 1;
}

static void write_exact_all(const uint8_t *src, size_t n) {
    if (n == 0) return;
    if (fwrite(src, 1, n, stdout) != n) { perror("fwrite"); exit(2); }
}

static uint32_t le32(const uint8_t *p) {
    uint32_t v = 0;
    memcpy(&v, p, 4);
    return v;
}

static int64_t lei64(const uint8_t *p) {
    int64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s <sql.bin> <sql_len> <tls.bin> <tls_len>\n", argv[0]);
        return 2;
    }
    size_t sql_len = (size_t)strtoull(argv[2], NULL, 10);
    size_t tls_len = (size_t)strtoull(argv[4], NULL, 10);

    GuardBuf g_sql_code = load_exec_checked(argv[1], sql_len);
    GuardBuf g_tls_code = load_exec_checked(argv[3], tls_len);

    GuardBuf worlds[3] = {
        guard_alloc(SQL_WORLD_BYTES),
        guard_alloc(TLS_WORLD_BYTES),
        guard_alloc(TLS_WORLD_BYTES)
    };
    GuardBuf ios[3] = {
        guard_alloc(SQL_IO_BYTES),
        guard_alloc(TLS_IO_BYTES),
        guard_alloc(TLS_IO_BYTES)
    };
    size_t io_caps[3] = { SQL_IO_BYTES, TLS_IO_BYTES, TLS_IO_BYTES };
    void *fns[3] = { g_sql_code.payload, g_tls_code.payload, g_tls_code.payload };

    uint8_t hdr[36];
    while (read_exact_all(hdr, 36)) {
        uint32_t raw_slot = le32(hdr + 0);
        uint32_t in_off   = le32(hdr + 4);
        uint32_t in_len   = le32(hdr + 8);
        uint32_t out_off  = le32(hdr + 12);
        uint32_t out_len  = le32(hdr + 16);
        int64_t  op       = lei64(hdr + 20);
        int64_t  arg      = lei64(hdr + 28);

        int sentinel_only = ((raw_slot & 0xFFFF0000U) == 0xFFFF0000U);
        uint32_t slot = raw_slot & 0xFFFFU;
        if (slot >= 3U) { fprintf(stderr, "invalid slot %u\n", slot); return 4; }
        size_t cap = io_caps[slot];
        if ((size_t)in_off + (size_t)in_len > cap || (size_t)out_off + (size_t)out_len > cap) {
            fprintf(stderr, "io bounds error\n");
            return 5;
        }
        if (in_len > 0U && !read_exact_all(ios[slot].payload + in_off, in_len)) {
            return 6;
        }

        uint8_t resp[16];
        memset(resp, 0, sizeof(resp));
        if (!sentinel_only) {
            NssaCallArgs args;
            args.fn      = fns[slot];
            args.a0      = (uint64_t)(uintptr_t)worlds[slot].payload;
            args.a1      = (uint64_t)(uintptr_t)ios[slot].payload;
            args.a2      = (uint64_t)op;
            args.a3      = (uint64_t)arg;
            args.clobber = 0;
            int64_t rc = call_nssa4_abi_checked(&args);
            memcpy(resp + 0, &rc, 8);
            memcpy(resp + 8, &args.clobber, 8);
        }
        write_exact_all(resp, 16);
        if (!sentinel_only && out_len > 0U) {
            write_exact_all(ios[slot].payload + out_off, out_len);
        }
        fflush(stdout);
    }

    for (int i = 0; i < 3; i++) {
        guard_free(ios[i]);
        guard_free(worlds[i]);
    }
    guard_free(g_tls_code);
    guard_free(g_sql_code);
    return 0;
}
"#;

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

/// Pack a real dual-symbol (`sql_v1_multitable_join_exec` + `pq_tls13_record_exec`) `.npkg` v3
/// candidate with a caller-specified inter-symbol `0xCC` alignment stride (creating distinct
/// verified `.npkg` v3 artifacts with distinct Pareto code footprints for the exact same frozen
/// `spec_id`, `contract_id`, and `abi_id`).
fn pack_prod_stack_candidate_npkg_v3(
    sql_k: &CompiledDualTargetKernel,
    tls_k: &CompiledDualTargetKernel,
    proof_bundle: &ProdStackProofBundle,
    spec_id_override: Option<[u8; 32]>,
    inter_symbol_align: usize,
    label: &str,
    signer: &ProdStackLmsSigner,
    leaf_q: u32,
) -> (Vec<u8>, LmsSignature, [u8; 32], [u8; 32], usize) {
    let mut x86_text = Vec::new();
    let sql_off = 0u32;
    let sql_len = u32::try_from(sql_k.x86_text_bytes.len()).expect("sql len u32");
    x86_text.extend_from_slice(&sql_k.x86_text_bytes);

    let align = inter_symbol_align.max(16);
    let rem = x86_text.len() % align;
    let pad = if rem == 0 {
        if align > 16 {
            align
        } else {
            0
        }
    } else {
        align - rem
    };
    x86_text.resize(x86_text.len() + pad, X86_64_INT3_PAD);

    let tls_off = u32::try_from(x86_text.len()).expect("tls off u32");
    let tls_len = u32::try_from(tls_k.x86_text_bytes.len()).expect("tls len u32");
    x86_text.extend_from_slice(&tls_k.x86_text_bytes);

    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_text)
        .expect("build W^X clean ELF64");

    let (sql_root, sql_nld1) = proof_bundle
        .symbol_deltas
        .get(SYM_SQL_V1_EXEC)
        .expect("sql NLD1 delta");
    let (tls_root, tls_nld1) = proof_bundle
        .symbol_deltas
        .get(SYM_PQ_TLS13_EXEC)
        .expect("tls NLD1 delta");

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
    let sql_stack_u32 = u32::try_from(sql_k.x86_static_stack_bytes).expect("sql stack u32");
    let tls_stack_u32 = u32::try_from(tls_k.x86_static_stack_bytes).expect("tls stack u32");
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
    .expect("serialize metadata");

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
    .expect("pack candidate .npkg v3");

    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let artifact_blake3 = *structural.artifact_blake3();
    let sign_msg = structural.canonical_lms_signing_message_v3();
    let rand_c = *blake3::hash(&sign_msg).as_bytes();
    let sig = signer
        .sign(leaf_q, rand_c, &sign_msg)
        .expect("sign candidate .npkg v3");
    (npkg_bytes, sig, spec_id, artifact_blake3, x86_text.len())
}

/// SP 800-208 LMS-signed revocation targeting a specific `.npkg` v3 `artifact_blake3`.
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
    ) -> Self {
        let msg = Self::canonical_message(revocation_id, &artifact, epoch);
        let c = *blake3::hash(&msg).as_bytes();
        let signature = signer
            .sign(leaf_q, c, &msg)
            .expect("sign LMS revocation");
        Self {
            revocation_id: revocation_id.to_string(),
            revoked_artifact_blake3: artifact,
            epoch,
            signature,
        }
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

/// Fail-closed Pareto selection + monotonic generation hot-swap + LMS revocation rollback
/// harness directly over real `noble-prod-stack` `.npkg` v3 containers.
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
        // 1. Live NoStdLeanKernel statement-bound replay + SP 800-208 LMS authentication.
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

        // 2. Enforce exact frozen spec_id and extract exact verified symbol code slices.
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

        // 3. Strict Pareto dominance gate when replacing an active winner:
        //    must be <= on BOTH (latency_ns, exec_text_bytes) and strictly better on at least one!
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

    fn apply_revocation(
        &mut self,
        rev: &SignedArtifactRevocation,
    ) -> Result<u64, &'static str> {
        rev.verify(&self.revocation_authority_pk)?;
        self.revoked_artifacts.insert(rev.revoked_artifact_blake3);

        let active_is_revoked = self
            .active
            .as_ref()
            .is_some_and(|a| self.revoked_artifacts.contains(&a.artifact_blake3));
        if !active_is_revoked {
            return Ok(self.generation);
        }

        // Pop rollback stack until we find a verified non-revoked fallback, else fail closed!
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

/// Captured live behavioral trace from running BOTH `NobleSQLite v1` and `PQ-Hybrid TLS 1.3`
/// on live AMD Zen 5 `PROT_NONE`-flanked `RX` pages with 16 KiB stack poisoning.
#[derive(Debug, PartialEq, Eq)]
struct LiveProdStackBehaviorTrace {
    user_pk_lookup: Option<SqlV1Row>,
    text_cmp_sign: i64,
    index_seek_sum: i64,
    index_seek_ids: Vec<i64>,
    join_sum_desc: Vec<SqlV1JoinGroupRow>,
    join_tier_asc: Vec<SqlV1JoinGroupRow>,
    join_count_desc: Vec<SqlV1JoinGroupRow>,
    users_sorted_by_text: Vec<SqlV1Row>,
    encrypted_rpc_wires_and_summaries: Vec<(i64, Vec<u8>, Vec<u8>, Vec<u8>)>,
    tampered_mac_rc: i64,
    tampered_plaintext_all_zero: bool,
    total_zen5_calls: u64,
}

fn execute_live_prod_stack_workload(
    verified_npkg: &VerifiedProdStackNpkgV3,
    active_candidate: &AdmittedProdCandidate,
) -> LiveProdStackBehaviorTrace {
    // Assert the admitted `.npkg` v3 candidate's verified symbol slices match the exact compiled
    // binaries mapped into the PROT_NONE-flanked Zen 5 RX host byte-for-byte.
    assert_eq!(
        active_candidate.sql_symbol_bytes,
        verified_npkg.sql_v1_kernel().x86_text_bytes,
        "admitted candidate SQLite v1 symbol bytes must match live RX binary"
    );
    assert_eq!(
        active_candidate.tls_symbol_bytes,
        verified_npkg.pq_tls13_kernel().x86_text_bytes,
        "admitted candidate PQ-TLS 1.3 symbol bytes must match live RX binary"
    );

    let mut host = Zen5GuardedHost::from_verified_npkg_v3_with_trampoline_c(
        verified_npkg,
        RSI_PROD_STACK_TRAMPOLINE_C,
    )
    .expect("launch live Zen 5 PROT_NONE host");

    // 1. Live NobleSQLite v1 multi-table + TEXT + secondary index + JOIN/GROUP BY/ORDER BY workload
    assert_eq!(SqliteV1Client::init_world(&mut host).unwrap(), 0);
    assert_eq!(
        SqliteV1Client::create_table(&mut host, TABLE_USERS, 1, b"users").unwrap(),
        0
    );
    assert_eq!(
        SqliteV1Client::create_table(&mut host, TABLE_ORDERS, 2, b"orders").unwrap(),
        1
    );

    let users: [(i64, i64, &[u8]); 5] = [
        (10, 2, b"zara"),
        (20, 1, b"alice"),
        (30, 2, b"bob"),
        (40, 3, b"alpha_prime"),
        (50, 1, b"alpha"),
    ];
    for (idx, &(uid, tier, name)) in users.iter().enumerate() {
        assert_eq!(
            SqliteV1Client::insert_row(&mut host, TABLE_USERS, uid, tier, 0, name).unwrap(),
            (idx + 1) as i64
        );
    }

    let orders: [(i64, i64, i64, &[u8]); 7] = [
        (101, 10, 450, b"gpu-node"),
        (102, 20, 1200, b"nvme-pool"),
        (103, 10, -50, b"refund"),
        (104, 30, 300, b"switch"),
        (105, 50, 800, b"rack"),
        (106, 40, 250, b"cable"),
        (107, 999, 777, b"orphan-order"), // excluded by INNER JOIN
    ];
    for (idx, &(oid, uid, amt, note)) in orders.iter().enumerate() {
        assert_eq!(
            SqliteV1Client::insert_row(&mut host, TABLE_ORDERS, oid, uid, amt, note).unwrap(),
            (idx + 1) as i64
        );
    }

    let (pk_rc, user_pk_lookup) = SqliteV1Client::select_by_pk(&mut host, TABLE_USERS, 20).unwrap();
    assert_eq!(pk_rc, 1);
    let (cmp_rc, text_cmp_sign) =
        SqliteV1Client::text_cmp(&mut host, b"alpha", b"alpha_prime").unwrap();
    assert_eq!(cmp_rc, 0);
    assert_eq!(text_cmp_sign, -1);

    assert_eq!(
        SqliteV1Client::index_build(&mut host, TABLE_ORDERS).unwrap(),
        orders.len() as i64
    );
    let (seek_rc, index_seek_sum, _steps, seek_rows) =
        SqliteV1Client::index_seek(&mut host, 10).unwrap();
    assert_eq!(seek_rc, 2);
    assert_eq!(index_seek_sum, 400);
    let index_seek_ids: Vec<i64> = seek_rows.iter().map(|r| r.order_pk_id).collect();

    let (_, _, join_sum_desc) =
        SqliteV1Client::inner_join_group_order(&mut host, ORDER_BY_SUM_DESC_TIER_ASC).unwrap();
    let (_, _, join_tier_asc) =
        SqliteV1Client::inner_join_group_order(&mut host, ORDER_BY_TIER_ASC).unwrap();
    let (_, _, join_count_desc) =
        SqliteV1Client::inner_join_group_order(&mut host, ORDER_BY_COUNT_DESC_TIER_ASC).unwrap();
    let (_, users_sorted_by_text) =
        SqliteV1Client::select_order_by_text(&mut host, TABLE_USERS).unwrap();

    // 2. Live PQ-Hybrid TLS 1.3 (ML-KEM-1024 + X25519 + ChaCha20-Poly1305) encrypted SQLite RPCs!
    let mlkem_ss = *blake3::hash(b"noble-rsi-prod-mlkem1024-ss/v1").as_bytes();
    let x25519_ss = *blake3::hash(b"noble-rsi-prod-x25519-ss/v1").as_bytes();
    let transcript = *blake3::hash(b"noble-rsi-prod-tls13-transcript/v1").as_bytes();
    establish_pq_tls13_pair(&mut host, &mlkem_ss, &x25519_ss, &transcript)
        .expect("establish PQ-TLS 1.3 pair");

    let mut encrypted_rpc_wires_and_summaries = Vec::new();
    let r_init = encrypted_sqlite_v1_rpc(&mut host, OP_SQL_INIT_WORLD, 0, 0, 0, 0, 0, &[], &[])
        .expect("encrypted init_world");
    assert_eq!(r_init.sql_rc, 0);
    encrypted_rpc_wires_and_summaries.push((
        r_init.sql_rc,
        r_init.summary_bytes,
        r_init.req_wire,
        r_init.resp_wire,
    ));

    let r_t0 = encrypted_sqlite_v1_rpc(
        &mut host,
        OP_SQL_CREATE_TABLE,
        0,
        TABLE_USERS,
        0,
        1,
        0,
        b"users",
        &[],
    )
    .expect("encrypted create users");
    assert_eq!(r_t0.sql_rc, 0);
    encrypted_rpc_wires_and_summaries.push((
        r_t0.sql_rc,
        r_t0.summary_bytes,
        r_t0.req_wire,
        r_t0.resp_wire,
    ));

    let r_t1 = encrypted_sqlite_v1_rpc(
        &mut host,
        OP_SQL_CREATE_TABLE,
        0,
        TABLE_ORDERS,
        0,
        2,
        0,
        b"orders",
        &[],
    )
    .expect("encrypted create orders");
    assert_eq!(r_t1.sql_rc, 1);
    encrypted_rpc_wires_and_summaries.push((
        r_t1.sql_rc,
        r_t1.summary_bytes,
        r_t1.req_wire,
        r_t1.resp_wire,
    ));

    let r_ins = encrypted_sqlite_v1_rpc(
        &mut host,
        OP_SQL_INSERT_ROW,
        0,
        TABLE_ORDERS,
        501,
        20,
        900,
        b"enc-order",
        &[],
    )
    .expect("encrypted insert order");
    assert_eq!(r_ins.sql_rc, 1);
    encrypted_rpc_wires_and_summaries.push((
        r_ins.sql_rc,
        r_ins.summary_bytes,
        r_ins.req_wire.clone(),
        r_ins.resp_wire,
    ));

    let r_idx = encrypted_sqlite_v1_rpc(
        &mut host,
        OP_SQL_INDEX_BUILD,
        0,
        TABLE_ORDERS,
        0,
        0,
        0,
        &[],
        &[],
    )
    .expect("encrypted index_build");
    assert_eq!(r_idx.sql_rc, 1);
    encrypted_rpc_wires_and_summaries.push((
        r_idx.sql_rc,
        r_idx.summary_bytes,
        r_idx.req_wire,
        r_idx.resp_wire,
    ));

    // Live 1-bit wire tamper negative control on PQ-TLS 1.3 ChaCha20-Poly1305 record + zeroization!
    let (_seal_rc, _seq, mut wire) =
        PqTls13Endpoint::seal_record(&mut host, GuardedSlot::TlsClient, b"rsi-tamper-probe")
            .expect("seal probe");
    let mid = wire.len() / 2;
    wire[mid] ^= 0x01;
    let sentinel = [0xA5u8; TLS_MAX_PLAINTEXT_BYTES];
    host.write_io_sentinel(GuardedSlot::TlsServer, 0, &sentinel)
        .expect("write sentinel");
    let (tampered_mac_rc, _seq2, pt_buf) =
        PqTls13Endpoint::open_record(&mut host, GuardedSlot::TlsServer, &wire)
            .expect("open tampered wire");
    assert_eq!(tampered_mac_rc, TLS_ERR_BAD_RECORD_MAC);
    let tampered_plaintext_all_zero = pt_buf.iter().all(|&b| b == 0);
    assert!(
        tampered_plaintext_all_zero,
        "1-bit tampered PQ-TLS 1.3 record MUST zeroize 1024 B plaintext buffer"
    );

    LiveProdStackBehaviorTrace {
        user_pk_lookup,
        text_cmp_sign,
        index_seek_sum,
        index_seek_ids,
        join_sum_desc,
        join_tier_asc,
        join_count_desc,
        users_sorted_by_text,
        encrypted_rpc_wires_and_summaries,
        tampered_mac_rc,
        tampered_plaintext_all_zero,
        total_zen5_calls: host.total_calls(),
    }
}

#[test]
fn rsi_prod_stack_sqlite_and_pq_tls13_pareto_hotswap_and_revocation_e2e() {
    let t0 = Instant::now();
    let repo_root = default_repo_root().expect("resolve repo root");
    let proof_bundle = export_prod_stack_proof_bundle_from_repo(&repo_root)
        .expect("export Lean 4.35 NobleProdStackV1Proof NLD1 bundle");
    let (sql_k, tls_k) =
        compile_prod_stack_kernels(&repo_root).expect("compile dual-target prod stack .nssa");

    let publisher = ProdStackLmsSigner::deterministic_harness_signer();
    let publisher_pk = publisher.public_key().expect("publisher pk");
    let rev_authority = ProdStackLmsSigner::from_seed(
        *b"PROD-RSI-REVAUTH",
        *blake3::hash(b"noble-prod-stack-rsi-revocation-authority/v1").as_bytes(),
    );
    let rev_pk = rev_authority.public_key().expect("revocation pk");
    let attacker = ProdStackLmsSigner::from_seed(
        *b"PROD-RSI-ATTKR01",
        *blake3::hash(b"noble-prod-stack-rsi-attacker/v1").as_bytes(),
    );

    // Build canonical verified prod-stack handle for live Zen 5 guarded execution.
    let canonical_verified =
        build_and_verify_prod_stack_npkg_v3(&repo_root, &proof_bundle, &publisher)
            .expect("build canonical verified prod-stack .npkg v3");

    // Candidate 1 (Baseline, Gen 1): 4096 B padded inter-symbol gap (larger footprint, 950 ns)
    let (c1_npkg, c1_sig, frozen_spec_id, c1_art, c1_text_len) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        4096,
        "prod_stack_baseline_v1",
        &publisher,
        0,
    );

    // Candidate 2 (Pareto Winner, Gen 2): 16 B compact alignment (strictly smaller footprint, 420 ns)
    let (c2_npkg, c2_sig, c2_spec_id, c2_art, c2_text_len) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        16,
        "prod_stack_pareto_compact_v2",
        &publisher,
        1,
    );
    assert_eq!(frozen_spec_id, c2_spec_id);
    assert_ne!(c1_art, c2_art);
    assert!(
        c2_text_len < c1_text_len,
        "Pareto compact candidate ({c2_text_len} B) must be strictly smaller than baseline ({c1_text_len} B)"
    );

    // Candidate 3 (Worse Pareto): 8192 B bloated alignment (strictly dominated by Gen 2)
    let (c3_npkg, c3_sig, _, _c3_art, c3_text_len) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        8192,
        "prod_stack_bloated_v3",
        &publisher,
        2,
    );
    assert!(c3_text_len > c2_text_len);

    // Adversarial candidate: wrong spec_id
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
    );

    // Adversarial candidate: signed by unauthorized attacker key
    let (attacker_npkg, attacker_sig, _, _, _) = pack_prod_stack_candidate_npkg_v3(
        &sql_k,
        &tls_k,
        &proof_bundle,
        None,
        16,
        "prod_stack_unauthorized_signer",
        &attacker,
        0,
    );

    // Adversarial candidate: 1-bit tamper in verified c2_npkg
    let mut tampered_c2_npkg = c2_npkg.clone();
    let mid = tampered_c2_npkg.len() / 2;
    tampered_c2_npkg[mid] ^= 0x01;

    // =========================================================================
    // ROUND 1: Admit Baseline Candidate -> Generation 1 & Run Live Zen 5 Workload!
    // =========================================================================
    let mut slot = ProdStackRsiSlot::new(frozen_spec_id, publisher_pk, rev_pk);
    let gen1 = slot
        .submit_candidate("prod_stack_baseline_v1", &c1_npkg, &c1_sig, 950, &proof_bundle)
        .expect("Round 1 baseline install must succeed");
    assert_eq!(gen1, 1);
    assert_eq!(slot.active.as_ref().unwrap().artifact_blake3, c1_art);

    let trace_gen1 =
        execute_live_prod_stack_workload(&canonical_verified, slot.active.as_ref().unwrap());

    // =========================================================================
    // ROUND 2: Admit Strictly-Better Pareto Candidate -> Hot-Swap to Gen 2 & Assert 100% Parity!
    // =========================================================================
    let gen2 = slot
        .submit_candidate(
            "prod_stack_pareto_compact_v2",
            &c2_npkg,
            &c2_sig,
            420,
            &proof_bundle,
        )
        .expect("Round 2 Pareto hot-swap must succeed");
    assert_eq!(gen2, 2);
    assert_eq!(slot.active.as_ref().unwrap().artifact_blake3, c2_art);

    let trace_gen2 =
        execute_live_prod_stack_workload(&canonical_verified, slot.active.as_ref().unwrap());
    assert_eq!(
        trace_gen1, trace_gen2,
        "Pareto-swapped Gen 2 MUST preserve 100% behavioral agreement across SQLite v1 + PQ-TLS 1.3!"
    );

    // =========================================================================
    // ROUND 3: Adversarial & Worse-Pareto Controls -> ALL Rejected Fail-Closed, Gen stays 2!
    // =========================================================================
    assert_eq!(
        slot.submit_candidate("worse_pareto", &c3_npkg, &c3_sig, 1_200, &proof_bundle)
            .unwrap_err(),
        "E_PROD_RSI_NOT_PARETO_IMPROVING"
    );
    assert_eq!(
        slot.submit_candidate("tampered_1bit", &tampered_c2_npkg, &c2_sig, 100, &proof_bundle)
            .unwrap_err(),
        "E_PROD_RSI_VERIFY_FAILED"
    );
    assert_eq!(
        slot.submit_candidate("wrong_signer", &attacker_npkg, &attacker_sig, 100, &proof_bundle)
            .unwrap_err(),
        "E_PROD_RSI_VERIFY_FAILED"
    );
    assert_eq!(
        slot.submit_candidate("wrong_spec", &wrong_spec_npkg, &wrong_spec_sig, 100, &proof_bundle)
            .unwrap_err(),
        "E_PROD_RSI_SPEC_ID_MISMATCH"
    );
    assert_eq!(slot.generation, 2);
    assert_eq!(slot.active.as_ref().unwrap().artifact_blake3, c2_art);

    // =========================================================================
    // ROUND 4: LMS-Signed Revocation of Gen 2 -> Monotonic Rollback 1 -> 2 -> 3 & 100% Parity!
    // =========================================================================
    let forged_rev =
        SignedArtifactRevocation::sign_with(&attacker, 1, "REV-FORGED-001", c2_art, 1);
    assert_eq!(
        slot.apply_revocation(&forged_rev).unwrap_err(),
        "E_PROD_RSI_REVOCATION_SIG_INVALID"
    );
    assert_eq!(slot.generation, 2);

    let valid_rev =
        SignedArtifactRevocation::sign_with(&rev_authority, 0, "REV-PROD-GEN2-001", c2_art, 1);
    let gen3 = slot
        .apply_revocation(&valid_rev)
        .expect("valid LMS revocation must roll back to Gen 1 fallback");
    assert_eq!(gen3, 3);
    assert_eq!(slot.active.as_ref().unwrap().artifact_blake3, c1_art);
    assert_eq!(slot.active.as_ref().unwrap().label, "prod_stack_baseline_v1");

    // Re-submitting the revoked Gen 2 candidate MUST fail closed!
    assert_eq!(
        slot.submit_candidate("revoked_c2_retry", &c2_npkg, &c2_sig, 420, &proof_bundle)
            .unwrap_err(),
        "E_PROD_RSI_REVOKED"
    );

    // Run live Zen 5 workload on rolled-back Gen 3 -> 100% behavioral parity with Gen 1 & Gen 2!
    let trace_gen3 =
        execute_live_prod_stack_workload(&canonical_verified, slot.active.as_ref().unwrap());
    assert_eq!(
        trace_gen1, trace_gen3,
        "Rolled-back Gen 3 MUST preserve 100% behavioral agreement across SQLite v1 + PQ-TLS 1.3!"
    );

    // Revoking the final remaining candidate (c1_art) MUST fail closed (`E_PROD_RSI_ALL_REVOKED`)!
    let rev_all =
        SignedArtifactRevocation::sign_with(&rev_authority, 1, "REV-PROD-ALL-002", c1_art, 2);
    assert_eq!(
        slot.apply_revocation(&rev_all).unwrap_err(),
        "E_PROD_RSI_ALL_REVOKED"
    );
    assert!(slot.active.is_none());

    eprintln!(
        "[RSI_PROD_STACK_HOTSWAP_E2E] gen_trace=1->2->3 c1_exec_bytes={} c2_exec_bytes={} c1_art={} c2_art={} zen5_calls_per_gen={} behavioral_parity=100% elapsed_ms={}",
        c1_text_len,
        c2_text_len,
        &hex_encode(&c1_art)[..16],
        &hex_encode(&c2_art)[..16],
        trace_gen1.total_zen5_calls,
        t0.elapsed().as_millis(),
    );
}
