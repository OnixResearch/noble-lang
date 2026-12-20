#![forbid(unsafe_code)]
//! Real Pure `.nssa` SQLite `.npkg` v3 Bootstrap, Zen 5 Head-to-Head Benchmark Race,
//! Verbatim Kernel Metadata, and Official `sqlite3` Interop Verification.

use std::path::Path;
use std::process::Command;

use noble_sqlite::{
    build_sqlite_npkg_v3_from_repo, build_sqlite_unpkg_from_repo, export_sqlite_v3_proof_bundle_from_repo,
    load_and_verify_npkg_v3_bytes, BuiltSqliteNpkgV3, BuiltSqliteUnpkg, NpkgVfsRunner,
    SqliteLmsSigner, VerifiedSqliteNpkgV3Handle, SQL_VDBE_ROOT_PEAK_STACK_BYTES,
    SYM_SQL_BTREE_BSEARCH_X86, SYM_SQL_FILTER_SUM_AVX512, SYM_SQL_VARINT_BATCH_X86,
    SYM_SQL_VDBE_ROOT_EXEC, SYM_SQL_WAL_CHECKSUM_X86,
};
use noble_sqlite_bench::{
    detect_cpu_model, detect_git_commit, run_head_to_head_race, BenchConfig, RaceReceipt,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;

use crate::types::{
    KernelSnapshot, LeaderboardEntry, TIER_AVX512_SUPEROPT, TIER_BTREE_BSEARCH_OPT,
    TIER_SCALAR_BASELINE,
};
use crate::{default_repo_root, normalize_toolchain_env, probe_sqlite3_bin, probe_sqlite3_version, ArenaError};

/// Number of leading bytes exposed in JSON `hex_bytes` for the 54,515 B `sql_vdbe_root_exec`
/// (covers the full 40 B Lean-proved SysV prologue + dispatch entry; arbitrary offsets across
/// all 54,515 B remain directly mutable via `POST /api/attack/flip-byte`).
pub const VDBE_ROOT_HEX_PREVIEW_LEN: usize = 256;

/// Canonical verified implementation tier sharing the exact same BLAKE3 `spec_id`.
#[derive(Debug, Clone)]
pub struct VerifiedTierSpec {
    pub tier_id: String,
    pub label: String,
    pub isa: String,
    pub artifact_blake3: String,
    pub artifact_bytes: Vec<u8>,
    pub step_bound: u64,
    pub stack_bound_bytes: u32,
    pub speedup_vs_sqlite3: f64,
    pub throughput_gbps: f64,
    pub latency_ns: f64,
    pub noble_qps: f64,
    pub sqlite3_qps: f64,
    pub cic_replay_ms: f64,
}

/// Exact symbol offset and metadata inside the real `.npkg` v3 `exec_text` slice.
#[derive(Debug, Clone)]
pub struct KernelCatalogEntry {
    pub id: String,
    pub name: String,
    pub size_bytes: usize,
    pub exec_text_rel_offset: usize,
    pub npkg_file_offset: usize,
    pub isa: String,
    pub stack_bound_bytes: u32,
    pub text_blake3: String,
    pub lean_module: String,
    pub lean_theorem: String,
    pub default_flip_offset: usize,
    pub default_flip_new_byte: u8,
    pub default_flip_desc: String,
    pub raw_bytes: Vec<u8>,
}

/// Configuration for bootstrapping [`ArenaEngine`].
#[derive(Debug, Clone, Copy)]
pub struct ArenaEngineConfig {
    pub bench_config: BenchConfig,
}

impl ArenaEngineConfig {
    /// Real Zen 5 silicon benchmark configuration balanced for fast startup (~1-2 s) while
    /// running every real AVX-512, B-tree, varint, WAL, and full `.nssa` SQLite vs `libsqlite3`
    /// head-to-head race with bit-exact parity assertions.
    pub const fn live_default() -> Self {
        Self {
            bench_config: BenchConfig {
                bench1_rows: 500_000,
                bench2_keys: 50_000,
                bench2_lookups: 50_000,
                bench3_varints: 250_000,
                bench4_frames: 500,
                bench5_rows: 1_000,
                bench5_point_lookups: 200,
            },
        }
    }
}

/// Live verified `.npkg` v3 + `.unpkg` + Zen 5 benchmark engine.
pub struct ArenaEngine {
    pub built_npkg: BuiltSqliteNpkgV3,
    pub verified_handle: VerifiedSqliteNpkgV3Handle,
    pub built_unpkg: BuiltSqliteUnpkg,
    pub race_receipt: RaceReceipt,
    pub tiers: Vec<VerifiedTierSpec>,
    pub kernels: Vec<KernelCatalogEntry>,
    pub cpu_model: String,
    pub git_commit: String,
    pub sqlite3_version: String,
}

impl ArenaEngine {
    /// Bootstrap the real proof-carrying `noble-sqlite.npkg` v3, verify it live via `#![no_std]`
    /// `NoStdLeanKernel` CIC replay + SP 800-208 LMS auth, build the real `.unpkg` negative
    /// control, and execute the live Zen 5 head-to-head race against official `libsqlite3`.
    pub fn bootstrap(cfg: ArenaEngineConfig) -> Result<Self, ArenaError> {
        normalize_toolchain_env();
        let repo_root = default_repo_root()?;

        let proof_bundle = export_sqlite_v3_proof_bundle_from_repo(&repo_root).map_err(|e| {
            ArenaError::NpkgVerify {
                code: e.code().to_string(),
                message: format!("export_sqlite_v3_proof_bundle_from_repo failed: {e}"),
            }
        })?;
        let signer = SqliteLmsSigner::sqlite_release_signer();
        let built_npkg = build_sqlite_npkg_v3_from_repo(&repo_root, Some(proof_bundle), &signer)
            .map_err(|e| ArenaError::NpkgVerify {
                code: e.code().to_string(),
                message: format!("build_sqlite_npkg_v3_from_repo failed: {e}"),
            })?;

        let verified_handle = load_and_verify_npkg_v3_bytes(
            &built_npkg.npkg_bytes,
            &built_npkg.lms_pubkey,
            &built_npkg.lms_signature,
            &built_npkg.proof_bundle.base_checkpoint,
            None,
        )
        .map_err(|e| ArenaError::NpkgVerify {
            code: e.code().to_string(),
            message: format!("load_and_verify_npkg_v3_bytes failed: {e}"),
        })?;

        // Statement-bound live replay is the gate; `admitted`/`spec_verified` stay `false`
        // because the SQLite theorems are not bound to the symbols' bytes (audit C1/C2).
        if !verified_handle.statement_bound() || !verified_handle.witness().live_replayed() {
            return Err(ArenaError::NpkgVerify {
                code: "E_ARENA_NPKG_NOT_ADMITTED".to_string(),
                message: "verified_handle failed required NoStdLeanKernel CIC replay flags"
                    .to_string(),
            });
        }

        let built_unpkg = build_sqlite_unpkg_from_repo(&repo_root).map_err(|e| {
            ArenaError::NpkgVerify {
                code: e.code().to_string(),
                message: format!("build_sqlite_unpkg_from_repo failed: {e}"),
            }
        })?;

        let race_outcome = run_head_to_head_race(cfg.bench_config)
            .map_err(|e| ArenaError::Benchmark(format!("run_head_to_head_race failed: {e}")))?;
        let race_receipt = race_outcome.receipt;
        if !race_receipt.bench1_filter_sum.bit_exact_equal
            || !race_receipt.bench2_btree_lookup.bit_exact_equal
            || !race_receipt.bench3_varint_decode.bit_exact_equal
            || !race_receipt.bench4_wal_checksum.bit_exact_equal
            || !race_receipt.bench5_full_sql_engine.bit_exact_equal
        {
            return Err(ArenaError::Benchmark(
                "Zen 5 head-to-head race failed bit-exact parity check".to_string(),
            ));
        }

        let kernels = build_kernel_catalog(&built_npkg, &verified_handle)?;
        let tiers = build_verified_tiers(&built_npkg, &verified_handle, &race_receipt)?;

        let cpu_model = detect_cpu_model();
        let git_commit = detect_git_commit();
        let sqlite3_version = probe_sqlite3_version()?;

        Ok(Self {
            built_npkg,
            verified_handle,
            built_unpkg,
            race_receipt,
            tiers,
            kernels,
            cpu_model,
            git_commit,
            sqlite3_version,
        })
    }

    /// Build a live `NpkgVfsRunner` strictly from the verified `.npkg` v3 handle.
    pub fn build_vfs_runner(&self) -> Result<NpkgVfsRunner, ArenaError> {
        NpkgVfsRunner::from_verified_npkg_v3(&self.verified_handle).map_err(|e| {
            ArenaError::NpkgVerify {
                code: e.code().to_string(),
                message: format!("NpkgVfsRunner::from_verified_npkg_v3 failed: {e}"),
            }
        })
    }

    pub fn spec_id(&self) -> &str {
        self.verified_handle.spec_id()
    }

    pub fn contract_id(&self) -> &str {
        self.verified_handle.contract_id()
    }

    pub fn abi_id(&self) -> &str {
        self.verified_handle.abi_id()
    }

    pub fn tier_by_id(&self, tier_id: &str) -> Option<&VerifiedTierSpec> {
        self.tiers.iter().find(|t| t.tier_id == tier_id)
    }

    pub fn kernel_by_id(&self, kernel_id: &str) -> Option<&KernelCatalogEntry> {
        self.kernels.iter().find(|k| k.id == kernel_id)
    }

    pub fn kernel_snapshots(&self) -> Vec<KernelSnapshot> {
        self.kernels
            .iter()
            .map(|k| {
                let preview_len = if k.id == SYM_SQL_VDBE_ROOT_EXEC {
                    k.raw_bytes.len().min(VDBE_ROOT_HEX_PREVIEW_LEN)
                } else {
                    k.raw_bytes.len()
                };
                let hex_bytes = k.raw_bytes[..preview_len]
                    .iter()
                    .map(|b| format!("{b:02x}"))
                    .collect();
                KernelSnapshot {
                    id: k.id.clone(),
                    name: k.name.clone(),
                    size_bytes: k.size_bytes,
                    isa: k.isa.clone(),
                    stack_bound_bytes: k.stack_bound_bytes,
                    text_blake3: k.text_blake3.clone(),
                    lean_module: k.lean_module.clone(),
                    lean_theorem: k.lean_theorem.clone(),
                    hex_bytes,
                    default_flip_offset: k.default_flip_offset,
                    default_flip_desc: k.default_flip_desc.clone(),
                }
            })
            .collect()
    }

    pub fn leaderboard_snapshots(&self, active_tier_id: &str) -> Vec<LeaderboardEntry> {
        let spec_id = self.spec_id().to_string();
        self.tiers
            .iter()
            .map(|t| LeaderboardEntry {
                tier_id: t.tier_id.clone(),
                label: t.label.clone(),
                active: t.tier_id == active_tier_id,
                spec_id: spec_id.clone(),
                artifact_blake3: t.artifact_blake3.clone(),
                isa: t.isa.clone(),
                speedup_vs_sqlite3: t.speedup_vs_sqlite3,
                throughput_gbps: t.throughput_gbps,
                latency_ns: t.latency_ns,
                cic_replay_ms: t.cic_replay_ms,
                stack_bound_bytes: t.stack_bound_bytes,
                admitted: self.verified_handle.admitted(),
            })
            .collect()
    }
}

fn build_kernel_catalog(
    built: &BuiltSqliteNpkgV3,
    handle: &VerifiedSqliteNpkgV3Handle,
) -> Result<Vec<KernelCatalogEntry>, ArenaError> {
    let structural = verify_npkg_v3_structural_bytes(&built.npkg_bytes).map_err(|e| {
        ArenaError::NpkgVerify {
            code: e.code.to_string(),
            message: format!("verify_npkg_v3_structural_bytes failed: {e}"),
        }
    })?;
    let exec_text_off = usize::try_from(structural.exec_text_off()).map_err(|_| {
        ArenaError::NpkgVerify {
            code: "E_ARENA_OFFSET_OVERFLOW".to_string(),
            message: "exec_text_off overflows usize".to_string(),
        }
    })?;

    struct MetaSpec<'a> {
        sym: &'a str,
        lean_module: &'a str,
        lean_theorem: &'a str,
        default_flip_offset: usize,
        default_flip_new_byte: u8,
        default_flip_desc: &'a str,
    }

    let ordered = [
        MetaSpec {
            sym: SYM_SQL_BTREE_BSEARCH_X86,
            lean_module: "NobleSqliteBehavioralRefineProof",
            lean_theorem: "sqlBtreeBsearchX86_refines_spec",
            default_flip_offset: 40,
            default_flip_new_byte: 0x4D,
            default_flip_desc: "Offset 40: cmovl (0x4C) -> cmovge (0x4D) [proved refutation neg_btree_mutated_byte_violates_spec]",
        },
        MetaSpec {
            sym: SYM_SQL_WAL_CHECKSUM_X86,
            lean_module: "NobleSqliteBehavioralRefineProof",
            lean_theorem: "sqlWalChecksumX86_refines_spec",
            default_flip_offset: 109,
            default_flip_new_byte: 0x00,
            default_flip_desc: "Offset 109: disp8 0x04 -> 0x00 reads w0 twice [proved refutation neg_wal_mutated_byte_violates_spec]",
        },
        MetaSpec {
            sym: SYM_SQL_VARINT_BATCH_X86,
            lean_module: "NobleSqliteBehavioralRefineProof",
            lean_theorem: "sqlVarintBatchX86_refines_spec",
            default_flip_offset: 93,
            default_flip_new_byte: 0x08,
            default_flip_desc: "Offset 93: shl 7 (0x07) -> shl 8 (0x08) corrupts 2-byte varint [proved refutation neg_varint_mutated_byte_violates_spec]",
        },
        MetaSpec {
            sym: SYM_SQL_FILTER_SUM_AVX512,
            lean_module: "NobleSqliteCoreByteProof",
            lean_theorem: "sqlFilterAgg_avx512_equiv_scalar",
            default_flip_offset: 16,
            default_flip_new_byte: 0x90,
            default_flip_desc: "Offset 16: overwrite AVX-512 EVEX filter lane opcode with NOP (0x90)",
        },
        MetaSpec {
            sym: SYM_SQL_VDBE_ROOT_EXEC,
            lean_module: "NobleSqliteComposedNpkgV3Proof",
            lean_theorem: "noble_sqlite_vdbe_root_composed_cert",
            default_flip_offset: 12,
            default_flip_new_byte: 0x90,
            default_flip_desc: "Offset 12: tamper SysV AMD64 prologue inside 54,515 B linked VDBE root",
        },
    ];

    let mut out = Vec::with_capacity(ordered.len());
    for m in ordered {
        let sym_bytes = handle.x86_symbol(m.sym).ok_or_else(|| {
            ArenaError::NpkgVerify {
                code: "E_ARENA_SYMBOL_MISSING".to_string(),
                message: format!("verified .npkg v3 missing required symbol `{}`", m.sym),
            }
        })?;
        let rel_off = usize::try_from(sym_bytes.exec_offset()).map_err(|_| {
            ArenaError::NpkgVerify {
                code: "E_ARENA_OFFSET_OVERFLOW".to_string(),
                message: format!("symbol `{}` exec_offset overflows usize", m.sym),
            }
        })?;
        let file_off = exec_text_off.checked_add(rel_off).ok_or_else(|| {
            ArenaError::NpkgVerify {
                code: "E_ARENA_OFFSET_OVERFLOW".to_string(),
                message: format!("symbol `{}` file offset overflow", m.sym),
            }
        })?;
        let mut flip_new = m.default_flip_new_byte;
        if let Some(&orig) = sym_bytes.bytes().get(m.default_flip_offset) {
            if orig == flip_new {
                flip_new = orig ^ 0x01;
            }
        }
        out.push(KernelCatalogEntry {
            id: m.sym.to_string(),
            name: m.sym.to_string(),
            size_bytes: sym_bytes.bytes().len(),
            exec_text_rel_offset: rel_off,
            npkg_file_offset: file_off,
            isa: sym_bytes.isa().to_string(),
            stack_bound_bytes: sym_bytes.stack_bound_bytes(),
            text_blake3: sym_bytes.text_blake3().to_string(),
            lean_module: m.lean_module.to_string(),
            lean_theorem: m.lean_theorem.to_string(),
            default_flip_offset: m.default_flip_offset,
            default_flip_new_byte: flip_new,
            default_flip_desc: m.default_flip_desc.to_string(),
            raw_bytes: sym_bytes.bytes().to_vec(),
        });
    }

    Ok(out)
}

fn build_verified_tiers(
    built: &BuiltSqliteNpkgV3,
    handle: &VerifiedSqliteNpkgV3Handle,
    race: &RaceReceipt,
) -> Result<Vec<VerifiedTierSpec>, ArenaError> {
    let vdbe_sym = handle.vdbe_root_x86();
    let [kf, kb, kv, kw] = handle.superopt_leaves().ok_or_else(|| {
        ArenaError::NpkgVerify {
            code: "E_ARENA_LEAVES_MISSING".to_string(),
            message: "verified .npkg v3 missing superopt leaf symbols".to_string(),
        }
    })?;

    let cic_ms = built.manifest.nostd_cic_replay_ms as f64;

    // Tier 1: Pure .nssa SQLite VDBE scalar baseline (`sql_vdbe_root_exec`).
    let b5 = &race.bench5_full_sql_engine;
    let total_ops_b5 = (b5.rows + b5.point_lookups + 2) as f64;
    let noble_vdbe_qps = if b5.noble_nssa_npkg.total_ms > 0.0 {
        total_ops_b5 / (b5.noble_nssa_npkg.total_ms / 1_000.0)
    } else {
        0.0
    };
    let sqlite3_vdbe_qps = if b5.sqlite3.total_ms > 0.0 {
        total_ops_b5 / (b5.sqlite3.total_ms / 1_000.0)
    } else {
        0.0
    };

    // Tier 2: Hot-swapped proved B-Tree + WAL + Varint leaf bundle (`86 B + 150 B + 163 B`).
    let b2 = &race.bench2_btree_lookup;
    let mut btree_bundle_bytes = Vec::with_capacity(
        kb.bytes().len() + kw.bytes().len() + kv.bytes().len(),
    );
    btree_bundle_bytes.extend_from_slice(kb.bytes());
    btree_bundle_bytes.extend_from_slice(kw.bytes());
    btree_bundle_bytes.extend_from_slice(kv.bytes());
    let btree_bundle_b3 = blake3::hash(&btree_bundle_bytes).to_hex().to_string();
    let noble_btree_qps = if b2.noble_bsearch_ns_per_op > 0.0 {
        1e9 / b2.noble_bsearch_ns_per_op
    } else {
        0.0
    };
    let sqlite3_btree_qps = if b2.sqlite3_prepared_ns_per_op > 0.0 {
        1e9 / b2.sqlite3_prepared_ns_per_op
    } else {
        0.0
    };

    // Tier 3: Hot-swapped proved AVX-512 superopt (`sql_filter_sum_avx512`, 498 B).
    let b1 = &race.bench1_filter_sum;
    let avx_ns_per_row = if b1.rows > 0 {
        (b1.noble_avx512_ms * 1e6) / (b1.rows as f64)
    } else {
        0.0
    };
    let noble_avx_qps = if b1.noble_avx512_ms > 0.0 {
        (b1.rows as f64) / (b1.noble_avx512_ms / 1_000.0)
    } else {
        0.0
    };
    let sqlite3_avx_qps = if b1.sqlite3_scan_ms > 0.0 {
        (b1.rows as f64) / (b1.sqlite3_scan_ms / 1_000.0)
    } else {
        0.0
    };

    Ok(vec![
        VerifiedTierSpec {
            tier_id: TIER_SCALAR_BASELINE.to_string(),
            label: "Pure .nssa SQLite VDBE (Scalar Baseline)".to_string(),
            isa: "x86_64".to_string(),
            artifact_blake3: vdbe_sym.text_blake3().to_string(),
            artifact_bytes: vdbe_sym.bytes().to_vec(),
            step_bound: 10_000,
            stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
            speedup_vs_sqlite3: b5.speedup_noble_vs_sqlite3_total,
            throughput_gbps: b1.sqlite3_scan_gbps,
            latency_ns: b5.noble_nssa_npkg.point_lookups_ns_per_op,
            noble_qps: noble_vdbe_qps,
            sqlite3_qps: sqlite3_vdbe_qps,
            cic_replay_ms: cic_ms,
        },
        VerifiedTierSpec {
            tier_id: TIER_BTREE_BSEARCH_OPT.to_string(),
            label: "Proved B-Tree + WAL + Varint x86-64 Opt (86+150+163 B)".to_string(),
            isa: "x86_64".to_string(),
            artifact_blake3: btree_bundle_b3,
            artifact_bytes: btree_bundle_bytes,
            step_bound: 1_200,
            stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
            speedup_vs_sqlite3: b2.speedup_noble_vs_sqlite3,
            throughput_gbps: race.bench4_wal_checksum.noble_wal_gbps,
            latency_ns: b2.noble_bsearch_ns_per_op,
            noble_qps: noble_btree_qps,
            sqlite3_qps: sqlite3_btree_qps,
            cic_replay_ms: cic_ms,
        },
        VerifiedTierSpec {
            tier_id: TIER_AVX512_SUPEROPT.to_string(),
            label: "Proved AVX-512 Filter+Agg Superopt (498 B)".to_string(),
            isa: "x86_64-avx512vl".to_string(),
            artifact_blake3: kf.text_blake3().to_string(),
            artifact_bytes: kf.bytes().to_vec(),
            step_bound: 160,
            stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
            speedup_vs_sqlite3: b1.speedup_noble_vs_sqlite3_scan,
            throughput_gbps: b1.noble_avx512_gbps,
            latency_ns: avx_ns_per_row,
            noble_qps: noble_avx_qps,
            sqlite3_qps: sqlite3_avx_qps,
            cic_replay_ms: cic_ms,
        },
    ])
}

/// Run official `sqlite3` CLI `PRAGMA integrity_check;` on `db_path` and assert `"ok"`.
pub fn run_official_sqlite3_integrity_check(db_path: &Path) -> Result<String, ArenaError> {
    let bin = probe_sqlite3_bin()?;
    let out = Command::new(&bin)
        .arg(db_path)
        .arg("PRAGMA integrity_check;")
        .output()
        .map_err(|e| ArenaError::Toolchain(format!("invoke `{bin}` for integrity_check: {e}")))?;
    if !out.status.success() {
        return Err(ArenaError::IntegrityFailed(format!(
            "sqlite3 PRAGMA integrity_check failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    let status = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if status != "ok" {
        return Err(ArenaError::IntegrityFailed(format!(
            "sqlite3 PRAGMA integrity_check returned `{status}` (expected `ok`)"
        )));
    }
    Ok(status)
}

/// Query up to `limit` rows from the canonical `sqlite_master` table (`items`) using official
/// `sqlite3` CLI (ZERO Rust SQL logic!).
pub fn read_official_sqlite3_kv_rows(
    db_path: &Path,
    limit: usize,
) -> Result<Vec<(i64, i64)>, ArenaError> {
    let bin = probe_sqlite3_bin()?;
    let query = format!("SELECT id, val FROM items ORDER BY id LIMIT {limit};");
    let out = Command::new(&bin)
        .arg(db_path)
        .arg(&query)
        .output()
        .map_err(|e| ArenaError::Toolchain(format!("invoke `{bin}` for preview rows: {e}")))?;
    if !out.status.success() {
        return Err(ArenaError::Io(format!(
            "sqlite3 preview query failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut rows = Vec::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((lhs, rhs)) = trimmed.split_once('|') {
            if let (Ok(id), Ok(val)) = (lhs.trim().parse::<i64>(), rhs.trim().parse::<i64>()) {
                rows.push((id, val));
            }
        }
    }
    Ok(rows)
}
