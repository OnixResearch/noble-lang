#![forbid(unsafe_code)]
//! Shared JSON wire contract types for Noble Arena (`noble-arena-state/v1` and
//! `noble-arena-demo-receipt/v1`).

use serde::{Deserialize, Serialize};

pub const ARENA_STATE_SCHEMA_V1: &str = "noble-arena-state/v1";
pub const ARENA_DEMO_RECEIPT_SCHEMA_V1: &str = "noble-arena-demo-receipt/v1";
pub const ARENA_LIVE_MODE: &str = "live-zen5-ring0";

pub const TIER_SCALAR_BASELINE: &str = "scalar-baseline";
pub const TIER_BTREE_BSEARCH_OPT: &str = "btree-bsearch-opt";
pub const TIER_AVX512_SUPEROPT: &str = "avx512-superopt";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NodeSnapshot {
    pub id: String,
    pub label: String,
    pub role: String,
    pub sip_state: String,
    pub endpoint_id: String,
    pub generation: u64,
    pub world_epoch: u64,
    pub world_blake3: String,
    pub queries_served: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActivePackageSnapshot {
    pub package_name: String,
    pub tier_id: String,
    pub tier_label: String,
    pub generation: u64,
    pub npkg_bytes: usize,
    pub npkg_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub admitted: bool,
    pub spec_verified: bool,
    pub statement_bound: bool,
    pub live_replayed: bool,
    pub independent_kernel_verified: bool,
    pub nostd_cic_replay_ms: u64,
    pub replayed_symbol_count: usize,
    pub total_delta_theorems_checked: usize,
    pub total_kernel_steps: u64,
    pub vdbe_root_bytes: usize,
    pub vdbe_root_blake3: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MetricsSnapshot {
    pub cpu_model: String,
    pub sqlite3_version: String,
    pub vdbe_speedup_vs_sqlite3: f64,
    pub btree_speedup_vs_sqlite3: f64,
    pub avx512_speedup_vs_sqlite3: f64,
    pub avx512_scan_gbps: f64,
    pub noble_qps: f64,
    pub sqlite3_qps: f64,
    pub cic_replay_ms: f64,
    pub last_teleport_ms: f64,
    pub total_queries: u64,
    pub dropped_queries: u64,
    pub total_attacks: u64,
    pub blocked_attacks: u64,
    pub breaches: u64,
    pub total_teleports: u64,
    pub lost_commits: u64,
    pub sqlite_integrity_check: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TelemetryPoint {
    pub tick: u64,
    pub t_secs: f64,
    pub tier_id: String,
    pub noble_qps: f64,
    pub sqlite3_qps: f64,
    pub noble_gbps: f64,
    pub sqlite3_gbps: f64,
    pub event: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LeaderboardEntry {
    pub tier_id: String,
    pub label: String,
    pub active: bool,
    pub spec_id: String,
    pub artifact_blake3: String,
    pub isa: String,
    pub speedup_vs_sqlite3: f64,
    pub throughput_gbps: f64,
    pub latency_ns: f64,
    pub cic_replay_ms: f64,
    pub stack_bound_bytes: u32,
    pub admitted: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelSnapshot {
    pub id: String,
    pub name: String,
    pub size_bytes: usize,
    pub isa: String,
    pub stack_bound_bytes: u32,
    pub text_blake3: String,
    pub lean_module: String,
    pub lean_theorem: String,
    pub hex_bytes: Vec<String>,
    pub default_flip_offset: usize,
    pub default_flip_desc: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackRecord {
    pub id: u64,
    pub vector_id: String,
    pub label: String,
    pub kernel: String,
    pub offset: usize,
    pub original_byte: u8,
    pub mutated_byte: u8,
    pub original_blake3: String,
    pub mutated_blake3: String,
    pub admitted: bool,
    pub instructions_executed: u64,
    pub error_code: String,
    pub error_detail: String,
    pub violated_theorem: String,
    pub cic_check_ms: f64,
    pub timestamp_secs: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TeleportRecord {
    pub id: u64,
    pub from_node: String,
    pub to_node: String,
    pub world_epoch: u64,
    pub db_bytes: usize,
    pub world_blake3: String,
    pub envelope_blake3: String,
    pub teleport_ms: f64,
    pub split_brain_rejected: bool,
    pub split_brain_error_code: String,
    pub integrity_check: String,
    pub lost_commits: u64,
    pub timestamp_secs: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DbRowPreview {
    pub id: i64,
    pub val: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DbPreview {
    pub table: String,
    pub row_count: i64,
    pub sum_val: Option<i64>,
    pub min_val: Option<i64>,
    pub max_val: Option<i64>,
    pub db_bytes: usize,
    pub db_blake3: String,
    pub integrity_check: String,
    pub sample_rows: Vec<DbRowPreview>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArenaStateSnapshot {
    pub schema: String,
    pub mode: String,
    pub uptime_secs: f64,
    pub autopilot_enabled: bool,
    pub active_node: String,
    pub standby_node: String,
    pub nodes: Vec<NodeSnapshot>,
    pub active_package: ActivePackageSnapshot,
    pub metrics: MetricsSnapshot,
    pub telemetry_series: Vec<TelemetryPoint>,
    pub leaderboard: Vec<LeaderboardEntry>,
    pub kernels: Vec<KernelSnapshot>,
    pub attacks: Vec<AttackRecord>,
    pub teleports: Vec<TeleportRecord>,
    pub db_preview: DbPreview,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SseEnvelope {
    pub kind: String,
    pub seq: u64,
    pub state: ArenaStateSnapshot,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SqlApiRequest {
    pub sql: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SqlApiResponse {
    pub ok: bool,
    pub sql: String,
    pub elapsed_ms: f64,
    pub node: String,
    pub columns: Vec<String>,
    pub rows: Vec<Vec<Option<i64>>>,
    pub rows_affected: i64,
    pub integrity_status: Option<String>,
    pub error: Option<String>,
    pub error_code: Option<String>,
    pub nssa_rc: Option<i64>,
    pub state: ArenaStateSnapshot,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttackPresetRequest {
    pub vector_id: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackPresetResponse {
    pub ok: bool,
    pub results: Vec<AttackRecord>,
    pub state: ArenaStateSnapshot,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttackFlipRequest {
    pub kernel: String,
    pub offset: usize,
    pub new_byte: u8,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackFlipResponse {
    pub ok: bool,
    pub result: AttackRecord,
    pub state: ArenaStateSnapshot,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HotswapRequest {
    pub tier_id: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HotswapResponse {
    pub ok: bool,
    pub tier_id: String,
    pub generation: u64,
    pub cic_ms: f64,
    pub dropped_queries: u64,
    pub state: ArenaStateSnapshot,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TeleportResponse {
    pub ok: bool,
    pub teleport: TeleportRecord,
    pub state: ArenaStateSnapshot,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutopilotRequest {
    pub enabled: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AutopilotResponse {
    pub ok: bool,
    pub autopilot_enabled: bool,
    pub state: ArenaStateSnapshot,
}

/// Content-addressed E2E showcase receipt emitted by `noble-arena run-demo`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArenaDemoReceipt {
    pub schema: String,
    pub mode: String,
    pub git_commit: String,
    pub cpu_model: String,
    pub sqlite3_version: String,
    pub npkg_blake3: String,
    pub spec_id: String,
    pub admitted: bool,
    pub spec_verified: bool,
    pub statement_bound: bool,
    pub live_replayed: bool,
    pub independent_kernel_verified: bool,
    pub nostd_cic_replay_ms: u64,
    pub vdbe_speedup_vs_sqlite3: f64,
    pub btree_speedup_vs_sqlite3: f64,
    pub avx512_speedup_vs_sqlite3: f64,
    pub avx512_scan_gbps: f64,
    pub hotswaps_completed: usize,
    pub dropped_queries: u64,
    pub attacks_tested: usize,
    pub attacks_blocked: usize,
    pub breaches: u64,
    pub custom_byte_flip_blocked: bool,
    pub teleports_completed: usize,
    pub lost_commits: u64,
    pub split_brain_rejections_verified: usize,
    pub sqlite_integrity_check: String,
    pub final_row_count: i64,
    pub final_db_blake3: String,
    pub attacks: Vec<AttackRecord>,
    pub teleports: Vec<TeleportRecord>,
    pub receipt_blake3: String,
}
