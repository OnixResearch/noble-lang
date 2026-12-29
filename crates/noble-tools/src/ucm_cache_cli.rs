#![forbid(unsafe_code)]
//! CLI handlers for `noble ucm cache-put`, `noble ucm cache-get`, and `noble ucm cache-stats`.
//!
//! Persists the content-addressed `NPC1` Merkle-HAMT root atomically in
//! `<store>/ucm-proof-cache.root` using symlink-safe `O_NOFOLLOW` I/O and backs all blobs with
//! `ShardedDiskBlobStore` under `<store>/blobs`.
//!
//! Honest boundary: `NPC1` cache receipts are offline verification/test acceleration receipts
//! ONLY (`execution_admitted: false`). Executable RX sealing remains strictly gated by typed
//! Gate 17 `.npkg` v3 admission.

use std::path::{Path, PathBuf};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::fs_slot::{
    reject_symlink_in_path, resolve_out_dir_path, verify_existing_dir_no_symlinks,
};
use noble_store_core::local_disk::{
    read_proof_cache_root_file, ProofCacheRootLock, ShardedDiskBlobStore,
};
use noble_store_core::storage_port::StoreError;
use noble_store_core::ucm_proof_cache::{
    cache_hamt_key, collect_proof_cache_stats, get_proof_cache_entry, put_proof_cache_entry,
    ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload, ProofCacheStats,
    E_NPC1_BLOB_MISSING, E_NPC1_EXECUTION_ADMITTED_FORBIDDEN, E_NPC1_FUZZ_FAILED,
    E_NPC1_INCOMPLETE_KERNEL_CHECK, E_NPC1_INVALID_KEY, E_NPC1_INVALID_NANODA_STACK,
    E_NPC1_INVALID_NLD1, E_NPC1_INVALID_NPKG, E_NPC1_INVALID_PROOF_METRICS,
    E_NPC1_INVALID_TEST_METRICS, E_NPC1_KEY_MISMATCH, E_NPC1_WIRE_INVALID, E_NPC1_WIRE_MAGIC,
    E_NPC1_WIRE_TOO_LARGE, E_NPC1_WIRE_TRAILING_BYTES, E_NPC1_WIRE_TRUNCATED,
};
use noble_store_core::ucm_propagate::{normalize_pareto_isa_tag, E_UCM_INVALID_ISA};
use serde_json::{json, Value};

use crate::ucm_cli::{
    emit_ucm_report, map_store_err, ucm_usage_err, UcmCliError, UcmOutputFormat, E_NUCM_IO,
    E_NUCM_STORE,
};

/// Canonical relative filename for the atomic `NPC1` Merkle-HAMT root pointer.
pub const PROOF_CACHE_ROOT_FILENAME: &str = "ucm-proof-cache.root";

/// Frozen JSON schema identifier for `noble ucm cache-put`.
pub const UCM_CACHE_PUT_SCHEMA_V1: &str = "noble.ucm-cache-put.v1";

/// Frozen JSON schema identifier for `noble ucm cache-get`.
pub const UCM_CACHE_GET_SCHEMA_V1: &str = "noble.ucm-cache-get.v1";

/// Frozen JSON schema identifier for `noble ucm cache-stats`.
pub const UCM_CACHE_STATS_SCHEMA_V1: &str = "noble.ucm-cache-stats.v1";

const CACHE_CLI_USAGE: &str = "\
usage:
  noble ucm cache-put --store <dir> --kind <proof|fuzz|test> \\
      --dag-root <hex64> --spec-id <hex64> --abi-id <hex64> \\
      --checker-id <str> --isa <isa> [kind flags...] [--json]
    proof flags: --npkg-blob <hex64> --proof-blob <hex64> --semantics-blake3 <hex64> \\
                 --nanoda-stack 8388608 --con-ron-verified <true|false> \\
                 --leanchecker-verified <true|false> --step-bound <u64> --stack-bytes <u64>
    fuzz flags:  --calls <u64> --guard-page-prot-none <true|false> \\
                 --poison-pattern <u64|0xhex> --mismatches <u64>
    test flags:  --input-digest <hex64> --output-digest <hex64> --passed <true|false> \\
                 [--step-count 1]
  noble ucm cache-get --store <dir> --kind <proof|fuzz|test> \\
      --dag-root <hex64> --spec-id <hex64> --abi-id <hex64> \\
      --checker-id <str> --isa <isa> [--json]
  noble ucm cache-stats --store <dir> [--json]";

struct CacheCliFlags {
    help: bool,
    format: UcmOutputFormat,
    store: Option<PathBuf>,
    kind: Option<String>,
    dag_root: Option<String>,
    spec_id: Option<String>,
    abi_id: Option<String>,
    checker_id: Option<String>,
    isa: Option<String>,
    npkg_blob: Option<String>,
    proof_blob: Option<String>,
    semantics_blake3: Option<String>,
    nanoda_stack: Option<String>,
    con_ron_verified: Option<String>,
    leanchecker_verified: Option<String>,
    step_bound: Option<String>,
    stack_bytes: Option<String>,
    calls: Option<String>,
    guard_page_prot_none: Option<String>,
    poison_pattern: Option<String>,
    mismatches: Option<String>,
    input_digest: Option<String>,
    output_digest: Option<String>,
    passed: Option<String>,
    step_count: Option<String>,
}

impl CacheCliFlags {
    const fn new() -> Self {
        Self {
            help: false,
            format: UcmOutputFormat::Text,
            store: None,
            kind: None,
            dag_root: None,
            spec_id: None,
            abi_id: None,
            checker_id: None,
            isa: None,
            npkg_blob: None,
            proof_blob: None,
            semantics_blake3: None,
            nanoda_stack: None,
            con_ron_verified: None,
            leanchecker_verified: None,
            step_bound: None,
            stack_bytes: None,
            calls: None,
            guard_page_prot_none: None,
            poison_pattern: None,
            mismatches: None,
            input_digest: None,
            output_digest: None,
            passed: None,
            step_count: None,
        }
    }
}

fn assign_once_str(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `{cmd}`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn assign_once_path(
    slot: &mut Option<PathBuf>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `{cmd}`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(PathBuf::from(val));
    Ok(())
}

fn is_value_flag(flag: &str) -> bool {
    matches!(
        flag,
        "--store"
            | "--kind"
            | "--dag-root"
            | "--spec-id"
            | "--abi-id"
            | "--checker-id"
            | "--isa"
            | "--npkg-blob"
            | "--proof-blob"
            | "--semantics-blake3"
            | "--nanoda-stack"
            | "--con-ron-verified"
            | "--leanchecker-verified"
            | "--step-bound"
            | "--stack-bytes"
            | "--calls"
            | "--guard-page-prot-none"
            | "--poison-pattern"
            | "--mismatches"
            | "--input-digest"
            | "--output-digest"
            | "--passed"
            | "--step-count"
    )
}

fn assign_cache_flag(
    parsed: &mut CacheCliFlags,
    flag: &str,
    val: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    match flag {
        "--store" => assign_once_path(&mut parsed.store, val, flag, cmd),
        "--kind" => assign_once_str(&mut parsed.kind, val, flag, cmd),
        "--dag-root" => assign_once_str(&mut parsed.dag_root, val, flag, cmd),
        "--spec-id" => assign_once_str(&mut parsed.spec_id, val, flag, cmd),
        "--abi-id" => assign_once_str(&mut parsed.abi_id, val, flag, cmd),
        "--checker-id" => assign_once_str(&mut parsed.checker_id, val, flag, cmd),
        "--isa" => assign_once_str(&mut parsed.isa, val, flag, cmd),
        "--npkg-blob" => assign_once_str(&mut parsed.npkg_blob, val, flag, cmd),
        "--proof-blob" => assign_once_str(&mut parsed.proof_blob, val, flag, cmd),
        "--semantics-blake3" => assign_once_str(&mut parsed.semantics_blake3, val, flag, cmd),
        "--nanoda-stack" => assign_once_str(&mut parsed.nanoda_stack, val, flag, cmd),
        "--con-ron-verified" => assign_once_str(&mut parsed.con_ron_verified, val, flag, cmd),
        "--leanchecker-verified" => {
            assign_once_str(&mut parsed.leanchecker_verified, val, flag, cmd)
        }
        "--step-bound" => assign_once_str(&mut parsed.step_bound, val, flag, cmd),
        "--stack-bytes" => assign_once_str(&mut parsed.stack_bytes, val, flag, cmd),
        "--calls" => assign_once_str(&mut parsed.calls, val, flag, cmd),
        "--guard-page-prot-none" => {
            assign_once_str(&mut parsed.guard_page_prot_none, val, flag, cmd)
        }
        "--poison-pattern" => assign_once_str(&mut parsed.poison_pattern, val, flag, cmd),
        "--mismatches" => assign_once_str(&mut parsed.mismatches, val, flag, cmd),
        "--input-digest" => assign_once_str(&mut parsed.input_digest, val, flag, cmd),
        "--output-digest" => assign_once_str(&mut parsed.output_digest, val, flag, cmd),
        "--passed" => assign_once_str(&mut parsed.passed, val, flag, cmd),
        "--step-count" => assign_once_str(&mut parsed.step_count, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn parse_cache_flags(args: &[String], cmd: &str) -> Result<CacheCliFlags, UcmCliError> {
    let mut parsed = CacheCliFlags::new();
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                parsed.help = true;
                i = i.saturating_add(1);
            }
            "--json" => {
                parsed.format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            flag if is_value_flag(flag) => {
                let val = args.get(i.saturating_add(1)).ok_or_else(|| {
                    ucm_usage_err(format!("{flag} requires a value for `{cmd}`"))
                })?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{flag} requires a value before flag `{val}` for `{cmd}`"
                    )));
                }
                assign_cache_flag(&mut parsed, flag, val, cmd)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    if is_value_flag(flag) {
                        assign_cache_flag(&mut parsed, flag, val, cmd)?;
                        i = i.saturating_add(1);
                        continue;
                    }
                }
                return Err(ucm_usage_err(format!(
                    "unexpected argument `{other}` for `{cmd}`"
                )));
            }
        }
    }
    Ok(parsed)
}

fn require_str<'a>(
    opt: &'a Option<String>,
    flag: &str,
    cmd: &str,
) -> Result<&'a str, UcmCliError> {
    opt.as_deref()
        .ok_or_else(|| ucm_usage_err(format!("missing required `{flag}` for `{cmd}`")))
}

fn require_hex32(opt: &Option<String>, flag: &str, cmd: &str) -> Result<Blake3Hex32, UcmCliError> {
    let raw = require_str(opt, flag, cmd)?;
    Blake3Hex32::parse_hex(raw)
        .map_err(|e| ucm_usage_err(format!("invalid {flag} hex digest `{raw}`: {e}")))
}

fn parse_u64_flag(raw: &str, flag: &str) -> Result<u64, UcmCliError> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|e| ucm_usage_err(format!("invalid hex {flag} `{raw}`: {e}")))
    } else {
        raw.parse::<u64>()
            .map_err(|e| ucm_usage_err(format!("invalid u64 {flag} `{raw}`: {e}")))
    }
}

fn parse_bool_flag(raw: &str, flag: &str) -> Result<bool, UcmCliError> {
    match raw {
        "true" | "1" => Ok(true),
        "false" | "0" => Ok(false),
        other => Err(ucm_usage_err(format!(
            "invalid boolean {flag} `{other}` (expected true|false)"
        ))),
    }
}

fn reject_flags_if_set(pairs: &[(&str, bool)], cmd: &str) -> Result<(), UcmCliError> {
    for &(flag, present) in pairs {
        if present {
            return Err(ucm_usage_err(format!(
                "flag `{flag}` is not applicable to `{cmd}`"
            )));
        }
    }
    Ok(())
}

fn map_npc1_store_err(err: StoreError) -> UcmCliError {
    if let StoreError::Storage(ref msg) = err {
        let npc1_codes = [
            E_NPC1_WIRE_MAGIC,
            E_NPC1_WIRE_TRUNCATED,
            E_NPC1_WIRE_TRAILING_BYTES,
            E_NPC1_WIRE_TOO_LARGE,
            E_NPC1_WIRE_INVALID,
            E_NPC1_INVALID_KEY,
            E_NPC1_KEY_MISMATCH,
            E_NPC1_INVALID_NANODA_STACK,
            E_NPC1_INCOMPLETE_KERNEL_CHECK,
            E_NPC1_INVALID_PROOF_METRICS,
            E_NPC1_FUZZ_FAILED,
            E_NPC1_INVALID_TEST_METRICS,
            E_NPC1_BLOB_MISSING,
            E_NPC1_INVALID_NPKG,
            E_NPC1_INVALID_NLD1,
            E_NPC1_EXECUTION_ADMITTED_FORBIDDEN,
            E_UCM_INVALID_ISA,
        ];
        for code in npc1_codes {
            if msg.starts_with(code) {
                return UcmCliError::fail(code, msg.clone());
            }
        }
    }
    map_store_err(err)
}

fn read_proof_cache_root(store_dir: &Path) -> Result<Option<Blake3Hex32>, UcmCliError> {
    read_proof_cache_root_file(store_dir).map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))
}

fn open_existing_cache_blob_store(store_dir: &Path) -> Result<ShardedDiskBlobStore, UcmCliError> {
    let resolved = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    verify_existing_dir_no_symlinks(&resolved)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("store dir missing or invalid: {e}")))?;
    ShardedDiskBlobStore::open_existing(resolved.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))
}

fn parse_key_from_flags(
    parsed: &CacheCliFlags,
    cmd: &str,
) -> Result<ProofCacheKey, UcmCliError> {
    let kind_raw = require_str(&parsed.kind, "--kind", cmd)?;
    let kind = ProofCacheKind::parse_str(kind_raw).map_err(map_npc1_store_err)?;
    let dag_root = require_hex32(&parsed.dag_root, "--dag-root", cmd)?;
    let spec_id = require_hex32(&parsed.spec_id, "--spec-id", cmd)?;
    let abi_id = require_hex32(&parsed.abi_id, "--abi-id", cmd)?;
    let checker_id = require_str(&parsed.checker_id, "--checker-id", cmd)?.to_string();
    let isa_raw = require_str(&parsed.isa, "--isa", cmd)?;
    let isa_tag = normalize_pareto_isa_tag(isa_raw)
        .map_err(map_npc1_store_err)?
        .to_string();
    Ok(ProofCacheKey {
        dag_root,
        spec_id,
        abi_id,
        checker_id,
        isa_tag,
        kind,
    })
}

fn reject_proof_flags(parsed: &CacheCliFlags, cmd: &str) -> Result<(), UcmCliError> {
    reject_flags_if_set(
        &[
            ("--npkg-blob", parsed.npkg_blob.is_some()),
            ("--proof-blob", parsed.proof_blob.is_some()),
            ("--semantics-blake3", parsed.semantics_blake3.is_some()),
            ("--nanoda-stack", parsed.nanoda_stack.is_some()),
            ("--con-ron-verified", parsed.con_ron_verified.is_some()),
            (
                "--leanchecker-verified",
                parsed.leanchecker_verified.is_some(),
            ),
            ("--step-bound", parsed.step_bound.is_some()),
            ("--stack-bytes", parsed.stack_bytes.is_some()),
        ],
        cmd,
    )
}

fn reject_fuzz_flags(parsed: &CacheCliFlags, cmd: &str) -> Result<(), UcmCliError> {
    reject_flags_if_set(
        &[
            ("--calls", parsed.calls.is_some()),
            (
                "--guard-page-prot-none",
                parsed.guard_page_prot_none.is_some(),
            ),
            ("--poison-pattern", parsed.poison_pattern.is_some()),
            ("--mismatches", parsed.mismatches.is_some()),
        ],
        cmd,
    )
}

fn reject_test_flags(parsed: &CacheCliFlags, cmd: &str) -> Result<(), UcmCliError> {
    reject_flags_if_set(
        &[
            ("--input-digest", parsed.input_digest.is_some()),
            ("--output-digest", parsed.output_digest.is_some()),
            ("--passed", parsed.passed.is_some()),
            ("--step-count", parsed.step_count.is_some()),
        ],
        cmd,
    )
}

fn reject_key_flags(parsed: &CacheCliFlags, cmd: &str) -> Result<(), UcmCliError> {
    reject_flags_if_set(
        &[
            ("--kind", parsed.kind.is_some()),
            ("--dag-root", parsed.dag_root.is_some()),
            ("--spec-id", parsed.spec_id.is_some()),
            ("--abi-id", parsed.abi_id.is_some()),
            ("--checker-id", parsed.checker_id.is_some()),
            ("--isa", parsed.isa.is_some()),
        ],
        cmd,
    )
}

fn build_proof_payload(
    parsed: &CacheCliFlags,
    cmd: &str,
) -> Result<ProofCachePayload, UcmCliError> {
    reject_fuzz_flags(parsed, cmd)?;
    reject_test_flags(parsed, cmd)?;
    let npkg_v3_blob = require_hex32(&parsed.npkg_blob, "--npkg-blob", cmd)?;
    let proof_nld1_blob = require_hex32(&parsed.proof_blob, "--proof-blob", cmd)?;
    let semantics_blake3 = require_hex32(&parsed.semantics_blake3, "--semantics-blake3", cmd)?;
    let nanoda_stack_bytes = parse_u64_flag(
        require_str(&parsed.nanoda_stack, "--nanoda-stack", cmd)?,
        "--nanoda-stack",
    )?;
    let con_ron_verified = parse_bool_flag(
        require_str(&parsed.con_ron_verified, "--con-ron-verified", cmd)?,
        "--con-ron-verified",
    )?;
    let leanchecker_verified = parse_bool_flag(
        require_str(&parsed.leanchecker_verified, "--leanchecker-verified", cmd)?,
        "--leanchecker-verified",
    )?;
    let proven_step_bound = parse_u64_flag(
        require_str(&parsed.step_bound, "--step-bound", cmd)?,
        "--step-bound",
    )?;
    let proven_stack_bytes = parse_u64_flag(
        require_str(&parsed.stack_bytes, "--stack-bytes", cmd)?,
        "--stack-bytes",
    )?;
    Ok(ProofCachePayload::OptionBProof {
        npkg_v3_blob,
        proof_nld1_blob,
        semantics_blake3,
        nanoda_stack_bytes,
        con_ron_verified,
        leanchecker_verified,
        proven_step_bound,
        proven_stack_bytes,
    })
}

fn build_fuzz_payload(
    parsed: &CacheCliFlags,
    cmd: &str,
) -> Result<ProofCachePayload, UcmCliError> {
    reject_proof_flags(parsed, cmd)?;
    reject_test_flags(parsed, cmd)?;
    let calls_executed = parse_u64_flag(require_str(&parsed.calls, "--calls", cmd)?, "--calls")?;
    let guard_page_prot_none = parse_bool_flag(
        require_str(&parsed.guard_page_prot_none, "--guard-page-prot-none", cmd)?,
        "--guard-page-prot-none",
    )?;
    let stack_poison_pattern = parse_u64_flag(
        require_str(&parsed.poison_pattern, "--poison-pattern", cmd)?,
        "--poison-pattern",
    )?;
    let mismatches = parse_u64_flag(
        require_str(&parsed.mismatches, "--mismatches", cmd)?,
        "--mismatches",
    )?;
    Ok(ProofCachePayload::SiliconFuzz {
        calls_executed,
        guard_page_prot_none,
        stack_poison_pattern,
        mismatches,
    })
}

fn build_test_payload(
    parsed: &CacheCliFlags,
    cmd: &str,
) -> Result<ProofCachePayload, UcmCliError> {
    reject_proof_flags(parsed, cmd)?;
    reject_fuzz_flags(parsed, cmd)?;
    let input_digest = require_hex32(&parsed.input_digest, "--input-digest", cmd)?;
    let output_digest = require_hex32(&parsed.output_digest, "--output-digest", cmd)?;
    let passed = parse_bool_flag(require_str(&parsed.passed, "--passed", cmd)?, "--passed")?;
    let step_count = match parsed.step_count.as_deref() {
        Some(raw) => parse_u64_flag(raw, "--step-count")?,
        None => 1,
    };
    Ok(ProofCachePayload::PureTest {
        input_digest,
        output_digest,
        passed,
        step_count,
    })
}

fn build_payload_from_flags(
    parsed: &CacheCliFlags,
    kind: ProofCacheKind,
    cmd: &str,
) -> Result<ProofCachePayload, UcmCliError> {
    match kind {
        ProofCacheKind::OptionBProof => build_proof_payload(parsed, cmd),
        ProofCacheKind::SiliconFuzz => build_fuzz_payload(parsed, cmd),
        ProofCacheKind::PureTest => build_test_payload(parsed, cmd),
    }
}

fn key_to_json(key: &ProofCacheKey) -> Value {
    let ProofCacheKey {
        dag_root,
        spec_id,
        abi_id,
        checker_id,
        isa_tag,
        kind,
    } = key;
    json!({
        "kind": kind.as_str(),
        "dag_root": dag_root.to_hex(),
        "spec_id": spec_id.to_hex(),
        "abi_id": abi_id.to_hex(),
        "checker_id": checker_id,
        "isa_tag": isa_tag,
    })
}

fn payload_to_json(payload: &ProofCachePayload) -> Value {
    match payload {
        ProofCachePayload::OptionBProof {
            npkg_v3_blob,
            proof_nld1_blob,
            semantics_blake3,
            nanoda_stack_bytes,
            con_ron_verified,
            leanchecker_verified,
            proven_step_bound,
            proven_stack_bytes,
        } => json!({
            "kind": "proof",
            "npkg_v3_blob": npkg_v3_blob.to_hex(),
            "proof_nld1_blob": proof_nld1_blob.to_hex(),
            "semantics_blake3": semantics_blake3.to_hex(),
            "nanoda_stack_bytes": nanoda_stack_bytes,
            "con_ron_verified": con_ron_verified,
            "leanchecker_verified": leanchecker_verified,
            "proven_step_bound": proven_step_bound,
            "proven_stack_bytes": proven_stack_bytes,
        }),
        ProofCachePayload::SiliconFuzz {
            calls_executed,
            guard_page_prot_none,
            stack_poison_pattern,
            mismatches,
        } => json!({
            "kind": "fuzz",
            "calls_executed": calls_executed,
            "guard_page_prot_none": guard_page_prot_none,
            "stack_poison_pattern": stack_poison_pattern,
            "mismatches": mismatches,
        }),
        ProofCachePayload::PureTest {
            input_digest,
            output_digest,
            passed,
            step_count,
        } => json!({
            "kind": "test",
            "input_digest": input_digest.to_hex(),
            "output_digest": output_digest.to_hex(),
            "passed": passed,
            "step_count": step_count,
        }),
    }
}

/// CLI entrypoint for `noble ucm cache-put`.
pub fn run_ucm_cache_put_cli(args: &[String]) -> Result<(), UcmCliError> {
    let cmd = "noble ucm cache-put";
    let parsed = parse_cache_flags(args, cmd)?;
    if parsed.help {
        println!("{CACHE_CLI_USAGE}");
        return Ok(());
    }
    let store_dir = parsed
        .store
        .clone()
        .ok_or_else(|| ucm_usage_err(format!("missing required `--store <dir>` for `{cmd}`")))?;
    let key = parse_key_from_flags(&parsed, cmd)?;
    let payload = build_payload_from_flags(&parsed, key.kind, cmd)?;
    let entry = ProofCacheEntry::new(key, payload).map_err(map_npc1_store_err)?;

    let resolved = resolve_out_dir_path(&store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    reject_symlink_in_path(&resolved, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in store path: {e}")))?;
    let (root_lock, mut store) = match entry.key().kind {
        ProofCacheKind::OptionBProof => {
            let existing_store = open_existing_cache_blob_store(&store_dir)?;
            let lock = ProofCacheRootLock::acquire_existing(&resolved).map_err(|e| {
                UcmCliError::fail(E_NUCM_IO, format!("acquire proof cache root lock: {e}"))
            })?;
            (lock, existing_store)
        }
        ProofCacheKind::SiliconFuzz | ProofCacheKind::PureTest => {
            let lock = ProofCacheRootLock::acquire(&resolved).map_err(|e| {
                UcmCliError::fail(E_NUCM_IO, format!("acquire proof cache root lock: {e}"))
            })?;
            let blob_store = ShardedDiskBlobStore::open(resolved.join("blobs"))
                .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
            (lock, blob_store)
        }
    };

    let prev_root = root_lock
        .read_root()
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, format!("read cache root: {e}")))?;
    let receipt =
        put_proof_cache_entry(&mut store, prev_root.as_ref(), &entry).map_err(map_npc1_store_err)?;
    root_lock
        .write_root(receipt.new_cache_root())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write cache root: {e}")))?;

    let json_val = json!({
        "schema": UCM_CACHE_PUT_SCHEMA_V1,
        "ok": true,
        "store_dir": store_dir.display().to_string(),
        "kind": receipt.kind().as_str(),
        "hamt_key": receipt.hamt_key().to_hex(),
        "entry_blob_blake3": receipt.entry_blob_blake3().to_hex(),
        "prev_cache_root": prev_root.as_ref().map(Blake3Hex32::to_hex),
        "new_cache_root": receipt.new_cache_root().to_hex(),
        "key": key_to_json(entry.key()),
        "payload": payload_to_json(entry.payload()),
        "execution_admitted": receipt.execution_admitted(),
    });
    let rows = [
        ("kind", receipt.kind().as_str().to_string()),
        ("hamt_key", receipt.hamt_key().to_hex()),
        ("entry_blob", receipt.entry_blob_blake3().to_hex()),
        ("new_cache_root", receipt.new_cache_root().to_hex()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Cache Put", &rows)
}

/// CLI entrypoint for `noble ucm cache-get`.
pub fn run_ucm_cache_get_cli(args: &[String]) -> Result<(), UcmCliError> {
    let cmd = "noble ucm cache-get";
    let parsed = parse_cache_flags(args, cmd)?;
    if parsed.help {
        println!("{CACHE_CLI_USAGE}");
        return Ok(());
    }
    reject_proof_flags(&parsed, cmd)?;
    reject_fuzz_flags(&parsed, cmd)?;
    reject_test_flags(&parsed, cmd)?;
    let store_dir = parsed
        .store
        .clone()
        .ok_or_else(|| ucm_usage_err(format!("missing required `--store <dir>` for `{cmd}`")))?;
    let key = parse_key_from_flags(&parsed, cmd)?;
    let hamt_key = cache_hamt_key(&key).map_err(map_npc1_store_err)?;

    let store = open_existing_cache_blob_store(&store_dir)?;
    let cache_root = read_proof_cache_root(&store_dir)?;
    let found_entry =
        get_proof_cache_entry(&store, cache_root.as_ref(), &key).map_err(map_npc1_store_err)?;

    let (found, entry_json, status_str) = match &found_entry {
        Some(entry) => (
            true,
            json!({
                "key": key_to_json(entry.key()),
                "payload": payload_to_json(entry.payload()),
                "execution_admitted": entry.execution_admitted(),
            }),
            "hit".to_string(),
        ),
        None => (false, Value::Null, "miss".to_string()),
    };

    let json_val = json!({
        "schema": UCM_CACHE_GET_SCHEMA_V1,
        "ok": true,
        "store_dir": store_dir.display().to_string(),
        "cache_root": cache_root.as_ref().map(Blake3Hex32::to_hex),
        "hamt_key": hamt_key.to_hex(),
        "found": found,
        "entry": entry_json,
        "execution_admitted": false,
    });
    let rows = [
        ("status", status_str),
        ("kind", key.kind.as_str().to_string()),
        ("hamt_key", hamt_key.to_hex()),
        (
            "cache_root",
            cache_root
                .as_ref()
                .map_or_else(|| "none".to_string(), Blake3Hex32::to_hex),
        ),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Cache Get", &rows)
}

/// CLI entrypoint for `noble ucm cache-stats`.
pub fn run_ucm_cache_stats_cli(args: &[String]) -> Result<(), UcmCliError> {
    let cmd = "noble ucm cache-stats";
    let parsed = parse_cache_flags(args, cmd)?;
    if parsed.help {
        println!("{CACHE_CLI_USAGE}");
        return Ok(());
    }
    reject_key_flags(&parsed, cmd)?;
    reject_proof_flags(&parsed, cmd)?;
    reject_fuzz_flags(&parsed, cmd)?;
    reject_test_flags(&parsed, cmd)?;
    let store_dir = parsed
        .store
        .clone()
        .ok_or_else(|| ucm_usage_err(format!("missing required `--store <dir>` for `{cmd}`")))?;

    let store = open_existing_cache_blob_store(&store_dir)?;
    let cache_root = read_proof_cache_root(&store_dir)?;
    let stats = collect_proof_cache_stats(&store, cache_root.as_ref()).map_err(map_npc1_store_err)?;
    let ProofCacheStats {
        total_entries,
        option_b_proofs,
        silicon_fuzz,
        pure_tests,
        hamt_blobs,
        execution_admitted,
    } = stats;

    let json_val = json!({
        "schema": UCM_CACHE_STATS_SCHEMA_V1,
        "ok": true,
        "store_dir": store_dir.display().to_string(),
        "cache_root": cache_root.as_ref().map(Blake3Hex32::to_hex),
        "total_entries": total_entries,
        "option_b_proofs": option_b_proofs,
        "silicon_fuzz": silicon_fuzz,
        "pure_tests": pure_tests,
        "hamt_blobs": hamt_blobs,
        "execution_admitted": execution_admitted,
    });
    let rows = [
        (
            "cache_root",
            cache_root
                .as_ref()
                .map_or_else(|| "none".to_string(), Blake3Hex32::to_hex),
        ),
        ("total_entries", total_entries.to_string()),
        ("option_b_proofs", option_b_proofs.to_string()),
        ("silicon_fuzz", silicon_fuzz.to_string()),
        ("pure_tests", pure_tests.to_string()),
        ("hamt_blobs", hamt_blobs.to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Cache Stats", &rows)
}
