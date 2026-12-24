#![forbid(unsafe_code)]
//! Consumer-owned sandboxed Option B Lean 4.35 -> NDJSON exporter (`export-option-b-ssa`).
//!
//! Runs untrusted Lean 4.35 elaboration inside `bwrap` + `prlimit` + `seccomp` against a
//! content-addressed read-only `VerifiedBaseOleanStage` (never writing `.olean`s into
//! `verification/`), verifies the exported DAG against the consumer-built StoreWorld
//! obligation (`build_consumer_store_world_obligation`), writes the verified `.ndjson`,
//! and emits an honest `admitted: false, live_replayed: false` export summary including
//! the exact consumer-verified `target_theorem_ast_blake3` and `semantics_closure_blake3`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pcc_elf::{resolve_default_lean_bin, LeanTrustOptions, ToolchainSearchEnv};
use noble_pcc::release::custody::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, verify_option_b_export, OptionBPinnedBaseClosure,
    OptionBSandboxPolicy, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::{
    build_consumer_store_world_obligation, ArtifactByteListLayout, BaseOleanCachePolicy,
    BaseOleanClosure, ConsumerStoreWorldSpec, OptionBProgBindingMode, PinnedToolchain,
    VerifiedBaseOleanStage, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
};
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};
use serde::Serialize;

use crate::{decode_strict_hex_32, werr, WitnessCheckError};

/// Request for [`export_store_world_option_b_ssa`].
#[derive(Clone, Debug)]
pub struct OptionBExportSsaRequest<'a> {
    pub ssa_source: &'a str,
    pub untrusted_lean_source: &'a str,
    pub module_name: &'a str,
    pub artifact_bytes: &'a [u8],
    pub artifact_chunked: bool,
    pub spec_id_hex: &'a str,
    pub contract_id_hex: &'a str,
    pub abi_id_hex: &'a str,
    pub max_stack_bytes: u64,
    pub target_theorem: &'a str,
    pub artifact_def_name: &'a str,
    pub prog_def_name: &'a str,
    pub entry_pre_def_name: &'a str,
    pub nonvacuous_theorem_name: &'a str,
    pub proof_dir: &'a Path,
    pub out_ndjson: &'a Path,
    pub base_cache_dir: Option<&'a Path>,
    pub lean_bin: &'a Path,
    pub timeout_ms: u64,
}

/// Honest non-admitting summary returned by [`export_store_world_option_b_ssa`].
///
/// Always sets `admitted = false` and `live_replayed = false`; admission requires
/// triple-kernel replay via `verify-option-b-export --nonvacuous-theorem ... --live-replay`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OptionBExportSsaSummary {
    pub status: &'static str,
    pub admitted: bool,
    pub live_replayed: bool,
    pub statement_authority: &'static str,
    pub module_name: String,
    pub target_theorem: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub candidate_ssa_blake3: String,
    pub artifact_blake3: String,
    pub artifact_len: usize,
    pub max_stack_bytes: u64,
    pub semantics_closure_blake3: String,
    pub target_theorem_ast_blake3: String,
    pub export_blake3: String,
    pub export_byte_len: usize,
    pub export_format_version: String,
    pub dag_decl_count: usize,
    pub dag_top_level_decl_count: usize,
    pub axioms: Vec<String>,
    pub out_ndjson: String,
}

fn default_base_cache_dir() -> Result<PathBuf, WitnessCheckError> {
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        return Ok(PathBuf::from(xdg).join("noble-pcc").join("base-oleans"));
    }
    let home = std::env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| werr("E_USAGE", "HOME or XDG_CACHE_HOME or --base-cache-dir must be set"))?;
    Ok(PathBuf::from(home).join(".cache").join("noble-pcc").join("base-oleans"))
}

/// Elaborate an untrusted StoreWorld Lean 4.35 module inside the hardened Option B sandbox,
/// verify its exported DAG against the consumer-derived `.nssa` obligation, and persist the
/// raw NDJSON export to `req.out_ndjson`.
pub fn export_store_world_option_b_ssa(
    req: &OptionBExportSsaRequest<'_>,
) -> Result<OptionBExportSsaSummary, WitnessCheckError> {
    let spec_id = decode_strict_hex_32(req.spec_id_hex, "spec_id")?;
    let contract_id = decode_strict_hex_32(req.contract_id_hex, "contract_id")?;
    let abi_id = decode_strict_hex_32(req.abi_id_hex, "abi_id")?;
    let artifact_blake3 = *blake3::hash(req.artifact_bytes).as_bytes();
    let artifact_len = req.artifact_bytes.len();

    let parsed = parse_store_world_ssa_with_resolver(
        req.ssa_source,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("failed parsing --ssa: {e:?}")))?;
    let candidate_ssa_blake3 = parsed.ssa_blake3().to_string();

    let consumer_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        artifact_len,
        artifact_layout: if req.artifact_chunked {
            ArtifactByteListLayout::ChunkedListOfLists
        } else {
            ArtifactByteListLayout::FlatListUInt8
        },
        theorem_name: req.target_theorem,
        artifact_def_name: req.artifact_def_name,
        prog_def_name: req.prog_def_name,
        entry_pre_def_name: req.entry_pre_def_name,
        max_stack_bytes: req.max_stack_bytes,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: req.nonvacuous_theorem_name,
        behavioral_spec: None,
    };
    let built = build_consumer_store_world_obligation(&consumer_spec)
        .map_err(WitnessCheckError::from_denial)?;

    let strict_trust = LeanTrustOptions {
        expected_lean_blake3: None,
        expected_libleanshared_blake3: None,
        expected_lean_sha256: None,
        expected_libleanshared_sha256: None,
        allow_unpinned_lean: false,
        allow_unpinned_semantics: false,
        expected_source_closure: None,
        expected_olean_blake3: BTreeMap::new(),
        require_pinned_oleans: false,
        allow_unpinned_base_cache: false,
    };
    let toolchain =
        PinnedToolchain::verify(req.lean_bin, &strict_trust).map_err(WitnessCheckError::from_denial)?;

    let prebuilt_root = std::env::var_os(ENV_NOBLE_PCC_BASE_OLEANS_DIR)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let cache_root = match req.base_cache_dir {
        Some(dir) => dir.to_path_buf(),
        None => default_base_cache_dir()?,
    };
    let staged_base = VerifiedBaseOleanStage::load_or_build(
        &toolchain,
        req.proof_dir,
        BaseOleanClosure::StoreWorld,
        BaseOleanCachePolicy::PrebuiltOrCacheRoot { prebuilt_root, cache_root },
    )
    .map_err(WitnessCheckError::from_denial)?;

    let timeout_secs = req.timeout_ms.div_ceil(1000).max(60);
    let policy = OptionBSandboxPolicy::default_hardened()
        .map_err(WitnessCheckError::from_denial)?
        .with_quotas(timeout_secs, 8 * 1024 * 1024 * 1024, req.timeout_ms.max(60_000), 128 * 1024 * 1024)
        .map_err(WitnessCheckError::from_denial)?;

    let roots = [
        req.target_theorem,
        req.artifact_def_name,
        req.prog_def_name,
        req.entry_pre_def_name,
        req.nonvacuous_theorem_name,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let exported = elaborate_and_export_in_sandbox(
        &policy,
        &toolchain,
        req.module_name,
        req.untrusted_lean_source,
        &roots,
        Some(staged_base.path()),
    )
    .map_err(WitnessCheckError::from_denial)?;

    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let verified_export = verify_option_b_export(
        exported.raw_ndjson(),
        built.binding(),
        built.expected_theorem_ast(),
        &pinned_base,
    )
    .map_err(WitnessCheckError::from_denial)?;

    if let Some(parent) = req.out_ndjson.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| {
            werr("E_IO", format!("failed creating parent dir `{}`: {e}", parent.display()))
        })?;
    }
    fs::write(req.out_ndjson, exported.raw_ndjson()).map_err(|e| {
        werr("E_IO", format!("failed writing NDJSON export `{}`: {e}", req.out_ndjson.display()))
    })?;

    Ok(OptionBExportSsaSummary {
        status: "exported_unreplayed",
        admitted: false,
        live_replayed: false,
        statement_authority: "consumer_generated",
        module_name: req.module_name.to_string(),
        target_theorem: req.target_theorem.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        candidate_ssa_blake3,
        artifact_blake3: encode_hex(&artifact_blake3),
        artifact_len,
        max_stack_bytes: req.max_stack_bytes,
        semantics_closure_blake3: encode_hex(&verified_export.base_closure_blake3()),
        target_theorem_ast_blake3: encode_hex(&verified_export.target_theorem_ast_blake3()),
        export_blake3: encode_hex(&verified_export.export_blake3()),
        export_byte_len: exported.raw_ndjson().len(),
        export_format_version: verified_export.format_version().to_string(),
        dag_decl_count: verified_export.dag_decl_count(),
        dag_top_level_decl_count: verified_export.dag_top_level_decl_count(),
        axioms: verified_export.axioms().to_vec(),
        out_ndjson: req.out_ndjson.display().to_string(),
    })
}

/// CLI entrypoint for `noble-witness-check export-option-b-ssa`.
pub fn run_export_option_b_ssa_cli(
    rest: &[String],
    tc_env: &ToolchainSearchEnv,
) -> Result<OptionBExportSsaSummary, WitnessCheckError> {
    let value_flags = [
        "--ssa", "--lean", "--module", "--artifact-bin", "--spec-id", "--contract-id",
        "--abi-id", "--max-stack-bytes", "--target-theorem", "--artifact-def", "--prog-def",
        "--entry-pre-def", "--nonvacuous-theorem", "--proof-dir", "--out-ndjson",
        "--base-cache-dir", "--lean-bin", "--timeout-ms",
    ];
    let mut seen_bools = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx + 1 >= rest.len() {
                return Err(werr("E_USAGE", format!("export-option-b-ssa: flag `{tok}` requires a value")));
            }
            idx += 2;
        } else if tok == "--artifact-chunked" {
            if !seen_bools.insert(tok) {
                return Err(werr("E_USAGE", format!("export-option-b-ssa: duplicate flag `{tok}`")));
            }
            idx += 1;
        } else {
            return Err(werr("E_USAGE", format!("export-option-b-ssa: unknown argument `{tok}`")));
        }
    }
    let opt = |flag: &str| {
        cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message))
    };
    let req = |flag: &str| {
        opt(flag)?.ok_or_else(|| werr("E_USAGE", format!("export-option-b-ssa requires {flag} <VALUE>")))
    };
    let read_text = |p: &str, lbl: &str| {
        fs::read_to_string(p).map_err(|e| werr("E_IO", format!("failed reading {lbl} `{p}`: {e}")))
    };
    let read_bytes = |p: &str, lbl: &str| {
        fs::read(p).map_err(|e| werr("E_IO", format!("failed reading {lbl} `{p}`: {e}")))
    };
    let ssa_source = read_text(&req("--ssa")?, "ssa")?;
    let untrusted_lean_source = read_text(&req("--lean")?, "lean")?;
    let module_name = req("--module")?;
    let artifact_bytes = read_bytes(&req("--artifact-bin")?, "artifact-bin")?;
    let spec_id_hex = req("--spec-id")?;
    let contract_id_hex = req("--contract-id")?;
    let abi_id_hex = req("--abi-id")?;
    let max_stack_bytes = parse_opt_u64_checked(rest, "--max-stack-bytes")
        .map_err(|e| werr("E_USAGE", e.message))?
        .ok_or_else(|| werr("E_USAGE", "export-option-b-ssa requires --max-stack-bytes <U64>"))?;
    let target_theorem = req("--target-theorem")?;
    let artifact_def_name = req("--artifact-def")?;
    let prog_def_name = req("--prog-def")?;
    let entry_pre_def_name = req("--entry-pre-def")?;
    let nonvacuous_theorem_name = req("--nonvacuous-theorem")?;
    let proof_dir = PathBuf::from(req("--proof-dir")?);
    let out_ndjson = PathBuf::from(req("--out-ndjson")?);
    let base_cache_dir = opt("--base-cache-dir")?.map(PathBuf::from);
    let lean_bin = opt("--lean-bin")?
        .map(PathBuf::from)
        .unwrap_or_else(|| resolve_default_lean_bin(tc_env));
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let artifact_chunked = cli_has_flag(rest, "--artifact-chunked");
    export_store_world_option_b_ssa(&OptionBExportSsaRequest {
        ssa_source: &ssa_source,
        untrusted_lean_source: &untrusted_lean_source,
        module_name: &module_name,
        artifact_bytes: &artifact_bytes,
        artifact_chunked,
        spec_id_hex: &spec_id_hex,
        contract_id_hex: &contract_id_hex,
        abi_id_hex: &abi_id_hex,
        max_stack_bytes,
        target_theorem: &target_theorem,
        artifact_def_name: &artifact_def_name,
        prog_def_name: &prog_def_name,
        entry_pre_def_name: &entry_pre_def_name,
        nonvacuous_theorem_name: &nonvacuous_theorem_name,
        proof_dir: &proof_dir,
        out_ndjson: &out_ndjson,
        base_cache_dir: base_cache_dir.as_deref(),
        lean_bin: &lean_bin,
        timeout_ms,
    })
}

/// CLI entrypoint for `noble-witness-check verify-option-b-export`.
pub fn run_verify_option_b_export_cli(
    rest: &[String],
    tc_env: &ToolchainSearchEnv,
) -> Result<serde_json::Value, WitnessCheckError> {
    let value_flags = [
        "--ndjson", "--manifest", "--lms-pubkey-hex", "--target-theorem", "--artifact-def",
        "--artifact-len", "--candidate-ssa-blake3", "--artifact-blake3",
        "--expected-prop-merkle", "--obligation-sexp", "--ssa", "--prog-def",
        "--entry-pre-def", "--spec-def", "--spec-ast-blake3", "--lean-bin", "--timeout-ms", "--nonvacuous-theorem",
    ];
    let bool_flags = ["--live-replay", "--artifact-chunked", "--require-spec-verified"];
    let mut seen_bools = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx + 1 >= rest.len() {
                return Err(werr("E_USAGE", format!("verify-option-b-export: flag `{tok}` requires a value")));
            }
            idx += 2;
        } else if bool_flags.contains(&tok) {
            if !seen_bools.insert(tok) {
                return Err(werr("E_USAGE", format!("verify-option-b-export: duplicate flag `{tok}`")));
            }
            idx += 1;
        } else {
            return Err(werr("E_USAGE", format!("verify-option-b-export: unknown argument `{tok}`")));
        }
    }
    let opt = |flag: &str| cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message));
    let req = |flag: &str| {
        opt(flag)?.ok_or_else(|| werr("E_USAGE", format!("verify-option-b-export requires {flag} <VALUE>")))
    };
    let read_text = |p: &str, lbl: &str| {
        fs::read_to_string(p).map_err(|e| werr("E_IO", format!("failed reading {lbl} `{p}`: {e}")))
    };
    let read_bytes = |p: &str, lbl: &str| {
        fs::read(p).map_err(|e| werr("E_IO", format!("failed reading {lbl} `{p}`: {e}")))
    };
    let raw_ndjson = read_bytes(&req("--ndjson")?, "ndjson")?;
    let raw_manifest = read_text(&req("--manifest")?, "manifest")?;
    let pubkey = crate::parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?;
    let target_theorem = req("--target-theorem")?;
    let artifact_def = req("--artifact-def")?;
    let artifact_len_u64 = parse_opt_u64_checked(rest, "--artifact-len")
        .map_err(|e| werr("E_USAGE", e.message))?
        .ok_or_else(|| werr("E_USAGE", "verify-option-b-export requires --artifact-len <VALUE>"))?;
    let artifact_len = usize::try_from(artifact_len_u64)
        .map_err(|_| werr("E_USAGE", "--artifact-len exceeds usize"))?;
    let artifact_chunked = cli_has_flag(rest, "--artifact-chunked");
    let candidate_ssa = req("--candidate-ssa-blake3")?;
    let artifact_b3 = req("--artifact-blake3")?;
    let expected_prop_merkle = opt("--expected-prop-merkle")?;
    let obligation_sexp = match opt("--obligation-sexp")? { Some(p) => Some(read_text(&p, "obligation-sexp")?), None => None };
    let ssa_source = match opt("--ssa")? { Some(p) => Some(read_text(&p, "ssa")?), None => None };
    let prog_def = opt("--prog-def")?;
    let entry_pre_def = opt("--entry-pre-def")?;
    let spec_def = opt("--spec-def")?;
    let spec_ast_b3 = opt("--spec-ast-blake3")?;
    let require_spec_verified = cli_has_flag(rest, "--require-spec-verified");
    let lean_bin = opt("--lean-bin")?.map(PathBuf::from).unwrap_or_else(|| resolve_default_lean_bin(tc_env));
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let replay_cfg = cli_has_flag(rest, "--live-replay").then_some(super::LiveReplayConfig { lean_bin, timeout_ms });
    let request = super::OptionBStandaloneRequest {
        raw_ndjson: &raw_ndjson,
        manifest_json: &raw_manifest,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: &target_theorem,
        artifact_def_name: &artifact_def,
        artifact_len,
        artifact_chunked,
        expected_candidate_ssa_blake3: &candidate_ssa,
        expected_artifact_blake3: &artifact_b3,
        expected_prop_merkle_blake3: expected_prop_merkle.as_deref(),
        obligation_sexp: obligation_sexp.as_deref(),
        ssa_source: ssa_source.as_deref(),
        prog_def_name: prog_def.as_deref(),
        entry_pre_def_name: entry_pre_def.as_deref(),
        spec_def_name: spec_def.as_deref(),
        spec_ast_blake3: spec_ast_b3.as_deref(),
        require_spec_verified,
        live_replay: replay_cfg.as_ref(),
    };
    if let Some(name) = opt("--nonvacuous-theorem")? {
        serde_json::to_value(super::certify_store_world_export(&request, &name)?)
    } else {
        serde_json::to_value(super::verify_option_b_export_standalone(&request)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("JSON serialize failed: {e}")))
}
