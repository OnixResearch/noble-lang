#![forbid(unsafe_code)]

#[path = "bin/noble_synth_check.rs"]
mod noble_synth_check;

use std::io::Read as _;
use std::path::PathBuf;

use noble_lower::aarch64_lower::{
    emit_builtin_aarch64_kernel, lower_nssa_to_aarch64, BuiltinAarch64Kernel,
};
use noble_lower::affine_check::{
    audit_lowered_llvm_provenance, check_noble_buffer_linearity, AffineProofCertificate,
};
use noble_lower::avx2_emit::{
    run_emit_avx2_pcc, run_emit_avx512_pcc, run_emit_resp_index_pcc, EmitAvx2PccArgs,
    EmitAvx512PccArgs, EmitRespIndexPccArgs,
};
use noble_lower::build_ffi::{run_build_ffi, BuildFfiArgs};
use noble_lower::literal_find_avx2::{run_emit_literal_find_avx2, EmitLiteralFindAvx2Args};
use noble_pcc::cli::{cli_has_flag, try_dispatch_pcc_cli};

fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i + 1).cloned();
        }
        i += 1;
    }
    None
}

fn cli_nonempty_val(args: &[String], flag: &str) -> Option<String> {
    cli_arg_val(args, flag).filter(|v| !v.trim().is_empty() && !v.starts_with("--"))
}

fn cli_nonempty_path(args: &[String], flag: &str) -> Option<PathBuf> {
    cli_nonempty_val(args, flag).map(PathBuf::from)
}

fn cli_nonempty_ssa_path(args: &[String]) -> Option<PathBuf> {
    cli_nonempty_val(args, "--ssa")
        .or_else(|| cli_nonempty_val(args, "--nssa"))
        .map(PathBuf::from)
}

fn matches_flag(arg: &str, flag: &str) -> bool {
    arg == flag || arg.strip_prefix(flag).is_some_and(|s| s.starts_with('='))
}

fn parse_single_flag_once<T>(
    args: &[String],
    idx: &mut usize,
    flag: &str,
    slot: &mut Option<T>,
    convert: impl FnOnce(String) -> T,
) {
    if let Err(e) = parse_flag_value_strict(args, idx, flag)
        .and_then(|v| set_single_flag_once(slot, flag, convert(v)))
    {
        emit_subcmd_error("E_USAGE", &e, 2);
    }
}

struct CommonReportFlags {
    repo_root: Option<PathBuf>,
    out_path: Option<PathBuf>,
    as_json: bool,
}

fn parse_common_report_flags(
    rest: &[String],
    subcmd: &str,
    allow_repo_root: bool,
) -> Option<CommonReportFlags> {
    let opts = if allow_repo_root {
        "[--repo-root <DIR>] [--json] [--out <FILE>]"
    } else {
        "[--json] [--out <FILE>]"
    };
    let mut repo_root: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if arg == "--help" || arg == "-h" {
            println!("Usage: noble-lower {subcmd} {opts}");
            return None;
        } else if arg == "--json" {
            as_json = true;
            i += 1;
        } else if allow_repo_root && matches_flag(arg, "--repo-root") {
            let v = parse_flag_value_strict(rest, &mut i, "--repo-root")
                .unwrap_or_else(|e| emit_subcmd_error("E_USAGE", &e, 2));
            repo_root = Some(PathBuf::from(v));
        } else if matches_flag(arg, "--out") {
            let v = parse_flag_value_strict(rest, &mut i, "--out")
                .unwrap_or_else(|e| emit_subcmd_error("E_USAGE", &e, 2));
            out_path = Some(PathBuf::from(v));
        } else {
            emit_subcmd_error(
                "E_USAGE",
                &format!("unknown argument `{arg}` for {subcmd} (expected {opts})"),
                2,
            );
        }
    }
    Some(CommonReportFlags {
        repo_root,
        out_path,
        as_json,
    })
}

fn write_opt_strict_or_exit(path: Option<&std::path::Path>, bytes: &[u8]) {
    if let Some(p) = path {
        if let Err(e) = write_out_file_strict(p, bytes) {
            emit_subcmd_error("E_IO", &e, 1);
        }
    }
}

fn serialize_and_write_strict<T: Serialize>(
    value: &T,
    out_path: Option<&std::path::Path>,
) -> String {
    let pretty = serde_json::to_string_pretty(value)
        .unwrap_or_else(|e| emit_subcmd_error("E_SERIALIZE", &e.to_string(), 1));
    write_opt_strict_or_exit(out_path, pretty.as_bytes());
    pretty
}

fn exit_json_coded_error(
    code: impl AsRef<str>,
    error: impl std::fmt::Display,
    exit_code: i32,
) -> ! {
    println!(
        "{}",
        serde_json::json!({
            "status": "error",
            "code": code.as_ref(),
            "error": error.to_string(),
        })
    );
    std::process::exit(exit_code);
}

fn exit_json_plain_error(error: impl std::fmt::Display, exit_code: i32) -> ! {
    println!(
        "{}",
        serde_json::json!({ "status": "error", "error": error.to_string() })
    );
    std::process::exit(exit_code);
}

fn exit_flagged_json_error(
    flag_key: &str,
    status: &str,
    error_code: &str,
    error: impl std::fmt::Display,
    pretty: bool,
    exit_code: i32,
) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert(
        "status".to_string(),
        serde_json::Value::String(status.to_string()),
    );
    obj.insert(flag_key.to_string(), serde_json::Value::Bool(false));
    obj.insert(
        "error_code".to_string(),
        serde_json::Value::String(error_code.to_string()),
    );
    obj.insert(
        "error".to_string(),
        serde_json::Value::String(error.to_string()),
    );
    let val = serde_json::Value::Object(obj);
    if pretty {
        println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
    } else {
        println!("{val}");
    }
    std::process::exit(exit_code);
}

fn exit_a64_error(status: &str, code: &str, error: impl std::fmt::Display, exit_code: i32) -> ! {
    println!(
        "{}",
        serde_json::json!({
            "status": status,
            "compiler_trust_role": "untrusted",
            "error_code": code,
            "error": error.to_string(),
        })
    );
    std::process::exit(exit_code);
}

fn read_string_or_coded_exit(path: &std::path::Path, io_code: &str, verb: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| {
        exit_json_coded_error(io_code, format!("{verb} {}: {e}", path.display()), 1)
    })
}

fn format_json_lossy<T: Serialize>(val: &T, pretty: bool) -> String {
    if pretty {
        serde_json::to_string_pretty(val).unwrap_or_default()
    } else {
        serde_json::to_string(val).unwrap_or_default()
    }
}

fn require_coded_usage(cond: bool, error: &str) {
    if !cond {
        exit_json_coded_error("E_USAGE", error, 2);
    }
}

fn load_sw_callee_store_opt(path: Option<&std::path::Path>) -> Option<StoreWorldCalleeStore> {
    path.map(|p| {
        StoreWorldCalleeStore::load_from_path(p)
            .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1))
    })
}

fn write_file_or_coded_exit(
    path: &std::path::Path,
    bytes: &[u8],
    create_parents: bool,
    io_code: &str,
    verb: &str,
) {
    if create_parents {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = std::fs::create_dir_all(parent);
            }
        }
    }
    std::fs::write(path, bytes).unwrap_or_else(|e| {
        exit_json_coded_error(io_code, format!("{verb} {}: {e}", path.display()), 1)
    });
}

fn write_opt_file_or_coded_exit(path: Option<&std::path::Path>, bytes: &[u8], io_code: &str) {
    if let Some(p) = path {
        write_file_or_coded_exit(p, bytes, true, io_code, "failed writing");
    }
}

fn write_opt_json_or_coded_exit<T: Serialize>(
    path: Option<&std::path::Path>,
    val: &T,
    pretty: bool,
    io_code: &str,
) {
    if let Some(p) = path {
        let json = format_json_lossy(val, pretty);
        write_file_or_coded_exit(p, json.as_bytes(), true, io_code, "failed writing");
    }
}

fn write_a64_opt_file(path: Option<&std::path::Path>, bytes: &[u8]) {
    let Some(p) = path else {
        return;
    };
    std::fs::write(p, bytes).unwrap_or_else(|err| {
        exit_a64_error(
            "error",
            "E_A64_LOWER_IO",
            format!("failed to write `{}`: {err}", p.display()),
            1,
        )
    });
}

fn read_stdin_or_plain_exit() -> String {
    let mut buf = String::new();
    if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
        exit_json_plain_error(e, 2);
    }
    buf
}

fn req_positional_path(rest: &[String], usage_err: &str) -> PathBuf {
    rest.first()
        .filter(|s| !s.starts_with("--"))
        .map(PathBuf::from)
        .unwrap_or_else(|| exit_json_plain_error(usage_err, 2))
}

fn req_plain_flag(rest: &[String], flag: &str, usage_err: &str) -> String {
    cli_arg_val(rest, flag).unwrap_or_else(|| exit_json_plain_error(usage_err, 2))
}

fn parse_opt_u32_flag(rest: &[String], flag: &str) -> Option<u32> {
    cli_arg_val(rest, flag).map(|raw| {
        raw.parse::<u32>().unwrap_or_else(|e| {
            exit_json_coded_error("E_USAGE", format!("invalid {flag} `{raw}`: {e}"), 2)
        })
    })
}

fn resolve_tool_bin(rest: &[String], flag: &str, env_var: &str, default: &str) -> PathBuf {
    PathBuf::from(
        cli_arg_val(rest, flag)
            .or_else(|| std::env::var(env_var).ok())
            .unwrap_or_else(|| default.to_string()),
    )
}

fn emit_json_or_plain_exit<T: Serialize>(res: Result<T, String>, pretty: bool) {
    match res {
        Ok(val) => println!("{}", format_json_lossy(&val, pretty)),
        Err(e) => exit_json_plain_error(e, 1),
    }
}

fn exit_flagged_err_parts<E>(
    flag_key: &str,
    pretty: bool,
    exit_code: i32,
    err: &E,
    parts: impl FnOnce(&E) -> (&str, &str),
) -> ! {
    let (code, msg) = parts(err);
    exit_flagged_json_error(flag_key, "rejected", code, msg, pretty, exit_code)
}

fn emit_flagged_result<T: Serialize, E>(
    res: Result<T, E>,
    flag_key: &str,
    parts: impl FnOnce(&E) -> (&str, &str),
) {
    match res {
        Ok(receipt) => println!("{}", format_json_lossy(&receipt, true)),
        Err(err) => exit_flagged_err_parts(flag_key, true, 1, &err, parts),
    }
}

fn parse_opt_built_flag<T, E>(
    rest: &[String],
    flags: &[&str],
    default: T,
    parse: impl FnOnce(&str) -> Result<T, E>,
    err_parts: impl FnOnce(&E) -> (&str, &str),
) -> T {
    match flags.iter().find_map(|f| cli_arg_val(rest, f)) {
        Some(raw) => parse(&raw)
            .unwrap_or_else(|err| exit_flagged_err_parts("built", false, 2, &err, err_parts)),
        None => default,
    }
}

fn require_built(cond: bool, error_code: &str, error: &str) {
    if !cond {
        exit_flagged_json_error("built", "error", error_code, error, false, 2);
    }
}

fn run_emit_pcc_cli<R: Serialize, E>(
    subcmd: &str,
    rest: &[String],
    run: impl FnOnce(PathBuf, String, PathBuf) -> Result<R, E>,
    err_parts: impl FnOnce(&E) -> (&str, &str),
) {
    let ssa_path = cli_nonempty_path(rest, "--ssa").unwrap_or_else(|| {
        exit_flagged_json_error(
            "compiled",
            "error",
            "E_USAGE",
            format!("{subcmd} requires --ssa <PATH> --fn <FN_NAME> --out-elf <PATH>"),
            false,
            2,
        )
    });
    let fn_name = cli_nonempty_val(rest, "--fn").unwrap_or_else(|| {
        exit_flagged_json_error(
            "compiled",
            "error",
            "E_USAGE",
            format!("{subcmd} requires --fn <FN_NAME>"),
            false,
            2,
        )
    });
    let out_elf_path = cli_nonempty_path(rest, "--out-elf").unwrap_or_else(|| {
        exit_flagged_json_error(
            "compiled",
            "error",
            "E_USAGE",
            format!("{subcmd} requires --out-elf <PATH>"),
            false,
            2,
        )
    });
    emit_flagged_result(run(ssa_path, fn_name, out_elf_path), "compiled", err_parts);
}
use noble_isa_lap::x86_typed::decode_stream_regalloc;
use noble_lower::crossover_search::{
    default_budget_ms, default_fn_name, default_max_depth, default_max_heap, default_max_nodes,
    default_ops, run_crossover_search, CrossoverSearchRequest, SearchMode, SearchPrior,
};
use noble_lower::emit_kernels::{
    run_emit_bytes_eq_pcc, run_emit_fnv1a_pcc, run_emit_rfc1071_cksum_pcc, EmitBytesEqPccArgs,
    EmitFnv1aPccArgs, EmitRfc1071CksumPccArgs,
};
use noble_lower::flat_dag_bridge::DEFAULT_NFD1_EXPORT_NAME;
use noble_lower::lower_noble_native::{
    lower_noble_module_to_native_llvm, lower_noble_to_native_llvm_with_buffers, parse_noble_module,
    run_build_nssa, BuildNssaArgs,
};
use noble_lower::multi_target_npkg::{
    assemble_nfat_v3_slices, lower_nfd1_to_multi_target_npkg_v3_with_export,
    lower_nssa_to_multi_target_npkg_v3, verify_multi_target_bundle, MultiTargetNpkgBundle,
    MultiTargetSlice, MultiTargetSliceKind, RtlVerilogMetadata, MULTI_TARGET_NFAT_VERSION,
};
use noble_lower::nssa_call_emit::{compile_and_link_scalar_call, linked_text_hex_diagnostic};
use noble_lower::nssa_call_ir::{
    eval_scalar_call_fn, hex_to_bytes, parse_nssa_call_fn_with_contract_impls, CalleeRegistry,
};
use noble_lower::nssa_fast_codegen::compile_store_world_fast_with_tv;
use noble_lower::nssa_merkle::hash_nssa_source;
use noble_lower::nssa_module::lower_nssa_module_to_llvm;
use noble_lower::opt_path_groupoid::{
    HomotopyPathArchive, OptNodeId, OptPath, OptPathGroupoidReceipt, OptStepKind, PathCost,
    VerifiedOptEdge,
};
use noble_lower::pure_noble_os::{
    run_build_pure_noble_os, run_build_pure_noble_os_r5_composed, run_build_pure_noble_os_r5_hw,
    BuildPureNobleOsArgs,
};
use noble_lower::rep_transport_rsi::{
    compile_and_verify_rep_transport_pair, run_all_rep_transport_rsi_pairs, RepEquivWitness,
    RepKind,
};
use noble_lower::self_evolving_passes::{
    load_default_evolution_corpus, run_self_evolving_pass_campaign,
    validate_candidate_with_self_tv, validate_fast_tv_bundle_with_self_tv, CompilerPassCandidate,
    CompilerPassSpec, PeepholePassRule, RegAllocStrategy, SelfTvValidatorSuite,
};
use noble_lower::ssa_surface::lower_noble_ssa_to_native_llvm;
use noble_lower::store_world_emit::{
    compile_store_world_program, compile_store_world_ssa_to_linked_elf,
    compile_store_world_ssa_with_link_inputs, compile_store_world_ssa_with_sw_store,
    store_world_text_hex_diagnostic, StoreWorldCalleeStore, StoreWorldProgramKind,
};
use noble_lower::store_world_regalloc::{
    build_regalloc_cli_output, build_regalloc_linked_cli_output, compile_store_world_regalloc,
    compile_store_world_regalloc_ssa_with_link_table, compile_store_world_regalloc_ssa_with_store,
    compile_store_world_ssa_regalloc, load_sw_link_input_table_from_path,
    optimize_regalloc_text_with_rewrite_trace, RegallocCalleeAbiKind, RegallocCliOutputs,
    RegallocEmitMode,
};
use noble_lower::store_world_superopt::{
    build_superopt_cli_output, compile_store_world_ssa_superopt, compile_store_world_superopt,
    SuperoptCliOutputs,
};
use noble_lower::unikernel::{
    parse_ipv4_octets, run_build_noble_os, run_build_unikernel, BuildNobleOsArgs,
    BuildUnikernelArgs, NobleOsVmmTarget, UnikernelDiagnosticMode, UnikernelMode,
    DEFAULT_BYTES_EQ_FN, DEFAULT_CKSUM_FN, DEFAULT_CLANG_BIN, DEFAULT_FNV1A_FN, DEFAULT_GATEWAY_IP,
    DEFAULT_GUEST_IP, DEFAULT_K1_FN, DEFAULT_K5_FN, DEFAULT_LLD_BIN, DEFAULT_RESP_CMD_ROUTER_FN,
    DEFAULT_RESP_INDEX_FN, DEFAULT_VIRTIO_CONSUME_FN, DEFAULT_VIRTIO_RECYCLE_FN,
    DEFAULT_VIRTIO_TX_RECLAIM_FN, DEFAULT_VIRTIO_TX_SUBMIT_FN,
};
use noble_lower::verify_elf::{verify_elf_file_with_expectations, VerifyElfExpectations};
use noble_ssa::identity::VerificationTier;
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, MAX_STORE_WORLD_SSA_BYTES};
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, ReadRegularFileError,
};
use noble_store_core::local_disk::write_file_atomic_nofollow;
use noble_verify_ext::flat_ssa_dag::MAX_FLAT_DAG_BYTES;
use serde::{Deserialize, Serialize};

#[derive(Deserialize)]
struct CrossoverSearchPayload {
    #[serde(default)]
    request: Option<CrossoverSearchRequest>,
    #[serde(default = "default_fn_name")]
    fn_name: String,
    #[serde(default)]
    param_names: Vec<String>,
    #[serde(default)]
    test_inputs: Vec<Vec<i64>>,
    #[serde(default)]
    expected_outputs: Vec<i64>,
    #[serde(default)]
    constants: Vec<i64>,
    #[serde(default)]
    ops: Option<Vec<String>>,
    #[serde(default)]
    search_mode: Option<SearchMode>,
    #[serde(default)]
    budget_ms: Option<u64>,
    #[serde(default)]
    max_nodes: Option<usize>,
    #[serde(default)]
    max_depth: Option<usize>,
    #[serde(default)]
    max_heap: Option<usize>,
    #[serde(default)]
    prior: Option<SearchPrior>,
}

#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case")]
enum LowerRequest {
    LowerNobleNative {
        fn_name: String,
        #[serde(default)]
        num_buffers: usize,
        num_inputs: usize,
        noble_source: String,
    },
    LowerNobleModule {
        entry_name: String,
        noble_source: String,
    },
    LowerNobleSsa {
        ssa_source: String,
    },
    LowerNssaModule {
        nssa_source: String,
        entry_name: String,
        #[serde(default = "default_nssa_filename")]
        source_filename: String,
        #[serde(default = "default_nssa_dir")]
        source_dir: String,
        #[serde(default)]
        debug_dwarf: bool,
    },
    MerkleHash {
        nssa_source: String,
    },
    CheckAffineLinearity {
        fn_name: String,
        num_buffers: usize,
        num_inputs: usize,
        noble_source: String,
    },
    AuditLlvmProvenance {
        llvm_ir: String,
        #[serde(default)]
        upstream_cert: Option<AffineProofCertificate>,
    },
    VerifyElf {
        path: String,
        #[serde(default)]
        expected_cert: Option<String>,
        #[serde(default)]
        expected_exec_hash: Option<String>,
    },
    CrossoverSearch(Box<CrossoverSearchPayload>),
}

fn default_nssa_filename() -> String {
    "module.nssa".to_string()
}

fn default_nssa_dir() -> String {
    ".".to_string()
}

fn parse_contract_impl_flags(
    rest: &[String],
) -> Result<std::collections::BTreeMap<String, String>, String> {
    let mut map = std::collections::BTreeMap::new();
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        let spec_opt = if arg == "--contract-impl" {
            let val = rest
                .get(i + 1)
                .ok_or_else(|| "--contract-impl requires <contract>=<impl>".to_string())?;
            i += 2;
            Some(val.as_str())
        } else if let Some(val) = arg.strip_prefix("--contract-impl=") {
            i += 1;
            Some(val)
        } else {
            i += 1;
            None
        };
        if let Some(spec) = spec_opt {
            let (contract_key, impl_val) = spec.split_once('=').ok_or_else(|| {
                format!("invalid --contract-impl `{spec}` (expected <contract_name_or_blake3>=<impl_name_or_blake3>)")
            })?;
            if contract_key.trim().is_empty() || impl_val.trim().is_empty() {
                return Err(format!(
                    "invalid --contract-impl `{spec}`: both contract and impl must be non-empty"
                ));
            }
            map.insert(contract_key.trim().to_string(), impl_val.trim().to_string());
        }
    }
    Ok(map)
}

fn dispatch(req: LowerRequest) -> Result<serde_json::Value, String> {
    match req {
        LowerRequest::LowerNobleNative {
            fn_name,
            num_buffers,
            num_inputs,
            noble_source,
        } => {
            let art = lower_noble_to_native_llvm_with_buffers(
                &fn_name,
                num_buffers,
                num_inputs,
                &noble_source,
            )?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNobleModule {
            entry_name,
            noble_source,
        } => {
            let defs = parse_noble_module(&noble_source)?;
            let art = lower_noble_module_to_native_llvm(&defs, &entry_name)?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNobleSsa { ssa_source } => {
            let art = lower_noble_ssa_to_native_llvm(&ssa_source)?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::LowerNssaModule {
            nssa_source,
            entry_name,
            source_filename,
            source_dir,
            debug_dwarf,
        } => {
            let art = lower_nssa_module_to_llvm(
                &nssa_source,
                &entry_name,
                &source_filename,
                &source_dir,
                debug_dwarf,
            )?;
            serde_json::to_value(art).map_err(|e| e.to_string())
        }
        LowerRequest::MerkleHash { nssa_source } => {
            let report = hash_nssa_source(&nssa_source)?;
            serde_json::to_value(report).map_err(|e| e.to_string())
        }
        LowerRequest::CheckAffineLinearity {
            fn_name,
            num_buffers,
            num_inputs,
            noble_source,
        } => {
            let cert =
                check_noble_buffer_linearity(&fn_name, num_buffers, num_inputs, &noble_source)?;
            serde_json::to_value(cert).map_err(|e| e.to_string())
        }
        LowerRequest::AuditLlvmProvenance {
            llvm_ir,
            upstream_cert,
        } => {
            let audit = audit_lowered_llvm_provenance(&llvm_ir, upstream_cert.as_ref())?;
            serde_json::to_value(audit).map_err(|e| e.to_string())
        }
        LowerRequest::VerifyElf {
            path,
            expected_cert,
            expected_exec_hash,
        } => {
            let expectations = VerifyElfExpectations {
                expected_cert_blake3: expected_cert,
                expected_exec_sections_blake3: expected_exec_hash,
            };
            match verify_elf_file_with_expectations(std::path::Path::new(&path), &expectations) {
                Ok(report) => serde_json::to_value(report).map_err(|e| e.to_string()),
                Err(err) => Ok(err.to_json(Some(&path))),
            }
        }
        LowerRequest::CrossoverSearch(payload) => {
            let CrossoverSearchPayload {
                request,
                fn_name,
                param_names,
                test_inputs,
                expected_outputs,
                constants,
                ops,
                search_mode,
                budget_ms,
                max_nodes,
                max_depth,
                max_heap,
                prior,
            } = *payload;
            let req = request.unwrap_or_else(|| CrossoverSearchRequest {
                fn_name,
                param_names,
                test_inputs,
                expected_outputs,
                constants,
                ops: ops.unwrap_or_else(default_ops),
                mode: search_mode.unwrap_or(SearchMode::Unguided),
                budget_ms: budget_ms.unwrap_or_else(default_budget_ms),
                max_nodes: max_nodes.unwrap_or_else(default_max_nodes),
                max_depth: max_depth.unwrap_or_else(default_max_depth),
                max_heap: max_heap.unwrap_or_else(default_max_heap),
                prior,
            });
            let res = run_crossover_search(&req)?;
            serde_json::to_value(res).map_err(|e| e.to_string())
        }
    }
}

const DEFAULT_MULTI_TARGET_NSSA_FALLBACK: &str =
    include_str!("../../../kernels/fleet/rising_tide_promotion_gate.nssa");

#[derive(Serialize)]
struct PackMultiTargetSliceSummary {
    target: MultiTargetSliceKind,
    target_tag: String,
    abi_name: String,
    spec_id: String,
    fn_name: String,
    verification_tier: VerificationTier,
    residual_assumptions: Vec<String>,
    payload_len: usize,
    payload_blake3: String,
    slice_blake3: String,
    static_stack_bound_bytes: usize,
    instruction_or_op_count: usize,
    lap_roundtrip_verified: bool,
    rtl_metadata: Option<RtlVerilogMetadata>,
}

#[derive(Serialize)]
struct PackMultiTargetCliReport {
    schema: String,
    compiler_trust_role: String,
    independent_kernel_verified: bool,
    execution_admitted: bool,
    input_kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    nfd1_path: Option<String>,
    fn_name: String,
    arity: usize,
    spec_id: String,
    spec_sem_id: String,
    nssa_source_blake3: String,
    slice_count: usize,
    targets: Vec<String>,
    nfat_magic: String,
    nfat_version: u16,
    nfat_bytes_len: usize,
    nfat_blake3: String,
    bundle_blake3: String,
    slices: Vec<PackMultiTargetSliceSummary>,
}

enum PackMultiTargetInput {
    Nfd1 {
        path: PathBuf,
        fn_name: String,
    },
    Nssa {
        path: Option<PathBuf>,
        repo_root: Option<PathBuf>,
    },
}

fn noble_lower_usage_text() -> &'static str {
    "noble-lower 0.1.0 — Untrusted Noble SSA compiler, superoptimizer, RSI/HoTT & multi-ISA CLI

USAGE:
  noble-lower <SUBCOMMAND> [OPTIONS]
  noble-lower --help | -h | --version

RSI, HoTT & MULTI-ISA SUBCOMMANDS:
  evolve-passes [--repo-root <DIR>] [--json] [--out <FILE>]
      Run RSI Loop #2 self-evolving compiler pass campaign gated by self-hosted
      kernels/verify/tv_*.nssa validators over the real Noble corpus
      (emits noble.self-evolving-passes.v1, execution_admitted: false).

  rep-transport-rsi [--json] [--out <FILE>]
      Run HoTT Idea #1 representation-changing RSI across all 3 bijective .nssa
      pairs (AosToSoaPair64, Unpacked2xU32ToPackedU64, PlainToXorMasked64),
      verifying >= 1,024 bijectivity vectors each and StoreWorld SSA univalent
      commutation (emits noble.rep-transport-rsi.v1, execution_admitted: false).

  opt-path-groupoid [--repo-root <DIR>] [--json] [--out <FILE>]
      Run HoTT Idea #2 proof-relevant OptPath groupoid over real tv_*.nssa and
      RepEquivWitness trajectories, deduplicating homotopic paths to Pareto
      winners (emits noble.opt-path-groupoid.v1, execution_admitted: false).

  pack-multi-target [--ssa <FILE.nssa> | --nfd1 <FILE.nfd1>] [--fn-name <NAME>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>]
  publish-store --store-dir <DIR> --npkg <FILE> [--verify-roundtrip] [--json]
      Lower a canonical .nssa or store-native .nfd1 flat DAG kernel across
      x86_64, aarch64, riscv64, wasm32, and clocked RTL Verilog under one
      shared spec_id, verify the multi-target bundle, and assemble NFAT v3
      slices (execution_admitted: false).

CORE LOWERING & BUILD SUBCOMMANDS:
  compile-store-world | compile-store-world-regalloc | compile-store-world-superopt
  compile-aarch64 | compile-wasm | build-native | build-ffi | build-nssa
  build-unikernel | build-noble-os | build-pure-noble-os | propagate-hash
  merkle-hash | check | lsp | synth-check-nvme | crossover-search
  --request <JSON_FILE> (or JSON request on stdin)"
}

fn emit_subcmd_error(code: &str, error: &str, exit_code: i32) -> ! {
    eprintln!(
        "{}",
        serde_json::json!({
            "status": "error",
            "code": code,
            "error": error,
        })
    );
    std::process::exit(exit_code);
}

fn parse_flag_value_strict(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    let raw = args
        .get(*idx)
        .ok_or_else(|| format!("{flag} missing argument"))?;
    let val = if raw == flag {
        let next = args
            .get(*idx + 1)
            .ok_or_else(|| format!("{flag} requires a value"))?;
        *idx += 2;
        next.as_str()
    } else if let Some(stripped) = raw.strip_prefix(&format!("{flag}=")) {
        *idx += 1;
        stripped
    } else {
        return Err(format!("unexpected flag `{raw}` while parsing `{flag}`"));
    };
    if val.trim().is_empty() || val.starts_with('-') {
        return Err(format!(
            "invalid value `{val}` for {flag}: expected a non-empty non-flag argument"
        ));
    }
    Ok(val.to_string())
}

fn write_out_file_strict(path: &std::path::Path, bytes: &[u8]) -> Result<(), String> {
    if path.as_os_str().is_empty() {
        return Err("output path must not be empty".to_string());
    }
    let resolved = resolve_out_dir_path(path)
        .map_err(|e| format!("invalid output path `{}`: {e}", path.display()))?;
    let parent = resolved.parent().ok_or_else(|| {
        format!(
            "output path `{}` has no parent directory",
            resolved.display()
        )
    })?;
    verify_existing_dir_no_symlinks(parent).map_err(|e| {
        format!(
            "invalid output parent directory `{}`: {e}",
            parent.display()
        )
    })?;
    reject_symlink_in_path(&resolved, true)
        .map_err(|e| format!("symlink rejected for output path `{}`: {e}", path.display()))?;
    match std::fs::symlink_metadata(&resolved) {
        Ok(meta) if meta.is_dir() => {
            return Err(format!(
                "output path `{}` is a directory, not a file",
                path.display()
            ));
        }
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!(
                "output path `{}` is a symlink (rejected fail-closed)",
                path.display()
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("failed inspecting `{}`: {e}", path.display()));
        }
    }
    write_file_atomic_nofollow(&resolved, bytes)
        .map_err(|e| format!("failed atomically writing `{}`: {e}", path.display()))
}

fn has_tv_suite_root(dir: &std::path::Path) -> bool {
    dir.join("kernels/verify/tv_peephole_equiv.nssa").is_file()
        && dir.join("kernels/verify/tv_cfg_regalloc.nssa").is_file()
}

fn find_tv_suite_ancestor(start: &std::path::Path) -> Option<PathBuf> {
    start
        .ancestors()
        .find(|anc| has_tv_suite_root(anc))
        .map(std::path::Path::to_path_buf)
}

fn resolve_repo_root_for_cli(explicit: Option<PathBuf>) -> Result<PathBuf, String> {
    if let Some(dir) = explicit {
        if !dir.is_dir() {
            return Err(format!(
                "--repo-root `{}` is not an existing directory",
                dir.display()
            ));
        }
        return Ok(dir);
    }
    for candidate in [std::env::current_dir(), std::env::current_exe()] {
        if let Ok(path) = candidate {
            if let Some(root) = find_tv_suite_ancestor(&path) {
                return Ok(root);
            }
        }
    }
    if let Some(manifest_root) = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(std::path::Path::parent)
    {
        if has_tv_suite_root(manifest_root) {
            return Ok(manifest_root.to_path_buf());
        }
    }
    Err(concat!(
        "unable to locate Noble repository root containing kernels/verify/tv_*.nssa; ",
        "pass --repo-root <DIR>"
    )
    .to_string())
}

fn count_decoded_x86_insts(bytes: &[u8]) -> usize {
    decode_stream_regalloc(bytes)
        .map(|v| v.len())
        .unwrap_or_else(|_| (bytes.len() / 4).max(1))
}

fn run_evolve_passes_cli(rest: &[String]) {
    let Some(flags) = parse_common_report_flags(rest, "evolve-passes", true) else {
        return;
    };

    let repo_root = resolve_repo_root_for_cli(flags.repo_root)
        .unwrap_or_else(|e| emit_subcmd_error("E_EVOLVE_REPO_ROOT", &e, 1));
    let suite = SelfTvValidatorSuite::load_from_repo_root(&repo_root)
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
    let corpus = load_default_evolution_corpus(&repo_root)
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
    let output = run_self_evolving_pass_campaign(&suite, &corpus)
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
    output
        .receipt
        .verify_receipt_blake3()
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));

    let pretty = serialize_and_write_strict(&output.receipt, flags.out_path.as_deref());
    if flags.as_json {
        println!("{pretty}");
    } else {
        let r = &output.receipt;
        println!(
            concat!(
                "evolve-passes (schema={}, trust_role={}, execution_admitted={})\n",
                "  corpus_kernels: {}\n",
                "  text_bytes: {}B -> {}B (saved {:+}B / {:.2}%)\n",
                "  inst_count: {} -> {} (saved {:+})\n",
                "  mutants_killed: {}/{} ({:.1}%)\n",
                "  pareto_entries: {}\n",
                "  receipt_blake3: {}"
            ),
            r.schema,
            r.trust_role,
            r.execution_admitted,
            r.corpus_count,
            r.baseline_total_text_bytes,
            r.evolved_total_text_bytes,
            r.total_text_bytes_saved,
            r.total_text_reduction_pct,
            r.baseline_total_insts,
            r.evolved_total_insts,
            r.total_insts_saved,
            r.mutants_killed,
            r.mutants_tested,
            r.mutant_kill_rate_pct,
            r.pareto_archive.entries().len(),
            r.receipt_blake3,
        );
    }
}

fn run_rep_transport_rsi_cli(rest: &[String]) {
    let Some(flags) = parse_common_report_flags(rest, "rep-transport-rsi", false) else {
        return;
    };

    let (receipt, _compiled_pairs) =
        run_all_rep_transport_rsi_pairs(2_048, 128, 0x517C_C1B7_2722_0A95)
            .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
    receipt
        .verify_receipt_blake3()
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));

    let pretty = serialize_and_write_strict(&receipt, flags.out_path.as_deref());
    if flags.as_json {
        println!("{pretty}");
    } else {
        println!(
            concat!(
                "rep-transport-rsi (schema={}, trust_role={}, execution_admitted={})\n",
                "  pairs: {}\n",
                "  code_bytes: {}B -> {}B (saved {:+}B)\n",
                "  insn_count: {} -> {} (saved {:+})\n",
                "  bijectivity_vectors_checked: {}\n",
                "  ssa_commutation_vectors_checked: {}\n",
                "  receipt_blake3: {}"
            ),
            receipt.schema,
            receipt.trust_role,
            receipt.execution_admitted,
            receipt.pairs.len(),
            receipt.total_baseline_code_bytes,
            receipt.total_transformed_code_bytes,
            receipt.total_code_bytes_saved,
            receipt.total_baseline_insn_count,
            receipt.total_transformed_insn_count,
            receipt.total_insn_count_saved,
            receipt.total_bijectivity_vectors_checked,
            receipt.total_ssa_commutation_vectors_checked,
            receipt.receipt_blake3,
        );
        for pair in &receipt.pairs {
            println!(
                "  - {}: {}B/{}i -> {}B/{}i (saved {:+}B/{:+}i)",
                pair.rep_kind.as_str(),
                pair.baseline_code_bytes,
                pair.baseline_insn_count,
                pair.transformed_code_bytes,
                pair.transformed_insn_count,
                pair.code_bytes_saved,
                pair.insn_count_saved,
            );
        }
    }
}

fn build_opt_path_groupoid_receipt(
    repo_root: &std::path::Path,
) -> Result<OptPathGroupoidReceipt, (String, String)> {
    let suite = SelfTvValidatorSuite::load_from_repo_root(repo_root)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let cand_ra_lin = CompilerPassCandidate::new(
        "hott_ra_linear",
        1,
        None,
        CompilerPassSpec::RegAlloc(RegAllocStrategy::LinearScanCallerFirst),
        "9-GPR linear scan regalloc",
    );
    let verdict_ra_lin = validate_candidate_with_self_tv(&suite, &cand_ra_lin)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let cand_ra_sup = CompilerPassCandidate::new(
        "hott_ra_superopt",
        1,
        None,
        CompilerPassSpec::RegAlloc(RegAllocStrategy::SuperoptPool11Gpr),
        "11-GPR leaf superopt pool",
    );
    let verdict_ra_sup = validate_candidate_with_self_tv(&suite, &cand_ra_sup)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let cand_peep = CompilerPassCandidate::new(
        "hott_peep_alg",
        1,
        None,
        CompilerPassSpec::Peephole(PeepholePassRule::AlgebraicIdentityAndStrengthReduce),
        "LAP peephole rewrite trace",
    );
    let verdict_peep = validate_candidate_with_self_tv(&suite, &cand_peep)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    // Homotopy Class 1: real `kernels/nssa2/kv_slot_commit.nssa` across 3 parallel routes.
    let kv_path = repo_root.join("kernels/nssa2/kv_slot_commit.nssa");
    let kv_src = std::fs::read_to_string(&kv_path).map_err(|e| {
        (
            "E_OPT_PATH_IO".to_string(),
            format!("failed reading {}: {e}", kv_path.display()),
        )
    })?;
    let kv_prog = parse_store_world_ssa(&kv_src, &reg)
        .map_err(|e| ("E_OPT_PATH_PARSE".to_string(), e.to_string()))?;
    let kv_spec_id = format!("spec:kv_slot_commit:{}", kv_prog.ssa_blake3());

    let kv_ra = compile_store_world_regalloc(&kv_prog)
        .map_err(|e| ("E_OPT_PATH_COMPILE".to_string(), e.to_string()))?;
    let kv_ra_insts = count_decoded_x86_insts(&kv_ra.text_bytes);
    let kv_peep = optimize_regalloc_text_with_rewrite_trace(&kv_ra.text_bytes, None)
        .map_err(|e| ("E_OPT_PATH_PEEPHOLE".to_string(), e.to_string()))?;
    let kv_peep_blake3 = blake3::hash(&kv_peep.bytes).to_hex().to_string();
    let kv_sup = compile_store_world_superopt(&kv_prog)
        .map_err(|e| ("E_OPT_PATH_SUPEROPT".to_string(), e.to_string()))?;
    let kv_sup_insts = count_decoded_x86_insts(&kv_sup.text_bytes);
    let (kv_fast, kv_fast_bundle) = compile_store_world_fast_with_tv(&kv_prog)
        .map_err(|e| ("E_OPT_PATH_FAST_TV".to_string(), e.to_string()))?;
    let kv_fast_insts = count_decoded_x86_insts(&kv_fast.text_bytes);
    let kv_fast_verdict =
        validate_fast_tv_bundle_with_self_tv(&suite, &kv_fast_bundle, &kv_fast.text_bytes)
            .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let kv_node_canon = OptNodeId::new(&kv_spec_id, "canonical_ssa", kv_prog.ssa_blake3());
    let kv_cost_canon = PathCost::new(
        kv_ra.text_len.saturating_add(32),
        kv_ra.static_stack_bound_bytes.saturating_add(16),
        kv_ra_insts.saturating_add(8),
        true,
    );
    let kv_node_ra = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_ra.text_blake3);
    let kv_cost_ra = PathCost::new(
        kv_ra.text_len,
        kv_ra.static_stack_bound_bytes,
        kv_ra_insts,
        true,
    );
    let kv_node_peep = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_peep_blake3);
    let kv_cost_peep = PathCost::new(
        kv_peep.bytes.len(),
        kv_ra.static_stack_bound_bytes,
        kv_peep.insts.len(),
        true,
    );
    let kv_node_sup = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_sup.text_blake3);
    let kv_cost_sup = PathCost::new(
        kv_sup.text_len,
        kv_sup.static_stack_bound_bytes,
        kv_sup_insts,
        true,
    );
    let kv_node_fast = OptNodeId::new(&kv_spec_id, "canonical_x86", &kv_fast.text_blake3);
    let kv_cost_fast = PathCost::new(
        kv_fast.text_len,
        kv_fast.static_stack_bound_bytes,
        kv_fast_insts,
        true,
    );

    let e_kv_ra = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:regalloc_linear",
        kv_node_canon.clone(),
        kv_node_ra.clone(),
        kv_cost_canon,
        kv_cost_ra,
        &verdict_ra_lin,
    )
    .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let e_kv_peep = VerifiedOptEdge::from_self_tv_pass_verdict(
        "kv:peephole_trace",
        kv_node_ra,
        kv_node_peep,
        kv_cost_ra,
        kv_cost_peep,
        &verdict_peep,
    )
    .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let path_kv_1a = OptPath::from_edge(e_kv_ra)
        .compose(&OptPath::from_edge(e_kv_peep))
        .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let path_kv_1b = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "kv:superopt_11gpr",
            kv_node_canon.clone(),
            kv_node_sup,
            kv_cost_canon,
            kv_cost_sup,
            &verdict_ra_sup,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    );

    let path_kv_1c = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_bundle_verdict(
            "kv:fast_codegen_tv",
            OptStepKind::RegAllocHeuristic,
            kv_node_canon,
            kv_node_fast,
            kv_cost_canon,
            kv_cost_fast,
            &kv_fast_verdict,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    );

    // Homotopy Class 2: `Unpacked2xU32ToPackedU64` crossing a representation boundary via RepEquivWitness.
    let rep_kind = RepKind::Unpacked2xU32ToPackedU64;
    let rep_witness = RepEquivWitness::verify_bijection(rep_kind, 1_024, 0xCAFE_BABE_1234_5678)
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let rep_pair =
        compile_and_verify_rep_transport_pair(rep_kind, &rep_witness, 64, 0xCAFE_BABE_1234_5678)
            .map_err(|e| (e.code.to_string(), e.to_string()))?;
    let rep_spec = rep_kind.spec_id();

    let unpacked_prog = parse_store_world_ssa(rep_kind.source_nssa(), &reg)
        .map_err(|e| ("E_OPT_PATH_PARSE".to_string(), e.to_string()))?;
    let unpacked_sup = compile_store_world_superopt(&unpacked_prog)
        .map_err(|e| ("E_OPT_PATH_SUPEROPT".to_string(), e.to_string()))?;
    let unpacked_sup_insts = count_decoded_x86_insts(&unpacked_sup.text_bytes);
    let unpacked_peep =
        optimize_regalloc_text_with_rewrite_trace(&rep_pair.baseline_text_bytes, None)
            .map_err(|e| ("E_OPT_PATH_PEEPHOLE".to_string(), e.to_string()))?;
    let unpacked_peep_blake3 = blake3::hash(&unpacked_peep.bytes).to_hex().to_string();

    let rep_node_src = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &rep_pair.summary.source_ssa_blake3,
    );
    let rep_cost_src = PathCost::new(
        rep_pair.summary.baseline_code_bytes.saturating_add(48),
        rep_pair.summary.baseline_stack_bytes.saturating_add(16),
        rep_pair.summary.baseline_insn_count.saturating_add(10),
        true,
    );
    let rep_node_ra = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &rep_pair.summary.baseline_text_blake3,
    );
    let rep_cost_ra = PathCost::new(
        rep_pair.summary.baseline_code_bytes,
        rep_pair.summary.baseline_stack_bytes,
        rep_pair.summary.baseline_insn_count,
        true,
    );
    let rep_node_peep = OptNodeId::new(rep_spec, rep_kind.source_repr_tag(), &unpacked_peep_blake3);
    let rep_cost_peep = PathCost::new(
        unpacked_peep.bytes.len(),
        rep_pair.summary.baseline_stack_bytes,
        unpacked_peep.insts.len(),
        true,
    );
    let rep_node_sup = OptNodeId::new(
        rep_spec,
        rep_kind.source_repr_tag(),
        &unpacked_sup.text_blake3,
    );
    let rep_cost_sup = PathCost::new(
        unpacked_sup.text_len,
        unpacked_sup.static_stack_bound_bytes,
        unpacked_sup_insts,
        true,
    );
    let rep_node_packed_ssa = OptNodeId::new(
        rep_spec,
        rep_kind.target_repr_tag(),
        &rep_pair.summary.target_ssa_blake3,
    );
    let rep_cost_packed_ssa = PathCost::new(
        rep_pair.summary.transformed_regalloc_code_bytes,
        rep_pair.summary.transformed_stack_bytes,
        rep_pair.summary.transformed_regalloc_insn_count,
        true,
    );
    let rep_node_packed_opt = OptNodeId::new(
        rep_spec,
        rep_kind.target_repr_tag(),
        &rep_pair.summary.transformed_text_blake3,
    );
    let rep_cost_packed_opt = PathCost::new(
        rep_pair.summary.transformed_code_bytes,
        rep_pair.summary.transformed_stack_bytes,
        rep_pair.summary.transformed_insn_count,
        true,
    );

    let path_rep_2a = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_regalloc",
            rep_node_src.clone(),
            rep_node_ra.clone(),
            rep_cost_src,
            rep_cost_ra,
            &verdict_ra_lin,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    )
    .compose(&OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_peephole",
            rep_node_ra,
            rep_node_peep,
            rep_cost_ra,
            rep_cost_peep,
            &verdict_peep,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    ))
    .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let path_rep_2b = OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:unpacked_superopt",
            rep_node_src.clone(),
            rep_node_sup,
            rep_cost_src,
            rep_cost_sup,
            &verdict_ra_sup,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    );

    let path_rep_2c = OptPath::from_edge(
        VerifiedOptEdge::from_rep_equiv_witness(
            "rep:unpacked2xu32_to_packed_u64",
            rep_node_src,
            rep_node_packed_ssa.clone(),
            rep_cost_src,
            rep_cost_packed_ssa,
            &rep_witness,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    )
    .compose(&OptPath::from_edge(
        VerifiedOptEdge::from_self_tv_pass_verdict(
            "rep:packed_superopt",
            rep_node_packed_ssa,
            rep_node_packed_opt,
            rep_cost_packed_ssa,
            rep_cost_packed_opt,
            &verdict_ra_sup,
        )
        .map_err(|e| (e.code.to_string(), e.to_string()))?,
    ))
    .map_err(|e| (e.code.to_string(), e.to_string()))?;

    let mut archive = HomotopyPathArchive::new();
    for path in [
        path_kv_1a,
        path_kv_1b,
        path_kv_1c,
        path_rep_2a,
        path_rep_2b,
        path_rep_2c,
    ] {
        archive
            .ingest_path(path)
            .map_err(|e| (e.code.to_string(), e.to_string()))?;
    }

    let receipt = archive
        .emit_receipt()
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    receipt
        .verify_receipt_blake3()
        .map_err(|e| (e.code.to_string(), e.to_string()))?;
    Ok(receipt)
}

fn run_opt_path_groupoid_cli(rest: &[String]) {
    let Some(flags) = parse_common_report_flags(rest, "opt-path-groupoid", true) else {
        return;
    };

    let repo_root = resolve_repo_root_for_cli(flags.repo_root)
        .unwrap_or_else(|e| emit_subcmd_error("E_OPT_PATH_REPO_ROOT", &e, 1));
    let receipt = build_opt_path_groupoid_receipt(&repo_root)
        .unwrap_or_else(|(code, detail)| emit_subcmd_error(&code, &detail, 1));

    let pretty = serialize_and_write_strict(&receipt, flags.out_path.as_deref());
    if flags.as_json {
        println!("{pretty}");
    } else {
        println!(
            concat!(
                "opt-path-groupoid (schema={}, trust_role={}, execution_admitted={})\n",
                "  homotopy_classes: {}\n",
                "  paths_ingested: {} (unique={}, homotopic_dedup={})\n",
                "  receipt_blake3: {}"
            ),
            receipt.schema,
            receipt.trust_role,
            receipt.execution_admitted,
            receipt.homotopy_class_count,
            receipt.total_paths_ingested,
            receipt.unique_canonical_paths,
            receipt.homotopic_paths_deduplicated,
            receipt.receipt_blake3,
        );
        for class in &receipt.classes {
            println!(
                "  - spec={} trajectories={} dedup={} winner_repr={} cost={}B/{}i/stack={}B",
                class.spec_id,
                class.trajectory_count,
                class.homotopic_dedup_count,
                class.winner.dst_repr_tag,
                class.winner.cost.code_bytes,
                class.winner.cost.insn_count,
                class.winner.cost.stack_bytes,
            );
        }
    }
}

fn set_single_flag_once<T>(slot: &mut Option<T>, flag: &str, value: T) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("duplicate `{flag}` flag is not allowed"));
    }
    *slot = Some(value);
    Ok(())
}

fn read_input_file_nofollow(
    path: &std::path::Path,
    max_bytes: usize,
) -> Result<Vec<u8>, (&'static str, String)> {
    let resolved = resolve_out_dir_path(path).map_err(|e| {
        (
            "E_MULTI_TARGET_IO",
            format!("invalid input path `{}`: {e}", path.display()),
        )
    })?;
    if let Some(parent) = resolved.parent() {
        reject_symlink_in_path(parent, false).map_err(|e| {
            (
                "E_MULTI_TARGET_IO",
                format!("symlink rejected in ancestor of `{}`: {e}", path.display()),
            )
        })?;
    }
    read_regular_file_nofollow(&resolved, max_bytes).map_err(|err| match err {
        ReadRegularFileError::SymlinkAttack(msg) => ("E_MULTI_TARGET_IO", msg),
        ReadRegularFileError::Other => (
            "E_MULTI_TARGET_IO",
            format!(
                "failed reading regular input file `{}` (must exist, be a regular non-symlink file, and be <= {max_bytes} bytes)",
                path.display()
            ),
        ),
    })
}

fn read_input_file_nofollow_utf8(
    path: &std::path::Path,
    max_bytes: usize,
) -> Result<String, (&'static str, String)> {
    let bytes = read_input_file_nofollow(path, max_bytes)?;
    String::from_utf8(bytes).map_err(|e| {
        (
            "E_MULTI_TARGET_IO",
            format!("input `{}` is not valid UTF-8: {e}", path.display()),
        )
    })
}

fn run_pack_multi_target_cli(rest: &[String]) {
    const USAGE: &str = concat!(
        "Usage: noble-lower pack-multi-target [--ssa <FILE.nssa> | --nfd1 <FILE.nfd1>] ",
        "[--fn-name <NAME>] [--repo-root <DIR>] [--out-nfat <FILE>] [--json] [--out <FILE>]"
    );
    let mut ssa_path: Option<PathBuf> = None;
    let mut nfd1_path: Option<PathBuf> = None;
    let mut fn_name_arg: Option<String> = None;
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut out_nfat_path: Option<PathBuf> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if arg == "--help" || arg == "-h" {
            println!("{USAGE}");
            return;
        } else if arg == "--json" {
            as_json = true;
            i += 1;
        } else if matches_flag(arg, "--ssa") {
            parse_single_flag_once(rest, &mut i, "--ssa", &mut ssa_path, PathBuf::from);
        } else if matches_flag(arg, "--nfd1") {
            parse_single_flag_once(rest, &mut i, "--nfd1", &mut nfd1_path, PathBuf::from);
        } else if matches_flag(arg, "--fn-name") {
            parse_single_flag_once(rest, &mut i, "--fn-name", &mut fn_name_arg, |v| v);
        } else if matches_flag(arg, "--repo-root") {
            parse_single_flag_once(
                rest,
                &mut i,
                "--repo-root",
                &mut repo_root_arg,
                PathBuf::from,
            );
        } else if matches_flag(arg, "--out") {
            parse_single_flag_once(rest, &mut i, "--out", &mut out_path, PathBuf::from);
        } else if matches_flag(arg, "--out-nfat") {
            parse_single_flag_once(
                rest,
                &mut i,
                "--out-nfat",
                &mut out_nfat_path,
                PathBuf::from,
            );
        } else {
            emit_subcmd_error(
                "E_USAGE",
                &format!("unknown argument `{arg}` for pack-multi-target ({USAGE})"),
                2,
            );
        }
    }

    let input = match (ssa_path, nfd1_path) {
        (Some(_), Some(_)) => emit_subcmd_error(
            "E_USAGE",
            "--ssa and --nfd1 are mutually exclusive for pack-multi-target",
            2,
        ),
        (None, Some(path)) => {
            if repo_root_arg.is_some() {
                emit_subcmd_error(
                    "E_USAGE",
                    "--repo-root cannot be combined with --nfd1 for pack-multi-target",
                    2,
                );
            }
            PackMultiTargetInput::Nfd1 {
                path,
                fn_name: fn_name_arg.unwrap_or_else(|| DEFAULT_NFD1_EXPORT_NAME.to_string()),
            }
        }
        (path, None) => {
            if fn_name_arg.is_some() {
                emit_subcmd_error(
                    "E_USAGE",
                    concat!(
                        "--fn-name is only supported with --nfd1 ",
                        "(for .nssa inputs the function name comes from the .nssa source)"
                    ),
                    2,
                );
            }
            PackMultiTargetInput::Nssa {
                path,
                repo_root: repo_root_arg,
            }
        }
    };

    let (bundle, input_kind, nfd1_path_str) = match input {
        PackMultiTargetInput::Nfd1 { path, fn_name } => {
            let nfd1_bytes = read_input_file_nofollow(&path, MAX_FLAT_DAG_BYTES)
                .unwrap_or_else(|(code, msg)| emit_subcmd_error(code, &msg, 1));
            let bundle = lower_nfd1_to_multi_target_npkg_v3_with_export(&nfd1_bytes, &fn_name)
                .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
            (bundle, "nfd1", Some(path.display().to_string()))
        }
        PackMultiTargetInput::Nssa { path, repo_root } => {
            let nssa_src = if let Some(ref p) = path {
                read_input_file_nofollow_utf8(p, MAX_STORE_WORLD_SSA_BYTES)
                    .unwrap_or_else(|(code, msg)| emit_subcmd_error(code, &msg, 1))
            } else if let Some(ref root) = repo_root {
                let default_kernel = root.join("kernels/fleet/rising_tide_promotion_gate.nssa");
                read_input_file_nofollow_utf8(&default_kernel, MAX_STORE_WORLD_SSA_BYTES)
                    .unwrap_or_else(|(code, msg)| emit_subcmd_error(code, &msg, 1))
            } else if let Ok(root) = resolve_repo_root_for_cli(None) {
                let default_kernel = root.join("kernels/fleet/rising_tide_promotion_gate.nssa");
                read_input_file_nofollow_utf8(&default_kernel, MAX_STORE_WORLD_SSA_BYTES)
                    .unwrap_or_else(|_| DEFAULT_MULTI_TARGET_NSSA_FALLBACK.to_string())
            } else {
                DEFAULT_MULTI_TARGET_NSSA_FALLBACK.to_string()
            };
            let bundle = lower_nssa_to_multi_target_npkg_v3(&nssa_src)
                .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
            (bundle, "nssa", None)
        }
    };

    verify_multi_target_bundle(&bundle)
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
    let nfat_bytes = assemble_nfat_v3_slices(&bundle)
        .unwrap_or_else(|e| emit_subcmd_error(e.code, &e.to_string(), 1));
    write_opt_strict_or_exit(out_nfat_path.as_deref(), &nfat_bytes);

    let MultiTargetNpkgBundle {
        schema,
        compiler_trust_role,
        independent_kernel_verified,
        execution_admitted,
        fn_name,
        arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slices,
        bundle_blake3,
    } = bundle;

    if independent_kernel_verified || execution_admitted {
        emit_subcmd_error(
            "E_MULTI_TARGET_DISHONEST_TRUST_ROLE",
            "untrusted noble-lower multi-target bundle must never claim verification or admission",
            1,
        );
    }

    let targets: Vec<String> = slices.iter().map(|s| s.target_tag.clone()).collect();
    let slice_summaries: Vec<PackMultiTargetSliceSummary> = slices
        .into_iter()
        .map(|slice| {
            let MultiTargetSlice {
                target,
                target_tag,
                abi_name,
                spec_id,
                fn_name,
                verification_tier,
                residual_assumptions,
                payload_bytes: _,
                payload_len,
                payload_blake3,
                slice_blake3,
                static_stack_bound_bytes,
                instruction_or_op_count,
                lap_roundtrip_verified,
                rtl_metadata,
            } = slice;
            PackMultiTargetSliceSummary {
                target,
                target_tag,
                abi_name,
                spec_id,
                fn_name,
                verification_tier,
                residual_assumptions,
                payload_len,
                payload_blake3,
                slice_blake3,
                static_stack_bound_bytes,
                instruction_or_op_count,
                lap_roundtrip_verified,
                rtl_metadata,
            }
        })
        .collect();

    let report = PackMultiTargetCliReport {
        schema,
        compiler_trust_role,
        independent_kernel_verified: false,
        execution_admitted: false,
        input_kind,
        nfd1_path: nfd1_path_str,
        fn_name,
        arity,
        spec_id,
        spec_sem_id,
        nssa_source_blake3,
        slice_count: slice_summaries.len(),
        targets,
        nfat_magic: "NFAT".to_string(),
        nfat_version: MULTI_TARGET_NFAT_VERSION,
        nfat_bytes_len: nfat_bytes.len(),
        nfat_blake3: blake3::hash(&nfat_bytes).to_hex().to_string(),
        bundle_blake3,
        slices: slice_summaries,
    };

    let pretty = serialize_and_write_strict(&report, out_path.as_deref());
    if as_json {
        println!("{pretty}");
    } else {
        println!(
            "pack-multi-target (schema={}, trust_role={}, execution_admitted={}, input_kind={})",
            report.schema, report.compiler_trust_role, report.execution_admitted, report.input_kind,
        );
        if let Some(ref p) = report.nfd1_path {
            println!("  nfd1_path: {p}");
        }
        println!(
            concat!(
                "  fn_name: {} (arity={})\n",
                "  spec_id: {}\n",
                "  slices: {} ({})\n",
                "  nfat_v{}: {}B (blake3={})\n",
                "  bundle_blake3: {}"
            ),
            report.fn_name,
            report.arity,
            report.spec_id,
            report.slice_count,
            report.targets.join(", "),
            report.nfat_version,
            report.nfat_bytes_len,
            report.nfat_blake3,
            report.bundle_blake3,
        );
        for s in &report.slices {
            println!(
                "  - {:<8} tier={} payload={}B ops={} stack={}B abi={}",
                s.target_tag,
                s.verification_tier.canonical_name(),
                s.payload_len,
                s.instruction_or_op_count,
                s.static_stack_bound_bytes,
                s.abi_name,
            );
        }
    }
}

fn run_publish_store_cli(args: &[String]) {
    let mut store_dir: Option<PathBuf> = None;
    let mut npkg_path: Option<PathBuf> = None;
    let mut verify_roundtrip = false;
    let mut json_mode = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--store-dir" | "--npkg" => {
                let slot = if args[i] == "--store-dir" {
                    &mut store_dir
                } else {
                    &mut npkg_path
                };
                i += 1;
                *slot = args.get(i).map(PathBuf::from);
            }
            "--verify-roundtrip" => verify_roundtrip = true,
            "--json" => json_mode = true,
            "-h" | "--help" => {
                println!(
                    "Usage: noble-lower publish-store --store-dir <DIR> --npkg <FILE> [--verify-roundtrip] [--json]"
                );
                return;
            }
            other => {
                eprintln!("publish-store: unknown argument `{other}`");
                std::process::exit(2);
            }
        }
        i += 1;
    }
    let (Some(store_dir), Some(npkg_path)) = (store_dir, npkg_path) else {
        eprintln!("publish-store: requires --store-dir <DIR> and --npkg <FILE>");
        std::process::exit(2);
    };
    let npkg_bytes = match std::fs::read(&npkg_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!(
                "publish-store: failed to read `{}`: {e}",
                npkg_path.display()
            );
            std::process::exit(1);
        }
    };
    let payload = noble_lower::noble_store_publish::UniversalGpuNobleStorePayload {
        npkg_v3_bytes: &npkg_bytes,
        spirv_nfat_v3_bytes: b"nfat-spirv-placeholder",
        metal_nfat_v3_bytes: b"nfat-metal-placeholder",
        ptx_nfat_v3_bytes: b"nfat-ptx-placeholder",
        base_checkpoint_bytes: b"base-checkpoint-placeholder",
        lms_pubkey_bytes: b"lms-pubkey-placeholder",
        lms_sig_bytes: b"lms-sig-placeholder",
        lut_meaning_pin_bytes: b"lut-pin-placeholder",
        xnor_meaning_pin_bytes: b"xnor-pin-placeholder",
        gpu_vcgen_lean_cert_bytes: b"gpu-vcgen-placeholder",
        spirv_slice_count: 1,
        metal_slice_count: 1,
        ptx_slice_count: 1,
        fn_inputs: Vec::new(),
    };
    let report = match noble_lower::noble_store_publish::publish_universal_gpu_to_noble_store(
        &store_dir, &payload,
    ) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("publish-store: publish failed: {e}");
            std::process::exit(1);
        }
    };
    if verify_roundtrip {
        if let Err(e) =
            noble_lower::noble_store_publish::verify_noble_store_hostile_roundtrip(&store_dir)
        {
            eprintln!("publish-store: hostile roundtrip verification failed: {e}");
            std::process::exit(1);
        }
    }
    if json_mode {
        match serde_json::to_string_pretty(&report.manifest) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("publish-store: json serialize failed: {e}");
                std::process::exit(1);
            }
        }
    } else {
        println!(
            "publish-store PASS: manifest_blake3={} logical_bytes={} chunks_total={} roundtrip={}",
            report.manifest.manifest_blake3,
            report.total_logical_bytes,
            report.base_checkpoint_chunks_total,
            verify_roundtrip
        );
    }
}

fn run_compile_store_world_superopt_cli(rest: &[String]) {
    let ssa_path = cli_nonempty_ssa_path(rest).unwrap_or_else(|| {
        exit_json_coded_error(
            "E_USAGE",
            concat!(
                "compile-store-world-superopt requires --ssa <FILE.nssa> ",
                "[--out-elf <OUT.so>] [--out-bin <RAW.bin>] [--out-witness <WITNESS.json>] ",
                "[--out-locations <LOCATIONS.json>] [--out-json <RECEIPT.json>] [--fn-name <SYM>]"
            ),
            2,
        )
    });
    let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
    let out_bin = cli_arg_val(rest, "--out-bin").map(PathBuf::from);
    let out_witness = cli_arg_val(rest, "--out-witness").map(PathBuf::from);
    let out_locations = cli_arg_val(rest, "--out-locations").map(PathBuf::from);
    let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
    let fn_name_override = cli_arg_val(rest, "--fn-name");

    let ssa_src = read_string_or_coded_exit(&ssa_path, "E_SUPEROPT_IO", "failed reading");
    let artifact = compile_store_world_ssa_superopt(&ssa_src, fn_name_override.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let baseline = compile_store_world_ssa_to_linked_elf(&ssa_src, fn_name_override.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));

    write_opt_file_or_coded_exit(out_elf.as_deref(), &artifact.elf_bytes, "E_SUPEROPT_IO");
    write_opt_file_or_coded_exit(out_bin.as_deref(), &artifact.text_bytes, "E_SUPEROPT_IO");
    write_opt_json_or_coded_exit(
        out_witness.as_deref(),
        &artifact.witness,
        true,
        "E_SUPEROPT_IO",
    );
    write_opt_json_or_coded_exit(
        out_locations.as_deref(),
        &artifact.locations,
        false,
        "E_SUPEROPT_IO",
    );

    let cli_out = build_superopt_cli_output(
        &artifact,
        baseline.caller_len,
        baseline.frame_bytes,
        SuperoptCliOutputs {
            elf_path: out_elf.as_ref().map(|p| p.display().to_string()),
            bin_path: out_bin.as_ref().map(|p| p.display().to_string()),
            witness_path: out_witness.as_ref().map(|p| p.display().to_string()),
            locations_path: out_locations.as_ref().map(|p| p.display().to_string()),
        },
    );
    let out_str = serde_json::to_string_pretty(&cli_out).unwrap_or_default();
    write_opt_file_or_coded_exit(out_json.as_deref(), out_str.as_bytes(), "E_SUPEROPT_IO");
    println!("{out_str}");
}

fn run_compile_wasm_cli(rest: &[String]) {
    let ssa_path = cli_nonempty_ssa_path(rest).unwrap_or_else(|| {
        exit_json_coded_error(
            "E_USAGE",
            concat!(
                "compile-wasm requires --ssa <FILE.nssa> --out <OUT.wasm> ",
                "[--min-pages N] [--max-pages N]"
            ),
            2,
        )
    });
    let out_wasm = cli_nonempty_path(rest, "--out")
        .or_else(|| cli_nonempty_path(rest, "--out-wasm"))
        .unwrap_or_else(|| {
            exit_json_coded_error("E_USAGE", "compile-wasm requires --out <OUT.wasm>", 2)
        });
    let min_pages = parse_opt_u32_flag(rest, "--min-pages").unwrap_or(1);
    let max_pages = parse_opt_u32_flag(rest, "--max-pages").or(Some(4));
    let src = read_string_or_coded_exit(&ssa_path, "E_IO", "read");
    let opts = noble_lower::wasm_emit::WasmEmitOptions::defined_memory(min_pages, max_pages)
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let art = noble_lower::wasm_emit::lower_store_world_source_to_wasm(&src, &opts)
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    noble_lower::wasm_emit::validate_wasm_module_bytes(
        &art.wasm_bytes,
        &noble_lower::wasm_emit::WasmImportPolicy::deny_all(),
    )
    .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    write_file_or_coded_exit(&out_wasm, &art.wasm_bytes, true, "E_IO", "write");
    println!(
        "{}",
        serde_json::json!({
            "status": "ok",
            "fn_name": art.metadata.fn_name,
            "ssa_blake3": art.metadata.ssa_blake3,
            "out_wasm": out_wasm.display().to_string(),
            "wasm_bytes": art.wasm_bytes.len(),
            "wasm_raw_blake3": art.metadata.wasm_raw_blake3,
            "wasm_artifact_blake3": art.metadata.wasm_artifact_blake3,
            "verification_tier": art.metadata.verification_tier.canonical_name(),
            "host_wasm_jit_outside_lean_tcb": art.metadata.host_wasm_jit_outside_lean_tcb
        })
    );
}

fn run_compile_store_world_regalloc_cli(rest: &[String]) {
    let ssa_path = cli_nonempty_ssa_path(rest).unwrap_or_else(|| {
        exit_json_coded_error(
            "E_USAGE",
            concat!(
                "compile-store-world-regalloc requires --ssa <FILE.nssa> ",
                "[--canonical-linked-pcc] [--callee-link-table <TABLE.json>] ",
                "[--callee-store <STORE.json>] [--out-elf <OUT.so>] [--out-bin <RAW.bin>] ",
                "[--out-alloc-map <MAP.json>] [--out-locations <LOCATIONS.json>] ",
                "[--out-json <RECEIPT.json>] [--fn-name <SYM>]"
            ),
            2,
        )
    });
    let canonical_linked_pcc = rest.iter().any(|a| a == "--canonical-linked-pcc");
    let callee_link_table_path = cli_nonempty_path(rest, "--callee-link-table");
    let callee_store_path = cli_nonempty_path(rest, "--callee-store");
    require_coded_usage(
        !(callee_link_table_path.is_some() && callee_store_path.is_some()),
        concat!(
            "compile-store-world-regalloc accepts at most one of ",
            "--callee-link-table or --callee-store"
        ),
    );
    let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
    let out_bin = cli_arg_val(rest, "--out-bin").map(PathBuf::from);
    let out_alloc_map = cli_arg_val(rest, "--out-alloc-map").map(PathBuf::from);
    let out_locations = cli_arg_val(rest, "--out-locations").map(PathBuf::from);
    let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
    let fn_name_override = cli_arg_val(rest, "--fn-name");

    let ssa_src = read_string_or_coded_exit(&ssa_path, "E_REGALLOC_IO", "failed reading");

    if canonical_linked_pcc || callee_link_table_path.is_some() || callee_store_path.is_some() {
        require_coded_usage(
            out_locations.is_none(),
            concat!(
                "compile-store-world-regalloc --out-locations supports leaf builds only ",
                "(no --canonical-linked-pcc, --callee-link-table or --callee-store)"
            ),
        );
        let emit_mode = if canonical_linked_pcc {
            RegallocEmitMode::CanonicalLinkedPcc
        } else {
            RegallocEmitMode::OptimizedLeaf
        };
        let (artifact, baseline_caller_len, baseline_linked_text_len, baseline_frame_bytes) =
            if let Some(ref table_path) = callee_link_table_path {
                let link_table = load_sw_link_input_table_from_path(table_path)
                    .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
                let art = compile_store_world_regalloc_ssa_with_link_table(
                    &ssa_src,
                    fn_name_override.as_deref(),
                    &link_table,
                    RegallocCalleeAbiKind::StackStoreWorld,
                    emit_mode,
                )
                .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
                let baseline = compile_store_world_ssa_with_link_inputs(
                    &ssa_src,
                    fn_name_override.as_deref(),
                    &link_table,
                )
                .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
                (
                    art,
                    baseline.caller_len,
                    baseline.linked_text_len,
                    baseline.frame_bytes,
                )
            } else {
                let sw_store = load_sw_callee_store_opt(callee_store_path.as_deref());
                let art = compile_store_world_regalloc_ssa_with_store(
                    &ssa_src,
                    fn_name_override.as_deref(),
                    sw_store.as_ref(),
                    emit_mode,
                )
                .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
                let baseline = if sw_store.is_some() {
                    compile_store_world_ssa_with_sw_store(
                        &ssa_src,
                        fn_name_override.as_deref(),
                        sw_store.as_ref(),
                    )
                } else {
                    compile_store_world_ssa_to_linked_elf(&ssa_src, fn_name_override.as_deref())
                }
                .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
                (
                    art,
                    baseline.caller_len,
                    baseline.linked_text_len,
                    baseline.frame_bytes,
                )
            };

        write_opt_file_or_coded_exit(out_elf.as_deref(), &artifact.elf_bytes, "E_REGALLOC_IO");
        write_opt_file_or_coded_exit(
            out_bin.as_deref(),
            &artifact.linked_text_bytes,
            "E_REGALLOC_IO",
        );
        if let Some(ref linked_map) = artifact.linked_alloc_map {
            write_opt_json_or_coded_exit(
                out_alloc_map.as_deref(),
                linked_map,
                true,
                "E_REGALLOC_IO",
            );
        } else {
            write_opt_json_or_coded_exit(
                out_alloc_map.as_deref(),
                &artifact.alloc_map,
                true,
                "E_REGALLOC_IO",
            );
        }

        let cli_out = build_regalloc_linked_cli_output(
            &artifact,
            baseline_caller_len,
            baseline_linked_text_len,
            baseline_frame_bytes,
            RegallocCliOutputs {
                elf_path: out_elf.as_ref().map(|p| p.display().to_string()),
                bin_path: out_bin.as_ref().map(|p| p.display().to_string()),
                alloc_map_path: out_alloc_map.as_ref().map(|p| p.display().to_string()),
                locations_path: None,
            },
        );
        let out_str = serde_json::to_string_pretty(&cli_out).unwrap_or_default();
        write_opt_file_or_coded_exit(out_json.as_deref(), out_str.as_bytes(), "E_REGALLOC_IO");
        println!("{out_str}");
        return;
    }

    let artifact = compile_store_world_ssa_regalloc(&ssa_src, fn_name_override.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let baseline = compile_store_world_ssa_to_linked_elf(&ssa_src, fn_name_override.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));

    write_opt_file_or_coded_exit(out_elf.as_deref(), &artifact.elf_bytes, "E_REGALLOC_IO");
    write_opt_file_or_coded_exit(out_bin.as_deref(), &artifact.text_bytes, "E_REGALLOC_IO");
    write_opt_json_or_coded_exit(
        out_alloc_map.as_deref(),
        &artifact.alloc_map,
        true,
        "E_REGALLOC_IO",
    );
    write_opt_json_or_coded_exit(
        out_locations.as_deref(),
        &artifact.locations,
        false,
        "E_REGALLOC_IO",
    );

    let cli_out = build_regalloc_cli_output(
        &artifact,
        baseline.caller_len,
        baseline.frame_bytes,
        RegallocCliOutputs {
            elf_path: out_elf.as_ref().map(|p| p.display().to_string()),
            bin_path: out_bin.as_ref().map(|p| p.display().to_string()),
            alloc_map_path: out_alloc_map.as_ref().map(|p| p.display().to_string()),
            locations_path: out_locations.as_ref().map(|p| p.display().to_string()),
        },
    );
    let out_str = serde_json::to_string_pretty(&cli_out).unwrap_or_default();
    write_opt_file_or_coded_exit(out_json.as_deref(), out_str.as_bytes(), "E_REGALLOC_IO");
    println!("{out_str}");
}

fn run_compile_store_world_cli(rest: &[String]) {
    let ssa_path = cli_nonempty_ssa_path(rest);
    let program_raw = cli_nonempty_val(rest, "--program");
    require_coded_usage(
        ssa_path.is_some() != program_raw.is_some(),
        concat!(
            "compile-store-world requires exactly one of --ssa <FILE.nssa> or ",
            "--program <wire_echo_be|kv_wire_tx> [--callee-store <DIR_OR_JSON>] ",
            "[--out-elf <OUT.so>] [--out-witness <WITNESS.json>] [--out-bin <RAW.bin>] ",
            "[--out-json <RECEIPT.json>] [--fn-name <SYM>]"
        ),
    );
    let callee_store_path = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
    let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
    let out_witness = cli_arg_val(rest, "--out-witness").map(PathBuf::from);
    let out_bin = cli_arg_val(rest, "--out-bin").map(PathBuf::from);
    let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
    let fn_name_override = cli_arg_val(rest, "--fn-name");

    let sw_store = load_sw_callee_store_opt(callee_store_path.as_deref());

    let artifact = if let Some(ref sp) = ssa_path {
        let ssa_src = read_string_or_coded_exit(sp, "E_STORE_WORLD_IO", "failed reading");
        compile_store_world_ssa_with_sw_store(
            &ssa_src,
            fn_name_override.as_deref(),
            sw_store.as_ref(),
        )
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1))
    } else {
        let kind = StoreWorldProgramKind::parse_cli(program_raw.as_deref().unwrap_or(""))
            .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 2));
        compile_store_world_program(kind, fn_name_override.as_deref())
            .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1))
    };
    write_opt_file_or_coded_exit(out_elf.as_deref(), &artifact.elf_bytes, "E_STORE_WORLD_IO");
    write_opt_file_or_coded_exit(
        out_bin.as_deref(),
        &artifact.linked_text_bytes,
        "E_STORE_WORLD_IO",
    );
    write_opt_json_or_coded_exit(
        out_witness.as_deref(),
        &artifact.witness,
        true,
        "E_STORE_WORLD_IO",
    );
    let receipt = serde_json::json!({
        "schema": "noble-lower-compile-store-world/v1",
        "status": "ok",
        "trust_role": "untrusted_compiler_zero_lean_emission",
        "artifact": artifact,
        "diagnostic_linked_text_hex": store_world_text_hex_diagnostic(&artifact),
        "outputs": {
            "elf_path": out_elf.as_ref().map(|p| p.display().to_string()),
            "bin_path": out_bin.as_ref().map(|p| p.display().to_string()),
            "witness_path": out_witness.as_ref().map(|p| p.display().to_string()),
        }
    });
    let receipt_str = serde_json::to_string_pretty(&receipt).unwrap_or_default();
    write_opt_file_or_coded_exit(
        out_json.as_deref(),
        receipt_str.as_bytes(),
        "E_STORE_WORLD_IO",
    );
    println!("{receipt_str}");
}

fn run_compile_linked_call_cli(rest: &[String]) {
    let nssa_path = cli_arg_val(rest, "--nssa")
        .or_else(|| cli_arg_val(rest, "--ssa"))
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            exit_json_coded_error(
                "E_USAGE",
                concat!(
                    "compile-linked-call requires --nssa <FILE.nssa> --out-elf <OUT.so> ",
                    "--out-witness <WITNESS.json> [--contract-impl <CONTRACT>=<IMPL>] ",
                    "[--callee-store <STORE.json>] [--out-json <RECEIPT.json>]"
                ),
                2,
            )
        });
    let out_elf = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
    let out_witness = cli_arg_val(rest, "--out-witness").map(PathBuf::from);
    let out_json = cli_arg_val(rest, "--out-json").map(PathBuf::from);
    let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
    let contract_impls = parse_contract_impl_flags(rest)
        .unwrap_or_else(|msg| exit_json_coded_error("E_USAGE", msg, 2));

    let source = read_string_or_coded_exit(&nssa_path, "E_CALL_IO", "failed reading");
    let reg = CalleeRegistry::with_builtin_and_store(callee_store.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let parsed = parse_nssa_call_fn_with_contract_impls(&source, &reg, &contract_impls)
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let artifact = compile_and_link_scalar_call(&parsed)
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    write_opt_file_or_coded_exit(out_elf.as_deref(), &artifact.elf_bytes, "E_CALL_IO");
    write_opt_json_or_coded_exit(out_witness.as_deref(), &artifact.witness, true, "E_CALL_IO");
    let receipt = serde_json::json!({
        "schema": "noble-lower-compile-linked-call/v1",
        "status": "ok",
        "trust_role": "untrusted_compiler_zero_lean_emission",
        "source_path": nssa_path.display().to_string(),
        "artifact": artifact,
        "diagnostic_linked_text_hex": linked_text_hex_diagnostic(&artifact),
        "outputs": {
            "elf_path": out_elf.as_ref().map(|p| p.display().to_string()),
            "witness_path": out_witness.as_ref().map(|p| p.display().to_string()),
        }
    });
    let receipt_str = serde_json::to_string_pretty(&receipt).unwrap_or_default();
    if let Some(ref p) = out_json {
        write_file_or_coded_exit(
            p,
            receipt_str.as_bytes(),
            false,
            "E_CALL_IO",
            "failed writing",
        );
    }
    println!("{receipt_str}");
}

fn run_eval_linked_call_cli(rest: &[String]) {
    let nssa_path = cli_arg_val(rest, "--nssa")
        .or_else(|| cli_arg_val(rest, "--ssa"))
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            exit_json_coded_error(
                "E_USAGE",
                concat!(
                    "eval-linked-call requires --nssa <FILE.nssa> --mem-hex <HEX> ",
                    "--args <a0,a1,a2,a3> [--callee-store <STORE.json>]"
                ),
                2,
            )
        });
    let mem_hex = cli_arg_val(rest, "--mem-hex").unwrap_or_default();
    let args_raw = cli_arg_val(rest, "--args").unwrap_or_default();
    let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
    let contract_impls = parse_contract_impl_flags(rest)
        .unwrap_or_else(|msg| exit_json_coded_error("E_USAGE", msg, 2));
    let mut call_args = [0u64; 4];
    for (idx, tok) in args_raw.split(',').enumerate() {
        if idx >= 4 {
            break;
        }
        let t = tok.trim();
        if !t.is_empty() {
            let parsed_u64 = if let Some(h) = t.strip_prefix("0x") {
                u64::from_str_radix(h, 16)
            } else {
                t.parse::<u64>()
            };
            call_args[idx] = parsed_u64.unwrap_or_else(|_| {
                exit_json_coded_error("E_CALL_CLI", format!("invalid arg `{t}`"), 2)
            });
        }
    }
    let source = read_string_or_coded_exit(&nssa_path, "E_CALL_IO", "failed reading");
    let mut mem =
        hex_to_bytes(&mem_hex).unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let reg = CalleeRegistry::with_builtin_and_store(callee_store.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let parsed = parse_nssa_call_fn_with_contract_impls(&source, &reg, &contract_impls)
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let ret = eval_scalar_call_fn(&parsed, call_args, &mut mem)
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "status": "ok",
            "fn_name": parsed.fn_name,
            "depth": parsed.depth,
            "ret_u64": ret,
            "ret_u64_str": ret.to_string(),
            "ret_hex": format!("0x{ret:016x}"),
        }))
        .unwrap_or_default()
    );
}

fn run_linked_callee_registry_cli(rest: &[String]) {
    let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
    let reg = CalleeRegistry::with_builtin_and_store(callee_store.as_deref())
        .unwrap_or_else(|e| exit_json_coded_error(e.code, &e.message, 1));
    let entries: Vec<_> = reg
        .all()
        .iter()
        .map(|r| {
            serde_json::json!({
                "canonical_name": r.canonical_name,
                "depth": r.depth,
                "lean_contract_ident": r.lean_contract_ident,
                "ssa_blake3": r.ssa_blake3,
                "raw_text_blake3": r.raw_text_blake3,
                "text_blake3": r.text_blake3,
                "byte_len": r.text_bytes.len(),
                "arity": r.arity,
                "static_stack_bytes": r.static_stack_bytes,
                "memory_effect": r.memory_effect,
            })
        })
        .collect();
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "schema": "noble-nssa1-callee-registry/v1",
            "count": entries.len(),
            "callees": entries,
        }))
        .unwrap_or_default()
    );
}

fn run_build_ffi_cli(rest: &[String]) {
    let nssa_path = req_positional_path(rest, "build-ffi requires <INPUT.nssa>");
    let out_dir = PathBuf::from(req_plain_flag(
        rest,
        "--out-dir",
        "build-ffi requires --out-dir <DIR>",
    ));
    let lib_name = cli_arg_val(rest, "--lib-name");
    let fargs = BuildFfiArgs {
        nssa_path,
        out_dir,
        lib_name,
    };
    emit_json_or_plain_exit(run_build_ffi(&fargs), true);
}

fn run_merkle_hash_cli(rest: &[String]) {
    let nssa_path = req_positional_path(rest, "merkle-hash requires <FILE.nssa>");
    let src = std::fs::read_to_string(&nssa_path).unwrap_or_else(|e| {
        exit_json_plain_error(format!("failed reading {}: {e}", nssa_path.display()), 1)
    });
    emit_json_or_plain_exit(hash_nssa_source(&src), true);
}

fn run_build_nssa_cli(rest: &[String]) {
    let nssa_path = req_positional_path(rest, "build-nssa requires <FILE.nssa>");
    let entry_name = req_plain_flag(rest, "--entry", "build-nssa requires --entry <FN>");
    let out_dir = PathBuf::from(req_plain_flag(
        rest,
        "--out-dir",
        "build-nssa requires --out-dir <DIR>",
    ));
    let nargs = BuildNssaArgs {
        nssa_path,
        entry_name,
        out_dir,
        no_libc: cli_has_flag(rest, "--no-libc"),
        stream_io: cli_has_flag(rest, "--stream-io"),
        debug_dwarf: cli_has_flag(rest, "--debug-dwarf"),
    };
    emit_json_or_plain_exit(run_build_nssa(&nargs), true);
}

fn run_crossover_search_cli(rest: &[String]) {
    let input = if let Some(req_path) = cli_arg_val(rest, "--request") {
        std::fs::read_to_string(&req_path)
            .unwrap_or_else(|e| exit_json_plain_error(format!("failed reading {req_path}: {e}"), 2))
    } else if cli_has_flag(rest, "--request") {
        exit_json_plain_error("crossover-search --request requires <REQ.json>", 2);
    } else {
        read_stdin_or_plain_exit()
    };
    let req: CrossoverSearchRequest = serde_json::from_str(&input).unwrap_or_else(|e| {
        exit_json_plain_error(format!("invalid crossover-search request: {e}"), 2)
    });
    emit_json_or_plain_exit(run_crossover_search(&req), false);
}

fn run_emit_literal_find_avx2_cli(rest: &[String]) {
    let ssa_path = cli_nonempty_path(rest, "--ssa").unwrap_or_else(|| {
        exit_flagged_json_error(
            "compiled",
            "error",
            "E_USAGE",
            concat!(
                "emit-literal-find-avx2 requires --ssa <FILE.nssa> ",
                "[--fn-name <SYM>] [--out-elf <OUT.so>] [--out-bin <RAW.bin>]"
            ),
            false,
            2,
        )
    });
    let eargs = EmitLiteralFindAvx2Args {
        ssa_path,
        fn_name: cli_nonempty_val(rest, "--fn-name"),
        out_elf: cli_nonempty_path(rest, "--out-elf"),
        out_bin: cli_nonempty_path(rest, "--out-bin"),
    };
    emit_flagged_result(run_emit_literal_find_avx2(&eargs), "compiled", |e| {
        (e.code.as_ref(), &e.message)
    });
}

fn run_build_unikernel_cli(rest: &[String]) {
    let fnv1a_pcc_path = cli_nonempty_path(rest, "--fnv1a-pcc");
    let fnv1a_expected_blake3 = cli_nonempty_val(rest, "--fnv1a-expected-blake3");
    let fnv1a_fn_name =
        cli_arg_val(rest, "--fnv1a-fn").unwrap_or_else(|| DEFAULT_FNV1A_FN.to_string());
    let bytes_eq_pcc_path = cli_nonempty_path(rest, "--bytes-eq-pcc");
    let bytes_eq_expected_blake3 = cli_nonempty_val(rest, "--bytes-eq-expected-blake3");
    let bytes_eq_fn_name =
        cli_arg_val(rest, "--bytes-eq-fn").unwrap_or_else(|| DEFAULT_BYTES_EQ_FN.to_string());
    let cksum_pcc_path = cli_nonempty_path(rest, "--cksum-pcc");
    let cksum_expected_blake3 = cli_nonempty_val(rest, "--cksum-expected-blake3");
    let cksum_fn_name =
        cli_arg_val(rest, "--cksum-fn").unwrap_or_else(|| DEFAULT_CKSUM_FN.to_string());
    let virtio_consume_pcc_path = cli_nonempty_path(rest, "--virtio-consume-pcc");
    let virtio_consume_expected_blake3 = cli_nonempty_val(rest, "--virtio-consume-expected-blake3");
    let virtio_consume_fn_name = cli_arg_val(rest, "--virtio-consume-fn")
        .unwrap_or_else(|| DEFAULT_VIRTIO_CONSUME_FN.to_string());
    let virtio_recycle_pcc_path = cli_nonempty_path(rest, "--virtio-recycle-pcc");
    let virtio_recycle_expected_blake3 = cli_nonempty_val(rest, "--virtio-recycle-expected-blake3");
    let virtio_recycle_fn_name = cli_arg_val(rest, "--virtio-recycle-fn")
        .unwrap_or_else(|| DEFAULT_VIRTIO_RECYCLE_FN.to_string());
    let virtio_tx_reclaim_pcc_path = cli_nonempty_path(rest, "--virtio-tx-reclaim-pcc");
    let virtio_tx_reclaim_expected_blake3 =
        cli_nonempty_val(rest, "--virtio-tx-reclaim-expected-blake3");
    let virtio_tx_reclaim_fn_name = cli_arg_val(rest, "--virtio-tx-reclaim-fn")
        .unwrap_or_else(|| DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string());
    let virtio_tx_submit_pcc_path = cli_nonempty_path(rest, "--virtio-tx-submit-pcc");
    let virtio_tx_submit_expected_blake3 =
        cli_nonempty_val(rest, "--virtio-tx-submit-expected-blake3");
    let virtio_tx_submit_fn_name = cli_arg_val(rest, "--virtio-tx-submit-fn")
        .unwrap_or_else(|| DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string());
    let resp_cmd_router_pcc_path = cli_nonempty_path(rest, "--resp-cmd-router-elf")
        .or_else(|| cli_nonempty_path(rest, "--resp-cmd-router-pcc"));
    let resp_cmd_router_expected_blake3 =
        cli_nonempty_val(rest, "--resp-cmd-router-expected-blake3");
    let resp_cmd_router_fn_name = cli_arg_val(rest, "--resp-cmd-router-fn")
        .unwrap_or_else(|| DEFAULT_RESP_CMD_ROUTER_FN.to_string());
    let is_4kernel_cli = fnv1a_pcc_path.is_some()
        || bytes_eq_pcc_path.is_some()
        || cksum_pcc_path.is_some()
        || virtio_consume_pcc_path.is_some()
        || virtio_recycle_pcc_path.is_some()
        || virtio_tx_reclaim_pcc_path.is_some()
        || virtio_tx_submit_pcc_path.is_some()
        || resp_cmd_router_pcc_path.is_some();

    let k1_pcc_path = cli_nonempty_path(rest, "--k1-pcc");
    let k1_expected_blake3 = cli_nonempty_val(rest, "--k1-expected-blake3");
    let k5_pcc_path = cli_nonempty_path(rest, "--k5-pcc");
    let k5_expected_blake3 = cli_nonempty_val(rest, "--k5-expected-blake3");

    if !is_4kernel_cli {
        require_built(
            k1_pcc_path.is_some(),
            "E_UNIKERNEL_USAGE",
            concat!(
                "build-unikernel requires --k1-pcc <PATH> --k1-expected-blake3 <HEX> ",
                "--k5-pcc <PATH> --k5-expected-blake3 <HEX> --output <PATH> ",
                "[--mode <selftest|resp-server>] [--diagnostic-mode ",
                "<normal|wx-write-fault|wx-write-fault-page1|guard-read-fault|",
                "tamper-rx-hash|stub-indexer|stub-cksum|stub-virtio-consume|",
                "stub-cmd-router|tamper-resp-cmd-router>] ",
                "[--clang <PATH>] [--lld <PATH>]"
            ),
        );
        require_built(
            k1_expected_blake3.is_some(),
            "E_UNIKERNEL_USAGE",
            "build-unikernel requires --k1-expected-blake3 <HEX>",
        );
        require_built(
            k5_pcc_path.is_some(),
            "E_UNIKERNEL_USAGE",
            "build-unikernel requires --k5-pcc <PATH>",
        );
        require_built(
            k5_expected_blake3.is_some(),
            "E_UNIKERNEL_USAGE",
            "build-unikernel requires --k5-expected-blake3 <HEX>",
        );
    }
    let output_path = cli_nonempty_path(rest, "--output").unwrap_or_else(|| {
        exit_flagged_json_error(
            "built",
            "error",
            "E_UNIKERNEL_USAGE",
            "build-unikernel requires --output <PATH>",
            false,
            2,
        )
    });
    let k1_fn_name = cli_arg_val(rest, "--k1-fn").unwrap_or_else(|| DEFAULT_K1_FN.to_string());
    let k5_fn_name = cli_arg_val(rest, "--k5-fn").unwrap_or_else(|| DEFAULT_K5_FN.to_string());
    let resp_index_pcc_path = cli_arg_val(rest, "--resp-index-pcc").map(PathBuf::from);
    let resp_index_expected_blake3 = cli_arg_val(rest, "--resp-index-expected-blake3");
    let resp_index_fn_name =
        cli_arg_val(rest, "--resp-index-fn").unwrap_or_else(|| DEFAULT_RESP_INDEX_FN.to_string());
    let guest_ip = parse_opt_built_flag(
        rest,
        &["--guest-ip"],
        DEFAULT_GUEST_IP,
        parse_ipv4_octets,
        |e| (e.code.as_ref(), &e.message),
    );
    let gateway_ip = parse_opt_built_flag(
        rest,
        &["--gateway-ip"],
        DEFAULT_GATEWAY_IP,
        parse_ipv4_octets,
        |e| (e.code.as_ref(), &e.message),
    );
    let mode = parse_opt_built_flag(
        rest,
        &["--mode"],
        UnikernelMode::SelfTest,
        UnikernelMode::parse_cli,
        |e| (e.code.as_ref(), &e.message),
    );
    let diagnostic_mode = parse_opt_built_flag(
        rest,
        &["--diagnostic-mode", "--diagnostic"],
        UnikernelDiagnosticMode::Normal,
        UnikernelDiagnosticMode::parse_cli,
        |e| (e.code.as_ref(), &e.message),
    );
    let clang_bin = resolve_tool_bin(rest, "--clang", "NOBLE_CLANG_BIN", DEFAULT_CLANG_BIN);
    let lld_bin = resolve_tool_bin(rest, "--lld", "NOBLE_LLD_BIN", DEFAULT_LLD_BIN);
    let uargs = BuildUnikernelArgs {
        k1_pcc_path,
        k1_expected_blake3,
        k1_fn_name,
        k5_pcc_path,
        k5_expected_blake3,
        k5_fn_name,
        resp_index_pcc_path,
        resp_index_expected_blake3,
        resp_index_fn_name,
        fnv1a_pcc_path,
        fnv1a_expected_blake3,
        fnv1a_fn_name,
        bytes_eq_pcc_path,
        bytes_eq_expected_blake3,
        bytes_eq_fn_name,
        cksum_pcc_path,
        cksum_expected_blake3,
        cksum_fn_name,
        virtio_consume_pcc_path,
        virtio_consume_expected_blake3,
        virtio_consume_fn_name,
        virtio_recycle_pcc_path,
        virtio_recycle_expected_blake3,
        virtio_recycle_fn_name,
        virtio_tx_reclaim_pcc_path,
        virtio_tx_reclaim_expected_blake3,
        virtio_tx_reclaim_fn_name,
        virtio_tx_submit_pcc_path,
        virtio_tx_submit_expected_blake3,
        virtio_tx_submit_fn_name,
        resp_cmd_router_pcc_path,
        resp_cmd_router_expected_blake3,
        resp_cmd_router_fn_name,
        guest_ip,
        gateway_ip,
        output_path,
        mode,
        diagnostic_mode,
        clang_bin,
        lld_bin,
    };
    emit_flagged_result(run_build_unikernel(&uargs), "built", |e| {
        (e.code.as_ref(), &e.message)
    });
}

fn run_build_noble_os_cli(rest: &[String]) {
    let output_path = cli_nonempty_path(rest, "--out")
        .or_else(|| cli_nonempty_path(rest, "--output"))
        .unwrap_or_else(|| {
            exit_flagged_json_error(
                "built",
                "error",
                "E_UNIKERNEL_USAGE",
                concat!(
                    "build-noble-os requires --out <ELF> [--vmm cloud-hypervisor|qemu] ",
                    "[--ip <A.B.C.D>] [--gateway <A.B.C.D>] ",
                    "[--resp-cmd-router-pcc <PATH> | --resp-cmd-router-elf <PATH> | ",
                    "--cmd-router-elf <PATH>] [--diagnostic-mode <MODE>] ",
                    "[--clang <PATH>] [--lld <PATH>]"
                ),
                false,
                2,
            )
        });
    let vmm = parse_opt_built_flag(
        rest,
        &["--vmm"],
        NobleOsVmmTarget::CloudHypervisor,
        NobleOsVmmTarget::parse_cli,
        |e| (e.code.as_ref(), &e.message),
    );
    let guest_ip = parse_opt_built_flag(
        rest,
        &["--ip", "--guest-ip"],
        None,
        |s| parse_ipv4_octets(s).map(Some),
        |e| (e.code.as_ref(), &e.message),
    );
    let gateway_ip = parse_opt_built_flag(
        rest,
        &["--gateway", "--gateway-ip"],
        None,
        |s| parse_ipv4_octets(s).map(Some),
        |e| (e.code.as_ref(), &e.message),
    );
    let diagnostic_mode = parse_opt_built_flag(
        rest,
        &["--diagnostic-mode", "--diagnostic"],
        UnikernelDiagnosticMode::Normal,
        UnikernelDiagnosticMode::parse_cli,
        |e| (e.code.as_ref(), &e.message),
    );
    let resp_cmd_router_pcc_path = cli_nonempty_path(rest, "--resp-cmd-router-pcc")
        .or_else(|| cli_nonempty_path(rest, "--resp-cmd-router-elf"))
        .or_else(|| cli_nonempty_path(rest, "--cmd-router-elf"));
    let os_args = BuildNobleOsArgs {
        output_path,
        vmm,
        guest_ip,
        gateway_ip,
        resp_index_pcc_path: cli_nonempty_path(rest, "--resp-index-pcc"),
        resp_index_expected_blake3: cli_nonempty_val(rest, "--resp-index-expected-blake3"),
        fnv1a_pcc_path: cli_nonempty_path(rest, "--fnv1a-pcc"),
        fnv1a_expected_blake3: cli_nonempty_val(rest, "--fnv1a-expected-blake3"),
        bytes_eq_pcc_path: cli_nonempty_path(rest, "--bytes-eq-pcc"),
        bytes_eq_expected_blake3: cli_nonempty_val(rest, "--bytes-eq-expected-blake3"),
        cksum_pcc_path: cli_nonempty_path(rest, "--cksum-pcc"),
        cksum_expected_blake3: cli_nonempty_val(rest, "--cksum-expected-blake3"),
        virtio_consume_pcc_path: cli_nonempty_path(rest, "--virtio-consume-pcc"),
        virtio_consume_expected_blake3: cli_nonempty_val(rest, "--virtio-consume-expected-blake3"),
        virtio_recycle_pcc_path: cli_nonempty_path(rest, "--virtio-recycle-pcc"),
        virtio_recycle_expected_blake3: cli_nonempty_val(rest, "--virtio-recycle-expected-blake3"),
        virtio_tx_reclaim_pcc_path: cli_nonempty_path(rest, "--virtio-tx-reclaim-pcc"),
        virtio_tx_reclaim_expected_blake3: cli_nonempty_val(
            rest,
            "--virtio-tx-reclaim-expected-blake3",
        ),
        virtio_tx_submit_pcc_path: cli_nonempty_path(rest, "--virtio-tx-submit-pcc"),
        virtio_tx_submit_expected_blake3: cli_nonempty_val(
            rest,
            "--virtio-tx-submit-expected-blake3",
        ),
        resp_cmd_router_pcc_path,
        resp_cmd_router_expected_blake3: cli_nonempty_val(
            rest,
            "--resp-cmd-router-expected-blake3",
        ),
        diagnostic_mode,
        clang_bin: resolve_tool_bin(rest, "--clang", "NOBLE_CLANG_BIN", DEFAULT_CLANG_BIN),
        lld_bin: resolve_tool_bin(rest, "--lld", "NOBLE_LLD_BIN", DEFAULT_LLD_BIN),
    };
    emit_flagged_result(run_build_noble_os(&os_args), "built", |e| {
        (e.code.as_ref(), &e.message)
    });
}

fn run_build_pure_noble_os_cli(rest: &[String]) {
    let output_path = cli_nonempty_path(rest, "--out")
        .or_else(|| cli_nonempty_path(rest, "--output"))
        .unwrap_or_else(|| {
            exit_flagged_json_error(
                "built",
                "error",
                "E_PURE_OS_USAGE",
                "build-pure-noble-os requires --out <ELF>",
                false,
                2,
            )
        });
    let has_nvme_ssa_flag = rest.iter().any(|a| matches_flag(a, "--nvme-queue-ssa"));
    let nvme_queue_ssa = if has_nvme_ssa_flag {
        Some(
            cli_nonempty_path(rest, "--nvme-queue-ssa").unwrap_or_else(|| {
                exit_flagged_json_error(
                    "built",
                    "error",
                    "E_PURE_OS_USAGE",
                    "--nvme-queue-ssa requires <PATH.nssa>",
                    false,
                    2,
                )
            }),
        )
    } else {
        None
    };
    let is_r5_hw_composed = cli_has_flag(rest, "--r5-hw-composed");
    require_built(
        !(nvme_queue_ssa.is_some() && !is_r5_hw_composed),
        "E_PURE_OS_USAGE",
        "--nvme-queue-ssa is only supported with --r5-hw-composed",
    );
    let pure_args = BuildPureNobleOsArgs {
        output_path,
        nvme_queue_ssa,
    };
    if is_r5_hw_composed {
        emit_flagged_result(
            run_build_pure_noble_os_r5_composed(&pure_args),
            "built",
            |e| (e.code.as_ref(), &e.message),
        );
        return;
    }
    let res = if cli_has_flag(rest, "--r5-hw") {
        run_build_pure_noble_os_r5_hw(&pure_args)
    } else {
        run_build_pure_noble_os(&pure_args)
    };
    emit_flagged_result(res, "built", |e| (e.code.as_ref(), &e.message));
}

fn run_compile_aarch64_cli(rest: &[String]) {
    let kernel_arg = cli_nonempty_val(rest, "--kernel");
    let ssa_arg = cli_nonempty_val(rest, "--ssa");
    let out_bin = cli_nonempty_path(rest, "--out-bin");
    let out_json = cli_nonempty_path(rest, "--out-json");

    let lowered = match (kernel_arg, ssa_arg) {
        (Some(kname), None) => BuiltinAarch64Kernel::parse_strict(&kname)
            .and_then(emit_builtin_aarch64_kernel)
            .unwrap_or_else(|err| exit_a64_error("rejected", err.code(), err, 1)),
        (None, Some(ssa_path)) => {
            let ssa_src = std::fs::read_to_string(&ssa_path).unwrap_or_else(|err| {
                exit_a64_error(
                    "error",
                    "E_A64_LOWER_IO",
                    format!("failed to read `{ssa_path}`: {err}"),
                    1,
                )
            });
            let reg = CalleeRegistry::with_builtin_proved_kernels();
            let prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(&ssa_src, &reg)
                .unwrap_or_else(|err| exit_a64_error("rejected", "E_A64_LOWER_PARSE", err, 1));
            lower_nssa_to_aarch64(&prog)
                .unwrap_or_else(|err| exit_a64_error("rejected", err.code(), err, 1))
        }
        _ => exit_a64_error(
            "error",
            "E_A64_LOWER_USAGE",
            concat!(
                "compile-aarch64 requires exactly one of --kernel <name> or ",
                "--ssa <file.nssa> [--out-bin <path>] [--out-json <path>]"
            ),
            2,
        ),
    };

    write_a64_opt_file(out_bin.as_deref(), &lowered.bytes);
    let report = lowered.to_compile_report();
    let pretty = serde_json::to_string_pretty(&report).unwrap_or_default();
    write_a64_opt_file(out_json.as_deref(), pretty.as_bytes());
    println!("{pretty}");
}

fn run_json_request_cli(args: &[String]) {
    let input = if args.len() == 3 && args[1] == "--request" {
        std::fs::read_to_string(&args[2]).unwrap_or_else(|e| exit_json_plain_error(e, 2))
    } else {
        read_stdin_or_plain_exit()
    };
    let req: LowerRequest = serde_json::from_str(&input)
        .unwrap_or_else(|e| exit_json_plain_error(format!("invalid request: {e}"), 2));
    emit_json_or_plain_exit(dispatch(req), false);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-lower 0.1.0");
        return;
    }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h" | "help") {
        println!("{}", noble_lower_usage_text());
        return;
    }
    let rest = args.get(2..).unwrap_or(&[]);
    match args.get(1).map(String::as_str) {
        Some("evolve-passes") => return run_evolve_passes_cli(rest),
        Some("rep-transport-rsi") => return run_rep_transport_rsi_cli(rest),
        Some("opt-path-groupoid") => return run_opt_path_groupoid_cli(rest),
        Some("pack-multi-target") => return run_pack_multi_target_cli(rest),
        Some("publish-store") => return run_publish_store_cli(rest),
        Some("synth-check-nvme") => return noble_synth_check::main(),
        Some("propagate-hash") => {
            return noble_lower::propagate_hash::run_propagate_hash_cli(rest);
        }
        Some("refinement-store") if args.get(2).map(String::as_str) == Some("propagate-hash") => {
            return noble_lower::propagate_hash::run_propagate_hash_cli(
                args.get(3..).unwrap_or(&[]),
            );
        }
        _ => {}
    }
    if let Some(code) = try_dispatch_pcc_cli(&noble_os_port::StdHostIoPort::new(), &args) {
        if code != 0 {
            std::process::exit(code);
        }
        return;
    }
    // (Retired research-only lsp / check / rwkv7 subcommands with crates/noble-research)
    match args.get(1).map(String::as_str) {
        Some("compile-store-world-superopt") => run_compile_store_world_superopt_cli(rest),
        Some("compile-wasm") => run_compile_wasm_cli(rest),
        Some("compile-store-world-regalloc") => run_compile_store_world_regalloc_cli(rest),
        Some("compile-store-world") => run_compile_store_world_cli(rest),
        Some("compile-linked-call" | "lower-call") => run_compile_linked_call_cli(rest),
        Some("eval-linked-call") => run_eval_linked_call_cli(rest),
        Some("linked-callee-registry") => run_linked_callee_registry_cli(rest),
        Some("build-ffi") => run_build_ffi_cli(rest),
        Some("merkle-hash") => run_merkle_hash_cli(rest),
        Some("build-nssa") => run_build_nssa_cli(rest),
        Some("crossover-search") => run_crossover_search_cli(rest),
        Some("emit-avx2-pcc") => run_emit_pcc_cli(
            "emit-avx2-pcc",
            rest,
            |ssa_path, fn_name, out_elf_path| {
                run_emit_avx2_pcc(&EmitAvx2PccArgs {
                    ssa_path,
                    fn_name,
                    out_elf_path,
                })
            },
            |e| (e.code.as_ref(), &e.message),
        ),
        Some("emit-literal-find-avx2") => run_emit_literal_find_avx2_cli(rest),
        Some("emit-resp-index-pcc") => run_emit_pcc_cli(
            "emit-resp-index-pcc",
            rest,
            |ssa_path, fn_name, out_elf_path| {
                run_emit_resp_index_pcc(&EmitRespIndexPccArgs {
                    ssa_path,
                    fn_name,
                    out_elf_path,
                })
            },
            |e| (e.code.as_ref(), &e.message),
        ),
        Some("emit-avx512-pcc") => run_emit_pcc_cli(
            "emit-avx512-pcc",
            rest,
            |ssa_path, fn_name, out_elf_path| {
                run_emit_avx512_pcc(&EmitAvx512PccArgs {
                    ssa_path,
                    fn_name,
                    out_elf_path,
                })
            },
            |e| (e.code.as_ref(), &e.message),
        ),
        Some("emit-fnv1a-pcc") => run_emit_pcc_cli(
            "emit-fnv1a-pcc",
            rest,
            |ssa_path, fn_name, out_elf_path| {
                run_emit_fnv1a_pcc(&EmitFnv1aPccArgs {
                    ssa_path,
                    fn_name,
                    out_elf_path,
                })
            },
            |e| (e.code.as_ref(), &e.message),
        ),
        Some("emit-rfc1071-cksum-pcc") => run_emit_pcc_cli(
            "emit-rfc1071-cksum-pcc",
            rest,
            |ssa_path, fn_name, out_elf_path| {
                run_emit_rfc1071_cksum_pcc(&EmitRfc1071CksumPccArgs {
                    ssa_path,
                    fn_name,
                    out_elf_path,
                })
            },
            |e| (e.code.as_ref(), &e.message),
        ),
        Some("emit-bytes-eq-pcc") => run_emit_pcc_cli(
            "emit-bytes-eq-pcc",
            rest,
            |ssa_path, fn_name, out_elf_path| {
                run_emit_bytes_eq_pcc(&EmitBytesEqPccArgs {
                    ssa_path,
                    fn_name,
                    out_elf_path,
                })
            },
            |e| (e.code.as_ref(), &e.message),
        ),
        Some("build-unikernel" | "build-pvh-unikernel") => run_build_unikernel_cli(rest),
        Some("build-noble-os") => run_build_noble_os_cli(rest),
        Some("build-pure-noble-os") => run_build_pure_noble_os_cli(rest),
        Some("compile-aarch64") => run_compile_aarch64_cli(rest),
        _ => run_json_request_cli(&args),
    }
}
