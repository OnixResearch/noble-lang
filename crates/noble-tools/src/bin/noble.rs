#![forbid(unsafe_code)]
//! Unified User-Facing `noble` CLI Binary.
//!
//! Provides ergonomic inspection, schema-freeze validation, manifest validation,
//! and strict sibling-binary dispatching (`noble-lower`, `noble-witness-check`,
//! `noble-pcc`, `noble-pack`, `noble-iroh-store`, `noble-ci-gates`) with:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, exhaustive enum matching,
//!   and ZERO `..` struct wildcards.
//! - Bounded, symlink-rejecting regular-file reads.
//! - Direct `Command::new` arg forwarding (NEVER `sh -c`).

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use noble_tools::self_dogfood_gate::{
    run_self_dogfood_gate, run_spec_breaker_preflight, AlphaHashStageSummary,
    GatekeeperStageSummary, HygieneStageSummary, SelfDogfoodGateReport, SpecBreakerPreflightPolicy,
    SpecBreakerPreflightReport, SpecBreakerStageSummary, TwoLevelStageSummary,
};
use noble_tools::spec_guide::{
    parse_spec_cli_args, render_spec_guide_json, render_spec_guide_text, SpecCliAction,
    SpecGuideFormat, SPEC_CLI_HELP,
};
use noble_tools::stdlib_ffi_pack::{
    export_ffi_pack, parse_kernel_selection,
    reject_duplicate_json_keys as scan_reject_duplicate_json_keys, verify_ffi_pack, FfiPackConfig,
    FfiPackError, FfiPackExportResult, FfiPackKernelRecord, FfiPackManifest, FfiPackVerifyReport,
    FFI_PACK_SCHEMA_V1,
};
use noble_tools::two_level_guard::{run_two_level_spec_guard, TwoLevelGuardReport};
use noble_tools::valence_bridge::{
    export_valence_cache_for_nssa, extract_ct_secret_params,
    guard_nssa_with_fastvc_cache_and_hints, parse_and_validate_distilled_hints_json,
    parse_and_validate_valence_cache_json, DistilledHintMatch, DistilledHintStore,
    DistilledHintsLookupReport, FastVcDiagnostic, FastVcReport, NssaGuardDiagnostic,
    NssaGuardReport, NssaGuardedFunction, ValenceBridgeError, ValenceCacheFunctionLookup,
    ValenceCacheLookupReport, GUARD_NSSA_BATCH_SCHEMA_V1, MAX_DISTILLED_HINTS_BYTES,
    MAX_GUARD_NSSA_BYTES, MAX_VALENCE_CACHE_BYTES, MAX_VALENCE_EVIDENCE_BYTES,
};
use noble_tools::workflow_cli::{
    is_unpkg_magic, verify_unpkg_structural_bytes, E_NPKG_PROOF_REQUIRED, E_UNPKG_NOT_NPKG,
    UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export, BinaryDeltaHeader, MAX_DELTA_WIRE_BYTES, NLD1_SCHEMA_ID,
};
use noble_verify_core::lean_kernel_nostd::{
    BaseCheckpointRoots, DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat,
    NpkgContainerView, NpkgCoreAuth, NpkgCoreIsaProfile, NpkgElfKind, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_MAGIC_V2,
    NPKG_MAX_FILE_BYTES, NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE,
    NPKG_SYM_NAME_MAX, NPKG_VERSION_V2,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::option_b_dag::{
    decode_hex32_strict, ExportDag, ExportDeclDetail, NOSTD_PERMITTED_AXIOMS,
    OPTB_BASE_DECL_DIGEST_DOMAIN,
};
use noble_verify_core::ports::{NoStdLeanKernel, NOSTD_LEAN_KERNEL_ID};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::witness_envelope::{
    AllocationWitness, CalleeDependencyEntry, DependencyWitness, FragmentLayoutEntry,
    LayoutWitness, RewriteSite, RewriteWitness, SlotLocationKind, SlotWitnessEntry,
    WitnessEnvelopeV1, WITNESS_ENVELOPE_SCHEMA_V1,
};
use noble_verify_ext::encode_delta_from_dag;
use noble_verify_ext::npkg_recipe::{
    diff_npkg_provenance, evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind,
    NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeProvenanceV1, NpkgSemanticDiff,
    NpkgSliceRecipeEntry, NpkgSliceSemanticDiff, NpkgUpgradeDecision,
    E_NPKG_RECIPE_DIGEST_MISMATCH, E_NPKG_RECIPE_MISSING_FIELD, E_NPKG_RECIPE_MISSING_SLICE,
    E_NPKG_RECIPE_SLICE_MISMATCH, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
    E_NPKG_WITNESS_DIGEST_MISMATCH, E_NPKG_WITNESS_SLICE_MISMATCH, MANTLE_CASTORE_ROOT_PREFIX,
    NPKG_COMPACT_WITNESS_SCHEMA_V1, NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
};
use noble_verify_ext::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff,
    validate_blake3_hex64, NobleRecipeV1, NobleRecipeV1Params, RecipeTransformKind,
    SemanticCutoffDecision, E_RECIPE_DIGEST_MISMATCH, E_RECIPE_TOOLCHAIN_MISMATCH,
    MAX_RECIPE_JSON_BYTES, NOBLE_RECIPE_SCHEMA_V1,
};
use noble_verify_ext::vcgen_refine_pipeline::AnnotatedNssaSpec;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

const SCHEMA_BUILD_VERIFIED_V1: &str = "noble.build-verified.v1";
const BUILD_VERIFIED_BINDING_DOMAIN_V1: &str = "noble.build-verified.binding.v1";

const NOBLE_VERSION: &str = env!("CARGO_PKG_VERSION");

const SCHEMA_NPKG_V2: &str = "npkg/v2";
const SCHEMA_WITNESS_ENVELOPE_V1: &str = WITNESS_ENVELOPE_SCHEMA_V1;
const SCHEMA_PINNED_SPEC_MANIFEST_V2: &str = "noble-pinned-spec-manifest/v2";
const SCHEMA_PINNED_SPEC_MANIFEST_V1: &str = "noble-pinned-spec-manifest/v1";
const SCHEMA_LEAN435_NESTED_DETAIL_V1: &str = "noble-lean435-nested-detail/v1";
const SCHEMA_MANTLE_STORE_STATE_V2: &str = "mantle-store-state-v2";
const SCHEMA_MANTLE_OUTPUT_PATHINFO_V1: &str = "noble-mantle-output-pathinfo/v1";
const SCHEMA_NOBLE_RECIPE_V1: &str = NOBLE_RECIPE_SCHEMA_V1;
const SCHEMA_NPKG_RECIPE_PROVENANCE_V1: &str = NPKG_RECIPE_PROVENANCE_SCHEMA_V1;
const SCHEMA_NPKG_COMPACT_WITNESS_V1: &str = NPKG_COMPACT_WITNESS_SCHEMA_V1;

const MAX_MANIFEST_FILE_BYTES: u64 = 4 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SiblingBinary {
    NobleLower,
    NobleWitnessCheck,
    NoblePcc,
    NoblePack,
    NobleIrohStore,
    NobleCiGates,
}

impl SiblingBinary {
    const fn exe_name(self) -> &'static str {
        match self {
            Self::NobleLower => "noble-lower",
            Self::NobleWitnessCheck => "noble-witness-check",
            Self::NoblePcc => "noble-pcc",
            Self::NoblePack => "noble-pack",
            Self::NobleIrohStore => "noble-iroh-store",
            Self::NobleCiGates => "noble-ci-gates",
        }
    }
}

#[derive(Clone, Debug)]
struct CliError {
    code: &'static str,
    message: String,
    exit_code: u8,
}

impl CliError {
    fn with_exit(code: &'static str, message: impl Into<String>, exit_code: u8) -> Self {
        Self {
            code,
            message: message.into(),
            exit_code,
        }
    }

    fn usage(message: impl Into<String>) -> Self {
        Self::with_exit("E_NOBLE_CLI_USAGE", message, 2)
    }

    fn fail(code: &'static str, message: impl Into<String>) -> Self {
        Self::with_exit(code, message, 1)
    }

    fn help(cmd: &str) -> Self {
        Self::with_exit("E_NOBLE_CLI_HELP", format!("see usage for `{cmd}`"), 0)
    }
}

fn ensure_cli_usage(cond: bool, msg: impl FnOnce() -> String) -> Result<(), CliError> {
    if cond {
        Ok(())
    } else {
        Err(CliError::usage(msg()))
    }
}

fn cli_coded_err(code: &'static str, context: &str, sub_code: &str, sub_msg: &str) -> CliError {
    CliError::fail(code, format!("{context} ({sub_code}): {sub_msg}"))
}

const fn npkg_elf_kind_upper(kind: NpkgElfKind) -> &'static str {
    match kind {
        NpkgElfKind::Exec => "ET_EXEC",
        NpkgElfKind::Dyn => "ET_DYN",
    }
}

fn strip_nssa_line_comment(line: &str) -> &str {
    line.split("//").next().unwrap_or(line)
}

fn run_workflow_subcmd(
    res: Result<(), noble_tools::workflow_cli::WorkflowError>,
) -> Result<u8, CliError> {
    res.map(|()| 0).map_err(map_workflow_err)
}

fn ensure_cli_ok(
    cond: bool,
    code: &'static str,
    msg: impl FnOnce() -> String,
) -> Result<(), CliError> {
    if cond {
        Ok(())
    } else {
        Err(CliError::fail(code, msg()))
    }
}

fn ensure_promote_return_eq(
    label: &str,
    expected_rc: i64,
    orig_rc: u64,
    prom_rc: u64,
) -> Result<(), CliError> {
    let expected_u64 = expected_rc as u64;
    ensure_cli_ok(
        orig_rc == expected_u64 && prom_rc == expected_u64,
        "E_PROMOTE_DIFFERENTIAL_MISMATCH",
        || {
            format!(
                "{label}: return mismatch (expected={expected_rc}, original={}, promoted={})",
                orig_rc as i64, prom_rc as i64
            )
        },
    )
}

fn ensure_golden_tamper_rejected(
    canonical: &str,
    digest_hex: &str,
    tampered_parse_err_code: impl FnOnce(&[u8]) -> Option<&'static str>,
    expected_err_code: &'static str,
    fail_code: &'static str,
    field_name: &str,
) -> Result<(), CliError> {
    let mut bad_chars: Vec<char> = digest_hex.chars().collect();
    bad_chars[0] = if bad_chars[0] == '0' { '1' } else { '0' };
    let bad_hex: String = bad_chars.into_iter().collect();
    let tampered = canonical.replace(digest_hex, &bad_hex);
    ensure_cli_ok(
        tampered_parse_err_code(tampered.as_bytes()) == Some(expected_err_code),
        fail_code,
        || format!("negative control failed: tampered {field_name} was not rejected"),
    )
}

fn ensure_regular_file_type(meta: &fs::Metadata, path: &Path, desc: &str) -> Result<(), CliError> {
    ensure_cli_ok(
        meta.file_type().is_file(),
        "E_NOBLE_NOT_REGULAR_FILE",
        || format!("{desc}: `{}`", path.display()),
    )
}

fn ensure_cmd_output_ok(
    out: &std::process::Output,
    code: &'static str,
    prefix: &str,
    include_stdout: bool,
) -> Result<(), CliError> {
    ensure_cli_ok(out.status.success(), code, || {
        let stderr = String::from_utf8_lossy(&out.stderr);
        if include_stdout {
            format!(
                "{prefix}: stdout={} stderr={stderr}",
                String::from_utf8_lossy(&out.stdout),
            )
        } else {
            format!("{prefix}: {stderr}")
        }
    })
}

fn ensure_promote_eq<T: PartialEq + ?Sized>(
    actual: &T,
    expected: &T,
    msg: impl FnOnce() -> String,
) -> Result<(), CliError> {
    ensure_cli_ok(actual == expected, "E_PROMOTE_DIFFERENTIAL_MISMATCH", msg)
}

fn print_usage() {
    eprintln!(
        "usage: noble [--bin-dir <DIR>] <subcommand> [args...]\n\
         \n\
         Native subcommands:\n\
           init <DIR> [--name <PKG>] [--template kernel|stdlib-ffi] [--force] [--json]\n\
               Scaffold a new Noble project (noble.json, starter .nssa kernel, .gitignore, README.md).\n\
               Fail-closed if <DIR> is non-empty without --force.\n\
           export-ffi --out-dir <DIR> [--kernels all|<csv>] [--verify] [--json]\n\
               Export the drop-in stdlib FFI library pack (raw kernel .bin blobs, libnoble_verified.so,\n\
               C/Rust/Python/JS bindings, and manifest.json) and optionally verify integrity fail-closed.\n\
           version [--json]\n\
               Print Noble version, 4-layer identity scheme, default PQC/BLAKE3 posture, and frozen schemas.\n\
           spec [--json] [--section <all|nssa|identity|npkg|ratchets|dst>]\n\
               Print the Noble agent-onboarding specification guide (pure .nssa waist, 4-layer BLAKE3\n\
               identity, .npkg v3 admission, 22-gate ratchets, ChaosControl DST preflight; read-only).\n\
           spec why <SPEC_ID_OR_NAME> --store-dir <DIR> [--json]\n\
               Verify and print the BLAKE3-authenticated reflective `$ why` provenance record for a store node.\n\
           schemas [--json]\n\
               Print the frozen wire/container schema table and validate embedded golden fixtures fail-closed.\n\
           inspect-npkg --npkg <PATH> [--json]\n\
               Read-only structural inspection of a proof-carrying .npkg v3 container via noble-verify-core\n\
               (rejects .unpkg with E_UNPKG_NOT_NPKG and unproved legacy .npkg with E_NPKG_PROOF_REQUIRED;\n\
               inspection is NOT authentication or execution admission).\n\
           inspect-unpkg --unpkg <PATH> [--json]\n\
               Read-only structural BLAKE3 integrity inspection of an unverified .unpkg container\n\
               (`UNPK\\x01\\x00\\x00\\x00`; always reports kind=unpkg_unverified, proof_present=false, admitted=false).\n\
           verify-manifest --manifest <PATH> [--json]\n\
               Validate a strict-JSON noble-pinned-spec-manifest/v2 file (rejects v1 spec-only pins).\n\
           check <FILE.nssa> [--json]\n\
               Sub-50ms interactive static preflight of an .nssa kernel (full parse, whole-input\n\
               exhaustion, alpha-canonical ssa_blake3, definite assignment, linearity, and CT/loop\n\
               hazard audit; static_preflight_only, execution_admitted=false).\n\
           guard-nssa (<FILE.nssa>... | --stdin) [--fastvc] [--cache <FILE>] [--hints <FILE>] [--json]\n\
               Sub-50ms shift-left .nssa structural guard, canonical BLAKE3 kernel fingerprinter,\n\
               optional FastVC pre-check, optional Valence verification cache early-cutoff lookup,\n\
               and optional valence.distilled-hints.v1 synthesis hints (exits 0 on pass, 1 on error;\n\
               never admits execution).\n\
           build-verified <FILE.nssa> [--cache <FILE>] [--hints <FILE>] [--out-dir <DIR>] [--json]\n\
               Unified zero-bespoke-Lean build pipeline: guard-nssa + FastVC pre-check (fail-closed),\n\
               Valence proof-cache early-cutoff, optional distilled hints, and noble-lower codegen\n\
               (noble.build-verified.v1; never fabricates independent_kernel_verified=true or admits execution).\n\
           dogfood-gate [--repo-root <DIR>] [--json]\n\
               Execute Noble's own self-hosted .nssa dogfood & gatekeeper kernels (noble_hygiene_scan,\n\
               noble_alpha_hash_prep, agent_eval_admit), committed Spec-Breaker dossier preflight,\n\
               and Two-Level Equality Discipline guard (noble.dogfood-gate.v1; execution_admitted=false).\n\
           two-level-guard [--repo-root <DIR>] [--json]\n\
               Enforce Two-Level Equality Discipline across all committed Dual-Spec Dossiers (Level-1\n\
               purity + Level-0 strict ABI binding), cross-route ¬StrictByteEq ∧ SpecObsEq kernel\n\
               separation, and adversarial negative controls (noble.two-level-guard.v1; execution_admitted=false).\n\
           spec-breaker-gate <DOSSIER.json> [--repo-root <DIR>] [--strict-redteam] [--max-score <N>] [--json]\n\
               Mandatory Spec-Breaker anti-Goodharting pre-flight gate for Dual-Spec Dossiers\n\
               (enforces frozen status, canonical integrity, 100% mutation kill rate / E_SPEC_MUTANT_SURVIVED,\n\
               zero blocking critical findings, and 6-class red-team telemetry; execution_admitted=false).\n\
           valence-export --nssa <FILE> --spec-id <HEX> --contract-id <HEX> [--npkg <PATH>] [--evidence <PATH>] [--repo <NAME>] [--out <PATH>] [--json]\n\
               Export canonical valence.verification-cache.v1 receipts for .nssa kernels\n\
               (strict TCB: NEVER fabricates verified without real .npkg v3 or evidence verification).\n\
           recipe <inspect|cutoff|verify|replay-alpha> [args...]\n\
               Inspect noble-recipe/v1 derivations, evaluate 4-layer semantic early cutoff,\n\
               deterministically verify/replay recipes (Noble's `jj verify`), or run alpha-rename.\n\
           npkg <diff|reproduce|inspect-witness> [args...]\n\
               Compute 4-layer semantic diffs and upgrade-gate decisions across .npkg containers,\n\
               verify bit-exact .npkg provenance reproducibility, or inspect compact witnesses\n\
               (all checks are non-admitting: execution_admitted=false).\n\
           delta <encode|verify> [args...]\n\
               Encode Lean 4.35 exports into deterministic NLD1 binary Merkle-deltas or replay\n\
               them via the embedded #![no_std] CIC kernel (execution_admitted=false).\n\
           dag <encode|inspect|diff|store-put|store-get> [args...]\n\
               Encode .nssa into store-native NFD1 hash-consed binary SSA DAGs, inspect/verify\n\
               NFD1 files, diff alpha-equivalence, or persist/fetch NFD1 CAS blobs (execution_admitted=false).\n\
           ucm <init|add|update|move|alias|view|find|diff|merge|scratch|remote-pack|remote-verify> [args...]\n\
               Unison-grade store-first namespace branches, zero-cost rename/alias, reverse-dep propagation,\n\
               3-way merge, hash-cached scratchpad, signature/hash search, and .npkg v3 remote closures (execution_admitted=false).\n\
           view <FILE.nssa> [--style rust|c|nssa-annotated] [--json]\n\
               Strictly read-only, untrusted human syntax projection over canonical .nssa.\n\
           inspect <PATH(.nssa | .npkg | .unpkg | .nsto | dossier.json | .noble-cache)> [--json]\n\
               Read-only 4-layer identity and container/cache inspection (admitted=false).\n\
           run <ARTIFACT.npkg> [args...]\n\
               Fail-closed spec_verified admission and zero-unsafe W^X RX sealing (refuses .unpkg with E_UNPKG_EXECUTION_FORBIDDEN).\n\
           ouroboros <bootstrap|verify|status> [args...]\n\
               Deploy, audit, or inspect the 14-node Self-Hosted Ouroboros Noble Store DAG (.npkg v3 CAS,\n\
               Gen-1 -> Gen-2 zero-reproof hot-swap, 4-way fixed-point receipt) via noble-store-core.\n\
           store exec-live --store-dir <DIR> --kernel <PATH.nssa> [--arg0 <u64>]..[--arg5 <u64>] [--json]\n\
               Compile (or alpha-normalized early-cutoff reuse from CAS), fail-closed .npkg v3 admit + SealPermit\n\
               W^X seal, and live-execute native x86-64 machine bytes with NobleMemSem parity checking.\n\
           store ablate <PATH.nssa> --store-dir <DIR> [--args <a0,a1,...>] [--json]\n\
               Prove live dependency-cut invariance (irrelevant-input ablation with Lean stripped + required-dep\n\
               tamper/deletion fail-closed controls) and persist DependencyCutAblationReceipt.\n\
           store reflect --kernels-dir <DIR> --store-dir <DIR> [--max-candidates <N>] [--commit-world-root] [--json]\n\
               Discover disjoint repeated .nssa store-promotion candidates (via vein or built-in AST fallback),\n\
               write BLAKE3-signed ReflectiveWhyProvenance records, and emit ReflectiveDiscoveryReport.\n\
           store index-nfd1 --nssa <FILE> [--nssa <FILE>...] --store-dir <DIR> [--proof-blob <64-HEX>] [--json]\n\
               Lower .nssa kernel(s) into NFD1 FlatDagArena subgraphs, memoize them in the sharded CAS Merkle-HAMT,\n\
               and commit a monotonic MVCC WorldRootSnapshot to <DIR>/world_root.hex (execution_admitted=false).\n\
           store world-status --store-dir <DIR> [--json]\n\
               Load and BLAKE3-verify the current MVCC WorldRootSnapshot and count Merkle-reachable CAS blobs.\n\
           store promote --original <ORIG.nssa> --promoted <PROMOTED.nssa> --callee <CALLEE.nssa> --store-dir <DIR> [--json]\n\
               Verify a subtractive call_sw store-node promotion (exact callee ssa_blake3 binding, positive\n\
               non-ws byte reduction, and 100% differential parity) and persist receipt + `$ why` provenance.\n\
           store optimize-loop --kernel <PATH.nssa> --role <ROLE> --store-dir <DIR> [--inject-mutant] [--seed <u64>] [--vectors <N>] [--json]\n\
               Run the closed autonomous verified store-optimization loop (spec freeze, baseline/regalloc\n\
               lowering, ChaosControl DST pre-falsification + ddmin shrinking, Lean 4.35 .npkg v3 proof,\n\
               CAS publish, and live atomic W^X Gen 1 -> Gen 2 hot-swap with RX revocation).\n\
         \n\
         Unified workflow & sibling-binary dispatchers (strict Command::new forwarding, never sh -c):\n\
           build [args...]          -> unified 4-layer cached build (or noble-lower passthrough)\n\
           verify [pcc] [args...]   -> fail-closed spec_verified verifier (or noble-witness-check/noble-pcc)\n\
           prove [args...]          -> ergonomic alias to noble-pcc (or noble-witness-check for witness subcommands)\n\
           pack [args...]           -> unified .npkg v3 (proof-required) / .nsto packager (or noble-pack passthrough)\n\
           pack-unpkg [args...]     -> emit unverified .unpkg container (`UNPK\\x01\\x00\\x00\\x00`, admitted=false)\n\
           publish [args...]        -> ergonomic alias to noble-iroh-store [args...]\n\
           store [args...]          -> noble-iroh-store [args...]\n\
           tcb-footprint [args...]  -> noble-ci-gates tcb-footprint-report [args...]\n\
         \n\
         Global options:\n\
           --bin-dir <DIR>          Explicit directory to resolve sibling binaries (fail-closed if absent).\n\
           -h, --help, help         Show this usage text."
    );
}

fn map_workflow_err(err: noble_tools::workflow_cli::WorkflowError) -> CliError {
    CliError {
        code: err.code,
        message: err.message,
        exit_code: err.exit_code,
    }
}

fn map_view_err(err: noble_tools::view::ViewError) -> CliError {
    let exit_code = if err.code == noble_tools::view::E_NVIEW_USAGE
        || err.code == noble_tools::view::E_NVIEW_INVALID_STYLE
    {
        2
    } else {
        1
    };
    CliError {
        code: err.code,
        message: err.message,
        exit_code,
    }
}

fn should_passthrough_with_help(
    explicit_bin_dir: Option<&Path>,
    rest: &[String],
    subcommands: &[&str],
) -> bool {
    let first = rest.first().map(String::as_str);
    (explicit_bin_dir.is_some() && matches!(first, Some("--help" | "-h")))
        || first.is_some_and(|s| subcommands.contains(&s))
}

const PASSTHROUGH_BUILD_SUBCMDS: &[&str] = &[
    "compile-store-world",
    "compile-store-world-regalloc",
    "build-unikernel",
    "lower-nssa",
    "lower-store-world",
];

const PASSTHROUGH_PACK_SUBCMDS: &[&str] = &["pack-so", "pack-fat", "pack-elf", "sign"];

fn should_passthrough_verify(rest: &[String]) -> bool {
    matches!(
        rest.first().map(String::as_str),
        Some(
            "pcc"
                | "--pcc"
                | "verify-npkg"
                | "verify-receipt"
                | "verify-option-b-export"
                | "verify-lms-manifest"
        )
    )
}

fn dispatch_or_workflow(
    passthrough: bool,
    bin: SiblingBinary,
    explicit_bin_dir: Option<&Path>,
    rest: &[String],
    workflow_fn: fn(
        &[String],
        Option<&Path>,
    ) -> Result<(), noble_tools::workflow_cli::WorkflowError>,
) -> Result<u8, CliError> {
    if passthrough {
        cmd_dispatch(bin, &[], explicit_bin_dir, rest)
    } else {
        workflow_fn(rest, explicit_bin_dir).map_err(map_workflow_err)?;
        Ok(0)
    }
}

fn should_passthrough_pack_unpkg(rest: &[String]) -> bool {
    rest.iter().any(|arg| {
        matches!(
            arg.as_str(),
            "--elf" | "--input" | "--metadata" | "--config"
        )
    })
}

fn main() -> ExitCode {
    let raw_args: Vec<String> = env::args().skip(1).collect();
    match run_main(&raw_args) {
        Ok(code) => ExitCode::from(code),
        Err(err) => {
            eprintln!("error [{}]: {}", err.code, err.message);
            ExitCode::from(err.exit_code)
        }
    }
}

fn run_main(raw_args: &[String]) -> Result<u8, CliError> {
    let mut explicit_bin_dir: Option<PathBuf> = None;
    let mut idx = 0usize;

    while idx < raw_args.len() {
        let arg = raw_args[idx].as_str();
        if arg == "--bin-dir" {
            let dir = raw_args
                .get(idx + 1)
                .ok_or_else(|| CliError::usage("--bin-dir requires a directory argument"))?;
            explicit_bin_dir = Some(PathBuf::from(dir));
            idx += 2;
        } else if let Some(val) = arg.strip_prefix("--bin-dir=") {
            if val.is_empty() {
                return Err(CliError::usage("--bin-dir= requires a non-empty directory"));
            }
            explicit_bin_dir = Some(PathBuf::from(val));
            idx += 1;
        } else {
            break;
        }
    }

    let Some(sub) = raw_args.get(idx).map(String::as_str) else {
        print_usage();
        return Err(CliError::usage("missing subcommand"));
    };
    let rest = &raw_args[idx + 1..];

    match sub {
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(0)
        }
        "init" => {
            cmd_init(rest)?;
            Ok(0)
        }
        "export-ffi" => {
            cmd_export_ffi(rest)?;
            Ok(0)
        }
        "version" => {
            cmd_version(rest)?;
            Ok(0)
        }
        "spec" => {
            cmd_spec(rest)?;
            Ok(0)
        }
        "schemas" => {
            cmd_schemas(rest)?;
            Ok(0)
        }
        "inspect-npkg" => {
            cmd_inspect_npkg(rest)?;
            Ok(0)
        }
        "inspect-unpkg" => {
            cmd_inspect_unpkg(rest)?;
            Ok(0)
        }
        "verify-manifest" => {
            cmd_verify_manifest(rest)?;
            Ok(0)
        }
        "check" => {
            cmd_check(rest)?;
            Ok(0)
        }
        "guard-nssa" => cmd_guard_nssa(rest),
        "build-verified" => cmd_build_verified(rest, explicit_bin_dir.as_deref()),
        "dogfood-gate" => cmd_dogfood_gate(rest),
        "two-level-guard" => cmd_two_level_guard(rest),
        "spec-breaker-gate" => cmd_spec_breaker_gate(rest),
        "valence-export" => {
            cmd_valence_export(rest)?;
            Ok(0)
        }
        "recipe" => {
            cmd_recipe(rest)?;
            Ok(0)
        }
        "npkg" => {
            cmd_npkg(rest)?;
            Ok(0)
        }
        "delta" => {
            cmd_delta(rest)?;
            Ok(0)
        }
        "dag" => {
            noble_tools::dag_cli::run_dag_cli(rest).map_err(map_workflow_err)?;
            Ok(0)
        }
        "ucm" => {
            noble_tools::ucm_cli::run_ucm_cli(rest).map_err(map_workflow_err)?;
            Ok(0)
        }
        "view" => {
            noble_tools::view::run_view_cli(rest).map_err(map_view_err)?;
            Ok(0)
        }
        "inspect" => run_workflow_subcmd(noble_tools::workflow_cli::cmd_workflow_inspect(rest)),
        "run" => run_workflow_subcmd(noble_tools::workflow_cli::cmd_workflow_run(
            rest,
            explicit_bin_dir.as_deref(),
        )),
        "ouroboros" => {
            cmd_ouroboros(rest)?;
            Ok(0)
        }
        "build" => dispatch_or_workflow(
            should_passthrough_with_help(
                explicit_bin_dir.as_deref(),
                rest,
                PASSTHROUGH_BUILD_SUBCMDS,
            ),
            SiblingBinary::NobleLower,
            explicit_bin_dir.as_deref(),
            rest,
            noble_tools::workflow_cli::cmd_workflow_build,
        ),
        "verify" => {
            if should_passthrough_verify(rest) {
                cmd_dispatch_routed(SiblingRouteMode::Verify, explicit_bin_dir.as_deref(), rest)
            } else {
                run_workflow_subcmd(noble_tools::workflow_cli::cmd_workflow_verify(
                    rest,
                    explicit_bin_dir.as_deref(),
                ))
            }
        }
        "pack" => dispatch_or_workflow(
            should_passthrough_with_help(
                explicit_bin_dir.as_deref(),
                rest,
                PASSTHROUGH_PACK_SUBCMDS,
            ),
            SiblingBinary::NoblePack,
            explicit_bin_dir.as_deref(),
            rest,
            noble_tools::workflow_cli::cmd_workflow_pack,
        ),
        "pack-unpkg" => {
            if should_passthrough_pack_unpkg(rest) {
                let prefix = if rest.iter().any(|a| a == "--config") {
                    &["fat-pack-unpkg"][..]
                } else {
                    &["pack-unpkg"][..]
                };
                cmd_dispatch(
                    SiblingBinary::NoblePack,
                    prefix,
                    explicit_bin_dir.as_deref(),
                    rest,
                )
            } else {
                noble_tools::workflow_cli::cmd_workflow_pack_unpkg(
                    rest,
                    explicit_bin_dir.as_deref(),
                )
                .map_err(map_workflow_err)?;
                Ok(0)
            }
        }
        "prove" => cmd_dispatch_routed(SiblingRouteMode::Prove, explicit_bin_dir.as_deref(), rest),
        "publish" => cmd_dispatch(
            SiblingBinary::NobleIrohStore,
            &[],
            explicit_bin_dir.as_deref(),
            rest,
        ),
        "store" => match rest.first().map(String::as_str) {
            Some("exec-live") => {
                cmd_store_exec_live(&rest[1..])?;
                Ok(0)
            }
            Some("ablate") => {
                cmd_store_ablate(&rest[1..])?;
                Ok(0)
            }
            Some("reflect") => {
                cmd_store_reflect(&rest[1..])?;
                Ok(0)
            }
            Some("promote") => {
                cmd_store_promote(&rest[1..])?;
                Ok(0)
            }
            Some("optimize-loop") => {
                cmd_store_optimize_loop(&rest[1..])?;
                Ok(0)
            }
            Some("index-nfd1") => {
                cmd_store_index_nfd1(&rest[1..])?;
                Ok(0)
            }
            Some("world-status") => {
                cmd_store_world_status(&rest[1..])?;
                Ok(0)
            }
            _ => cmd_dispatch(
                SiblingBinary::NobleIrohStore,
                &[],
                explicit_bin_dir.as_deref(),
                rest,
            ),
        },
        "compose" => cmd_dispatch(
            SiblingBinary::NobleIrohStore,
            &[],
            explicit_bin_dir.as_deref(),
            rest,
        ),
        "tcb-footprint" => cmd_dispatch(
            SiblingBinary::NobleCiGates,
            &["tcb-footprint-report"],
            explicit_bin_dir.as_deref(),
            rest,
        ),
        other => {
            print_usage();
            Err(CliError::usage(format!("unknown subcommand `{other}`")))
        }
    }
}

fn parse_format_only(args: &[String], cmd_name: &str) -> Result<OutputFormat, CliError> {
    let mut format = OutputFormat::Text;
    for arg in args {
        match arg.as_str() {
            "--json" => format = OutputFormat::Json,
            "-h" | "--help" => {
                print_usage();
                return Err(CliError {
                    code: "E_NOBLE_CLI_HELP",
                    message: format!("see usage for `noble {cmd_name}`"),
                    exit_code: 0,
                });
            }
            other => {
                return Err(CliError::usage(format!(
                    "unknown argument `{other}` for `noble {cmd_name}`"
                )));
            }
        }
    }
    Ok(format)
}

fn cmd_version(args: &[String]) -> Result<(), CliError> {
    let format = parse_format_only(args, "version")?;
    let frozen_schemas = [
        SCHEMA_NPKG_V2,
        SCHEMA_WITNESS_ENVELOPE_V1,
        SCHEMA_PINNED_SPEC_MANIFEST_V2,
        SCHEMA_LEAN435_NESTED_DETAIL_V1,
        SCHEMA_MANTLE_STORE_STATE_V2,
        SCHEMA_MANTLE_OUTPUT_PATHINFO_V1,
        SCHEMA_NOBLE_RECIPE_V1,
        SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
        SCHEMA_NPKG_COMPACT_WITNESS_V1,
    ];
    let payload = json!({
        "tool": "noble",
        "version": NOBLE_VERSION,
        "identity_scheme": {
            "layers": ["spec_id", "contract_id", "abi_id", "impl_cert"],
            "hash": "BLAKE3-256",
            "domains": {
                "spec_id": "noble-spec/v1",
                "contract_id": "noble-contract/v1",
                "abi_id": "noble-abi/v1",
                "option_b_base_decl": OPTB_BASE_DECL_DIGEST_DOMAIN,
            }
        },
        "crypto_posture": {
            "default_hash": "BLAKE3-256",
            "default_signatures": "NIST SP 800-208 LMS/HSS-SHAKE256 (H5/H10, 1-level & 2-level)",
            "classical_signature_defaults": false,
            "keyless_mode": "noble-pinned-spec-manifest/v2 (per-symbol spec_id + artifact_blake3 + exec_offset)",
            "permitted_lean_axioms": NOSTD_PERMITTED_AXIOMS,
        },
        "frozen_schemas": frozen_schemas,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!("noble {NOBLE_VERSION}");
            println!(
                "  4-layer identity : spec_id -> contract_id -> abi_id -> impl_cert (BLAKE3-256)"
            );
            println!("  default crypto   : BLAKE3-256 + NIST SP 800-208 LMS/HSS-SHAKE256 (zero classical defaults)");
            println!("  keyless pins     : {SCHEMA_PINNED_SPEC_MANIFEST_V2} (v1 spec-only pins rejected)");
            println!("  permitted axioms : {}", NOSTD_PERMITTED_AXIOMS.join(", "));
            println!("  frozen schemas   : {}", frozen_schemas.join(", "));
        }
    }
    Ok(())
}

fn cmd_spec(args: &[String]) -> Result<(), CliError> {
    if args.first().map(String::as_str) == Some("why") {
        return cmd_spec_why(&args[1..]);
    }
    let action = parse_spec_cli_args(args).map_err(|err| CliError {
        code: err.code,
        message: err.message,
        exit_code: err.exit_code,
    })?;
    match action {
        SpecCliAction::Help => {
            println!("{SPEC_CLI_HELP}");
        }
        SpecCliAction::Render { section, format } => match format {
            SpecGuideFormat::Text => {
                print!("{}", render_spec_guide_text(section));
            }
            SpecGuideFormat::Json => emit_json_value(&render_spec_guide_json(section))?,
        },
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct SchemaValidationEntry {
    schema: &'static str,
    category: &'static str,
    owner: &'static str,
    golden_digest_blake3: String,
    fixture_status: &'static str,
    notes: &'static str,
}

fn cmd_schemas(args: &[String]) -> Result<(), CliError> {
    let format = parse_format_only(args, "schemas")?;
    let entries = validate_all_frozen_schemas()?;

    match format {
        OutputFormat::Json => {
            let schema_rows: Vec<Value> = entries
                .iter()
                .map(|entry| {
                    let SchemaValidationEntry {
                        schema,
                        category,
                        owner,
                        golden_digest_blake3,
                        fixture_status,
                        notes,
                    } = entry;
                    json!({
                        "schema": schema,
                        "category": category,
                        "owner": owner,
                        "golden_digest_blake3": golden_digest_blake3,
                        "fixture_status": fixture_status,
                        "notes": notes,
                    })
                })
                .collect();
            let out = json!({
                "tool": "noble",
                "version": NOBLE_VERSION,
                "all_golden_fixtures_valid": true,
                "schema_count": schema_rows.len(),
                "schemas": schema_rows,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!(
                "Noble Frozen Wire & Container Schemas ({} validated fail-closed):",
                entries.len()
            );
            for entry in &entries {
                let SchemaValidationEntry {
                    schema,
                    category,
                    owner,
                    golden_digest_blake3,
                    fixture_status,
                    notes,
                } = entry;
                println!(
                    "  - {schema:<34} [{category:<9}] status={fixture_status} owner={owner}\n      golden_blake3={golden_digest_blake3}\n      {notes}"
                );
            }
        }
    }
    Ok(())
}

fn validate_all_frozen_schemas() -> Result<Vec<SchemaValidationEntry>, CliError> {
    let npkg_digest = validate_golden_npkg_v2()?;
    let envelope_digest = validate_golden_witness_envelope_v1()?;
    let manifest_digest = validate_golden_pinned_spec_manifest_v2()?;
    let nested_detail_digest = validate_golden_lean435_nested_detail_v1()?;
    let mantle_state_digest = validate_golden_mantle_store_state_v2()?;
    let mantle_pathinfo_digest = validate_golden_mantle_output_pathinfo_v1()?;
    let recipe_digest = validate_golden_noble_recipe_v1()?;
    let npkg_provenance_digest = validate_golden_npkg_recipe_provenance_v1()?;
    let npkg_compact_witness_digest = validate_golden_npkg_compact_witness_v1()?;

    Ok(vec![
        SchemaValidationEntry {
            schema: SCHEMA_NPKG_V2,
            category: "container",
            owner: "noble-verify-core::npkg_core",
            golden_digest_blake3: npkg_digest,
            fixture_status: "PASS",
            notes: "512-byte BLAKE3-sealed header, 4096-byte aligned sections, flat 128-byte symtab, NFAT multi-ISA directory",
        },
        SchemaValidationEntry {
            schema: SCHEMA_WITNESS_ENVELOPE_V1,
            category: "wire-json",
            owner: "noble-verify-core::witness_envelope",
            golden_digest_blake3: envelope_digest,
            fixture_status: "PASS",
            notes: "Strict data-only untrusted compiler hints (allocation/rewrite/dependency/layout); zero verification claims",
        },
        SchemaValidationEntry {
            schema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
            category: "policy",
            owner: "noble-witness-check::npkg::pinned",
            golden_digest_blake3: manifest_digest,
            fixture_status: "PASS",
            notes: "Per-symbol spec_id + artifact_blake3 + exec_offset keyless pins; spec-only v1 manifests rejected fail-closed",
        },
        SchemaValidationEntry {
            schema: SCHEMA_LEAN435_NESTED_DETAIL_V1,
            category: "proof-pin",
            owner: "noble-verify-core::option_b_dag",
            golden_digest_blake3: nested_detail_digest,
            fixture_status: "PASS",
            notes: "Full ExportDeclDetail (Ind/Ctor/Rec + Rec.rules RHS) BLAKE3 pin domain for Lean 4.35 Init nested inductives",
        },
        SchemaValidationEntry {
            schema: SCHEMA_MANTLE_STORE_STATE_V2,
            category: "store",
            owner: "noble-store-core::mantle_compat",
            golden_digest_blake3: mantle_state_digest,
            fixture_status: "PASS",
            notes: "Mantle Snix/Casita store identity record with explicit backend capability profile and no-clobber preflight",
        },
        SchemaValidationEntry {
            schema: SCHEMA_MANTLE_OUTPUT_PATHINFO_V1,
            category: "store",
            owner: "noble-store-core::mantle_compat",
            golden_digest_blake3: mantle_pathinfo_digest,
            fixture_status: "PASS",
            notes: "Content-bound Mantle output pathinfo (digest20_hex + content_size + content_blake3 + signer_name)",
        },
        SchemaValidationEntry {
            schema: SCHEMA_NOBLE_RECIPE_V1,
            category: "wire-json",
            owner: "noble-verify-core::recipe",
            golden_digest_blake3: recipe_digest,
            fixture_status: "PASS",
            notes: "Proof-carrying derivation recipe (4-layer identities, pinned toolchain, proved rule_hashes, BLAKE3 self-digest; zero execution admission)",
        },
        SchemaValidationEntry {
            schema: SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
            category: "wire-json",
            owner: "noble-verify-core::npkg_recipe",
            golden_digest_blake3: npkg_provenance_digest,
            fixture_status: "PASS",
            notes: "Embedded .npkg metadata recipe provenance binding package_recipe + per-ISA slice_recipes with domain-separated BLAKE3 self-digest",
        },
        SchemaValidationEntry {
            schema: SCHEMA_NPKG_COMPACT_WITNESS_V1,
            category: "wire-json",
            owner: "noble-verify-core::npkg_recipe",
            golden_digest_blake3: npkg_compact_witness_digest,
            fixture_status: "PASS",
            notes: "Compact .npkg witness transport pointer (ChunkedCastoreManifestRef) or proved rewrite trace (ProvedRewriteTraceWitness); NEVER standalone admission",
        },
    ])
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v.saturating_add(align.saturating_sub(rem))
    }
}

fn make_golden_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_golden_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

fn validate_golden_npkg_v2() -> Result<String, CliError> {
    let spec_id = *blake3::hash(b"noble-schema-freeze/npkg-v2/spec").as_bytes();
    let contract_id = *blake3::hash(b"noble-schema-freeze/npkg-v2/contract").as_bytes();
    let abi_id = *blake3::hash(b"noble-schema-freeze/npkg-v2/abi").as_bytes();

    let x86_slice = b"\x7fELF-noble-golden-x86-64-avx512vl";
    let arm_slice = b"\x7fELF-noble-golden-aarch64-neon";
    let nfat = build_golden_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx512Vl, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);

    let mut exec_text = vec![0u8; 4096 + 8];
    exec_text[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_text[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&make_golden_symtab_entry(
        "noble_blake3_compress",
        0,
        4,
        8,
        "x86_64-avx512vl",
    ));
    symtab.extend_from_slice(&make_golden_symtab_entry(
        "noble_blake3_compress",
        4096,
        8,
        8,
        "aarch64-neon",
    ));
    let meta = br#"{"schema":"npkg-fat-metadata/v1"}"#;

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(meta);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(&exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&nfat);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
    let payload_b3 = *blake3::hash(&nfat).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(meta).as_bytes();
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&2u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(meta.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    let view = verify_npkg_structural_bytes(&out).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_INVALID",
            format!("golden npkg/v2 fixture failed structural check: {e}"),
        )
    })?;
    if view.format() != NpkgContainerFormat::FatMultiIsaV2
        || view.version() != NPKG_VERSION_V2
        || view.fat_slices().len() != 2
    {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_INVALID",
            "golden npkg/v2 fixture did not decode as 2-slice FatMultiIsaV2",
        ));
    }
    // Verify negative control: v1 magic with v2 version must fail closed.
    let mut bad = out.clone();
    bad[0..8].copy_from_slice(&NPKG_MAGIC);
    if verify_npkg_structural_bytes(&bad).is_ok() {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_INVALID",
            "negative control failed: mismatched magic/version accepted",
        ));
    }
    Ok(encode_hex(view.header_blake3()))
}

fn validate_golden_witness_envelope_v1() -> Result<String, CliError> {
    let env = WitnessEnvelopeV1::new(
        Some(AllocationWitness {
            frame_bytes: 64,
            saved_callee_regs: vec!["rbx".to_string(), "r12".to_string()],
            slots: vec![
                SlotWitnessEntry {
                    slot: 0,
                    location: SlotLocationKind::Reg("rdi".to_string()),
                },
                SlotWitnessEntry {
                    slot: 1,
                    location: SlotLocationKind::Stack { rbp_offset: 8 },
                },
                SlotWitnessEntry {
                    slot: 2,
                    location: SlotLocationKind::Const(42),
                },
                SlotWitnessEntry {
                    slot: 3,
                    location: SlotLocationKind::Folded,
                },
                SlotWitnessEntry {
                    slot: 4,
                    location: SlotLocationKind::Dead,
                },
            ],
        }),
        Some(RewriteWitness {
            pass_name: "superopt_peephole".to_string(),
            rewritten_sites: vec![RewriteSite {
                offset: 16,
                original_len: 4,
                rewritten_len: 3,
                rule_id: "shift_by_one".to_string(),
            }],
        }),
        Some(DependencyWitness {
            callees: vec![CalleeDependencyEntry {
                symbol: "noble_blake3_compress".to_string(),
                artifact_blake3_hex: "aa".repeat(32),
                call_offset: 32,
            }],
        }),
        Some(LayoutWitness {
            text_bytes: 64,
            epilogue_offset: 56,
            fragments: vec![FragmentLayoutEntry {
                offset: 0,
                len: 56,
                jump_targets: vec![56],
            }],
        }),
    );
    let canonical = env.to_canonical_json();
    let reparsed = WitnessEnvelopeV1::from_strict_json(&canonical).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_ENVELOPE_INVALID",
            format!("golden witness envelope failed strict parse: {e}"),
        )
    })?;
    if reparsed != env {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_ENVELOPE_INVALID",
            "golden witness envelope roundtrip mismatch",
        ));
    }
    let digest = reparsed.digest_blake3().map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_ENVELOPE_INVALID",
            format!("golden witness envelope digest failed: {e}"),
        )
    })?;
    Ok(encode_hex(&digest))
}

fn validate_golden_pinned_spec_manifest_v2() -> Result<String, CliError> {
    let golden = r#"{"schema":"noble-pinned-spec-manifest/v2","witness":"symbol_receipts","symbol_receipts_blake3":"1111111111111111111111111111111111111111111111111111111111111111","abi_id":"2222222222222222222222222222222222222222222222222222222222222222","contract_id":"3333333333333333333333333333333333333333333333333333333333333333","symbols":{"noble_blake3_compress":{"spec_id":"4444444444444444444444444444444444444444444444444444444444444444","artifact_blake3":"5555555555555555555555555555555555555555555555555555555555555555","exec_offset":0}}}"#;
    let parsed = parse_pinned_spec_manifest_v2_strict(golden)?;
    // Negative control: v1 must fail closed with E_NPKG_PINNED_SPEC_V1_REJECTED.
    let v1 = r#"{"schema":"noble-pinned-spec-manifest/v1","symbols":{"noble_blake3_compress":"4444444444444444444444444444444444444444444444444444444444444444"}}"#;
    match parse_pinned_spec_manifest_v2_strict(v1) {
        Err(err) if err.code == "E_NPKG_PINNED_SPEC_V1_REJECTED" => {}
        _ => {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_MANIFEST_INVALID",
                "negative control failed: v1 manifest was not rejected with E_NPKG_PINNED_SPEC_V1_REJECTED",
            ));
        }
    }
    Ok(parsed.manifest_blake3_hex)
}

fn validate_golden_lean435_nested_detail_v1() -> Result<String, CliError> {
    let ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"FreezeUnit\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":3,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":1}],\"k\":true,\"isUnsafe\":false}]}}\n"
    );
    let dag = ExportDag::parse_ndjson(ndjson.as_bytes(), 65_536).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID",
            format!("golden leanexport DAG failed parse: {e}"),
        )
    })?;
    let rec_decl = dag.get_decl_by_str("FreezeUnit.rec").ok_or_else(|| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID",
            "golden leanexport DAG missing FreezeUnit.rec",
        )
    })?;
    let mut h = blake3::Hasher::new();
    h.update(SCHEMA_LEAN435_NESTED_DETAIL_V1.as_bytes());
    h.update(&[0u8]);
    let decl_digest = dag
        .compute_transitive_decl_digest("FreezeUnit.rec")
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID", e.to_string()))?;
    h.update(&decl_digest);
    match &rec_decl.detail {
        ExportDeclDetail::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            h.update(&num_params.to_le_bytes());
            h.update(&num_indices.to_le_bytes());
            h.update(&num_motives.to_le_bytes());
            h.update(&num_minors.to_le_bytes());
            h.update(&[u8::from(*k)]);
            h.update(&(all.len() as u64).to_le_bytes());
            h.update(&(rules.len() as u64).to_le_bytes());
            for rule in rules {
                let rhs_digest = dag.expr_merkle_digest(rule.rhs).map_err(|e| {
                    CliError::fail("E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID", e.to_string())
                })?;
                h.update(&rule.nfields.to_le_bytes());
                h.update(&rhs_digest);
            }
        }
        ExportDeclDetail::Axiom
        | ExportDeclDetail::Def { hints: _ }
        | ExportDeclDetail::Thm
        | ExportDeclDetail::Opaque
        | ExportDeclDetail::Quot { quot_kind: _ }
        | ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            all: _,
            ctors: _,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        }
        | ExportDeclDetail::Ctor {
            induct: _,
            cidx: _,
            num_params: _,
            num_fields: _,
        } => {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_NESTED_DETAIL_INVALID",
                "FreezeUnit.rec did not decode as ExportDeclDetail::Rec",
            ));
        }
    }
    Ok(encode_hex(h.finalize().as_bytes()))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct GoldenMantleStoreStateV2 {
    schema: String,
    store_id: String,
    backend: String,
    overlay_composition: bool,
    unsigned_admission: bool,
    max_root_changes: Option<u32>,
}

fn validate_golden_mantle_store_state_v2() -> Result<String, CliError> {
    let golden = r#"{"schema":"mantle-store-state-v2","store_id":"noble-mantle-golden-casita","backend":"casita","overlay_composition":false,"unsigned_admission":false,"max_root_changes":1024}"#;
    reject_duplicate_json_keys(golden)?;
    let parsed: GoldenMantleStoreStateV2 = serde_json::from_str(golden).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_STATE_INVALID",
            format!("golden mantle-store-state-v2 parse failed: {e}"),
        )
    })?;
    let GoldenMantleStoreStateV2 {
        schema,
        store_id,
        backend,
        overlay_composition,
        unsigned_admission,
        max_root_changes,
    } = parsed;
    if schema != SCHEMA_MANTLE_STORE_STATE_V2
        || store_id.is_empty()
        || backend != "casita"
        || overlay_composition
        || unsigned_admission
        || max_root_changes != Some(1024)
    {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_STATE_INVALID",
            "golden mantle-store-state-v2 invariant mismatch",
        ));
    }
    Ok(encode_hex(blake3::hash(golden.as_bytes()).as_bytes()))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct GoldenMantleOutputPathInfoV1 {
    schema: String,
    digest20_hex: String,
    content_size: u64,
    content_blake3: String,
    signer_name: String,
}

fn validate_golden_mantle_output_pathinfo_v1() -> Result<String, CliError> {
    let payload = b"noble-mantle-golden-output-bytes";
    let content_b3 = encode_hex(blake3::hash(payload).as_bytes());
    let digest20_hex = content_b3[0..40].to_string();
    let golden = format!(
        r#"{{"schema":"{SCHEMA_MANTLE_OUTPUT_PATHINFO_V1}","digest20_hex":"{digest20_hex}","content_size":{},"content_blake3":"{content_b3}","signer_name":"noble-casita-golden"}}"#,
        payload.len()
    );
    reject_duplicate_json_keys(&golden)?;
    let parsed: GoldenMantleOutputPathInfoV1 = serde_json::from_str(&golden).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_PATHINFO_INVALID",
            format!("golden noble-mantle-output-pathinfo/v1 parse failed: {e}"),
        )
    })?;
    let GoldenMantleOutputPathInfoV1 {
        schema,
        digest20_hex: parsed_d20,
        content_size,
        content_blake3: parsed_b3,
        signer_name,
    } = parsed;
    let decoded_b3 = decode_hex32_strict(&parsed_b3).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_PATHINFO_INVALID",
            format!("invalid content_blake3 hex: {e}"),
        )
    })?;
    if schema != SCHEMA_MANTLE_OUTPUT_PATHINFO_V1
        || parsed_d20.len() != 40
        || !parsed_d20
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        || content_size != payload.len() as u64
        || &decoded_b3 != blake3::hash(payload).as_bytes()
        || signer_name.is_empty()
    {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_MANTLE_PATHINFO_INVALID",
            "golden noble-mantle-output-pathinfo/v1 invariant mismatch",
        ));
    }
    Ok(encode_hex(blake3::hash(golden.as_bytes()).as_bytes()))
}

fn validate_golden_noble_recipe_v1() -> Result<String, CliError> {
    let parent_src =
        "fn add_golden(%a: u64, %b: u64) -> u64 {\n  %tmp = i64.add %a, %b\n  ret %tmp\n}\n";
    let renamed = alpha_rename_nssa_ident(parent_src, "%tmp", "%sum").map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden alpha_rename_nssa_ident failed: {e}"),
        )
    })?;
    let parent_canon = compute_alpha_canonical_ssa_blake3(parent_src);
    let renamed_canon = compute_alpha_canonical_ssa_blake3(&renamed);
    if parent_canon != renamed_canon {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            "golden alpha-rename did not preserve alpha-canonical SSA digest",
        ));
    }
    let toolchain = encode_hex(blake3::hash(b"noble-schema-freeze/recipe-v1/toolchain").as_bytes());
    let contract_id =
        encode_hex(blake3::hash(b"noble-schema-freeze/recipe-v1/contract").as_bytes());
    let abi_id = encode_hex(blake3::hash(b"noble-schema-freeze/recipe-v1/abi").as_bytes());
    let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: encode_hex(blake3::hash(parent_src.as_bytes()).as_bytes()),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: contract_id.clone(),
        parent_abi_id: abi_id.clone(),
        pinned_toolchain_blake3: toolchain.clone(),
        transform: RecipeTransformKind::AstAlphaRefactor,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"from":"%tmp","to":"%sum"}"#.to_string(),
        expected_output_blake3: encode_hex(blake3::hash(renamed.as_bytes()).as_bytes()),
        expected_canonical_ssa_blake3: renamed_canon,
        expected_contract_id: contract_id,
        expected_abi_id: abi_id,
    })
    .map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden noble-recipe/v1 build failed: {e}"),
        )
    })?;

    let canonical = recipe.to_canonical_json();
    let parsed = NobleRecipeV1::from_json_bytes(canonical.as_bytes()).map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden noble-recipe/v1 parse failed: {e}"),
        )
    })?;
    if parsed != recipe {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            "golden noble-recipe/v1 roundtrip mismatch",
        ));
    }
    parsed
        .verify_replayed_output(renamed.as_bytes(), &toolchain)
        .map_err(|e| {
            CliError::fail(
                "E_SCHEMA_GOLDEN_RECIPE_INVALID",
                format!("golden noble-recipe/v1 replay verification failed: {e}"),
            )
        })?;
    let cutoff = evaluate_semantic_early_cutoff(
        &parsed.parent_layer_identity(),
        &parsed.expected_layer_identity(),
    )
    .map_err(|e| {
        CliError::fail(
            "E_SCHEMA_GOLDEN_RECIPE_INVALID",
            format!("golden noble-recipe/v1 cutoff failed: {e}"),
        )
    })?;
    match cutoff {
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3,
        } if canonical_ssa_blake3 == parent_canon => {}
        _ => {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_RECIPE_INVALID",
                "golden noble-recipe/v1 did not yield AstAlphaIdenticalSkipAll",
            ));
        }
    }

    // Negative control: 1-char tampered recipe_blake3 MUST fail closed with E_RECIPE_DIGEST_MISMATCH.
    ensure_golden_tamper_rejected(
        &canonical,
        &parsed.recipe_blake3,
        |b| NobleRecipeV1::from_json_bytes(b).err().map(|e| e.code),
        E_RECIPE_DIGEST_MISMATCH,
        "E_SCHEMA_GOLDEN_RECIPE_INVALID",
        "recipe_blake3",
    )?;
    Ok(parsed.recipe_blake3)
}

fn validate_golden_npkg_recipe_provenance_v1() -> Result<String, CliError> {
    let ssa = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/ssa").as_bytes());
    let contract = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/contract").as_bytes());
    let abi_pkg = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/abi-fat").as_bytes());
    let abi_x86 = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/abi-x86").as_bytes());
    let abi_arm = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/abi-arm").as_bytes());
    let tc = encode_hex(blake3::hash(b"noble-schema-freeze/npkg-prov/toolchain").as_bytes());
    let x86_b3 = encode_hex(blake3::hash(b"\x7fELF-golden-x86-slice").as_bytes());
    let arm_b3 = encode_hex(blake3::hash(b"\x7fELF-golden-arm-slice").as_bytes());
    let nfat_b3 = encode_hex(blake3::hash(b"NFAT-golden-payload").as_bytes());

    let pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: ssa.clone(),
        parent_canonical_ssa_blake3: ssa.clone(),
        parent_contract_id: contract.clone(),
        parent_abi_id: abi_pkg.clone(),
        pinned_toolchain_blake3: tc.clone(),
        transform: RecipeTransformKind::PackFatNpkgV2,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"symbol":"noble_golden"}"#.to_string(),
        expected_output_blake3: nfat_b3,
        expected_canonical_ssa_blake3: ssa.clone(),
        expected_contract_id: contract.clone(),
        expected_abi_id: abi_pkg,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let x86_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: ssa.clone(),
        parent_canonical_ssa_blake3: ssa.clone(),
        parent_contract_id: contract.clone(),
        parent_abi_id: abi_x86.clone(),
        pinned_toolchain_blake3: tc.clone(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"x86_64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: x86_b3.clone(),
        expected_canonical_ssa_blake3: ssa.clone(),
        expected_contract_id: contract.clone(),
        expected_abi_id: abi_x86,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let arm_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: ssa.clone(),
        parent_canonical_ssa_blake3: ssa.clone(),
        parent_contract_id: contract.clone(),
        parent_abi_id: abi_arm.clone(),
        pinned_toolchain_blake3: tc,
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"a64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: arm_b3.clone(),
        expected_canonical_ssa_blake3: ssa,
        expected_contract_id: contract,
        expected_abi_id: abi_arm,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let s_x86 = NpkgSliceRecipeEntry::new("x86_64-baseline", x86_b3, 21, x86_recipe)
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    let s_arm = NpkgSliceRecipeEntry::new("aarch64-neon", arm_b3, 21, arm_recipe)
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;

    let prov = NpkgRecipeProvenanceV1::build(pkg_recipe, vec![s_x86, s_arm])
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    let canonical = prov.to_canonical_json();
    let parsed = NpkgRecipeProvenanceV1::from_json_bytes(canonical.as_bytes())
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    if parsed != prov {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_PROV_INVALID",
            "golden npkg-recipe-provenance/v1 roundtrip mismatch",
        ));
    }

    let wrapped = format!(r#"{{"schema":"npkg-fat-metadata/v1","recipe_provenance":{canonical}}}"#);
    let extracted = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(wrapped.as_bytes())
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_NPKG_PROV_INVALID", e.to_string()))?;
    if extracted.as_ref() != Some(&prov) {
        return Err(CliError::fail(
            "E_SCHEMA_GOLDEN_NPKG_PROV_INVALID",
            "golden npkg-recipe-provenance/v1 metadata extraction mismatch",
        ));
    }

    // Negative control: 1-char tampered provenance_blake3 MUST fail closed.
    ensure_golden_tamper_rejected(
        &canonical,
        &prov.provenance_blake3,
        |b| {
            NpkgRecipeProvenanceV1::from_json_bytes(b)
                .err()
                .map(|e| e.code)
        },
        E_NPKG_RECIPE_DIGEST_MISMATCH,
        "E_SCHEMA_GOLDEN_NPKG_PROV_INVALID",
        "provenance_blake3",
    )?;

    Ok(prov.provenance_blake3)
}

fn validate_golden_npkg_compact_witness_v1() -> Result<String, CliError> {
    let castore_root = format!(
        "{MANTLE_CASTORE_ROOT_PREFIX}{}",
        encode_hex(blake3::hash(b"noble-schema-freeze/compact-witness/castore").as_bytes())
    );
    let chunked = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
        full_proof_blake3: encode_hex(
            blake3::hash(b"noble-schema-freeze/compact-witness/full-proof").as_bytes(),
        ),
        manifest_castore_root: castore_root,
        chunk_count: 16,
        total_logical_bytes: 2_097_152,
        shared_base_chunks: 14,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string()))?;

    let opt_slice_b3 =
        encode_hex(blake3::hash(b"noble-schema-freeze/compact-witness/opt-slice").as_bytes());
    let trace = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
        base_slice_blake3: encode_hex(
            blake3::hash(b"noble-schema-freeze/compact-witness/base-slice").as_bytes(),
        ),
        optimized_slice_blake3: opt_slice_b3.clone(),
        base_receipt_blake3: encode_hex(
            blake3::hash(b"noble-schema-freeze/compact-witness/base-receipt").as_bytes(),
        ),
        rule_hashes: vec![encode_hex(
            blake3::hash(b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact")
                .as_bytes(),
        )],
        rule_offsets: vec![0u32],
        ct_checked_final_program: true,
        step_bound_non_increasing: true,
        byte_len_before: 64,
        byte_len_after: 60,
    })
    .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string()))?;

    for w in [&chunked, &trace] {
        if w.trust_role() != NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID",
                "compact witness trust role invariant violated",
            ));
        }
        let canon = w.to_canonical_json();
        let reparsed = NpkgCompactWitnessV1::from_json_bytes(canon.as_bytes()).map_err(|e| {
            CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string())
        })?;
        if &reparsed != w {
            return Err(CliError::fail(
                "E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID",
                "compact witness roundtrip mismatch",
            ));
        }
    }
    trace
        .verify_against_slice_digest(&opt_slice_b3)
        .map_err(|e| CliError::fail("E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID", e.to_string()))?;

    // Negative control: 1-char tampered witness_blake3 MUST fail closed.
    let trace_json = trace.to_canonical_json();
    ensure_golden_tamper_rejected(
        &trace_json,
        &trace.witness_blake3,
        |b| {
            NpkgCompactWitnessV1::from_json_bytes(b)
                .err()
                .map(|e| e.code)
        },
        E_NPKG_WITNESS_DIGEST_MISMATCH,
        "E_SCHEMA_GOLDEN_COMPACT_WITNESS_INVALID",
        "witness_blake3",
    )?;

    let mut h = blake3::Hasher::new();
    h.update(SCHEMA_NPKG_COMPACT_WITNESS_V1.as_bytes());
    h.update(&[0u8]);
    h.update(chunked.witness_blake3.as_bytes());
    h.update(&[0u8]);
    h.update(trace.witness_blake3.as_bytes());
    Ok(encode_hex(h.finalize().as_bytes()))
}

fn ensure_not_symlink_meta(
    meta: &fs::Metadata,
    path: &Path,
    verb: &str,
    label: &str,
) -> Result<(), CliError> {
    ensure_cli_ok(
        !meta.file_type().is_symlink(),
        "E_NOBLE_SYMLINK_REJECTED",
        || format!("refusing to {verb} for {label}: `{}`", path.display()),
    )
}

fn apply_linux_nofollow(open_opts: &mut fs::OpenOptions) {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        open_opts.custom_flags(0x20000); // O_NOFOLLOW (zero symlink TOCTOU)
    }
    #[cfg(not(target_os = "linux"))]
    let _ = open_opts;
}

fn write_regular_file_no_symlink(path: &Path, bytes: &[u8], label: &str) -> Result<(), CliError> {
    if let Ok(meta) = fs::symlink_metadata(path) {
        ensure_not_symlink_meta(&meta, path, "write through symlink", label)?;
        ensure_regular_file_type(
            &meta,
            path,
            &format!("refusing to write non-regular file for {label}"),
        )?;
    }
    let mut open_opts = fs::OpenOptions::new();
    open_opts.write(true).create(true).truncate(true);
    apply_linux_nofollow(&mut open_opts);
    let mut file = open_opts.open(path).map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_WRITE",
            format!(
                "failed to open {label} `{}` for writing: {e}",
                path.display()
            ),
        )
    })?;
    use std::io::Write as _;
    file.write_all(bytes).map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_WRITE",
            format!("failed to write {label} `{}`: {e}", path.display()),
        )
    })?;
    Ok(())
}

fn read_regular_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, CliError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_READ",
            format!("failed to stat {label} `{}`: {e}", path.display()),
        )
    })?;
    ensure_not_symlink_meta(&meta, path, "read symlink", label)?;
    ensure_regular_file_type(&meta, path, &format!("{label} is not a regular file"))?;
    if meta.len() > max_bytes {
        return Err(CliError::fail(
            "E_NOBLE_FILE_TOO_LARGE",
            format!(
                "{label} `{}` size {} B exceeds limit {} B",
                path.display(),
                meta.len(),
                max_bytes
            ),
        ));
    }
    let mut open_opts = fs::OpenOptions::new();
    open_opts.read(true);
    apply_linux_nofollow(&mut open_opts);
    let file = open_opts.open(path).map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_READ",
            format!("failed to open {label} `{}`: {e}", path.display()),
        )
    })?;
    let opened_meta = file.metadata().map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_READ",
            format!("failed to fstat {label} `{}`: {e}", path.display()),
        )
    })?;
    ensure_regular_file_type(
        &opened_meta,
        path,
        &format!("{label} is not a regular file after open"),
    )?;
    let cap = usize::try_from(meta.len()).unwrap_or(0);
    let mut buf = Vec::with_capacity(cap);
    let limit = max_bytes.saturating_add(1);
    file.take(limit).read_to_end(&mut buf).map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_READ",
            format!("failed to read {label} `{}`: {e}", path.display()),
        )
    })?;
    if (buf.len() as u64) > max_bytes {
        return Err(CliError::fail(
            "E_NOBLE_FILE_TOO_LARGE",
            format!(
                "{label} `{}` grew past limit {} B during read",
                path.display(),
                max_bytes
            ),
        ));
    }
    Ok(buf)
}

fn parse_single_path_cli(
    args: &[String],
    cmd_name: &'static str,
    flag: &'static str,
    usage: &'static str,
    allow_positional: bool,
) -> Result<(PathBuf, OutputFormat), CliError> {
    let mut path: Option<PathBuf> = None;
    let positional = if allow_positional {
        CliPositionalPath::FlagAlias { label: flag, flag }
    } else {
        CliPositionalPath::None
    };
    let flags = vec![(flag, CliFlagTarget::path("a file path", &mut path))];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(args, cmd_name, flags, positional)?
    else {
        return Err(CliError::usage(usage));
    };
    let path = path.ok_or_else(|| CliError::usage(usage))?;
    Ok((path, format))
}

fn cmd_inspect_npkg(args: &[String]) -> Result<(), CliError> {
    let (path, format) = parse_single_path_cli(
        args,
        "noble inspect-npkg",
        "--npkg",
        "usage: noble inspect-npkg --npkg <PATH> [--json]",
        false,
    )?;

    let bytes = read_regular_file_bounded(&path, NPKG_MAX_FILE_BYTES, "npkg container")?;
    if is_unpkg_magic(&bytes) {
        return Err(CliError::fail(
            E_UNPKG_NOT_NPKG,
            format!(
                "`{}` carries unverified .unpkg magic (`UNPK\\x01\\x00\\x00\\x00`), not .npkg; use `noble inspect-unpkg --unpkg {}`",
                path.display(),
                path.display()
            ),
        ));
    }
    if bytes.len() >= 8 && (bytes[0..8] == NPKG_MAGIC || bytes[0..8] == NPKG_MAGIC_V2) {
        return Err(CliError::fail(
            E_NPKG_PROOF_REQUIRED,
            format!(
                "`{}` is an unproved legacy .npkg v1/v2 container lacking mandatory v3 `NPTB`+`NLD1` embedded proofs; repackage as .npkg v3 via `noble pack --in <ARTIFACT> --nld1-dir <DIR> --out <OUT.npkg>` or inspect unverified containers as `.unpkg`",
                path.display()
            ),
        ));
    }
    let view = verify_npkg_v3_structural_bytes(&bytes).map_err(|e| {
        CliError::fail(
            e.code,
            format!("npkg v3 structural verification failed: {e}"),
        )
    })?;

    let format_str = if view.is_fat_multi_isa() {
        "fat_multi_isa_v3"
    } else {
        "single_isa_v3"
    };
    let elf_kind_str = npkg_elf_kind_upper(view.elf_kind());
    const HONEST_NOTICE: &str = "Structural inspection ONLY — inspection is NOT authentication, replay, or execution admission. Run `noble verify` / `noble run` with a base checkpoint to replay embedded NLD1 proofs before execution.";

    let symbols_json: Vec<Value> = view
        .symbols()
        .iter()
        .map(|s| {
            json!({
                "name": s.name(),
                "exec_offset": s.exec_offset(),
                "size_bytes": s.size_bytes(),
                "stack_bound_bytes": s.stack_bound_bytes(),
                "isa": s.isa(),
            })
        })
        .collect();
    let fat_slices_json: Vec<Value> = view
        .fat_slices()
        .iter()
        .map(|sl| {
            json!({
                "isa_profile": sl.isa_profile().as_str(),
                "wire_id": sl.isa_profile().wire_id(),
                "payload_offset": sl.payload_offset(),
                "payload_size_bytes": sl.payload_size_bytes(),
                "artifact_blake3": encode_hex(sl.artifact_blake3()),
            })
        })
        .collect();
    let symtab_blake3_hex = encode_hex(blake3::hash(view.symtab_slice()).as_bytes());
    let metadata_blake3_hex = encode_hex(blake3::hash(view.metadata_slice()).as_bytes());
    let payload_blake3_hex = encode_hex(blake3::hash(view.payload_slice()).as_bytes());
    let witness_blake3_hex = encode_hex(blake3::hash(view.witness_slice()).as_bytes());
    let approval_blake3_hex = encode_hex(blake3::hash(view.approval_slice()).as_bytes());

    match format {
        OutputFormat::Json => {
            let out = json!({
                "admission_status": "inspected_unauthenticated",
                "authenticated": false,
                "admitted": false,
                "proof_present": true,
                "proof_table_entries": view.proof_entries().len(),
                "notice": HONEST_NOTICE,
                "format": format_str,
                "version": view.version(),
                "elf_kind": elf_kind_str,
                "flags": view.flags(),
                "is_fat_multi_isa": view.is_fat_multi_isa(),
                "total_file_len": view.total_file_len(),
                "identities": {
                    "spec_id": encode_hex(view.spec_id()),
                    "contract_id": encode_hex(view.contract_id()),
                    "abi_id": encode_hex(view.abi_id()),
                    "artifact_blake3": encode_hex(view.artifact_blake3()),
                    "header_blake3": encode_hex(view.header_blake3()),
                },
                "sections": {
                    "symtab": {
                        "count": view.symbols().len(),
                        "blake3": symtab_blake3_hex,
                    },
                    "metadata": {
                        "len": view.metadata_slice().len(),
                        "blake3": metadata_blake3_hex,
                    },
                    "exec_text": {
                        "offset": view.exec_text_off(),
                        "len": view.exec_text_len(),
                        "blake3": encode_hex(view.exec_text_blake3()),
                    },
                    "payload": {
                        "offset": view.payload_off(),
                        "len": view.payload_len(),
                        "blake3": payload_blake3_hex,
                    },
                    "witness": {
                        "len": view.witness_slice().len(),
                        "blake3": witness_blake3_hex,
                    },
                    "approval": {
                        "len": view.approval_slice().len(),
                        "blake3": approval_blake3_hex,
                    },
                    "proof_table": {
                        "offset": view.proof_table_off(),
                        "len": view.proof_table_len(),
                        "entries": view.proof_entries().len(),
                        "blake3": encode_hex(view.proof_table_blake3()),
                    },
                },
                "symbols": symbols_json,
                "fat_slices": fat_slices_json,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NPKG v3 Structural Inspection ({})", path.display());
            println!("  NOTICE         : {HONEST_NOTICE}");
            println!("  format         : {format_str} (version={}, elf_kind={elf_kind_str}, flags=0x{:08x})", view.version(), view.flags());
            println!(
                "  proof_present  : true ({} embedded NLD1 entries, blake3={})",
                view.proof_entries().len(),
                encode_hex(view.proof_table_blake3())
            );
            println!("  total_file_len : {} B", view.total_file_len());
            println!("  spec_id        : {}", encode_hex(view.spec_id()));
            println!("  contract_id    : {}", encode_hex(view.contract_id()));
            println!("  abi_id         : {}", encode_hex(view.abi_id()));
            println!("  artifact_b3    : {}", encode_hex(view.artifact_blake3()));
            println!("  header_b3      : {}", encode_hex(view.header_blake3()));
            println!(
                "  exec_text      : off={} len={} B blake3={}",
                view.exec_text_off(),
                view.exec_text_len(),
                encode_hex(view.exec_text_blake3())
            );
            println!(
                "  payload        : off={} len={} B blake3={}",
                view.payload_off(),
                view.payload_len(),
                payload_blake3_hex
            );
            println!("  symbols ({}):", view.symbols().len());
            for s in view.symbols() {
                println!(
                    "    - {} @ exec_offset={} size={} B stack={} B isa={}",
                    s.name(),
                    s.exec_offset(),
                    s.size_bytes(),
                    s.stack_bound_bytes(),
                    s.isa()
                );
            }
            if !view.fat_slices().is_empty() {
                println!("  fat_slices ({}):", view.fat_slices().len());
                for sl in view.fat_slices() {
                    println!(
                        "    - {} (id={}) off={} len={} B blake3={}",
                        sl.isa_profile().as_str(),
                        sl.isa_profile().wire_id(),
                        sl.payload_offset(),
                        sl.payload_size_bytes(),
                        encode_hex(sl.artifact_blake3())
                    );
                }
            }
        }
    }
    Ok(())
}

fn cmd_inspect_unpkg(args: &[String]) -> Result<(), CliError> {
    let (path, format) = parse_single_path_cli(
        args,
        "noble inspect-unpkg",
        "--unpkg",
        "usage: noble inspect-unpkg --unpkg <PATH> [--json]",
        true,
    )?;

    let bytes = read_regular_file_bounded(&path, NPKG_MAX_FILE_BYTES, "unpkg container")?;
    let view = verify_unpkg_structural_bytes(&bytes).map_err(map_workflow_err)?;

    let elf_kind_str = npkg_elf_kind_upper(view.elf_kind());
    const UNPKG_NOTICE: &str = "UNVERIFIED .unpkg structural BLAKE3 integrity inspection ONLY — carries zero proofs, admitted=false, and is NEVER executed by `noble run`.";

    let symbols_json: Vec<Value> = view
        .symbols()
        .iter()
        .map(|s| {
            json!({
                "name": s.name,
                "exec_offset": s.exec_offset,
                "size_bytes": s.size_bytes,
                "stack_bound_bytes": s.stack_bound_bytes,
                "isa": s.isa,
            })
        })
        .collect();
    let fat_slices_json: Vec<Value> = view
        .fat_slices()
        .iter()
        .map(|sl| {
            json!({
                "isa_profile": sl.isa_profile.as_str(),
                "wire_id": sl.isa_profile.wire_id(),
                "payload_offset": sl.payload_offset,
                "payload_size_bytes": sl.payload_size_bytes,
                "artifact_blake3": encode_hex(&sl.artifact_blake3),
            })
        })
        .collect();

    match format {
        OutputFormat::Json => {
            let out = json!({
                "ok": true,
                "kind": "unpkg_unverified",
                "magic": "UNPK\\x01\\x00\\x00\\x00",
                "version": view.version(),
                "proof_present": view.proof_present(),
                "admitted": view.admitted(),
                "authenticated": false,
                "execution_admitted": false,
                "evidence_depth": UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
                "container_integrity_verified": true,
                "notice": UNPKG_NOTICE,
                "elf_kind": elf_kind_str,
                "flags": view.flags(),
                "is_fat_multi_isa": view.is_fat_multi_isa(),
                "total_file_len": view.total_file_len(),
                "identities": {
                    "spec_id": encode_hex(view.spec_id()),
                    "contract_id": encode_hex(view.contract_id()),
                    "abi_id": encode_hex(view.abi_id()),
                    "artifact_blake3": encode_hex(view.artifact_blake3()),
                    "header_blake3": encode_hex(view.header_blake3()),
                },
                "sections": {
                    "symtab": {
                        "offset": view.symtab_off(),
                        "count": view.symtab_count(),
                        "blake3": encode_hex(view.symtab_blake3()),
                    },
                    "metadata": {
                        "offset": view.metadata_off(),
                        "len": view.metadata_len(),
                        "blake3": encode_hex(view.metadata_blake3()),
                    },
                    "exec_text": {
                        "offset": view.exec_text_off(),
                        "len": view.exec_text_len(),
                        "blake3": encode_hex(view.exec_text_blake3()),
                    },
                    "payload": {
                        "offset": view.payload_off(),
                        "len": view.payload_len(),
                        "blake3": encode_hex(view.payload_blake3()),
                    },
                    "witness": {
                        "offset": view.witness_off(),
                        "len": view.witness_len(),
                        "blake3": encode_hex(view.witness_blake3()),
                    },
                    "approval": {
                        "offset": view.approval_off(),
                        "len": view.approval_len(),
                        "blake3": encode_hex(view.approval_blake3()),
                    },
                },
                "symbols": symbols_json,
                "fat_slices": fat_slices_json,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("UNPKG Structural Integrity Inspection ({})", path.display());
            println!("  NOTICE         : {UNPKG_NOTICE}");
            println!("  kind           : unpkg_unverified");
            println!("  proof_present  : false");
            println!("  admitted       : false");
            println!("  evidence_depth : {UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE}");
            println!(
                "  version        : {} (elf_kind={elf_kind_str}, fat={})",
                view.version(),
                view.is_fat_multi_isa()
            );
            println!("  total_file_len : {} B", view.total_file_len());
            println!("  header_b3      : {}", encode_hex(view.header_blake3()));
            println!("  symbols ({}):", view.symbols().len());
            for s in view.symbols() {
                println!(
                    "    - {} @ exec_offset={} size={} B stack={} B isa={}",
                    s.name, s.exec_offset, s.size_bytes, s.stack_bound_bytes, s.isa
                );
            }
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPinnedSpecManifestV2 {
    schema: String,
    witness: Option<String>,
    symbol_receipts_blake3: Option<String>,
    abi_id: Option<String>,
    contract_id: Option<String>,
    expected_exec_text_blake3: Option<String>,
    expected_artifact_blake3: Option<String>,
    symbols: BTreeMap<String, RawPinnedSymbolV2>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPinnedSymbolV2 {
    spec_id: Option<String>,
    artifact_blake3: String,
    exec_offset: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ManifestWitnessMode {
    BytesOnly,
    SymbolReceiptsUnpinnedBundle,
    SymbolReceiptsPinnedBundle([u8; 32]),
}

impl ManifestWitnessMode {
    const fn as_str(self) -> &'static str {
        match self {
            Self::BytesOnly => "none",
            Self::SymbolReceiptsUnpinnedBundle => "symbol_receipts",
            Self::SymbolReceiptsPinnedBundle(_) => "symbol_receipts",
        }
    }

    const fn requires_symbol_spec_id(self) -> bool {
        match self {
            Self::BytesOnly => false,
            Self::SymbolReceiptsUnpinnedBundle | Self::SymbolReceiptsPinnedBundle(_) => true,
        }
    }
}

#[derive(Clone, Debug)]
struct ValidatedManifestV2 {
    manifest_blake3_hex: String,
    witness_mode: ManifestWitnessMode,
    abi_id: Option<[u8; 32]>,
    contract_id: Option<[u8; 32]>,
    symbol_count: usize,
    symbol_offsets: BTreeMap<String, u32>,
}

fn decode_canonical_lower_hex32(hex: &str, label: &str) -> Result<[u8; 32], CliError> {
    noble_tools::evidence_transport::assert_hex32(hex, label)
        .map_err(|msg| CliError::fail("E_NPKG_PINNED_SPEC_INVALID", msg))?;
    decode_hex32_strict(hex).map_err(|e| {
        CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("invalid {label}: {e}"),
        )
    })
}

fn parse_pinned_spec_manifest_v2_strict(raw_json: &str) -> Result<ValidatedManifestV2, CliError> {
    reject_duplicate_json_keys(raw_json)?;
    let val: Value = serde_json::from_str(raw_json).map_err(|e| {
        CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("pinned spec manifest JSON syntax error: {e}"),
        )
    })?;
    if val.get("schema").and_then(Value::as_str) == Some(SCHEMA_PINNED_SPEC_MANIFEST_V1) {
        return Err(CliError::fail(
            "E_NPKG_PINNED_SPEC_V1_REJECTED",
            format!(
                "`{SCHEMA_PINNED_SPEC_MANIFEST_V1}` pins only spec_id, which does not authenticate code bytes; regenerate as `{SCHEMA_PINNED_SPEC_MANIFEST_V2}` with per-symbol `artifact_blake3` and `exec_offset`"
            ),
        ));
    }
    let decoded: RawPinnedSpecManifestV2 = serde_json::from_value(val).map_err(|e| {
        CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("pinned spec manifest decoding failed: {e}"),
        )
    })?;
    let RawPinnedSpecManifestV2 {
        schema,
        witness,
        symbol_receipts_blake3,
        abi_id,
        contract_id,
        expected_exec_text_blake3,
        expected_artifact_blake3,
        symbols,
    } = decoded;

    ensure_cli_ok(
        schema == SCHEMA_PINNED_SPEC_MANIFEST_V2,
        "E_NPKG_PINNED_SPEC_INVALID",
        || {
            format!(
                "unexpected pinned spec manifest schema `{schema}` (expected `{SCHEMA_PINNED_SPEC_MANIFEST_V2}`)"
            )
        },
    )?;
    if symbols.is_empty() {
        return Err(CliError::fail(
            "E_NPKG_PINNED_SPEC_MISSING",
            "pinned spec manifest `symbols` map must be non-empty",
        ));
    }
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS)
        .map_err(|_| CliError::fail("E_NPKG_PINNED_SPEC_INVALID", "symbol cap overflow"))?;
    if symbols.len() > max_syms {
        return Err(CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!(
                "pinned spec manifest declares {} symbols (> {NPKG_MAX_SYMBOLS})",
                symbols.len()
            ),
        ));
    }
    let parsed_abi_id = abi_id
        .as_deref()
        .map(|h| decode_canonical_lower_hex32(h, "pinned_spec_manifest.abi_id"))
        .transpose()?;
    let parsed_contract_id = contract_id
        .as_deref()
        .map(|h| decode_canonical_lower_hex32(h, "pinned_spec_manifest.contract_id"))
        .transpose()?;
    if let Some(h) = expected_exec_text_blake3.as_deref() {
        let d = decode_canonical_lower_hex32(h, "pinned_spec_manifest.expected_exec_text_blake3")?;
        ensure_cli_ok(d != [0u8; 32], "E_NPKG_PINNED_SPEC_INVALID", || {
            "pinned_spec_manifest.expected_exec_text_blake3 must be non-zero".to_string()
        })?;
    }
    if let Some(h) = expected_artifact_blake3.as_deref() {
        let d = decode_canonical_lower_hex32(h, "pinned_spec_manifest.expected_artifact_blake3")?;
        ensure_cli_ok(d != [0u8; 32], "E_NPKG_PINNED_SPEC_INVALID", || {
            "pinned_spec_manifest.expected_artifact_blake3 must be non-zero".to_string()
        })?;
    }
    let witness_mode = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        (None, None) => ManifestWitnessMode::SymbolReceiptsUnpinnedBundle,
        (Some("none"), None) => ManifestWitnessMode::BytesOnly,
        (Some("symbol_receipts"), Some(hex)) => {
            let bundle_b3 =
                decode_canonical_lower_hex32(hex, "pinned_spec_manifest.symbol_receipts_blake3")?;
            ManifestWitnessMode::SymbolReceiptsPinnedBundle(bundle_b3)
        }
        _ => {
            return Err(CliError::fail(
                "E_NPKG_PINNED_SPEC_INVALID",
                "invalid witness policy or missing symbol_receipts_blake3 pin",
            ));
        }
    };

    let mut symbol_offsets = BTreeMap::new();
    for (sym, entry) in symbols {
        if sym.trim().is_empty() || sym != sym.trim() || sym.len() > NPKG_SYM_NAME_MAX {
            return Err(CliError::fail(
                "E_NPKG_PINNED_SPEC_INVALID",
                format!("invalid symbol name `{sym}` in pinned spec manifest"),
            ));
        }
        let RawPinnedSymbolV2 {
            spec_id,
            artifact_blake3,
            exec_offset,
        } = entry;
        if spec_id.is_some() != witness_mode.requires_symbol_spec_id() {
            return Err(CliError::fail(
                "E_NPKG_PINNED_SPEC_INVALID",
                format!("symbol `{sym}` spec_id presence disagrees with witness policy"),
            ));
        }
        if let Some(sid) = spec_id {
            let _ = decode_canonical_lower_hex32(&sid, &format!("symbols.{sym}.spec_id"))?;
        }
        let _ = decode_canonical_lower_hex32(
            &artifact_blake3,
            &format!("symbols.{sym}.artifact_blake3"),
        )?;
        symbol_offsets.insert(sym, exec_offset);
    }

    let manifest_blake3_hex = encode_hex(blake3::hash(raw_json.as_bytes()).as_bytes());
    let symbol_count = symbol_offsets.len();
    Ok(ValidatedManifestV2 {
        manifest_blake3_hex,
        witness_mode,
        abi_id: parsed_abi_id,
        contract_id: parsed_contract_id,
        symbol_count,
        symbol_offsets,
    })
}

fn cmd_verify_manifest(args: &[String]) -> Result<(), CliError> {
    let (path, format) = parse_single_path_cli(
        args,
        "noble verify-manifest",
        "--manifest",
        "usage: noble verify-manifest --manifest <PATH> [--json]",
        false,
    )?;

    let raw_bytes = read_regular_file_bounded(&path, MAX_MANIFEST_FILE_BYTES, "manifest")?;
    let raw_str = String::from_utf8(raw_bytes).map_err(|e| {
        CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("manifest is not valid UTF-8: {e}"),
        )
    })?;
    let validated = parse_pinned_spec_manifest_v2_strict(&raw_str)?;
    let ValidatedManifestV2 {
        manifest_blake3_hex,
        witness_mode,
        abi_id,
        contract_id,
        symbol_count,
        symbol_offsets,
    } = validated;
    let bundle_pin = match witness_mode {
        ManifestWitnessMode::SymbolReceiptsPinnedBundle(b3) => Some(encode_hex(&b3)),
        ManifestWitnessMode::BytesOnly | ManifestWitnessMode::SymbolReceiptsUnpinnedBundle => None,
    };

    match format {
        OutputFormat::Json => {
            let symbol_names: Vec<&String> = symbol_offsets.keys().collect();
            let out = json!({
                "valid": true,
                "schema": SCHEMA_PINNED_SPEC_MANIFEST_V2,
                "manifest_blake3": manifest_blake3_hex,
                "witness_policy": witness_mode.as_str(),
                "symbol_receipts_blake3": bundle_pin,
                "abi_id": abi_id.map(|b| encode_hex(&b)),
                "contract_id": contract_id.map(|b| encode_hex(&b)),
                "symbol_count": symbol_count,
                "symbols": symbol_names,
                "symbol_exec_offsets": symbol_offsets,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("VALID {SCHEMA_PINNED_SPEC_MANIFEST_V2}: {}", path.display());
            println!("  manifest_blake3 : {manifest_blake3_hex}");
            println!("  witness_policy  : {}", witness_mode.as_str());
            if let Some(pin) = bundle_pin {
                println!("  receipts_blake3 : {pin}");
            }
            println!("  symbol_count    : {symbol_count}");
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RecipeAlphaParams {
    from: String,
    to: String,
}

fn print_recipe_usage() {
    eprintln!(
        "usage: noble recipe <action> [args...]\n\
         \n\
         Actions:\n\
           inspect --recipe <PATH> [--json]\n\
               Parse & verify recipe_blake3 of a noble-recipe/v1 JSON file (NOT execution admission).\n\
           cutoff --old <RECIPE_A> --new <RECIPE_B> [--json]\n\
               Evaluate Noble 4-layer semantic early cutoff between two verified recipes.\n\
           verify --recipe <PATH> --toolchain-blake3 <64-HEX> [--input <PATH>] [--output <PATH>] [--out <PATH>] [--json]\n\
               Deterministically replay pure transforms (AstAlphaRefactor) or verify supplied output\n\
               bytes against expected_output_blake3 and pinned_toolchain_blake3 fail-closed.\n\
           replay-alpha --input <PATH> --from <IDENT> --to <IDENT> [--contract-id <64-HEX>] [--abi-id <64-HEX>] [--toolchain-blake3 <64-HEX>] [--out <PATH>] [--recipe-out <PATH>] [--json]\n\
               Replay token-boundary-safe .nssa alpha-rename, emit a verified noble-recipe/v1, and\n\
               confirm AstAlphaIdenticalSkipAll early cutoff."
    );
}

fn load_verified_recipe_file(path: &Path, label: &str) -> Result<NobleRecipeV1, CliError> {
    let bytes = read_regular_file_bounded(path, MAX_RECIPE_JSON_BYTES as u64, label)?;
    NobleRecipeV1::from_json_bytes(&bytes).map_err(|err| CliError::fail(err.code, err.message))
}

fn cutoff_metadata(decision: &SemanticCutoffDecision) -> (&'static str, bool, bool, bool, Value) {
    match decision {
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3,
        } => (
            "ast_alpha_identical_skip_all",
            true,
            true,
            false,
            json!({ "canonical_ssa_blake3": canonical_ssa_blake3 }),
        ),
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id,
            abi_id,
        } => (
            "contract_preserved_reuse_callers",
            false,
            true,
            false,
            json!({ "contract_id": contract_id, "abi_id": abi_id }),
        ),
        SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id,
            old_abi_id,
            new_abi_id,
        } => (
            "contract_preserved_new_abi",
            true,
            false,
            true,
            json!({
                "contract_id": contract_id,
                "old_abi_id": old_abi_id,
                "new_abi_id": new_abi_id,
            }),
        ),
        SemanticCutoffDecision::FullReverifyRequired { reason } => (
            "full_reverify_required",
            false,
            false,
            true,
            json!({ "reason": reason }),
        ),
    }
}

fn dispatch_subcommand_table(
    args: &[String],
    cmd_name: &str,
    expected_desc: &str,
    print_usage: fn(),
    handlers: &[(&str, fn(&[String]) -> Result<(), CliError>)],
) -> Result<(), CliError> {
    let Some(action) = args.first().map(String::as_str) else {
        print_usage();
        return Err(CliError::usage(format!(
            "missing action for `{cmd_name}` (expected {expected_desc})"
        )));
    };
    let rest = &args[1..];
    if matches!(action, "-h" | "--help" | "help") {
        print_usage();
        return Ok(());
    }
    for &(name, handler) in handlers {
        if action == name {
            return handler(rest);
        }
    }
    print_usage();
    Err(CliError::usage(format!(
        "unknown `{cmd_name}` action `{action}`"
    )))
}

fn cmd_recipe(args: &[String]) -> Result<(), CliError> {
    dispatch_subcommand_table(
        args,
        "noble recipe",
        "inspect | cutoff | verify | replay-alpha",
        print_recipe_usage,
        &[
            ("inspect", cmd_recipe_inspect),
            ("cutoff", cmd_recipe_cutoff),
            ("verify", cmd_recipe_verify),
            ("replay-alpha", cmd_recipe_replay_alpha),
        ],
    )
}

fn parse_flag_value(
    args: &[String],
    idx: &mut usize,
    flag: &str,
) -> Result<Option<String>, CliError> {
    let Some(rest) = args[*idx].strip_prefix(flag) else {
        return Ok(None);
    };
    if rest.is_empty() {
        let val = args
            .get(*idx + 1)
            .ok_or_else(|| CliError::usage(format!("{flag} requires a value")))?;
        *idx += 2;
        return Ok(Some(val.clone()));
    }
    if let Some(val) = rest.strip_prefix('=') {
        ensure_cli_usage(!val.is_empty(), || {
            format!("{flag}= requires a non-empty value")
        })?;
        *idx += 1;
        return Ok(Some(val.to_string()));
    }
    Ok(None)
}

fn encode_json_pretty<T: Serialize + ?Sized>(value: &T) -> Result<String, CliError> {
    serde_json::to_string_pretty(value)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))
}

fn emit_json_value<T: Serialize + ?Sized>(value: &T) -> Result<(), CliError> {
    let rendered = encode_json_pretty(value)?;
    println!("{rendered}");
    Ok(())
}

enum ValueFlagSlot<'a> {
    Path(&'a mut Option<PathBuf>),
    Str(&'a mut Option<String>),
}

fn parse_value_flags_and_json(
    args: &[String],
    cmd_name: &str,
    mut slots: Vec<(&str, ValueFlagSlot<'_>)>,
) -> Result<OutputFormat, CliError> {
    let mut format = OutputFormat::Text;
    let mut i = 0usize;
    while i < args.len() {
        let mut matched = false;
        for (flag, slot) in &mut slots {
            if let Some(val) = parse_flag_value(args, &mut i, flag)? {
                match slot {
                    ValueFlagSlot::Path(dst) => **dst = Some(PathBuf::from(val)),
                    ValueFlagSlot::Str(dst) => **dst = Some(val),
                }
                matched = true;
                break;
            }
        }
        if matched {
            continue;
        }
        if args[i] == "--json" {
            format = OutputFormat::Json;
            i += 1;
        } else {
            return Err(CliError::usage(format!(
                "unknown argument `{}` for `{cmd_name}`",
                args[i]
            )));
        }
    }
    Ok(format)
}

fn cmd_recipe_inspect(args: &[String]) -> Result<(), CliError> {
    let mut recipe_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe inspect",
        vec![("--recipe", ValueFlagSlot::Path(&mut recipe_path))],
    )?;
    let path = recipe_path
        .ok_or_else(|| CliError::usage("usage: noble recipe inspect --recipe <PATH> [--json]"))?;

    let recipe = load_verified_recipe_file(&path, "recipe")?;
    let NobleRecipeV1 {
        schema,
        parent_blake3,
        parent_canonical_ssa_blake3,
        parent_contract_id,
        parent_abi_id,
        pinned_toolchain_blake3,
        transform,
        rule_hashes,
        params_canonical_json,
        expected_output_blake3,
        expected_canonical_ssa_blake3,
        expected_contract_id,
        expected_abi_id,
        recipe_blake3,
    } = recipe;
    const NOTICE: &str = "Recipe digest verified ONLY — inspection is NOT kernel verification or execution admission.";

    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": schema,
                "recipe_blake3": recipe_blake3,
                "transform": transform.as_str(),
                "rule_count": rule_hashes.len(),
                "rule_hashes": rule_hashes,
                "pinned_toolchain_blake3": pinned_toolchain_blake3,
                "parent_blake3": parent_blake3,
                "expected_output_blake3": expected_output_blake3,
                "params_canonical_json": params_canonical_json,
                "parent_layer_identity": {
                    "canonical_ssa_blake3": parent_canonical_ssa_blake3,
                    "contract_id": parent_contract_id,
                    "abi_id": parent_abi_id,
                },
                "expected_layer_identity": {
                    "canonical_ssa_blake3": expected_canonical_ssa_blake3,
                    "contract_id": expected_contract_id,
                    "abi_id": expected_abi_id,
                },
                "verified_recipe_digest": true,
                "execution_admitted": false,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            &format!("Noble Recipe Inspection ({})", path.display()),
            22,
            &[
                ("NOTICE", NOTICE.to_string()),
                ("schema", schema),
                ("recipe_blake3", recipe_blake3),
                ("transform", transform.as_str().to_string()),
                ("rule_count", rule_hashes.len().to_string()),
                ("pinned_toolchain_b3", pinned_toolchain_blake3),
                ("parent_blake3", parent_blake3),
                ("expected_output_blake3", expected_output_blake3),
                ("parent_ssa_blake3", parent_canonical_ssa_blake3),
                ("expected_ssa_blake3", expected_canonical_ssa_blake3),
                ("parent_contract_id", parent_contract_id),
                ("expected_contract_id", expected_contract_id),
                ("parent_abi_id", parent_abi_id),
                ("expected_abi_id", expected_abi_id),
                ("verified_recipe_digest", "true".to_string()),
                ("execution_admitted", "false".to_string()),
            ],
        ),
    }
    Ok(())
}

fn print_kv_report(header: &str, pad: usize, rows: &[(&str, String)]) {
    println!("{header}");
    for (k, v) in rows {
        println!("  {k:<pad$} : {v}");
    }
}

fn read_and_verify_recipe_parent(
    in_file: &Path,
    expected_parent_b3: &str,
) -> Result<Vec<u8>, CliError> {
    let input_bytes = read_regular_file_bounded(in_file, MAX_MANIFEST_FILE_BYTES, "input")?;
    let actual_parent_b3 = encode_hex(blake3::hash(&input_bytes).as_bytes());
    ensure_cli_ok(
        actual_parent_b3 == expected_parent_b3,
        "E_RECIPE_PARENT_MISMATCH",
        || {
            format!(
                "input BLAKE3 `{actual_parent_b3}` disagrees with recipe parent_blake3 `{expected_parent_b3}`"
            )
        },
    )?;
    Ok(input_bytes)
}

fn cmd_recipe_cutoff(args: &[String]) -> Result<(), CliError> {
    let mut old_path: Option<PathBuf> = None;
    let mut new_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe cutoff",
        vec![
            ("--old", ValueFlagSlot::Path(&mut old_path)),
            ("--new", ValueFlagSlot::Path(&mut new_path)),
        ],
    )?;
    let old_file = old_path.ok_or_else(|| {
        CliError::usage("usage: noble recipe cutoff --old <RECIPE_A> --new <RECIPE_B> [--json]")
    })?;
    let new_file = new_path.ok_or_else(|| {
        CliError::usage("usage: noble recipe cutoff --old <RECIPE_A> --new <RECIPE_B> [--json]")
    })?;

    let old_recipe = load_verified_recipe_file(&old_file, "old recipe")?;
    let new_recipe = load_verified_recipe_file(&new_file, "new recipe")?;
    let decision = evaluate_semantic_early_cutoff(
        &old_recipe.expected_layer_identity(),
        &new_recipe.expected_layer_identity(),
    )
    .map_err(|err| CliError::fail(err.code, err.message))?;

    let (decision_str, skip_lean_source_proof, skip_caller_reverify, reverify_target_abi, detail) =
        cutoff_metadata(&decision);

    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": SCHEMA_NOBLE_RECIPE_V1,
                "old_recipe_blake3": old_recipe.recipe_blake3,
                "new_recipe_blake3": new_recipe.recipe_blake3,
                "decision": decision_str,
                "skip_lean_source_proof": skip_lean_source_proof,
                "skip_caller_reverify": skip_caller_reverify,
                "reverify_target_abi": reverify_target_abi,
                "detail": detail,
                "execution_admitted": false,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            "Noble 4-Layer Semantic Early Cutoff",
            22,
            &[
                ("old_recipe_blake3", old_recipe.recipe_blake3),
                ("new_recipe_blake3", new_recipe.recipe_blake3),
                ("decision", decision_str.to_string()),
                ("skip_lean_source_proof", skip_lean_source_proof.to_string()),
                ("skip_caller_reverify", skip_caller_reverify.to_string()),
                ("reverify_target_abi", reverify_target_abi.to_string()),
            ],
        ),
    }
    Ok(())
}

fn cmd_recipe_verify(args: &[String]) -> Result<(), CliError> {
    let mut recipe_path: Option<PathBuf> = None;
    let mut input_path: Option<PathBuf> = None;
    let mut output_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut toolchain_blake3: Option<String> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe verify",
        vec![
            ("--recipe", ValueFlagSlot::Path(&mut recipe_path)),
            ("--input", ValueFlagSlot::Path(&mut input_path)),
            ("--output", ValueFlagSlot::Path(&mut output_path)),
            ("--out", ValueFlagSlot::Path(&mut out_path)),
            (
                "--toolchain-blake3",
                ValueFlagSlot::Str(&mut toolchain_blake3),
            ),
        ],
    )?;

    let recipe_file = recipe_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble recipe verify --recipe <PATH> --toolchain-blake3 <64-HEX> [--input <PATH>] [--output <PATH>] [--out <PATH>] [--json]",
        )
    })?;
    let actual_toolchain = toolchain_blake3.ok_or_else(|| {
        CliError::usage(
            "usage: noble recipe verify --recipe <PATH> --toolchain-blake3 <64-HEX> [--input <PATH>] [--output <PATH>] [--out <PATH>] [--json]",
        )
    })?;
    validate_blake3_hex64(&actual_toolchain, "toolchain_blake3")
        .map_err(|err| CliError::fail(err.code, err.message))?;

    let recipe = load_verified_recipe_file(&recipe_file, "recipe")?;

    let (replayed_mode, verified_output_bytes) = match (&input_path, &output_path) {
        (Some(in_file), None) => {
            let input_bytes = read_and_verify_recipe_parent(in_file, &recipe.parent_blake3)?;
            match recipe.transform {
                RecipeTransformKind::AstAlphaRefactor => {
                    reject_duplicate_json_keys(&recipe.params_canonical_json)?;
                    let params: RecipeAlphaParams =
                        serde_json::from_str(&recipe.params_canonical_json).map_err(|e| {
                            CliError::fail(
                                "E_RECIPE_INVALID_PARAMS",
                                format!("invalid AstAlphaRefactor params_canonical_json: {e}"),
                            )
                        })?;
                    let RecipeAlphaParams { from, to } = params;
                    let src = std::str::from_utf8(&input_bytes).map_err(|e| {
                        CliError::fail(
                            "E_RECIPE_INPUT_UTF8",
                            format!("input .nssa file is not valid UTF-8: {e}"),
                        )
                    })?;
                    let renamed = alpha_rename_nssa_ident(src, &from, &to)
                        .map_err(|err| CliError::fail(err.code, err.message))?;
                    let actual_canon = compute_alpha_canonical_ssa_blake3(&renamed);
                    if actual_canon != recipe.expected_canonical_ssa_blake3 {
                        return Err(CliError::fail(
                            "E_RECIPE_CANON_SSA_MISMATCH",
                            format!(
                                "replayed canonical_ssa_blake3 `{actual_canon}` disagrees with recipe expected `{}`",
                                recipe.expected_canonical_ssa_blake3
                            ),
                        ));
                    }
                    recipe
                        .verify_replayed_output(renamed.as_bytes(), &actual_toolchain)
                        .map_err(|err| CliError::fail(err.code, err.message))?;
                    ("replayed_ast_alpha_refactor", renamed.into_bytes())
                }
                RecipeTransformKind::AstContractRefactor
                | RecipeTransformKind::PeepholeRewriteTrace
                | RecipeTransformKind::LowerX86Regalloc
                | RecipeTransformKind::LowerAarch64Lap
                | RecipeTransformKind::SpecializePolicy
                | RecipeTransformKind::PackFatNpkgV2
                | RecipeTransformKind::GenerateWordTable => {
                    return Err(CliError::fail(
                        "E_RECIPE_REPLAY_REQUIRES_OUTPUT",
                        format!(
                            "transform `{}` cannot be replayed directly inside `noble`; pass --output <PATH> to verify externally produced bytes",
                            recipe.transform.as_str()
                        ),
                    ));
                }
            }
        }
        (maybe_in, Some(out_file_in)) => {
            if let Some(in_file) = maybe_in {
                let _ = read_and_verify_recipe_parent(in_file, &recipe.parent_blake3)?;
            }
            let output_bytes =
                read_regular_file_bounded(out_file_in, NPKG_MAX_FILE_BYTES, "output artifact")?;
            recipe
                .verify_replayed_output(&output_bytes, &actual_toolchain)
                .map_err(|err| CliError::fail(err.code, err.message))?;
            ("verified_supplied_output", output_bytes)
        }
        (None, None) => {
            return Err(CliError::usage(
                "noble recipe verify requires --input <PATH> (for AstAlphaRefactor replay) and/or --output <PATH>",
            ));
        }
    };

    if let Some(dest) = &out_path {
        write_regular_file_no_symlink(dest, &verified_output_bytes, "verified output")?;
    }

    let cutoff = evaluate_semantic_early_cutoff(
        &recipe.parent_layer_identity(),
        &recipe.expected_layer_identity(),
    )
    .map_err(|err| CliError::fail(err.code, err.message))?;
    let (cutoff_str, skip_lean_source_proof, skip_caller_reverify, reverify_target_abi, detail) =
        cutoff_metadata(&cutoff);
    let output_blake3 = encode_hex(blake3::hash(&verified_output_bytes).as_bytes());

    match format {
        OutputFormat::Json => {
            let out = json!({
                "verified": true,
                "mode": replayed_mode,
                "schema": recipe.schema,
                "recipe_blake3": recipe.recipe_blake3,
                "transform": recipe.transform.as_str(),
                "output_size_bytes": verified_output_bytes.len(),
                "output_blake3": output_blake3,
                "toolchain_blake3": actual_toolchain,
                "verified_recipe_digest": true,
                "verified_output_blake3": true,
                "verified_toolchain_blake3": true,
                "cutoff_decision": cutoff_str,
                "skip_lean_source_proof": skip_lean_source_proof,
                "skip_caller_reverify": skip_caller_reverify,
                "reverify_target_abi": reverify_target_abi,
                "cutoff_detail": detail,
                "execution_admitted": false,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("VERIFIED noble-recipe/v1 ({replayed_mode})");
            println!("  recipe_blake3          : {}", recipe.recipe_blake3);
            println!("  transform              : {}", recipe.transform.as_str());
            println!("  output_blake3          : {output_blake3}");
            println!(
                "  output_size_bytes      : {} B",
                verified_output_bytes.len()
            );
            println!("  toolchain_blake3       : {actual_toolchain}");
            println!("  cutoff_decision        : {cutoff_str}");
            println!("  skip_lean_source_proof : {skip_lean_source_proof}");
            println!("  skip_caller_reverify   : {skip_caller_reverify}");
            println!("  execution_admitted     : false");
        }
    }
    Ok(())
}

fn resolve_optional_blake3_hex64(
    opt: Option<String>,
    field: &str,
    default_fn: impl FnOnce() -> String,
) -> Result<String, CliError> {
    match opt {
        Some(hex) => {
            validate_blake3_hex64(&hex, field)
                .map_err(|err| CliError::fail(err.code, err.message))?;
            Ok(hex)
        }
        None => Ok(default_fn()),
    }
}

fn cmd_recipe_replay_alpha(args: &[String]) -> Result<(), CliError> {
    let mut input_path: Option<PathBuf> = None;
    let mut from_ident: Option<String> = None;
    let mut to_ident: Option<String> = None;
    let mut contract_id: Option<String> = None;
    let mut abi_id: Option<String> = None;
    let mut toolchain_blake3: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut recipe_out_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe replay-alpha",
        vec![
            ("--input", ValueFlagSlot::Path(&mut input_path)),
            ("--from", ValueFlagSlot::Str(&mut from_ident)),
            ("--to", ValueFlagSlot::Str(&mut to_ident)),
            ("--contract-id", ValueFlagSlot::Str(&mut contract_id)),
            ("--abi-id", ValueFlagSlot::Str(&mut abi_id)),
            (
                "--toolchain-blake3",
                ValueFlagSlot::Str(&mut toolchain_blake3),
            ),
            ("--out", ValueFlagSlot::Path(&mut out_path)),
            ("--recipe-out", ValueFlagSlot::Path(&mut recipe_out_path)),
        ],
    )?;

    let in_file = input_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble recipe replay-alpha --input <PATH> --from <IDENT> --to <IDENT> [--contract-id <64-HEX>] [--abi-id <64-HEX>] [--toolchain-blake3 <64-HEX>] [--out <PATH>] [--recipe-out <PATH>] [--json]",
        )
    })?;
    let from = from_ident
        .ok_or_else(|| CliError::usage("noble recipe replay-alpha requires --from <IDENT>"))?;
    let to = to_ident
        .ok_or_else(|| CliError::usage("noble recipe replay-alpha requires --to <IDENT>"))?;

    let raw_bytes = read_regular_file_bounded(&in_file, MAX_MANIFEST_FILE_BYTES, "input .nssa")?;
    let src = String::from_utf8(raw_bytes).map_err(|e| {
        CliError::fail(
            "E_RECIPE_INPUT_UTF8",
            format!("input .nssa file is not valid UTF-8: {e}"),
        )
    })?;
    let renamed = alpha_rename_nssa_ident(&src, &from, &to)
        .map_err(|err| CliError::fail(err.code, err.message))?;

    let parent_blake3 = encode_hex(blake3::hash(src.as_bytes()).as_bytes());
    let expected_output_blake3 = encode_hex(blake3::hash(renamed.as_bytes()).as_bytes());
    let parent_canon = compute_alpha_canonical_ssa_blake3(&src);
    let expected_canon = compute_alpha_canonical_ssa_blake3(&renamed);

    let resolved_contract = resolve_optional_blake3_hex64(contract_id, "contract_id", || {
        encode_hex(blake3::hash(b"noble-recipe-replay-alpha/default-contract/v1").as_bytes())
    })?;
    let resolved_abi = resolve_optional_blake3_hex64(abi_id, "abi_id", || {
        encode_hex(blake3::hash(b"noble-recipe-replay-alpha/default-abi/v1").as_bytes())
    })?;
    let resolved_toolchain =
        resolve_optional_blake3_hex64(toolchain_blake3, "toolchain_blake3", || {
            encode_hex(blake3::hash(b"noble-recipe-replay-alpha/default-toolchain/v1").as_bytes())
        })?;

    let params_json = serde_json::to_string(&json!({ "from": from, "to": to }))
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;

    let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: parent_blake3.clone(),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: resolved_contract.clone(),
        parent_abi_id: resolved_abi.clone(),
        pinned_toolchain_blake3: resolved_toolchain.clone(),
        transform: RecipeTransformKind::AstAlphaRefactor,
        rule_hashes: Vec::new(),
        params_canonical_json: params_json,
        expected_output_blake3: expected_output_blake3.clone(),
        expected_canonical_ssa_blake3: expected_canon.clone(),
        expected_contract_id: resolved_contract,
        expected_abi_id: resolved_abi,
    })
    .map_err(|err| CliError::fail(err.code, err.message))?;

    recipe
        .verify_replayed_output(renamed.as_bytes(), &resolved_toolchain)
        .map_err(|err| CliError::fail(err.code, err.message))?;
    let cutoff = evaluate_semantic_early_cutoff(
        &recipe.parent_layer_identity(),
        &recipe.expected_layer_identity(),
    )
    .map_err(|err| CliError::fail(err.code, err.message))?;
    let (cutoff_str, skip_lean_source_proof, skip_caller_reverify, reverify_target_abi, detail) =
        cutoff_metadata(&cutoff);

    let canonical_recipe_json = recipe.to_canonical_json();
    for (dest_opt, bytes, label) in [
        (&out_path, renamed.as_bytes(), "alpha-renamed output"),
        (
            &recipe_out_path,
            canonical_recipe_json.as_bytes(),
            "canonical recipe JSON",
        ),
    ] {
        if let Some(dest) = dest_opt {
            write_regular_file_no_symlink(dest, bytes, label)?;
        }
    }

    let raw_bytes_changed = src != renamed;
    match format {
        OutputFormat::Json => {
            let recipe_val: Value = serde_json::from_str(&canonical_recipe_json)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            let out = json!({
                "schema": SCHEMA_NOBLE_RECIPE_V1,
                "recipe_blake3": recipe.recipe_blake3,
                "parent_blake3": parent_blake3,
                "expected_output_blake3": expected_output_blake3,
                "canonical_ssa_blake3": expected_canon,
                "raw_bytes_changed": raw_bytes_changed,
                "cutoff_decision": cutoff_str,
                "skip_lean_source_proof": skip_lean_source_proof,
                "skip_caller_reverify": skip_caller_reverify,
                "reverify_target_abi": reverify_target_abi,
                "cutoff_detail": detail,
                "execution_admitted": false,
                "recipe": recipe_val,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            "ALPHA-RENAMED .nssa (noble-recipe/v1)",
            22,
            &[
                ("recipe_blake3", recipe.recipe_blake3),
                ("parent_blake3", parent_blake3),
                ("expected_output_blake3", expected_output_blake3),
                ("canonical_ssa_blake3", expected_canon),
                ("raw_bytes_changed", raw_bytes_changed.to_string()),
                ("cutoff_decision", cutoff_str.to_string()),
                ("skip_lean_source_proof", skip_lean_source_proof.to_string()),
                ("skip_caller_reverify", skip_caller_reverify.to_string()),
                ("execution_admitted", "false".to_string()),
            ],
        ),
    }
    Ok(())
}

fn print_npkg_usage() {
    eprintln!(
        "usage: noble npkg <action> [args...]\n\
         \n\
         Actions:\n\
           diff --old <A.npkg> --new <B.npkg> [--required-contract-id <64-HEX>] [--json]\n\
               Verify both .npkg containers and embedded noble-npkg-recipe-provenance/v1,\n\
               compute the 4-layer semantic diff and fail-closed upgrade decision\n\
               (execution_admitted=false).\n\
           reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]\n\
               Verify .npkg structure, embedded provenance, alpha-canonical .nssa source,\n\
               pinned toolchain, per-slice digests, and reproduced provenance_blake3\n\
               (exits non-zero on any mismatch; execution_admitted=false).\n\
           inspect-witness --npkg <PKG.npkg> [--json]\n\
               Verify .npkg structure, parse and verify embedded noble-npkg-compact-witness/v1,\n\
               bind against matching slice digest, and report transport_pointer_or_trace_only\n\
               metadata (exits non-zero on tamper or invalid witness; execution_admitted=false)."
    );
}

fn cmd_npkg(args: &[String]) -> Result<(), CliError> {
    dispatch_subcommand_table(
        args,
        "noble npkg",
        "diff | reproduce | inspect-witness",
        print_npkg_usage,
        &[
            ("diff", cmd_npkg_diff),
            ("reproduce", cmd_npkg_reproduce),
            ("inspect-witness", cmd_npkg_inspect_witness),
        ],
    )
}

fn open_verified_npkg_view<'a>(
    raw_npkg: &'a [u8],
    label: &str,
) -> Result<NpkgContainerView<'a>, CliError> {
    if is_unpkg_magic(raw_npkg) {
        return Err(CliError::fail(
            E_UNPKG_NOT_NPKG,
            format!(
                "{label} carries unverified .unpkg magic (`UNPK\\x01\\x00\\x00\\x00`), not .npkg"
            ),
        ));
    }
    let structural = verify_npkg_structural_bytes(raw_npkg).map_err(|e| {
        CliError::fail(
            e.code,
            format!("{label} structural verification failed: {e}"),
        )
    })?;
    verify_npkg_container_bytes(
        raw_npkg,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: *structural.spec_id(),
            expected_exec_text_blake3: *structural.exec_text_blake3(),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        },
    )
    .map_err(|e| {
        CliError::fail(
            e.code,
            format!("{label} container view binding failed: {e}"),
        )
    })
}

fn load_verified_npkg_with_provenance<'a>(
    raw_npkg: &'a [u8],
    label: &str,
) -> Result<(NpkgContainerView<'a>, NpkgRecipeProvenanceV1), CliError> {
    let view = open_verified_npkg_view(raw_npkg, label)?;
    let prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())
        .map_err(|e| CliError::fail(e.code, format!("{label} provenance parse failed: {e}")))?
        .ok_or_else(|| {
            CliError::fail(
                E_NPKG_RECIPE_MISSING_FIELD,
                format!("{label} lacks required embedded `recipe_provenance` in .npkg metadata"),
            )
        })?;
    prov.verify_against_npkg_view(&view, raw_npkg)
        .map_err(|e| CliError::fail(e.code, format!("{label} provenance binding failed: {e}")))?;
    verify_npkg_header_matches_provenance(&view, &prov, label)?;
    Ok((view, prov))
}

fn verify_npkg_header_matches_provenance(
    view: &NpkgContainerView<'_>,
    prov: &NpkgRecipeProvenanceV1,
    label: &str,
) -> Result<(), CliError> {
    let checks: [(&str, &str, String, &str); 3] = [
        (
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            "contract_id",
            encode_hex(view.contract_id()),
            &prov.package_recipe.expected_contract_id,
        ),
        (
            E_NPKG_RECIPE_SLICE_MISMATCH,
            "abi_id",
            encode_hex(view.abi_id()),
            &prov.package_recipe.expected_abi_id,
        ),
        (
            E_NPKG_RECIPE_SLICE_MISMATCH,
            "artifact_blake3",
            encode_hex(view.artifact_blake3()),
            &prov.package_recipe.expected_output_blake3,
        ),
    ];
    for (code, field, actual, expected) in checks {
        ensure_cli_ok(actual == expected, code, || {
            format!("{label} container header {field} `{actual}` disagrees with provenance `{expected}`")
        })?;
    }
    Ok(())
}

fn cmd_npkg_diff(args: &[String]) -> Result<(), CliError> {
    let mut old_path: Option<PathBuf> = None;
    let mut new_path: Option<PathBuf> = None;
    let mut required_contract_id: Option<String> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble npkg diff",
        vec![
            ("--old", ValueFlagSlot::Path(&mut old_path)),
            ("--new", ValueFlagSlot::Path(&mut new_path)),
            (
                "--required-contract-id",
                ValueFlagSlot::Str(&mut required_contract_id),
            ),
        ],
    )?;
    let old_file = old_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg diff --old <A.npkg> --new <B.npkg> [--required-contract-id <64-HEX>] [--json]",
        )
    })?;
    let new_file = new_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg diff --old <A.npkg> --new <B.npkg> [--required-contract-id <64-HEX>] [--json]",
        )
    })?;

    let old_bytes = read_regular_file_bounded(&old_file, NPKG_MAX_FILE_BYTES, "old .npkg")?;
    let new_bytes = read_regular_file_bounded(&new_file, NPKG_MAX_FILE_BYTES, "new .npkg")?;

    let (_old_view, old_prov) = load_verified_npkg_with_provenance(&old_bytes, "old .npkg")?;
    let (_new_view, new_prov) = load_verified_npkg_with_provenance(&new_bytes, "new .npkg")?;

    let effective_required_contract =
        resolve_optional_blake3_hex64(required_contract_id, "required_contract_id", || {
            old_prov.package_recipe.expected_contract_id.clone()
        })?;

    let diff = diff_npkg_provenance(&old_prov, &new_prov)
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let upgrade_res =
        evaluate_npkg_upgrade_gate(&effective_required_contract, &old_prov, &new_prov);

    let NpkgSemanticDiff {
        package_cutoff,
        package_transform,
        callers_affected,
        slice_diffs,
        added_isa_profiles,
        removed_isa_profiles,
    } = diff;
    let (pkg_cutoff_str, _, _, _, pkg_cutoff_detail) = cutoff_metadata(&package_cutoff);

    let slice_diff_rows: Vec<Value> = slice_diffs
        .iter()
        .map(|sd| {
            let NpkgSliceSemanticDiff {
                isa_profile,
                old_slice_blake3,
                new_slice_blake3,
                byte_len_delta,
                transform_kind,
                rule_hashes,
                cutoff,
            } = sd;
            let (sd_cutoff_str, _, _, _, sd_cutoff_detail) = cutoff_metadata(cutoff);
            json!({
                "isa_profile": isa_profile,
                "old_slice_blake3": old_slice_blake3,
                "new_slice_blake3": new_slice_blake3,
                "byte_len_delta": byte_len_delta,
                "transform_kind": transform_kind.as_str(),
                "rule_hashes": rule_hashes,
                "cutoff": sd_cutoff_str,
                "cutoff_detail": sd_cutoff_detail,
            })
        })
        .collect();

    let (
        decision_label,
        decision_variant,
        compatible,
        hotswap_compatible,
        decision_detail,
        gate_err,
    ) = match &upgrade_res {
        Ok(NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3,
        }) => (
            "reuse_cached_no_reprove",
            "ReuseCachedNoReprove",
            true,
            true,
            json!({ "canonical_ssa_blake3": canonical_ssa_blake3 }),
            None,
        ),
        Ok(NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id,
            abi_id,
        }) => (
            "hot_swap_callers_unaffected",
            "HotSwapCallersUnaffected",
            true,
            true,
            json!({ "contract_id": contract_id, "abi_id": abi_id }),
            None,
        ),
        Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id,
            old_abi_id,
            new_abi_id,
        }) => (
            "reverify_target_abi_only",
            "ReverifyTargetAbiOnly",
            true,
            false,
            json!({
                "contract_id": contract_id,
                "old_abi_id": old_abi_id,
                "new_abi_id": new_abi_id,
            }),
            None,
        ),
        Err(err) => (
            "reprove_and_relink_callers",
            "ReproveAndRelinkCallers",
            false,
            false,
            json!({
                "error_code": err.code,
                "reason": err.message,
            }),
            Some((err.code, err.message.clone())),
        ),
    };

    const NOTICE: &str = "4-layer semantic .npkg diff & upgrade-gate check ONLY — execution_admitted is strictly false until live authenticated admission.";
    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
                "old_provenance_blake3": old_prov.provenance_blake3,
                "new_provenance_blake3": new_prov.provenance_blake3,
                "required_contract_id": effective_required_contract,
                "old_contract_id": old_prov.package_recipe.expected_contract_id,
                "new_contract_id": new_prov.package_recipe.expected_contract_id,
                "package_transform": package_transform.as_str(),
                "package_cutoff": pkg_cutoff_str,
                "package_cutoff_detail": pkg_cutoff_detail,
                "callers_affected": callers_affected,
                "upgrade_decision": decision_label,
                "upgrade_decision_variant": decision_variant,
                "upgrade_decision_detail": decision_detail,
                "compatible": compatible,
                "hotswap_compatible": hotswap_compatible,
                "slice_diffs": slice_diff_rows,
                "added_isa_profiles": added_isa_profiles,
                "removed_isa_profiles": removed_isa_profiles,
                "execution_admitted": false,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("Noble .npkg 4-Layer Semantic Diff");
            println!("  NOTICE                 : {NOTICE}");
            println!("  old_provenance_blake3  : {}", old_prov.provenance_blake3);
            println!("  new_provenance_blake3  : {}", new_prov.provenance_blake3);
            println!("  required_contract_id   : {effective_required_contract}");
            println!("  package_cutoff         : {pkg_cutoff_str}");
            println!("  callers_affected       : {callers_affected}");
            println!("  upgrade_decision       : {decision_variant} ({decision_label})");
            println!("  compatible             : {compatible}");
            println!("  hotswap_compatible     : {hotswap_compatible}");
            println!("  slice_diffs            : {}", slice_diffs.len());
            for sd in &slice_diffs {
                println!(
                    "    - {} delta={} B old={} new={}",
                    sd.isa_profile, sd.byte_len_delta, sd.old_slice_blake3, sd.new_slice_blake3
                );
            }
            println!("  execution_admitted     : false");
        }
    }

    if let Some((code, msg)) = gate_err {
        return Err(CliError::fail(code, msg));
    }
    Ok(())
}

fn cmd_npkg_reproduce(args: &[String]) -> Result<(), CliError> {
    let mut npkg_path: Option<PathBuf> = None;
    let mut source_path: Option<PathBuf> = None;
    let mut toolchain_blake3: Option<String> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble npkg reproduce",
        vec![
            ("--npkg", ValueFlagSlot::Path(&mut npkg_path)),
            ("--source", ValueFlagSlot::Path(&mut source_path)),
            (
                "--toolchain-blake3",
                ValueFlagSlot::Str(&mut toolchain_blake3),
            ),
        ],
    )?;
    let npkg_file = npkg_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]",
        )
    })?;
    let src_file = source_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]",
        )
    })?;
    let actual_toolchain = toolchain_blake3.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]",
        )
    })?;
    validate_blake3_hex64(&actual_toolchain, "toolchain_blake3")
        .map_err(|e| CliError::fail(e.code, e.message))?;

    let npkg_bytes = read_regular_file_bounded(&npkg_file, NPKG_MAX_FILE_BYTES, "npkg container")?;
    let src_bytes = read_regular_file_bounded(&src_file, MAX_MANIFEST_FILE_BYTES, "source .nssa")?;
    let src_str = String::from_utf8(src_bytes).map_err(|e| {
        CliError::fail(
            "E_RECIPE_INPUT_UTF8",
            format!("source .nssa is not valid UTF-8: {e}"),
        )
    })?;

    let (view, prov) = load_verified_npkg_with_provenance(&npkg_bytes, "npkg")?;
    if prov.slice_recipes.is_empty() {
        return Err(CliError::fail(
            E_NPKG_RECIPE_MISSING_SLICE,
            "npkg provenance must include at least one slice_recipes entry",
        ));
    }
    let view_contract_hex = encode_hex(view.contract_id());
    verify_npkg_header_matches_provenance(&view, &prov, "npkg")?;
    let actual_source_raw_b3 = encode_hex(blake3::hash(src_str.as_bytes()).as_bytes());
    let actual_canon_ssa_b3 = compute_alpha_canonical_ssa_blake3(&src_str);

    let pkg_toolchain_matched = prov.package_recipe.pinned_toolchain_blake3 == actual_toolchain;
    let pkg_ssa_matched = prov.package_recipe.parent_canonical_ssa_blake3 == actual_canon_ssa_b3
        && prov.package_recipe.expected_canonical_ssa_blake3 == actual_canon_ssa_b3;
    let actual_payload_b3 = encode_hex(view.structure().payload_blake3());
    let pkg_payload_matched = prov.package_recipe.expected_output_blake3 == actual_payload_b3;

    let pkg_parent_b3 =
        if prov.package_recipe.parent_blake3 == prov.package_recipe.parent_canonical_ssa_blake3 {
            actual_canon_ssa_b3.clone()
        } else {
            actual_source_raw_b3.clone()
        };
    let reproduced_pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: pkg_parent_b3,
        parent_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
        parent_contract_id: prov.package_recipe.parent_contract_id.clone(),
        parent_abi_id: prov.package_recipe.parent_abi_id.clone(),
        pinned_toolchain_blake3: actual_toolchain.clone(),
        transform: prov.package_recipe.transform,
        rule_hashes: prov.package_recipe.rule_hashes.clone(),
        params_canonical_json: prov.package_recipe.params_canonical_json.clone(),
        expected_output_blake3: actual_payload_b3.clone(),
        expected_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
        expected_contract_id: prov.package_recipe.expected_contract_id.clone(),
        expected_abi_id: prov.package_recipe.expected_abi_id.clone(),
    })
    .map_err(|e| CliError::fail(e.code, e.message))?;

    let mut slice_reports: Vec<Value> = Vec::with_capacity(prov.slice_recipes.len());
    let mut reproduced_slices: Vec<NpkgSliceRecipeEntry> =
        Vec::with_capacity(prov.slice_recipes.len());
    let mut all_slices_matched = true;

    for entry in &prov.slice_recipes {
        let NpkgSliceRecipeEntry {
            isa_profile,
            slice_exec_blake3,
            slice_len_bytes,
            recipe,
        } = entry;

        let live_slice_bytes: &[u8] = match view.format() {
            NpkgContainerFormat::SingleIsaV1 => view.exec_text_slice(),
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
                let Some(found) = view
                    .fat_slices()
                    .iter()
                    .find(|sl| sl.isa_profile().as_str() == isa_profile.as_str())
                else {
                    return Err(CliError::fail(
                        "E_NPKG_REPRODUCE_SLICE_MISSING",
                        format!("NFAT slice `{isa_profile}` missing from container"),
                    ));
                };
                found.payload_slice()
            }
        };

        if recipe.expected_contract_id != view_contract_hex {
            return Err(CliError::fail(
                E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                format!(
                    "slice `{isa_profile}` expected_contract_id `{}` disagrees with container header contract_id `{view_contract_hex}`",
                    recipe.expected_contract_id
                ),
            ));
        }
        if recipe.expected_output_blake3 != *slice_exec_blake3 {
            return Err(CliError::fail(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                format!(
                    "slice `{isa_profile}` recipe.expected_output_blake3 `{}` disagrees with slice_exec_blake3 `{slice_exec_blake3}`",
                    recipe.expected_output_blake3
                ),
            ));
        }

        let live_slice_b3 = encode_hex(blake3::hash(live_slice_bytes).as_bytes());
        let live_slice_len = u64::try_from(live_slice_bytes.len()).map_err(|_| {
            CliError::fail("E_NPKG_REPRODUCE_INVALID", "live slice length overflow")
        })?;
        let slice_tc_ok = recipe.pinned_toolchain_blake3 == actual_toolchain;
        let slice_ssa_ok = recipe.parent_canonical_ssa_blake3 == actual_canon_ssa_b3
            && recipe.expected_canonical_ssa_blake3 == actual_canon_ssa_b3;
        let slice_bytes_ok =
            &live_slice_b3 == slice_exec_blake3 && live_slice_len == *slice_len_bytes;
        let slice_replay_ok = recipe
            .verify_replayed_output(live_slice_bytes, &actual_toolchain)
            .is_ok();
        let slice_matched = slice_tc_ok && slice_ssa_ok && slice_bytes_ok && slice_replay_ok;
        if !slice_matched {
            all_slices_matched = false;
        }

        let slice_parent_b3 = if recipe.parent_blake3 == recipe.parent_canonical_ssa_blake3 {
            actual_canon_ssa_b3.clone()
        } else {
            actual_source_raw_b3.clone()
        };
        let rebuilt_slice_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: slice_parent_b3,
            parent_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
            parent_contract_id: recipe.parent_contract_id.clone(),
            parent_abi_id: recipe.parent_abi_id.clone(),
            pinned_toolchain_blake3: actual_toolchain.clone(),
            transform: recipe.transform,
            rule_hashes: recipe.rule_hashes.clone(),
            params_canonical_json: recipe.params_canonical_json.clone(),
            expected_output_blake3: live_slice_b3.clone(),
            expected_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
            expected_contract_id: recipe.expected_contract_id.clone(),
            expected_abi_id: recipe.expected_abi_id.clone(),
        })
        .map_err(|e| CliError::fail(e.code, e.message))?;

        let rebuilt_entry = NpkgSliceRecipeEntry::new(
            isa_profile.clone(),
            live_slice_b3.clone(),
            live_slice_len,
            rebuilt_slice_recipe,
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        reproduced_slices.push(rebuilt_entry);

        slice_reports.push(json!({
            "isa_profile": isa_profile,
            "expected_slice_blake3": slice_exec_blake3,
            "actual_slice_blake3": live_slice_b3,
            "slice_len_bytes": live_slice_len,
            "toolchain_matched": slice_tc_ok,
            "source_canonical_ssa_matched": slice_ssa_ok,
            "replay_output_verified": slice_replay_ok,
            "matched": slice_matched,
        }));
    }

    let reproduced_prov = NpkgRecipeProvenanceV1::build(reproduced_pkg_recipe, reproduced_slices)
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let provenance_matched = reproduced_prov.provenance_blake3 == prov.provenance_blake3;
    let matched = pkg_toolchain_matched
        && pkg_ssa_matched
        && pkg_payload_matched
        && all_slices_matched
        && provenance_matched;

    const NOTICE: &str = "Deterministic .npkg provenance reproduction check ONLY — execution_admitted is strictly false.";
    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
                "matched": matched,
                "provenance_blake3_matched": provenance_matched,
                "expected_provenance_blake3": prov.provenance_blake3,
                "reproduced_provenance_blake3": reproduced_prov.provenance_blake3,
                "source_raw_blake3": actual_source_raw_b3,
                "source_canonical_ssa_blake3": actual_canon_ssa_b3,
                "expected_canonical_ssa_blake3": prov.package_recipe.expected_canonical_ssa_blake3,
                "source_canonical_ssa_matched": pkg_ssa_matched,
                "toolchain_blake3": actual_toolchain,
                "expected_toolchain_blake3": prov.package_recipe.pinned_toolchain_blake3,
                "toolchain_matched": pkg_toolchain_matched,
                "payload_blake3": actual_payload_b3,
                "payload_matched": pkg_payload_matched,
                "slices": slice_reports,
                "execution_admitted": false,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            &format!(
                "Noble .npkg Reproducibility Check ({})",
                npkg_file.display()
            ),
            26,
            &[
                ("NOTICE", NOTICE.to_string()),
                ("matched", matched.to_string()),
                ("provenance_blake3_matched", provenance_matched.to_string()),
                ("expected_provenance_b3", prov.provenance_blake3.clone()),
                (
                    "reproduced_provenance_b3",
                    reproduced_prov.provenance_blake3.clone(),
                ),
                ("source_canonical_ssa_ok", pkg_ssa_matched.to_string()),
                ("toolchain_matched", pkg_toolchain_matched.to_string()),
                ("slices_verified", slice_reports.len().to_string()),
                ("execution_admitted", "false".to_string()),
            ],
        ),
    }

    if !matched {
        if !pkg_toolchain_matched {
            return Err(CliError::fail(
                E_RECIPE_TOOLCHAIN_MISMATCH,
                format!(
                    "toolchain mismatch: provenance pins `{}`, got `{actual_toolchain}`",
                    prov.package_recipe.pinned_toolchain_blake3
                ),
            ));
        }
        if !pkg_ssa_matched {
            return Err(CliError::fail(
                "E_NPKG_REPRODUCE_SOURCE_MISMATCH",
                format!(
                    "source canonical SSA mismatch: provenance expects `{}`, got `{actual_canon_ssa_b3}`",
                    prov.package_recipe.expected_canonical_ssa_blake3
                ),
            ));
        }
        return Err(CliError::fail(
            "E_NPKG_REPRODUCE_MISMATCH",
            format!(
                "reproduced provenance_blake3 `{}` disagrees with embedded `{}`",
                reproduced_prov.provenance_blake3, prov.provenance_blake3
            ),
        ));
    }
    Ok(())
}

fn cmd_npkg_inspect_witness(args: &[String]) -> Result<(), CliError> {
    let mut npkg_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble npkg inspect-witness",
        vec![("--npkg", ValueFlagSlot::Path(&mut npkg_path))],
    )?;
    let npkg_file = npkg_path.ok_or_else(|| {
        CliError::usage("usage: noble npkg inspect-witness --npkg <PKG.npkg> [--json]")
    })?;

    let npkg_bytes = read_regular_file_bounded(&npkg_file, NPKG_MAX_FILE_BYTES, "npkg container")?;
    let view = open_verified_npkg_view(&npkg_bytes, "npkg")?;
    let witness_bytes = view.witness_slice();
    ensure_cli_ok(!witness_bytes.is_empty(), "E_NPKG_WITNESS_MISSING", || {
        format!(
            ".npkg container `{}` has no embedded witness section",
            npkg_file.display()
        )
    })?;

    let compact = NpkgCompactWitnessV1::from_json_bytes(witness_bytes)
        .map_err(|e| CliError::fail(e.code, format!("invalid compact witness: {e}")))?;

    let trust_role_str = match compact.trust_role() {
        NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly => {
            "transport_pointer_or_trace_only"
        }
    };

    // If embedded recipe provenance is present, verify it against the container view too.
    let maybe_prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())
        .map_err(|e| CliError::fail(e.code, format!("embedded provenance invalid: {e}")))?;
    if let Some(ref prov) = maybe_prov {
        prov.verify_against_npkg_view(&view, &npkg_bytes)
            .map_err(|e| CliError::fail(e.code, format!("embedded provenance mismatch: {e}")))?;
    }

    let candidate_slices: Vec<(String, String)> = match view.format() {
        NpkgContainerFormat::SingleIsaV1 => vec![(
            "single_isa_v1".to_string(),
            encode_hex(view.exec_text_blake3()),
        )],
        NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => view
            .fat_slices()
            .iter()
            .map(|sl| {
                (
                    sl.isa_profile().as_str().to_string(),
                    encode_hex(sl.artifact_blake3()),
                )
            })
            .collect(),
    };

    let (bound_slice_isa, bound_slice_blake3) = match &compact.witness_kind {
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: _,
            optimized_slice_blake3,
            base_receipt_blake3: _,
            rule_hashes: _,
            rule_offsets: _,
            ct_checked_final_program: _,
            step_bound_non_increasing: _,
            byte_len_before: _,
            byte_len_after: _,
        } => {
            let Some((isa, slice_b3)) = candidate_slices
                .iter()
                .find(|(_, b3)| compact.verify_against_slice_digest(b3).is_ok())
            else {
                return Err(CliError::fail(
                    E_NPKG_WITNESS_SLICE_MISMATCH,
                    format!(
                        "ProvedRewriteTraceWitness optimized_slice_blake3 `{optimized_slice_blake3}` matches no slice in .npkg container"
                    ),
                ));
            };
            (isa.clone(), slice_b3.clone())
        }
        NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: _,
            manifest_castore_root: _,
            chunk_count: _,
            total_logical_bytes: _,
            shared_base_chunks: _,
        } => {
            let (isa, slice_b3) = candidate_slices.first().cloned().ok_or_else(|| {
                CliError::fail(
                    E_NPKG_WITNESS_SLICE_MISMATCH,
                    "container has no slices to bind against compact witness",
                )
            })?;
            compact
                .verify_against_slice_digest(&slice_b3)
                .map_err(|e| CliError::fail(e.code, e.message))?;
            (isa, slice_b3)
        }
    };

    let compact_witness_bytes = witness_bytes.len();
    let (kind_str, kind_variant, full_witness_bytes_ref, detail_json) = match &compact.witness_kind
    {
        NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3,
            manifest_castore_root,
            chunk_count,
            total_logical_bytes,
            shared_base_chunks,
        } => (
            "chunked_castore_manifest_ref",
            "ChunkedCastoreManifestRef",
            *total_logical_bytes,
            json!({
                "full_proof_blake3": full_proof_blake3,
                "manifest_castore_root": manifest_castore_root,
                "chunk_count": chunk_count,
                "total_logical_bytes": total_logical_bytes,
                "shared_base_chunks": shared_base_chunks,
            }),
        ),
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3,
            optimized_slice_blake3,
            base_receipt_blake3,
            rule_hashes,
            rule_offsets,
            ct_checked_final_program,
            step_bound_non_increasing,
            byte_len_before,
            byte_len_after,
        } => (
            "proved_rewrite_trace_witness",
            "ProvedRewriteTraceWitness",
            u64::from(*byte_len_before),
            json!({
                "base_slice_blake3": base_slice_blake3,
                "optimized_slice_blake3": optimized_slice_blake3,
                "base_receipt_blake3": base_receipt_blake3,
                "rule_count": rule_hashes.len(),
                "rule_hashes": rule_hashes,
                "rule_offsets": rule_offsets,
                "ct_checked_final_program": ct_checked_final_program,
                "step_bound_non_increasing": step_bound_non_increasing,
                "byte_len_before": byte_len_before,
                "byte_len_after": byte_len_after,
            }),
        ),
    };

    const NOTICE: &str = "Compact .npkg witness is strictly transport_pointer_or_trace_only — NEVER standalone execution admission (execution_admitted=false).";
    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": compact.schema,
                "witness_blake3": compact.witness_blake3,
                "witness_kind": kind_str,
                "witness_kind_variant": kind_variant,
                "trust_role": trust_role_str,
                "execution_admitted": false,
                "compact_witness_bytes": compact_witness_bytes,
                "full_witness_reference_bytes": full_witness_bytes_ref,
                "bound_slice_isa": bound_slice_isa,
                "bound_slice_blake3": bound_slice_blake3,
                "slice_binding_verified": true,
                "provenance_present": maybe_prov.is_some(),
                "provenance_blake3": maybe_prov.as_ref().map(|p| p.provenance_blake3.as_str()),
                "detail": detail_json,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!(
                "Noble .npkg Compact Witness Inspection ({})",
                npkg_file.display()
            );
            println!("  NOTICE                       : {NOTICE}");
            println!("  schema                       : {}", compact.schema);
            println!(
                "  witness_blake3               : {}",
                compact.witness_blake3
            );
            println!("  witness_kind                 : {kind_variant} ({kind_str})");
            println!("  trust_role                   : {trust_role_str}");
            println!("  compact_witness_bytes        : {compact_witness_bytes} B");
            println!("  full_witness_reference_bytes : {full_witness_bytes_ref} B");
            println!("  bound_slice_isa              : {bound_slice_isa}");
            println!("  bound_slice_blake3           : {bound_slice_blake3}");
            println!("  provenance_present           : {}", maybe_prov.is_some());
            println!("  execution_admitted           : false");
        }
    }
    Ok(())
}

fn dispatch_routed_sibling(
    explicit_bin_dir: Option<&Path>,
    args: &[String],
    route: impl FnOnce(Option<&str>) -> (SiblingBinary, usize),
) -> Result<u8, CliError> {
    let (bin_dir_override, rest) = extract_leading_bin_dir(explicit_bin_dir, args)?;
    let (binary, skip) = route(rest.first().map(String::as_str));
    cmd_dispatch(binary, &[], bin_dir_override.as_deref(), &rest[skip..])
}

#[derive(Clone, Copy)]
enum SiblingRouteMode {
    Verify,
    Prove,
}

fn cmd_dispatch_routed(
    mode: SiblingRouteMode,
    explicit_bin_dir: Option<&Path>,
    args: &[String],
) -> Result<u8, CliError> {
    dispatch_routed_sibling(explicit_bin_dir, args, |first| match (mode, first) {
        (SiblingRouteMode::Verify, Some("pcc" | "--pcc")) => (SiblingBinary::NoblePcc, 1),
        (SiblingRouteMode::Verify, _) => (SiblingBinary::NobleWitnessCheck, 0),
        (SiblingRouteMode::Prove, Some("witness" | "--witness")) => {
            (SiblingBinary::NobleWitnessCheck, 1)
        }
        (
            SiblingRouteMode::Prove,
            Some(
                "verify-option-b-export" | "verify-lms-manifest" | "verify-receipt" | "verify-npkg",
            ),
        ) => (SiblingBinary::NobleWitnessCheck, 0),
        (SiblingRouteMode::Prove, Some("pcc" | "--pcc")) => (SiblingBinary::NoblePcc, 1),
        (SiblingRouteMode::Prove, _) => (SiblingBinary::NoblePcc, 0),
    })
}

fn extract_leading_bin_dir<'a>(
    global_bin_dir: Option<&Path>,
    args: &'a [String],
) -> Result<(Option<PathBuf>, &'a [String]), CliError> {
    if let Some(first) = args.first().map(String::as_str) {
        if first == "--bin-dir" {
            let dir = args
                .get(1)
                .ok_or_else(|| CliError::usage("--bin-dir requires a directory argument"))?;
            return Ok((Some(PathBuf::from(dir)), &args[2..]));
        }
        if let Some(val) = first.strip_prefix("--bin-dir=") {
            if val.is_empty() {
                return Err(CliError::usage("--bin-dir= requires a non-empty directory"));
            }
            return Ok((Some(PathBuf::from(val)), &args[1..]));
        }
    }
    Ok((global_bin_dir.map(Path::to_path_buf), args))
}

fn is_executable_regular_file(path: &Path) -> bool {
    fs::metadata(path).ok().is_some_and(|meta| {
        if !meta.is_file() {
            return false;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            (meta.permissions().mode() & 0o111) != 0
        }
        #[cfg(not(unix))]
        {
            true
        }
    })
}

fn resolve_sibling_binary(
    binary: SiblingBinary,
    explicit_bin_dir: Option<&Path>,
) -> Result<PathBuf, CliError> {
    let name = binary.exe_name();
    if let Some(dir) = explicit_bin_dir {
        let candidate = dir.join(name);
        if is_executable_regular_file(&candidate) {
            return Ok(candidate);
        }
        return Err(CliError::fail(
            "E_NOBLE_CLI_BIN_NOT_FOUND",
            format!(
                "required sibling binary `{name}` not found or not executable in explicit --bin-dir `{}`",
                dir.display()
            ),
        ));
    }

    let exe_dir = env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(Path::to_path_buf));
    let path_dirs: Vec<PathBuf> = env::var_os("PATH")
        .map(|p| env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Some(found) = exe_dir
        .into_iter()
        .chain(path_dirs)
        .map(|dir| dir.join(name))
        .find(|cand| is_executable_regular_file(cand))
    {
        return Ok(found);
    }

    Err(CliError::fail(
        "E_NOBLE_CLI_BIN_NOT_FOUND",
        format!(
            "required sibling binary `{name}` not found alongside `noble` or in PATH; build workspace binaries or pass --bin-dir <DIR>"
        ),
    ))
}

fn cmd_dispatch(
    binary: SiblingBinary,
    prefix_args: &[&str],
    global_bin_dir: Option<&Path>,
    args: &[String],
) -> Result<u8, CliError> {
    let (bin_dir_override, forwarded) = extract_leading_bin_dir(global_bin_dir, args)?;
    let exe_path = resolve_sibling_binary(binary, bin_dir_override.as_deref())?;

    let mut cmd = Command::new(&exe_path);
    cmd.args(prefix_args);
    cmd.args(forwarded);
    let status = cmd.status().map_err(|e| {
        CliError::fail(
            "E_NOBLE_CLI_EXEC_FAILED",
            format!("failed to execute `{}`: {e}", exe_path.display()),
        )
    })?;
    match status.code() {
        Some(code) => Ok(u8::try_from(code).unwrap_or(1)),
        None => Ok(1),
    }
}

/// Zero-dependency strict JSON duplicate-key scanner (enforces unique keys at every object depth).
fn reject_duplicate_json_keys(input: &str) -> Result<(), CliError> {
    scan_reject_duplicate_json_keys(
        input,
        "E_NPKG_PINNED_SPEC_INVALID",
        "E_WITNESS_DUPLICATE_JSON_KEY",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

// ===========================================================================
// Interactive Sub-50ms `noble check <file.nssa> [--json]` Static Preflight
// ===========================================================================

const MAX_NSSA_CHECK_FILE_BYTES: u64 = 1024 * 1024;
const MAX_NSSA_CHECK_NESTING_DEPTH: usize = 64;
const MAX_NSSA_CHECK_SLOTS: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NssaBlockMode {
    TopLevel,
    IfThen,
    ClosedOnly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum NssaBlockClose {
    Brace,
    ElseBrace,
    ElseIf {
        rest: String,
        line_no: usize,
        col_no: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NssaAuditHazard {
    code: &'static str,
    severity: &'static str,
    line: usize,
    column: usize,
    message: String,
    hint: String,
}

#[derive(Clone, Debug)]
struct NssaCheckReport {
    fn_name: String,
    arity: usize,
    slot_count: usize,
    pre_directive_count: usize,
    stmt_count: usize,
    loop_count: usize,
    branch_count: usize,
    whole_input_exhausted: bool,
    definite_assignment_ok: bool,
    linearity_ok: bool,
    ct_policy_declared: bool,
    hazards: Vec<NssaAuditHazard>,
}

struct NssaSourceLine {
    line_no: usize,
    col_no: usize,
    text: String,
}

struct NssaStaticChecker {
    lines: Vec<NssaSourceLine>,
    pos: usize,
    fn_name: String,
    param_names: Vec<String>,
    param_is_buf: BTreeSet<String>,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    mutable_vars: BTreeSet<String>,
    const_vars: BTreeSet<String>,
    bounded_vars: BTreeSet<String>,
    secret_vars: BTreeSet<String>,
    secret_bufs: BTreeSet<String>,
    ct_policy_declared: bool,
    pre_directive_count: usize,
    stmt_count: usize,
    loop_count: usize,
    branch_count: usize,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    hazards: Vec<NssaAuditHazard>,
}

fn nssa_check_err(code: &'static str, line: usize, col: usize, msg: impl Into<String>) -> CliError {
    CliError::fail(code, format!("line {line}:{col}: {}", msg.into()))
}

fn ensure_nssa_check_ok(
    cond: bool,
    code: &'static str,
    line: usize,
    col: usize,
    msg: impl FnOnce() -> String,
) -> Result<(), CliError> {
    if cond {
        Ok(())
    } else {
        Err(nssa_check_err(code, line, col, msg()))
    }
}

fn nssa_strip_comment_with_col(raw: &str) -> (usize, &str) {
    let code = strip_nssa_line_comment(raw);
    let lead = code.bytes().take_while(|b| b.is_ascii_whitespace()).count();
    (lead.saturating_add(1), code.trim())
}

fn nssa_validate_ident(name: &str, line: usize, col: usize) -> Result<String, CliError> {
    let trimmed = name.trim();
    let mut chars = trimmed.chars();
    let Some(first) = chars.next() else {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            "empty function identifier",
        ));
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("invalid function identifier `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn nssa_validate_var(name: &str, line: usize, col: usize) -> Result<String, CliError> {
    let trimmed = name.trim();
    let Some(rest) = trimmed.strip_prefix('%') else {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("expected SSA variable starting with `%`, got `{trimmed}`"),
        ));
    };
    if rest.is_empty()
        || !rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
    {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("invalid SSA variable name `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn nssa_parse_u64(tok: &str, line: usize, col: usize) -> Result<u64, CliError> {
    let s = tok.trim().replace('_', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("invalid hex immediate `{tok}`: {e}"),
            )
        })
    } else if let Some(neg) = s.strip_prefix('-') {
        let mag = neg.parse::<u64>().map_err(|e| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("invalid negative immediate `{tok}`: {e}"),
            )
        })?;
        Ok(0u64.wrapping_sub(mag))
    } else {
        s.parse::<u64>().map_err(|e| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("invalid integer immediate `{tok}`: {e}"),
            )
        })
    }
}

fn nssa_parse_arg_idx(tok: &str, line: usize, col: usize) -> Result<usize, CliError> {
    let raw = nssa_parse_u64(tok, line, col)?;
    let idx = usize::try_from(raw).map_err(|_| {
        nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("@pre arg index {raw} out of range (0..4)"),
        )
    })?;
    ensure_nssa_check_ok(idx < 4, "E_SW_PARSE", line, col, || {
        format!("@pre arg index {idx} out of range (0..4)")
    })?;
    Ok(idx)
}

impl NssaStaticChecker {
    fn new(src: &str) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in src.lines().enumerate() {
            let (col_no, clean) = nssa_strip_comment_with_col(raw);
            if !clean.is_empty() {
                lines.push(NssaSourceLine {
                    line_no: idx.saturating_add(1),
                    col_no,
                    text: clean.to_string(),
                });
            }
        }
        let (ct_policy_declared, secret_vars) = extract_ct_secret_params(src);
        Self {
            lines,
            pos: 0,
            fn_name: String::new(),
            param_names: Vec::new(),
            param_is_buf: BTreeSet::new(),
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            mutable_vars: BTreeSet::new(),
            const_vars: BTreeSet::new(),
            bounded_vars: BTreeSet::new(),
            secret_vars,
            secret_bufs: BTreeSet::new(),
            ct_policy_declared,
            pre_directive_count: 0,
            stmt_count: 0,
            loop_count: 0,
            branch_count: 0,
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4,
            hazards: Vec::new(),
        }
    }

    fn record_hazard(
        &mut self,
        code: &'static str,
        severity: &'static str,
        line: usize,
        column: usize,
        message: impl Into<String>,
        hint: impl Into<String>,
    ) {
        self.hazards.push(NssaAuditHazard {
            code,
            severity,
            line,
            column,
            message: message.into(),
            hint: hint.into(),
        });
    }

    fn define_var(
        &mut self,
        name: &str,
        is_mut_decl: bool,
        is_explicit_set: bool,
        line: usize,
        col: usize,
    ) -> Result<String, CliError> {
        let key = nssa_validate_var(name, line, col)?;
        if is_mut_decl {
            self.mutable_vars.insert(key.clone());
        } else if self.defined.contains(&key)
            && !self.mutable_vars.contains(&key)
            && !is_explicit_set
        {
            self.record_hazard(
                "H_SSA_LINEARITY_REASSIGN",
                "warning",
                line,
                col,
                format!("reassignment to immutable SSA binding `{key}`"),
                format!("declare `{key}` with `let mut {key} = ...` or bind a fresh SSA name"),
            );
        }
        if !self.slots.contains_key(&key) {
            let slot = self.next_slot;
            self.next_slot = self.next_slot.saturating_add(1);
            self.slots.insert(key.clone(), slot);
        }
        self.defined.insert(key.clone());
        Ok(key)
    }

    fn lookup_var(&self, name: &str, line: usize, col: usize) -> Result<String, CliError> {
        let key = nssa_validate_var(name, line, col)?;
        ensure_nssa_check_ok(
            self.defined.contains(&key),
            "E_SW_UNINIT_VAR",
            line,
            col,
            || format!("read of unassigned SSA variable `{name}`"),
        )?;
        Ok(key)
    }

    fn resolve_operand(
        &self,
        tok: &str,
        line: usize,
        col: usize,
    ) -> Result<(Option<String>, bool, bool), CliError> {
        let t = tok.trim();
        if t.starts_with('%') {
            let v = self.lookup_var(t, line, col)?;
            let is_secret = self.secret_vars.contains(&v) || self.secret_bufs.contains(&v);
            let is_bounded = self.const_vars.contains(&v) || self.bounded_vars.contains(&v);
            Ok((Some(v), is_secret, is_bounded))
        } else {
            let _ = nssa_parse_u64(t, line, col)?;
            Ok((None, false, true))
        }
    }

    fn parse_pre_directive(
        &mut self,
        rest: &str,
        line: usize,
        col: usize,
        bounded_arg_indices: &mut BTreeSet<usize>,
    ) -> Result<(), CliError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                "empty `@pre` directive",
            ));
        };
        let expect_len = |want: usize, expected_msg: &str| -> Result<(), CliError> {
            ensure_nssa_check_ok(tokens.len() == want, "E_SW_PARSE", line, col, || {
                expected_msg.to_string()
            })
        };
        let parse_lt_2p62 = |tok: &str, label: &str| -> Result<(), CliError> {
            let n = nssa_parse_u64(tok, line, col)?;
            if n >= (1u64 << 62) {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line,
                    col,
                    format!("{label} {n} must be < 2^62"),
                ));
            }
            Ok(())
        };
        match kind {
            "readable_const" | "writable_const" => {
                expect_len(3, &format!("expected `@pre {kind} <arg_idx> <bytes>`"))?;
                let _a = nssa_parse_arg_idx(tokens[1], line, col)?;
                parse_lt_2p62(tokens[2], &format!("{kind} size"))?;
            }
            "readable_slice" => {
                expect_len(
                    4,
                    "expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`",
                )?;
                let _p = nssa_parse_arg_idx(tokens[1], line, col)?;
                let l = nssa_parse_arg_idx(tokens[2], line, col)?;
                parse_lt_2p62(tokens[3], "readable_slice max_len")?;
                bounded_arg_indices.insert(l);
            }
            "writable_table" => {
                expect_len(
                    5,
                    "expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`",
                )?;
                let _p = nssa_parse_arg_idx(tokens[1], line, col)?;
                let c = nssa_parse_arg_idx(tokens[2], line, col)?;
                let stride = nssa_parse_u64(tokens[3], line, col)?;
                let _max_cap = nssa_parse_u64(tokens[4], line, col)?;
                if stride == 0 || !stride.is_power_of_two() {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line,
                        col,
                        format!("writable_table stride {stride} must be a non-zero power of two"),
                    ));
                }
                bounded_arg_indices.insert(c);
            }
            "arg_bounds" | "arg_bound" => {
                expect_len(4, "expected `@pre arg_bounds <arg_idx> <lo> <hi>`")?;
                let a = nssa_parse_arg_idx(tokens[1], line, col)?;
                let lo = nssa_parse_u64(tokens[2], line, col)?;
                let hi = nssa_parse_u64(tokens[3], line, col)?;
                ensure_nssa_check_ok(lo <= hi, "E_SW_PARSE", line, col, || {
                    format!("arg_bounds lo ({lo}) > hi ({hi})")
                })?;
                bounded_arg_indices.insert(a);
            }
            "has_world_token" => {
                if tokens.len() != 2 || (tokens[1] != "true" && tokens[1] != "false") {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line,
                        col,
                        "expected `@pre has_world_token <true|false>`",
                    ));
                }
            }
            other => {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line,
                    col,
                    format!("unsupported `@pre` directive `{other}`"),
                ));
            }
        }
        self.pre_directive_count = self.pre_directive_count.saturating_add(1);
        Ok(())
    }

    fn parse_fn_header(&mut self, bounded_arg_indices: &BTreeSet<usize>) -> Result<(), CliError> {
        let Some(entry) = self.lines.get(self.pos) else {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                1,
                1,
                "empty StoreWorld .nssa source",
            ));
        };
        let line_no = entry.line_no;
        let col_no = entry.col_no;
        let header = entry.text.clone();
        self.pos = self.pos.saturating_add(1);

        let rest = header.strip_prefix("fn ").ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                "expected `fn <name>(...) -> i64 {`",
            )
        })?;
        let open_paren = rest.find('(').ok_or_else(|| {
            nssa_check_err("E_SW_PARSE", line_no, col_no, "missing `(` in fn header")
        })?;
        let close_paren = rest.find(')').ok_or_else(|| {
            nssa_check_err("E_SW_PARSE", line_no, col_no, "missing `)` in fn header")
        })?;
        if close_paren < open_paren {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                "malformed parameter list in fn header",
            ));
        }
        self.fn_name = nssa_validate_ident(&rest[..open_paren], line_no, col_no.saturating_add(3))?;
        let ret_part = rest[close_paren.saturating_add(1)..]
            .trim()
            .strip_suffix('{')
            .ok_or_else(|| {
                nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "function header must end with `{`",
                )
            })?;
        let ret_ty = ret_part
            .trim()
            .strip_prefix("->")
            .map(str::trim)
            .ok_or_else(|| {
                nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "function header must specify `-> i64 {`",
                )
            })?;
        ensure_nssa_check_ok(ret_ty == "i64", "E_SW_PARSE", line_no, col_no, || {
            format!("StoreWorld functions must return `i64`, got `{ret_ty}`")
        })?;
        let params_str = rest[open_paren.saturating_add(1)..close_paren].trim();
        if params_str.is_empty() {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                "function must declare 1..4 parameters",
            ));
        }
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 4 {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "System V ABI supports at most 4 parameters",
                ));
            }
            let p = raw_param.trim();
            let (name, is_buf) =
                if let Some(v) = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")) {
                    (v.trim(), true)
                } else if let Some((v, ty)) = p.split_once(':') {
                    if ty.trim() != "i64" {
                        return Err(nssa_check_err(
                            "E_SW_PARSE",
                            line_no,
                            col_no,
                            format!("unsupported parameter type `{}`", ty.trim()),
                        ));
                    }
                    (v.trim(), false)
                } else {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line_no,
                        col_no,
                        format!("invalid parameter syntax `{p}`"),
                    ));
                };
            let vname = nssa_validate_var(name, line_no, col_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    format!("duplicate parameter `{vname}`"),
                ));
            }
            self.defined.insert(vname.clone());
            self.param_names.push(vname.clone());
            if is_buf {
                self.param_is_buf.insert(vname.clone());
                if self.secret_vars.remove(&vname) {
                    self.secret_bufs.insert(vname.clone());
                }
            }
            if bounded_arg_indices.contains(&slot_idx) {
                self.bounded_vars.insert(vname);
            }
        }
        Ok(())
    }

    fn parse_close_brace(
        mode: NssaBlockMode,
        line: &str,
        after_brace: &str,
        line_no: usize,
        col_no: usize,
    ) -> Result<NssaBlockClose, CliError> {
        match mode {
            NssaBlockMode::TopLevel => Err(nssa_check_err(
                "E_SW_TRAILING_SOURCE",
                line_no,
                col_no,
                format!("unexpected trailing source after top-level `}}`: `{line}`"),
            )),
            NssaBlockMode::ClosedOnly => Err(nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                format!("unexpected tokens after `}}`: `{line}`"),
            )),
            NssaBlockMode::IfThen => {
                if let Some(after_else) = after_brace.strip_prefix("else") {
                    if after_else.trim() == "{" {
                        return Ok(NssaBlockClose::ElseBrace);
                    }
                    if let Some(else_if_rest) = after_else
                        .strip_prefix(char::is_whitespace)
                        .map(str::trim_start)
                        .and_then(|s| s.strip_prefix("if"))
                        .and_then(|s| s.strip_prefix(char::is_whitespace))
                    {
                        return Ok(NssaBlockClose::ElseIf {
                            rest: else_if_rest.trim_start().to_string(),
                            line_no,
                            col_no,
                        });
                    }
                }
                Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    format!("unexpected tokens after `}}`: `{line}`"),
                ))
            }
        }
    }

    fn parse_block(&mut self, mode: NssaBlockMode) -> Result<(bool, NssaBlockClose), CliError> {
        let is_top_level = mode == NssaBlockMode::TopLevel;
        let mut saw_ret = false;
        while self.pos < self.lines.len() {
            let line_no = self.lines[self.pos].line_no;
            let col_no = self.lines[self.pos].col_no;
            let line = self.lines[self.pos].text.clone();
            self.pos = self.pos.saturating_add(1);

            if line == "}" {
                return Ok((saw_ret, NssaBlockClose::Brace));
            }
            if let Some(after_brace) = line.strip_prefix('}') {
                let close =
                    Self::parse_close_brace(mode, &line, after_brace.trim(), line_no, col_no)?;
                return Ok((saw_ret, close));
            }
            ensure_nssa_check_ok(
                !(is_top_level && saw_ret),
                "E_SW_UNREACHABLE_AFTER_RET",
                line_no,
                col_no,
                || format!("statement `{line}` after terminal `ret` is unreachable"),
            )?;
            self.stmt_count = self.stmt_count.saturating_add(1);

            if let Some(rest) = line.strip_prefix("for ") {
                self.parse_for_stmt(rest, line_no, col_no)?;
            } else if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line_no,
                        col_no,
                        "`ret` is only permitted at function top level",
                    ));
                }
                let _ = self.resolve_operand(arg, line_no, col_no)?;
                saw_ret = true;
            } else if line == "ret" {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "`ret` requires a return operand",
                ));
            } else if let Some(rest) = line.strip_prefix("if ") {
                self.parse_if_stmt(rest, line_no, col_no)?;
            } else if line == "break_if" {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "`break_if` requires a condition operand",
                ));
            } else if let Some(arg) = line.strip_prefix("break_if ") {
                if self.loop_depth == 0 {
                    return Err(nssa_check_err(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        line_no,
                        col_no,
                        "`break_if` is only permitted inside a `for` loop",
                    ));
                }
                let (_v, is_secret, _b) = self.resolve_operand(arg, line_no, col_no)?;
                self.record_secret_branch_hazard(
                    is_secret,
                    line_no,
                    col_no,
                    || format!("secret-dependent `break_if {arg}` leaks loop trip count"),
                    "remove secret early-exit and accumulate a branchless mask",
                );
            } else if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_buf_store(rest, line_no, col_no)?;
            } else if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_buf_store(rest, line_no, col_no)?;
            } else {
                let (is_mut_decl, is_explicit_set, assign_line) =
                    if let Some(after) = line.strip_prefix("let mut ") {
                        (true, false, after)
                    } else if let Some(after) = line.strip_prefix("set ") {
                        (false, true, after)
                    } else {
                        (false, false, line.as_str())
                    };
                let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line_no,
                        col_no,
                        format!("unrecognized statement `{line}`"),
                    ));
                };
                self.parse_assignment(
                    lhs_raw.trim(),
                    rhs_raw.trim(),
                    is_mut_decl,
                    is_explicit_set,
                    line_no,
                    col_no,
                )?;
            }
        }
        Err(nssa_check_err(
            "E_SW_PARSE",
            self.lines.last().map(|l| l.line_no).unwrap_or(1),
            1,
            "unexpected EOF before closing `}`",
        ))
    }

    fn parse_buf_store(&mut self, rest: &str, line: usize, col: usize) -> Result<(), CliError> {
        let rest = rest.strip_prefix("volatile.").unwrap_or(rest);
        let parts = nssa_parse_buf_op_parts(
            rest,
            "store",
            3,
            "buf.store expects `<base>, <idx>, <val>`",
            line,
            col,
        )?;
        let (base_var, _base_sec, _) = self.resolve_operand(parts[0], line, col)?;
        let (_idx_var, idx_sec, _) = self.resolve_operand(parts[1], line, col)?;
        let (_val_var, val_sec, _) = self.resolve_operand(parts[2], line, col)?;
        if idx_sec {
            self.record_secret_index_hazard(
                "store",
                parts[1],
                "use a public index and branchless masking for constant-time memory stores",
                line,
                col,
            );
        }
        if val_sec {
            if let Some(b) = base_var {
                self.secret_bufs.insert(b);
            }
        }
        Ok(())
    }

    fn parse_call_syntax(
        &mut self,
        call_expr: &str,
        kind: &str,
        missing_code: &'static str,
        line: usize,
        col: usize,
    ) -> Result<bool, CliError> {
        let open = call_expr.find('(').ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("expected `(` in {kind} `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("expected `)` in {kind} `{call_expr}`"),
            )
        })?;
        if close < open || !call_expr[close.saturating_add(1)..].trim().is_empty() {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("malformed {kind} expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        if !target.contains('#') {
            return Err(nssa_check_err(
                missing_code,
                line,
                col,
                format!("{kind} target `{target}` missing mandatory `#<blake3>` hash binding"),
            ));
        }
        let args_str = call_expr[open.saturating_add(1)..close].trim();
        let mut argc = 0usize;
        let mut any_secret = false;
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                ensure_nssa_check_ok(argc < 4, "E_SW_PARSE", line, col, || {
                    format!("{kind} passes >4 args (System V ABI max is 4)")
                })?;
                let (_, sec, _) = self.resolve_operand(raw_arg.trim(), line, col)?;
                if sec {
                    any_secret = true;
                }
                argc = argc.saturating_add(1);
            }
        }
        if kind == "call_sw" && argc == 0 {
            return Err(nssa_check_err(
                "E_SW_CALLEE_ARITY_MISMATCH",
                line,
                col,
                "call_sw passes 0 args (System V ABI requires 1..=4)",
            ));
        }
        Ok(any_secret)
    }

    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        is_mut_decl: bool,
        is_explicit_set: bool,
        line: usize,
        col: usize,
    ) -> Result<(), CliError> {
        let (is_const, is_bounded, is_secret) = if let Some(rest) = rhs.strip_prefix("call_sw ") {
            let sec = self.parse_call_syntax(
                rest.trim(),
                "call_sw",
                "E_SW_CALLEE_UNKNOWN_HASH",
                line,
                col,
            )?;
            (false, false, sec)
        } else if let Some(rest) = rhs.strip_prefix("call ") {
            let sec =
                self.parse_call_syntax(rest.trim(), "call", "E_CALL_UNKNOWN_HASH", line, col)?;
            (false, false, sec)
        } else if let Some(rest) = rhs
            .strip_prefix("buf.load_be.")
            .or_else(|| rhs.strip_prefix("buf.load."))
        {
            let rest = rest.strip_prefix("volatile.").unwrap_or(rest);
            let parts = nssa_parse_buf_op_parts(
                rest,
                "load",
                2,
                "buf.load expects `<base>, <idx>`",
                line,
                col,
            )?;
            let (base_var, base_sec, _) = self.resolve_operand(parts[0], line, col)?;
            let (_idx_var, idx_sec, _) = self.resolve_operand(parts[1], line, col)?;
            if idx_sec {
                self.record_secret_index_hazard(
                    "load",
                    parts[1],
                    "avoid secret-indexed table lookups; use constant-scan or bitsliced arithmetic",
                    line,
                    col,
                );
            }
            let from_secret_buf = base_var
                .as_ref()
                .map(|b| self.secret_bufs.contains(b))
                .unwrap_or(false);
            (false, false, base_sec || from_secret_buf)
        } else if let Some(rest) = rhs.strip_prefix("i64.") {
            let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
                nssa_check_err("E_SW_PARSE", line, col, format!("invalid `i64.{rest}`"))
            })?;
            let parts: Vec<&str> = ops.split(',').collect();
            if parts.len() != 2 {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line,
                    col,
                    format!("`i64.{op_name}` expects two comma-separated operands"),
                ));
            }
            let (lv, lsec, lb) = self.resolve_operand(parts[0], line, col)?;
            let (rv, rsec, rb) = self.resolve_operand(parts[1], line, col)?;
            match op_name.trim() {
                "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "shr" | "eq" | "ne"
                | "ult" | "ule" | "ugt" | "uge" | "lt" | "slt" | "le" | "sle" | "gt" | "sgt"
                | "ge" | "sge" => {}
                other => {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line,
                        col,
                        format!("unsupported binary op `i64.{other}`"),
                    ));
                }
            }
            // If `i64.ule %x, %bound` or `i64.ult %x, %bound` is evaluated against a bounded value,
            // mark `%x` as guarded-bounded for downstream loop audits.
            if let Some(var) = match op_name.trim() {
                "ule" | "ult" | "sle" | "slt" if rb => lv,
                "uge" | "ugt" | "sge" | "sgt" if lb => rv,
                _ => None,
            } {
                self.bounded_vars.insert(var);
            }
            let derived_bounded = match op_name.trim() {
                "and" => lb || rb,
                "shr" | "add" | "sub" | "mul" => lb && rb,
                _ => false,
            };
            (false, derived_bounded, lsec || rsec)
        } else if let Some(imm_str) = rhs.strip_prefix("const ") {
            let _ = nssa_parse_u64(imm_str.trim(), line, col)?;
            (true, true, false)
        } else if let Some(src_str) = rhs.strip_prefix("copy ") {
            let (_v, sec, b) = self.resolve_operand(src_str.trim(), line, col)?;
            (false, b, sec)
        } else if rhs.starts_with('%') {
            let (_v, sec, b) = self.resolve_operand(rhs, line, col)?;
            (false, b, sec)
        } else {
            let _ = nssa_parse_u64(rhs, line, col)?;
            (true, true, false)
        };

        let dst = self.define_var(lhs, is_mut_decl, is_explicit_set, line, col)?;
        if is_const {
            self.const_vars.insert(dst.clone());
        } else {
            self.const_vars.remove(&dst);
        }
        if is_bounded {
            self.bounded_vars.insert(dst.clone());
        }
        if is_secret {
            self.secret_vars.insert(dst);
        } else if !is_mut_decl && !is_explicit_set {
            self.secret_vars.remove(&dst);
        }
        Ok(())
    }

    fn check_nesting_depth(&self, line: usize, col: usize) -> Result<(), CliError> {
        if self.nesting_depth >= MAX_NSSA_CHECK_NESTING_DEPTH {
            return Err(nssa_check_err(
                "E_SW_NESTING_TOO_DEEP",
                line,
                col,
                format!(
                    "control-flow nesting depth exceeds maximum {MAX_NSSA_CHECK_NESTING_DEPTH}"
                ),
            ));
        }
        Ok(())
    }

    fn record_secret_branch_hazard(
        &mut self,
        is_secret: bool,
        line: usize,
        col: usize,
        msg: impl FnOnce() -> String,
        fix: &'static str,
    ) {
        if is_secret {
            self.record_hazard("H_CT_SECRET_BRANCH", "warning", line, col, msg(), fix);
        }
    }

    fn parse_if_stmt(&mut self, rest: &str, line: usize, col: usize) -> Result<(), CliError> {
        self.check_nesting_depth(line, col)?;
        let cond_str = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                nssa_check_err("E_SW_PARSE", line, col, "`if` header must end with `{`")
            })?
            .trim();
        let (_cv, cond_secret, _) = self.resolve_operand(cond_str, line, col)?;
        self.branch_count = self.branch_count.saturating_add(1);
        self.record_secret_branch_hazard(
            cond_secret,
            line,
            col,
            || format!("secret-dependent branch `if {cond_str}` violates constant-time discipline"),
            "replace branch with branchless mask/select arithmetic (`i64.and`/`i64.or`/`i64.xor`)",
        );

        let pre_defined = self.defined.clone();
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        let (_, close) = match self.parse_block(NssaBlockMode::IfThen) {
            Ok(v) => v,
            Err(e) => {
                self.nesting_depth = self.nesting_depth.saturating_sub(1);
                return Err(e);
            }
        };
        let then_defined = self.defined.clone();

        match close {
            NssaBlockClose::Brace => {
                self.defined = pre_defined;
            }
            NssaBlockClose::ElseBrace => {
                self.defined = pre_defined;
                if let Err(e) = self.parse_block(NssaBlockMode::ClosedOnly) {
                    self.nesting_depth = self.nesting_depth.saturating_sub(1);
                    return Err(e);
                }
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
            }
            NssaBlockClose::ElseIf {
                rest: else_if_rest,
                line_no: e_line,
                col_no: e_col,
            } => {
                self.defined = pre_defined;
                if let Err(e) = self.parse_if_stmt(&else_if_rest, e_line, e_col) {
                    self.nesting_depth = self.nesting_depth.saturating_sub(1);
                    return Err(e);
                }
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
            }
        }
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        Ok(())
    }

    fn parse_for_stmt(&mut self, rest: &str, line: usize, col: usize) -> Result<(), CliError> {
        self.check_nesting_depth(line, col)?;
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                nssa_check_err("E_SW_PARSE", line, col, "`for` header must end with `{`")
            })?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
            nssa_check_err("E_SW_PARSE", line, col, "expected `for %i in 0..<count> {`")
        })?;
        let count_tok = range_raw.trim().strip_prefix("0..").ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("`for` range must start with `0..`, got `{range_raw}`"),
            )
        })?;
        let (count_var, count_secret, count_bounded) =
            self.resolve_operand(count_tok.trim(), line, col)?;
        self.loop_count = self.loop_count.saturating_add(1);
        if count_secret {
            self.record_hazard(
                "H_CT_SECRET_LOOP_BOUND",
                "warning",
                line,
                col,
                format!(
                    "secret-dependent loop bound `0..{}` leaks iteration count",
                    count_tok.trim()
                ),
                "loop over a public constant bound and mask interior updates",
            );
        } else if !count_bounded {
            self.record_hazard(
                "H_LOOP_UNBOUNDED_PARAM",
                "warning",
                line,
                col,
                format!(
                    "loop bound `{}` lacks an explicit `@pre arg_bounds` / `@pre readable_slice` or `i64.ule` upper-bound guard",
                    count_tok.trim()
                ),
                "constrain the trip count with `@pre arg_bounds <arg> 0 <MAX>` or an explicit `i64.ule` guard before the loop",
            );
        }

        let pre_defined = self.defined.clone();
        let iter_var = self.define_var(iter_raw.trim(), false, false, line, col)?;
        if count_var.as_deref() == Some(iter_var.as_str()) {
            self.defined = pre_defined;
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                "`for` iterator slot must differ from count slot",
            ));
        }
        self.bounded_vars.insert(iter_var);
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        self.loop_depth = self.loop_depth.saturating_add(1);
        let body_res = self.parse_block(NssaBlockMode::ClosedOnly);
        self.loop_depth = self.loop_depth.saturating_sub(1);
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        body_res?;
        self.defined = pre_defined;
        Ok(())
    }

    fn run(mut self) -> Result<NssaCheckReport, CliError> {
        let mut bounded_arg_indices = BTreeSet::new();
        while let Some(entry) = self.lines.get(self.pos) {
            let line_no = entry.line_no;
            let col_no = entry.col_no;
            let text = entry.text.clone();
            if let Some(rest) = text.strip_prefix("@pre ") {
                self.parse_pre_directive(rest.trim(), line_no, col_no, &mut bounded_arg_indices)?;
                self.pos = self.pos.saturating_add(1);
                continue;
            } else if text == "@pre" {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "empty `@pre` directive",
                ));
            }
            break;
        }
        self.parse_fn_header(&bounded_arg_indices)?;
        let (saw_ret, _close) = self.parse_block(NssaBlockMode::TopLevel)?;
        if let Some(trail) = self.lines.get(self.pos) {
            return Err(nssa_check_err(
                "E_SW_TRAILING_SOURCE",
                trail.line_no,
                trail.col_no,
                format!(
                    "unexpected trailing source after top-level `}}`: `{}`",
                    trail.text
                ),
            ));
        }
        if !saw_ret {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                self.lines.last().map(|l| l.line_no).unwrap_or(1),
                1,
                "function body missing terminal `ret <operand>`",
            ));
        }
        let slot_count = self.next_slot.max(4);
        if slot_count > MAX_NSSA_CHECK_SLOTS {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                1,
                1,
                format!("function uses {slot_count} slots (exceeds cap {MAX_NSSA_CHECK_SLOTS})"),
            ));
        }
        let linearity_ok = !self
            .hazards
            .iter()
            .any(|h| h.code == "H_SSA_LINEARITY_REASSIGN");

        Ok(NssaCheckReport {
            fn_name: self.fn_name,
            arity: self.param_names.len(),
            slot_count,
            pre_directive_count: self.pre_directive_count,
            stmt_count: self.stmt_count,
            loop_count: self.loop_count,
            branch_count: self.branch_count,
            whole_input_exhausted: true,
            definite_assignment_ok: true,
            linearity_ok,
            ct_policy_declared: self.ct_policy_declared,
            hazards: self.hazards,
        })
    }
    fn record_secret_index_hazard(
        &mut self,
        op: &str,
        idx_expr: &str,
        hint: &str,
        line: usize,
        col: usize,
    ) {
        self.record_hazard(
            "H_CT_SECRET_TABLE_LOOKUP",
            "warning",
            line,
            col,
            format!("secret-dependent memory {op} index `{}`", idx_expr.trim()),
            hint,
        );
    }
}

fn nssa_parse_buf_op_parts<'a>(
    rest: &'a str,
    op_kind: &str,
    expected_arity: usize,
    arity_msg: &str,
    line: usize,
    col: usize,
) -> Result<Vec<&'a str>, CliError> {
    let (width_tok, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
        nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("invalid {op_kind} syntax `{rest}`"),
        )
    })?;
    if !matches!(width_tok.trim(), "u8" | "u16" | "u32" | "u64") {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("unsupported {op_kind} width `{}`", width_tok.trim()),
        ));
    }
    let parts: Vec<&str> = ops.split(',').collect();
    ensure_nssa_check_ok(
        parts.len() == expected_arity,
        "E_SW_PARSE",
        line,
        col,
        || arity_msg.to_string(),
    )?;
    Ok(parts)
}

fn cmd_check(args: &[String]) -> Result<(), CliError> {
    let started = Instant::now();
    let mut nssa_path: Option<PathBuf> = None;
    let flags = vec![("--nssa", CliFlagTarget::path("a file path", &mut nssa_path))];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble check",
        flags,
        CliPositionalPath::FlagAlias {
            label: ".nssa path",
            flag: "--nssa",
        },
    )?
    else {
        eprintln!("usage: noble check <FILE.nssa> [--json]");
        return Err(CliError::help("noble check"));
    };

    let path =
        nssa_path.ok_or_else(|| CliError::usage("usage: noble check <FILE.nssa> [--json]"))?;
    let bytes = read_regular_file_bounded(&path, MAX_NSSA_CHECK_FILE_BYTES, ".nssa source")?;
    let src = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa source is not valid UTF-8: {e}"),
        )
    })?;

    let report = NssaStaticChecker::new(&src).run()?;
    let ssa_blake3 = compute_alpha_canonical_ssa_blake3(&src);
    let source_blake3 = encode_hex(blake3::hash(src.as_bytes()).as_bytes());
    let elapsed_us = started.elapsed().as_micros();
    let elapsed_ms = (elapsed_us as f64) / 1000.0;

    let NssaCheckReport {
        fn_name,
        arity,
        slot_count,
        pre_directive_count,
        stmt_count,
        loop_count,
        branch_count,
        whole_input_exhausted,
        definite_assignment_ok,
        linearity_ok,
        ct_policy_declared,
        hazards,
    } = report;

    let ct_hazard_count = hazards
        .iter()
        .filter(|h| h.code.starts_with("H_CT_"))
        .count();
    let loop_hazard_count = hazards
        .iter()
        .filter(|h| h.code.starts_with("H_LOOP_"))
        .count();
    const PREFLIGHT_NOTICE: &str = "Static preflight ONLY — `noble check` performs fast syntax, definite-assignment, linearity, alpha-canonical hashing, and CT/loop hazard checks. It NEVER replays Lean proofs or admits execution.";

    match format {
        OutputFormat::Json => {
            let hazard_rows: Vec<Value> = hazards
                .iter()
                .map(|h| {
                    let NssaAuditHazard {
                        code,
                        severity,
                        line,
                        column,
                        message,
                        hint,
                    } = h;
                    json!({
                        "code": code,
                        "severity": severity,
                        "line": line,
                        "column": column,
                        "message": message,
                        "hint": hint,
                    })
                })
                .collect();
            let out = json!({
                "ok": true,
                "trust_role": "static_preflight_only",
                "execution_admitted": false,
                "proof_replayed": false,
                "notice": PREFLIGHT_NOTICE,
                "path": path.display().to_string(),
                "fn_name": fn_name,
                "arity": arity,
                "slot_count": slot_count,
                "pre_directive_count": pre_directive_count,
                "stmt_count": stmt_count,
                "loop_count": loop_count,
                "branch_count": branch_count,
                "ssa_blake3": ssa_blake3,
                "source_blake3": source_blake3,
                "whole_input_exhausted": whole_input_exhausted,
                "definite_assignment_ok": definite_assignment_ok,
                "linearity_ok": linearity_ok,
                "ct_policy_declared": ct_policy_declared,
                "ct_hazard_count": ct_hazard_count,
                "loop_hazard_count": loop_hazard_count,
                "hazard_count": hazard_rows.len(),
                "hazards": hazard_rows,
                "elapsed_ms": elapsed_ms,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NOBLE CHECK PASS: {} ({fn_name})", path.display());
            println!("  trust_role          : static_preflight_only (execution_admitted=false)");
            println!("  ssa_blake3 (alpha)  : {ssa_blake3}");
            println!("  source_blake3       : {source_blake3}");
            println!(
                "  structure           : arity={arity}, slots={slot_count}, @pre={pre_directive_count}, stmts={stmt_count}, loops={loop_count}, branches={branch_count}"
            );
            println!(
                "  static_audits       : whole_input_exhausted={whole_input_exhausted}, definite_assignment_ok={definite_assignment_ok}, linearity_ok={linearity_ok}, ct_hazards={ct_hazard_count}, loop_hazards={loop_hazard_count}"
            );
            println!("  elapsed_ms          : {elapsed_ms:.3}");
            for h in &hazards {
                println!(
                    "  [{} {} line {}:{}] {} (hint: {})",
                    h.severity, h.code, h.line, h.column, h.message, h.hint
                );
            }
        }
    }
    Ok(())
}

// ============================================================================
// Native `noble delta <encode|verify>` (NLD1 Binary Merkle-Delta CLI)
// ============================================================================

const MAX_DELTA_NDJSON_FILE_BYTES: u64 = 64 * 1024 * 1024;

const DELTA_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 20_000_000,
    max_depth: 512,
    max_expr_nodes: 1_000_000,
    max_decls: 100_000,
};

fn print_delta_usage() {
    eprintln!(
        "usage:\n\
           noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]\n\
           noble delta verify --base <base.ndjson> --delta <delta.nld1> [--target-decl <NAME>] [--json]"
    );
}

fn cmd_delta(args: &[String]) -> Result<(), CliError> {
    dispatch_subcommand_table(
        args,
        "noble delta",
        "encode | verify",
        print_delta_usage,
        &[("encode", cmd_delta_encode), ("verify", cmd_delta_verify)],
    )
}

fn set_unique_slot<T>(
    slot: &mut Option<T>,
    flag: &str,
    empty: bool,
    empty_kind: &str,
    cmd_name: &str,
    make: impl FnOnce() -> T,
) -> Result<(), CliError> {
    ensure_cli_usage(!empty, || {
        format!("{flag} requires a non-empty {empty_kind} for `{cmd_name}`")
    })?;
    ensure_cli_usage(slot.is_none(), || {
        format!("duplicate {flag} argument for `{cmd_name}`")
    })?;
    *slot = Some(make());
    Ok(())
}

fn set_unique_path(
    slot: &mut Option<PathBuf>,
    flag: &str,
    val: &str,
    cmd_name: &str,
) -> Result<(), CliError> {
    set_unique_slot(slot, flag, val.is_empty(), "path", cmd_name, || {
        PathBuf::from(val)
    })
}

fn next_flag_value<'a>(
    args: &'a [String],
    i: &mut usize,
    flag: &str,
    expected: &str,
) -> Result<&'a str, CliError> {
    let val = args
        .get(*i + 1)
        .ok_or_else(|| CliError::usage(format!("{flag} requires {expected}")))?;
    *i += 2;
    Ok(val.as_str())
}

fn take_unique_path_arg(
    args: &[String],
    i: &mut usize,
    slot: &mut Option<PathBuf>,
    flag: &str,
    expected: &str,
    cmd_name: &str,
) -> Result<(), CliError> {
    let val = next_flag_value(args, i, flag, expected)?;
    set_unique_path(slot, flag, val, cmd_name)
}

enum CliFlagTarget<'a> {
    UniquePath {
        expected: &'static str,
        slot: &'a mut Option<PathBuf>,
    },
    UniqueString {
        expected: &'static str,
        slot: &'a mut Option<String>,
    },
    UniqueU64 {
        expected: &'static str,
        slot: &'a mut Option<u64>,
    },
    Bool(&'a mut bool),
    Custom {
        expected: &'static str,
        apply: Box<dyn FnMut(&str, bool) -> Result<(), CliError> + 'a>,
    },
}

impl<'a> CliFlagTarget<'a> {
    fn path(expected: &'static str, slot: &'a mut Option<PathBuf>) -> Self {
        Self::UniquePath { expected, slot }
    }

    fn string(expected: &'static str, slot: &'a mut Option<String>) -> Self {
        Self::UniqueString { expected, slot }
    }

    fn expected_hint(&self) -> Option<&'static str> {
        match self {
            Self::Bool(_) => None,
            Self::UniquePath { expected, slot: _ }
            | Self::UniqueString { expected, slot: _ }
            | Self::UniqueU64 { expected, slot: _ }
            | Self::Custom { expected, apply: _ } => Some(expected),
        }
    }

    fn custom(
        expected: &'static str,
        apply: impl FnMut(&str, bool) -> Result<(), CliError> + 'a,
    ) -> Self {
        Self::Custom {
            expected,
            apply: Box::new(apply),
        }
    }
}

enum CliParseOutcome {
    Parsed(OutputFormat),
    Help,
}

enum CliPositionalPath<'a> {
    None,
    Slot {
        label: &'static str,
        slot: &'a mut Option<PathBuf>,
    },
    FlagAlias {
        label: &'static str,
        flag: &'static str,
    },
}

fn strip_flag_eq<'a>(arg: &'a str, flag: &str) -> Option<&'a str> {
    arg.strip_prefix(flag)
        .and_then(|rest| rest.strip_prefix('='))
}

fn match_value_flag<'a>(
    args: &'a [String],
    i: &mut usize,
    flag: &str,
    expected: &str,
) -> Result<Option<(&'a str, bool)>, CliError> {
    let cur = args[*i].as_str();
    if cur == flag {
        let val = next_flag_value(args, i, flag, expected)?;
        return Ok(Some((val, false)));
    }
    if let Some(val) = strip_flag_eq(cur, flag) {
        *i += 1;
        return Ok(Some((val, true)));
    }
    Ok(None)
}

fn parse_cli_flags(
    args: &[String],
    cmd_name: &str,
    mut flags: Vec<(&'static str, CliFlagTarget<'_>)>,
    mut positional_path: CliPositionalPath<'_>,
) -> Result<CliParseOutcome, CliError> {
    let mut format = OutputFormat::Text;
    let mut i = 0usize;

    while i < args.len() {
        let cur = args[i].as_str();
        if cur == "--json" {
            format = OutputFormat::Json;
            i += 1;
            continue;
        }
        if matches!(cur, "-h" | "--help") {
            return Ok(CliParseOutcome::Help);
        }

        let mut handled = false;
        for (flag, target) in &mut flags {
            if let Some(expected) = target.expected_hint() {
                if let Some((val, is_eq)) = match_value_flag(args, &mut i, flag, expected)? {
                    match target {
                        CliFlagTarget::Bool(_) => {}
                        CliFlagTarget::UniquePath { expected: _, slot } => {
                            set_unique_path(slot, flag, val, cmd_name)?;
                        }
                        CliFlagTarget::UniqueString { expected: _, slot } => {
                            set_unique_string(slot, flag, val, cmd_name)?;
                        }
                        CliFlagTarget::UniqueU64 { expected: _, slot } => {
                            ensure_cli_usage(slot.is_none(), || {
                                format!("duplicate {flag} argument for `{cmd_name}`")
                            })?;
                            **slot = Some(parse_u64_cli_arg(flag, val)?);
                        }
                        CliFlagTarget::Custom { expected: _, apply } => {
                            apply(val, is_eq)?;
                        }
                    }
                    handled = true;
                    break;
                }
            } else if let CliFlagTarget::Bool(dst) = target {
                if cur == *flag {
                    **dst = true;
                    i += 1;
                    handled = true;
                    break;
                }
            }
        }
        if handled {
            continue;
        }

        if !cur.starts_with('-') {
            match &mut positional_path {
                CliPositionalPath::None => {}
                CliPositionalPath::Slot { label, slot } => {
                    set_unique_path(slot, label, cur, cmd_name)?;
                    i += 1;
                    continue;
                }
                CliPositionalPath::FlagAlias { label, flag } => {
                    for (entry_flag, target) in &mut flags {
                        if *entry_flag == *flag {
                            if let CliFlagTarget::UniquePath { expected: _, slot } = target {
                                set_unique_path(slot, label, cur, cmd_name)?;
                                handled = true;
                                break;
                            }
                        }
                    }
                    if handled {
                        i += 1;
                        continue;
                    }
                }
            }
        }
        return Err(CliError::usage(format!(
            "unknown argument `{cur}` for `{cmd_name}`"
        )));
    }

    Ok(CliParseOutcome::Parsed(format))
}

fn cmd_delta_encode(args: &[String]) -> Result<(), CliError> {
    let started = Instant::now();
    let mut base_path: Option<PathBuf> = None;
    let mut full_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    let flags = vec![
        ("--base", CliFlagTarget::path("a file path", &mut base_path)),
        ("--full", CliFlagTarget::path("a file path", &mut full_path)),
        ("--out", CliFlagTarget::path("a file path", &mut out_path)),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble delta encode", flags, CliPositionalPath::None)?
    else {
        print_delta_usage();
        return Err(CliError::help("noble delta encode"));
    };

    let base_path = base_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]",
        )
    })?;
    let full_path = full_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]",
        )
    })?;
    let out_path = out_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]",
        )
    })?;

    let base_bytes = read_regular_file_bounded(
        &base_path,
        MAX_DELTA_NDJSON_FILE_BYTES,
        "base NDJSON export",
    )?;
    let full_bytes = read_regular_file_bounded(
        &full_path,
        MAX_DELTA_NDJSON_FILE_BYTES,
        "full NDJSON export",
    )?;

    let kernel = NoStdLeanKernel::new();
    let checkpoint = kernel
        .checkpoint_base_env(
            &base_bytes,
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_DELTA_NDJSON_FILE_BYTES as usize,
            &DELTA_KERNEL_LIMITS,
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;

    let full_dag = ExportDag::parse_ndjson(&full_bytes, MAX_DELTA_NDJSON_FILE_BYTES as usize)
        .map_err(|e| CliError::fail(e.code, format!("failed to parse full NDJSON export: {e}")))?;

    let delta_wire = encode_delta_from_dag(
        &full_dag,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .map_err(|e| CliError::fail(e.code, e.message))?;

    let decoded =
        decode_binary_delta_export(&delta_wire).map_err(|e| CliError::fail(e.code, e.message))?;
    let BinaryDeltaHeader {
        version,
        flags: _,
        base_closure_blake3,
        base_decl_count,
        delta_decl_count,
        string_table_len,
        name_table_len,
        level_table_len,
        expr_table_len,
        delta_payload_blake3,
    } = *decoded.header();

    write_regular_file_no_symlink(&out_path, &delta_wire, "NLD1 delta output")?;

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    let base_closure_hex = encode_hex(&base_closure_blake3);
    let delta_payload_hex = encode_hex(&delta_payload_blake3);
    let delta_wire_bytes = delta_wire.len();
    let full_ndjson_bytes = full_bytes.len();
    let byte_reduction_x = if delta_wire_bytes == 0 {
        0.0
    } else {
        (full_ndjson_bytes as f64) / (delta_wire_bytes as f64)
    };

    match format {
        OutputFormat::Json => {
            let out = json!({
                "ok": true,
                "schema": NLD1_SCHEMA_ID,
                "wire_version": version,
                "trust_role": "nostd_lean_kernel_delta_encode",
                "execution_admitted": false,
                "base_path": base_path.display().to_string(),
                "full_path": full_path.display().to_string(),
                "out_path": out_path.display().to_string(),
                "base_closure_blake3": base_closure_hex,
                "delta_payload_blake3": delta_payload_hex,
                "base_decl_count": base_decl_count,
                "delta_decl_count": delta_decl_count,
                "string_table_len": string_table_len,
                "name_table_len": name_table_len,
                "level_table_len": level_table_len,
                "expr_table_len": expr_table_len,
                "full_ndjson_bytes": full_ndjson_bytes,
                "delta_wire_bytes": delta_wire_bytes,
                "byte_reduction_x": byte_reduction_x,
                "elapsed_ms": elapsed_ms,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NOBLE DELTA ENCODE PASS: {}", out_path.display());
            println!("  schema               : {NLD1_SCHEMA_ID} (v{version})");
            println!("  trust_role           : nostd_lean_kernel_delta_encode (execution_admitted=false)");
            println!("  base_closure_blake3  : {base_closure_hex}");
            println!("  delta_payload_blake3 : {delta_payload_hex}");
            println!("  declarations         : base={base_decl_count}, delta={delta_decl_count}");
            println!(
                "  wire_bytes           : delta={delta_wire_bytes} B (full={full_ndjson_bytes} B, reduction={byte_reduction_x:.2}x)"
            );
            println!("  elapsed_ms           : {elapsed_ms:.3}");
        }
    }
    Ok(())
}

fn cmd_delta_verify(args: &[String]) -> Result<(), CliError> {
    let total_t0 = Instant::now();
    let mut base_path: Option<PathBuf> = None;
    let mut delta_path: Option<PathBuf> = None;
    let mut target_decl: Option<String> = None;

    let flags = vec![
        ("--base", CliFlagTarget::path("a file path", &mut base_path)),
        (
            "--delta",
            CliFlagTarget::path("a file path", &mut delta_path),
        ),
        (
            "--target-decl",
            CliFlagTarget::custom("a declaration name", |val, is_eq| {
                if val.is_empty() {
                    return Err(CliError::usage(if is_eq {
                        "--target-decl= requires a non-empty declaration name"
                    } else {
                        "--target-decl requires a non-empty declaration name"
                    }));
                }
                if target_decl.is_some() {
                    return Err(CliError::usage(
                        "duplicate --target-decl argument for `noble delta verify`",
                    ));
                }
                target_decl = Some(val.to_string());
                Ok(())
            }),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble delta verify", flags, CliPositionalPath::None)?
    else {
        print_delta_usage();
        return Err(CliError::help("noble delta verify"));
    };

    let base_path = base_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta verify --base <base.ndjson> --delta <delta.nld1> [--target-decl <NAME>] [--json]",
        )
    })?;
    let delta_path = delta_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta verify --base <base.ndjson> --delta <delta.nld1> [--target-decl <NAME>] [--json]",
        )
    })?;

    let base_bytes = read_regular_file_bounded(
        &base_path,
        MAX_DELTA_NDJSON_FILE_BYTES,
        "base NDJSON export",
    )?;
    let delta_bytes = read_regular_file_bounded(
        &delta_path,
        MAX_DELTA_WIRE_BYTES as u64,
        "NLD1 delta export",
    )?;

    let kernel = NoStdLeanKernel::new();

    let ckpt_t0 = Instant::now();
    let checkpoint = kernel
        .checkpoint_base_env(
            &base_bytes,
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_DELTA_NDJSON_FILE_BYTES as usize,
            &DELTA_KERNEL_LIMITS,
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let base_checkpoint_ms = (ckpt_t0.elapsed().as_micros() as f64) / 1000.0;

    let policy = DeltaVerifyPolicy {
        target_root: target_decl,
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits: DELTA_KERNEL_LIMITS,
    };

    let replay_t0 = Instant::now();
    let report = kernel
        .verify_binary_delta_export(&checkpoint, &delta_bytes, &policy)
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let elapsed_ms = (replay_t0.elapsed().as_micros() as f64) / 1000.0;
    let total_ms = (total_t0.elapsed().as_micros() as f64) / 1000.0;

    let base_closure_hex = encode_hex(&report.base_closure_blake3());
    let delta_payload_hex = encode_hex(&report.delta_payload_blake3());

    const DELTA_REPLAY_NOTICE: &str = "Standalone generic NLD1 delta replay via embedded #![no_std] CIC kernel — verifies delta declarations against the base closure with permitted axioms subset of [propext, Classical.choice, Quot.sound]. Does NOT bind a consumer target binary or admit execution (execution_admitted=false).";

    match format {
        OutputFormat::Json => {
            let out = json!({
                "ok": true,
                "schema": NLD1_SCHEMA_ID,
                "trust_role": "nostd_lean_kernel_delta_replay",
                "kernel_id": NOSTD_LEAN_KERNEL_ID,
                "execution_admitted": false,
                "notice": DELTA_REPLAY_NOTICE,
                "base_path": base_path.display().to_string(),
                "delta_path": delta_path.display().to_string(),
                "target_decl": report.target_root(),
                "base_closure_blake3": base_closure_hex,
                "delta_payload_blake3": delta_payload_hex,
                "base_decl_count": report.base_decl_count(),
                "delta_checked_decls": report.delta_checked_decls(),
                "delta_checked_theorems": report.delta_checked_theorems(),
                "delta_checked_defs": report.delta_checked_defs(),
                "axioms_used": report.axioms_used(),
                "target_axioms_used": report.target_axioms_used(),
                "steps_used": report.steps_used(),
                "delta_expr_nodes_allocated": report.delta_expr_nodes_allocated(),
                "total_expr_nodes_in_env": report.total_expr_nodes_in_env(),
                "delta_wire_bytes": report.delta_wire_bytes(),
                "elapsed_ms": elapsed_ms,
                "base_checkpoint_ms": base_checkpoint_ms,
                "total_ms": total_ms,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NOBLE DELTA VERIFY PASS: {}", delta_path.display());
            println!("  schema               : {NLD1_SCHEMA_ID}");
            println!("  trust_role           : nostd_lean_kernel_delta_replay (execution_admitted=false)");
            println!("  kernel_id            : {NOSTD_LEAN_KERNEL_ID}");
            if let Some(root) = report.target_root() {
                println!("  target_decl          : {root}");
            }
            println!("  base_closure_blake3  : {base_closure_hex}");
            println!("  delta_payload_blake3 : {delta_payload_hex}");
            println!(
                "  checked              : base_decls={}, delta_decls={} (theorems={}, defs={}), steps={}",
                report.base_decl_count(),
                report.delta_checked_decls(),
                report.delta_checked_theorems(),
                report.delta_checked_defs(),
                report.steps_used()
            );
            println!("  axioms_used (env)    : {:?}", report.axioms_used());
            if let Some(target_axioms) = report.target_axioms_used() {
                println!("  target_axioms_used   : {target_axioms:?}");
            }
            println!("  delta_wire_bytes     : {} B", report.delta_wire_bytes());
            println!(
                "  elapsed_ms           : {elapsed_ms:.3} ms (base_checkpoint_ms={base_checkpoint_ms:.3} ms, total_ms={total_ms:.3} ms)"
            );
        }
    }
    Ok(())
}

// ============================================================================
// Unified `noble init`, `noble export-ffi`, and `noble prove` subcommands
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InitTemplate {
    Kernel,
    StdlibFfi,
}

impl InitTemplate {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Kernel => "kernel",
            Self::StdlibFfi => "stdlib-ffi",
        }
    }

    fn parse(raw: &str) -> Result<Self, CliError> {
        match raw {
            "kernel" => Ok(Self::Kernel),
            "stdlib-ffi" => Ok(Self::StdlibFfi),
            other => Err(CliError::usage(format!(
                "unknown --template `{other}` for `noble init`; expected `kernel` or `stdlib-ffi`"
            ))),
        }
    }
}

const STARTER_KERNEL_NSSA: &str = r#"// Noble Starter Kernel (`noble_starter_checksum`)
// Pure Noble SSA (.nssa) -- POD-only, pre-wrap bounds-checked, zero CT hazards.
//
// ABI (System V AMD64, StoreWorld 4-arg):
//   %ctx : writable 64 B ([0..8) stores final u64 XOR-fold checksum on op=1)
//   %io  : readable 65536 B input buffer
//   %op  : i64 (1 = CHECKSUM; any other op returns -44)
//   %len : i64 (0 <= %len <= 65536 unsigned; else returns -1)
@pre writable_const 0 64
@pre readable_const 1 65536
fn noble_starter_checksum(buf.u8 %ctx, buf.u8 %io, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %max_len = const 65536
  %is_op1 = i64.eq %op, %c1
  %len_ok = i64.ule %len, %max_len

  let mut %rc = -44
  if %is_op1 {
    if %len_ok {
      let mut %acc = 0
      for %i in 0..%len {
        %b = buf.load.u8 %io, %i
        %acc = i64.xor %acc, %b
      }
      buf.store.u64 %ctx, %c0, %acc
      %rc = copy %acc
    } else {
      %rc = const -1
    }
  } else {
  }

  ret %rc
}
"#;

const STARTER_GITIGNORE: &str = "\
# Noble build, cache, and generated FFI artifacts
.noble-cache/
dist/
target/
*.so
*.o
*.olean
";

fn validate_project_name(raw: &str) -> Result<String, CliError> {
    if raw.is_empty() || raw.len() > 64 {
        return Err(CliError::fail(
            "E_NOBLE_INIT_INVALID_NAME",
            "project name must be 1..=64 ASCII characters",
        ));
    }
    let bytes = raw.as_bytes();
    if !bytes[0].is_ascii_alphabetic() {
        return Err(CliError::fail(
            "E_NOBLE_INIT_INVALID_NAME",
            format!("project name `{raw}` must start with an ASCII letter"),
        ));
    }
    if !bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'-' || *b == b'_')
    {
        return Err(CliError::fail(
            "E_NOBLE_INIT_INVALID_NAME",
            format!("project name `{raw}` may contain only ASCII letters, digits, `-`, and `_`"),
        ));
    }
    Ok(raw.to_string())
}

fn derive_default_project_name(dir: &Path) -> String {
    let raw = dir
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("noble_starter");
    let mut sanitized = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
            sanitized.push(ch);
        } else {
            sanitized.push('_');
        }
    }
    if sanitized.is_empty() || !sanitized.as_bytes()[0].is_ascii_alphabetic() {
        format!("noble_{sanitized}").chars().take(64).collect()
    } else {
        sanitized.chars().take(64).collect()
    }
}

fn cmd_init(args: &[String]) -> Result<(), CliError> {
    let mut target_dir: Option<PathBuf> = None;
    let mut pkg_name: Option<String> = None;
    let mut template = InitTemplate::Kernel;
    let mut force = false;
    let mut format = OutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "usage: noble init <DIR> [--name <PKG>] [--template kernel|stdlib-ffi] [--force] [--json]"
                );
                return Err(CliError::help("noble init"));
            }
            "--name" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--name requires a package name"))?;
                if pkg_name.is_some() {
                    return Err(CliError::usage(
                        "duplicate --name argument for `noble init`",
                    ));
                }
                pkg_name = Some(validate_project_name(val)?);
                i += 2;
            }
            "--template" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    CliError::usage("--template requires `kernel` or `stdlib-ffi`")
                })?;
                template = InitTemplate::parse(val)?;
                i += 2;
            }
            "--force" => {
                force = true;
                i += 1;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            other => {
                if let Some(val) = other.strip_prefix("--name=") {
                    if pkg_name.is_some() {
                        return Err(CliError::usage(
                            "duplicate --name argument for `noble init`",
                        ));
                    }
                    pkg_name = Some(validate_project_name(val)?);
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--template=") {
                    template = InitTemplate::parse(val)?;
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown option `{other}` for `noble init`"
                    )));
                } else if target_dir.is_none() {
                    target_dir = Some(PathBuf::from(other));
                    i += 1;
                } else {
                    return Err(CliError::usage(format!(
                        "unexpected extra positional argument `{other}` for `noble init`"
                    )));
                }
            }
        }
    }

    let dir = target_dir.ok_or_else(|| {
        CliError::usage(
            "usage: noble init <DIR> [--name <PKG>] [--template kernel|stdlib-ffi] [--force] [--json]",
        )
    })?;

    if let Ok(meta) = fs::symlink_metadata(&dir) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(CliError::fail(
                "E_NOBLE_INIT_INVALID_TARGET",
                format!(
                    "target path `{}` already exists and is not a regular directory",
                    dir.display()
                ),
            ));
        }
        let mut entries = fs::read_dir(&dir).map_err(|e| {
            CliError::fail(
                "E_NOBLE_INIT_IO",
                format!("failed inspecting directory `{}`: {e}", dir.display()),
            )
        })?;
        if entries.next().is_some() && !force {
            return Err(CliError::fail(
                "E_NOBLE_INIT_DIR_NOT_EMPTY",
                format!(
                    "target directory `{}` is non-empty; pass --force to overwrite starter files",
                    dir.display()
                ),
            ));
        }
    }

    let resolved_name = match pkg_name {
        Some(n) => n,
        None => derive_default_project_name(&dir),
    };

    let kernels_dir = dir.join("kernels");
    fs::create_dir_all(&kernels_dir).map_err(|e| {
        CliError::fail(
            "E_NOBLE_INIT_IO",
            format!("failed creating `{}`: {e}", kernels_dir.display()),
        )
    })?;

    let starter_ssa_b3 = compute_alpha_canonical_ssa_blake3(STARTER_KERNEL_NSSA);
    let mut noble_json_obj = json!({
        "schema": "noble-project/v1",
        "name": resolved_name,
        "template": template.as_str(),
        "entry": "kernels/starter.nssa",
        "starter_ssa_blake3": starter_ssa_b3,
        "default_isa": "x86_64",
        "admitted": false,
    });
    if template == InitTemplate::StdlibFfi {
        noble_json_obj["ffi_pack"] = json!({
            "schema": FFI_PACK_SCHEMA_V1,
            "default_out_dir": "dist/ffi",
            "kernels": [
                "adler32",
                "blake3",
                "levenshtein",
                "literal_find",
                "utf8_validate",
                "lz4_decompress",
                "sha256_compress",
                "json_scan_validate"
            ]
        });
    }
    let noble_json_str = encode_json_pretty(&noble_json_obj)?;

    let readme_str = match template {
        InitTemplate::Kernel => format!(
            "# {resolved_name}\n\n\
             Noble SSA (`.nssa`) starter kernel project (`template: kernel`).\n\n\
             ## Quickstart\n\n\
             ```bash\n\
             noble check kernels/starter.nssa\n\
             noble view kernels/starter.nssa --style rust\n\
             noble build kernels/starter.nssa\n\
             noble prove --help\n\
             ```\n"
        ),
        InitTemplate::StdlibFfi => format!(
            "# {resolved_name}\n\n\
             Noble SSA starter + drop-in stdlib FFI library pack project (`template: stdlib-ffi`).\n\n\
             ## Quickstart\n\n\
             ```bash\n\
             noble check kernels/starter.nssa\n\
             noble export-ffi --out-dir dist/ffi --verify\n\
             noble prove --help\n\
             noble publish --help\n\
             ```\n"
        ),
    };

    let files_to_write: [(&str, String); 4] = [
        ("noble.json", format!("{noble_json_str}\n")),
        ("kernels/starter.nssa", STARTER_KERNEL_NSSA.to_string()),
        (".gitignore", STARTER_GITIGNORE.to_string()),
        ("README.md", readme_str),
    ];

    let mut written_rel = Vec::with_capacity(files_to_write.len());
    for (rel, body) in &files_to_write {
        let abs = dir.join(rel);
        fs::write(&abs, body.as_bytes()).map_err(|e| {
            CliError::fail(
                "E_NOBLE_INIT_IO",
                format!("failed writing `{}`: {e}", abs.display()),
            )
        })?;
        written_rel.push((*rel).to_string());
    }

    match format {
        OutputFormat::Json => {
            let out = json!({
                "ok": true,
                "schema": "noble-project/v1",
                "dir": dir.display().to_string(),
                "name": resolved_name,
                "template": template.as_str(),
                "entry": "kernels/starter.nssa",
                "starter_ssa_blake3": starter_ssa_b3,
                "files": written_rel,
                "admitted": false,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!(
                "Initialized Noble project `{resolved_name}` (template={}) in {}",
                template.as_str(),
                dir.display()
            );
            for rel in &written_rel {
                println!("  + {rel}");
            }
            println!(
                "Next: run `noble check {}/kernels/starter.nssa`",
                dir.display()
            );
        }
    }
    Ok(())
}

fn map_ffi_pack_err(err: FfiPackError) -> CliError {
    let exit_code = if err.code == noble_tools::stdlib_ffi_pack::E_FFI_PACK_UNKNOWN_KERNEL
        || err.code == noble_tools::stdlib_ffi_pack::E_FFI_PACK_DUPLICATE_KERNEL
        || err.code == noble_tools::stdlib_ffi_pack::E_FFI_PACK_EMPTY_SELECTION
    {
        2
    } else {
        1
    };
    CliError {
        code: err.code,
        message: err.message,
        exit_code,
    }
}

fn cmd_export_ffi(args: &[String]) -> Result<(), CliError> {
    let mut out_dir: Option<PathBuf> = None;
    let mut kernels_spec: Option<String> = None;
    let mut do_verify = false;

    let flags = vec![
        (
            "--out-dir",
            CliFlagTarget::path("a directory path", &mut out_dir),
        ),
        (
            "--kernels",
            CliFlagTarget::custom("`all` or a comma-separated list", |val, _| {
                if kernels_spec.is_some() {
                    return Err(CliError::usage(
                        "duplicate --kernels argument for `noble export-ffi`",
                    ));
                }
                kernels_spec = Some(val.to_string());
                Ok(())
            }),
        ),
        ("--verify", CliFlagTarget::Bool(&mut do_verify)),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble export-ffi", flags, CliPositionalPath::None)?
    else {
        eprintln!(
            "usage: noble export-ffi --out-dir <DIR> [--kernels all|<csv>] [--verify] [--json]"
        );
        return Err(CliError::help("noble export-ffi"));
    };

    let out_dir = out_dir.ok_or_else(|| {
        CliError::usage(
            "usage: noble export-ffi --out-dir <DIR> [--kernels all|<csv>] [--verify] [--json]",
        )
    })?;
    let spec = kernels_spec.as_deref().unwrap_or("all");
    let kernels = parse_kernel_selection(spec).map_err(map_ffi_pack_err)?;

    let export_res = export_ffi_pack(&FfiPackConfig {
        out_dir: out_dir.clone(),
        kernels,
    })
    .map_err(map_ffi_pack_err)?;

    let verify_report: Option<FfiPackVerifyReport> = if do_verify {
        Some(verify_ffi_pack(&out_dir).map_err(map_ffi_pack_err)?)
    } else {
        None
    };

    let FfiPackExportResult {
        out_dir: exported_dir,
        compiler_used,
        manifest,
    } = export_res;

    let FfiPackManifest {
        schema,
        producer_trust_role,
        independent_kernel_verified,
        admitted,
        notice,
        so_filename,
        so_byte_len,
        so_blake3,
        bindings,
        kernels: kernel_records,
        manifest_content_blake3,
    } = manifest;

    let integrity_verified = match &verify_report {
        Some(rep) => {
            let FfiPackVerifyReport {
                schema: _rep_schema,
                integrity_verified,
                independent_kernel_verified: _rep_ikv,
                admitted: _rep_admitted,
                kernel_count: _rep_cnt,
                so_byte_len: _rep_so_len,
                so_blake3: _rep_so_b3,
                manifest_content_blake3: _rep_man_b3,
            } = rep;
            *integrity_verified
        }
        None => false,
    };

    match format {
        OutputFormat::Json => {
            let kernel_rows: Vec<Value> = kernel_records
                .iter()
                .map(|rec| {
                    let FfiPackKernelRecord {
                        name,
                        symbol,
                        bin_rel_path,
                        source_rel_path,
                        spec_id,
                        contract_id,
                        abi_id,
                        artifact_blake3,
                        byte_len,
                        stack_bound_bytes,
                        isa_required,
                        verification_tier,
                        proof_module,
                        residual_assumptions,
                    } = rec;
                    json!({
                        "name": name,
                        "symbol": symbol,
                        "bin_rel_path": bin_rel_path,
                        "source_rel_path": source_rel_path,
                        "spec_id": spec_id,
                        "contract_id": contract_id,
                        "abi_id": abi_id,
                        "artifact_blake3": artifact_blake3,
                        "byte_len": byte_len,
                        "stack_bound_bytes": stack_bound_bytes,
                        "isa_required": isa_required,
                        "verification_tier": verification_tier,
                        "proof_module": proof_module,
                        "residual_assumptions": residual_assumptions,
                    })
                })
                .collect();
            let out = json!({
                "ok": true,
                "schema": schema,
                "producer_trust_role": producer_trust_role,
                "independent_kernel_verified": independent_kernel_verified,
                "admitted": admitted,
                "integrity_verified": integrity_verified,
                "notice": notice,
                "out_dir": exported_dir.display().to_string(),
                "compiler_used": compiler_used,
                "so_filename": so_filename,
                "so_byte_len": so_byte_len,
                "so_blake3": so_blake3,
                "manifest_content_blake3": manifest_content_blake3,
                "bindings": bindings,
                "kernel_count": kernel_rows.len(),
                "kernels": kernel_rows,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!(
                "Exported Noble Stdlib FFI Pack ({schema}) to {}",
                exported_dir.display()
            );
            println!("  compiler             : {compiler_used}");
            println!(
                "  shared library       : {so_filename} ({so_byte_len} B, blake3={so_blake3})"
            );
            println!("  manifest_blake3      : {manifest_content_blake3}");
            println!("  integrity_verified   : {integrity_verified}");
            println!("  admitted             : {admitted} (independent_kernel_verified={independent_kernel_verified})");
            println!("  kernels ({}):", kernel_records.len());
            for rec in &kernel_records {
                let FfiPackKernelRecord {
                    name,
                    symbol,
                    bin_rel_path: _,
                    source_rel_path: _,
                    spec_id: _,
                    contract_id: _,
                    abi_id: _,
                    artifact_blake3,
                    byte_len,
                    stack_bound_bytes: _,
                    isa_required,
                    verification_tier,
                    proof_module: _,
                    residual_assumptions: _,
                } = rec;
                println!(
                    "    - {name:<20} {symbol:<26} {byte_len:>6} B  {verification_tier:<24} [{isa_required}]  b3={}",
                    &artifact_blake3[..16]
                );
            }
        }
    }
    Ok(())
}

fn map_valence_err(err: ValenceBridgeError) -> CliError {
    CliError::fail(err.code, err.message)
}

fn read_stdin_bounded(max_bytes: u64) -> Result<Vec<u8>, CliError> {
    let mut buf = Vec::new();
    let limit = max_bytes.saturating_add(1);
    std::io::stdin()
        .take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| CliError::fail("E_NOBLE_IO_READ", format!("failed to read stdin: {e}")))?;
    if (buf.len() as u64) > max_bytes {
        return Err(CliError::fail(
            "E_NOBLE_FILE_TOO_LARGE",
            format!("stdin .nssa input exceeds limit {max_bytes} B"),
        ));
    }
    Ok(buf)
}

fn load_validated_valence_cache_file(
    path: &Path,
) -> Result<noble_tools::valence_bridge::ValenceVerificationCache, CliError> {
    let bytes = read_regular_file_bounded(path, MAX_VALENCE_CACHE_BYTES, "Valence cache JSON")?;
    let raw = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_VALENCE_CACHE_JSON",
            format!("Valence cache `{}` is not valid UTF-8: {e}", path.display()),
        )
    })?;
    reject_duplicate_json_keys(&raw)?;
    parse_and_validate_valence_cache_json(&raw).map_err(|err| CliError::fail(err.code, err.message))
}

fn load_validated_distilled_hints_file(path: &Path) -> Result<DistilledHintStore, CliError> {
    let bytes = read_regular_file_bounded(
        path,
        MAX_DISTILLED_HINTS_BYTES,
        "Valence distilled hints JSON",
    )?;
    let raw = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_VALENCE_HINTS_JSON",
            format!(
                "Valence distilled hints `{}` is not valid UTF-8: {e}",
                path.display()
            ),
        )
    })?;
    reject_duplicate_json_keys(&raw)?;
    parse_and_validate_distilled_hints_json(&raw)
        .map_err(|err| CliError::fail(err.code, err.message))
}

fn print_guard_nssa_text(report: NssaGuardReport) {
    let NssaGuardReport {
        schema,
        ok: report_ok,
        file,
        functions,
        diagnostics,
        fastvc,
        cache,
        distilled_hints,
    } = report;
    let status = if report_ok { "PASS" } else { "FAIL" };
    println!("NOBLE GUARD-NSSA {status}: {file} (schema={schema})");
    for func in functions {
        let NssaGuardedFunction {
            name,
            canonical_fn_blake3,
            has_precondition,
            param_count,
        } = func;
        println!(
            "  fn {name} (params={param_count}, @pre={has_precondition}) blake3={canonical_fn_blake3}"
        );
    }
    if let Some(fvc) = fastvc {
        let FastVcReport {
            ok: fvc_ok,
            trust_role,
            execution_admitted,
            spec_verified,
            solver_status,
            proved_obligations,
            verus_checked_certs,
            bundle_blake3,
            ct_policy_declared,
            ct_hazard_count,
            bounds_error_count,
            overflow_hazard_count,
            missing_invariant_count,
            diagnostics: fvc_diags,
        } = fvc;
        println!(
            "  fastvc: ok={fvc_ok}, status={solver_status}, proved={proved_obligations}, verus_certs={verus_checked_certs}, bounds_err={bounds_error_count}, overflow={overflow_hazard_count}, ct_hazards={ct_hazard_count} (ct_policy={ct_policy_declared}), missing_inv={missing_invariant_count}, trust_role={trust_role}, spec_verified={spec_verified}, execution_admitted={execution_admitted}"
        );
        if let Some(b3) = bundle_blake3 {
            println!("  fastvc_bundle_blake3: {b3}");
        }
        for d in fvc_diags {
            let FastVcDiagnostic {
                code,
                severity,
                function,
                line,
                message,
                hint,
            } = d;
            println!("  [fastvc {severity} {code} {function}:{line}] {message} (hint: {hint})");
        }
    }
    if let Some(c) = cache {
        let ValenceCacheLookupReport {
            cache_schema,
            total_functions,
            hit_count,
            miss_count,
            early_cutoff_eligible,
            execution_admitted,
            lookups,
        } = c;
        println!(
            "  valence_cache: hits={hit_count}/{total_functions}, misses={miss_count}, early_cutoff_eligible={early_cutoff_eligible}, schema={cache_schema}, execution_admitted={execution_admitted}"
        );
        for entry in lookups {
            let ValenceCacheFunctionLookup {
                function,
                canonical_fn_blake3: _,
                cache_hit,
                verdict,
                key_hash,
                proof_artifact_hash,
                contract_hash: _,
                policy_hash: _,
                provenance_badge,
            } = entry;
            let hit_tag = if cache_hit { "HIT" } else { "MISS" };
            println!(
                "    [{hit_tag}] fn {function}: verdict={} badge=\"{provenance_badge}\" key_hash={} proof_hash={}",
                verdict.as_str(),
                key_hash.as_deref().unwrap_or("<none>"),
                proof_artifact_hash.as_deref().unwrap_or("<none>"),
            );
        }
    }
    if let Some(h) = distilled_hints {
        let DistilledHintsLookupReport {
            hints_schema,
            trust_role,
            execution_admitted,
            matched_count,
            matches,
        } = h;
        println!(
            "  distilled_hints: matched={matched_count}, schema={hints_schema}, trust_role={trust_role}, execution_admitted={execution_admitted}"
        );
        for m in matches {
            let DistilledHintMatch {
                hint_id: _,
                function_name,
                match_basis,
                kind,
                hint_text,
                source_proof_hash: _,
                observed_success_count,
                trust_role: _,
                execution_admitted: _,
            } = m;
            println!(
                "    [{match_basis} {} x{observed_success_count}] fn {function_name}: {hint_text}",
                kind.as_str()
            );
        }
    }
    for diag in diagnostics {
        let NssaGuardDiagnostic {
            code,
            severity,
            line,
            message,
        } = diag;
        println!("  [{severity} {code} line {line}] {message}");
    }
}

fn cmd_guard_nssa(args: &[String]) -> Result<u8, CliError> {
    let mut file_paths: Vec<PathBuf> = Vec::new();
    let mut stdin_label: Option<PathBuf> = None;
    let mut cache_path: Option<PathBuf> = None;
    let mut hints_path: Option<PathBuf> = None;
    let mut use_stdin = false;
    let mut run_fastvc = false;
    let mut format = OutputFormat::Text;
    let mut i = 0usize;

    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "--fastvc" => {
                run_fastvc = true;
                i += 1;
            }
            "--stdin" => {
                use_stdin = true;
                i += 1;
            }
            "--file" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--file requires a path argument"))?;
                push_guard_file_arg(val, "--file", use_stdin, &mut stdin_label, &mut file_paths)?;
                i += 2;
            }
            "--cache" => take_unique_path_arg(
                args,
                &mut i,
                &mut cache_path,
                "--cache",
                "a valence-cache.json path",
                "noble guard-nssa",
            )?,
            "--hints" => take_unique_path_arg(
                args,
                &mut i,
                &mut hints_path,
                "--hints",
                "a valence.distilled-hints.v1 JSON path",
                "noble guard-nssa",
            )?,
            "-h" | "--help" => {
                eprintln!(
                    "usage: noble guard-nssa (<FILE.nssa>... | --stdin [--file <LABEL>]) [--fastvc] [--cache <FILE>] [--hints <FILE>] [--json]"
                );
                return Ok(0);
            }
            other => {
                if let Some(val) = other.strip_prefix("--file=") {
                    push_guard_file_arg(
                        val,
                        "--file=",
                        use_stdin,
                        &mut stdin_label,
                        &mut file_paths,
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--cache=") {
                    set_unique_path(&mut cache_path, "--cache", val, "noble guard-nssa")?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--hints=") {
                    set_unique_path(&mut hints_path, "--hints", val, "noble guard-nssa")?;
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble guard-nssa`"
                    )));
                } else {
                    file_paths.push(PathBuf::from(other));
                    i += 1;
                }
            }
        }
    }

    let validated_cache = cache_path
        .as_deref()
        .map(load_validated_valence_cache_file)
        .transpose()?;
    let validated_hints = hints_path
        .as_deref()
        .map(load_validated_distilled_hints_file)
        .transpose()?;

    if use_stdin {
        if file_paths.len() > 1 || (stdin_label.is_some() && !file_paths.is_empty()) {
            return Err(CliError::usage(
                "`noble guard-nssa --stdin` accepts at most one `--file <LABEL>`",
            ));
        }
        let label = stdin_label
            .or_else(|| file_paths.into_iter().next())
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<stdin>".to_string());
        let bytes = read_stdin_bounded(MAX_GUARD_NSSA_BYTES)?;
        let source = String::from_utf8(bytes).map_err(|e| {
            CliError::fail(
                "E_SW_PARSE",
                format!(".nssa source is not valid UTF-8: {e}"),
            )
        })?;
        let report = guard_nssa_with_fastvc_cache_and_hints(
            &label,
            &source,
            run_fastvc,
            validated_cache.as_ref(),
            validated_hints.as_ref(),
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        return emit_guard_nssa_single(report, format);
    }

    if file_paths.is_empty() {
        return Err(CliError::usage(
            "usage: noble guard-nssa (<FILE.nssa>... | --stdin) [--fastvc] [--cache <FILE>] [--hints <FILE>] [--json]",
        ));
    }

    if file_paths.len() == 1 {
        let path = &file_paths[0];
        let label = path.display().to_string();
        let bytes = read_regular_file_bounded(path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
        let source = String::from_utf8(bytes).map_err(|e| {
            CliError::fail(
                "E_SW_PARSE",
                format!(".nssa source is not valid UTF-8: {e}"),
            )
        })?;
        let report = guard_nssa_with_fastvc_cache_and_hints(
            &label,
            &source,
            run_fastvc,
            validated_cache.as_ref(),
            validated_hints.as_ref(),
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        return emit_guard_nssa_single(report, format);
    }

    // Batch mode for multiple `.nssa` files (used by pre-commit and `cargo xtask dev-check`).
    let mut reports = Vec::with_capacity(file_paths.len());
    let mut passed = 0usize;
    let mut failed = 0usize;
    for path in &file_paths {
        let label = path.display().to_string();
        let bytes = read_regular_file_bounded(path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
        let source = String::from_utf8(bytes).map_err(|e| {
            CliError::fail(
                "E_SW_PARSE",
                format!(".nssa source is not valid UTF-8: {e}"),
            )
        })?;
        let report = guard_nssa_with_fastvc_cache_and_hints(
            &label,
            &source,
            run_fastvc,
            validated_cache.as_ref(),
            validated_hints.as_ref(),
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        if report.ok {
            passed = passed.saturating_add(1);
        } else {
            failed = failed.saturating_add(1);
        }
        reports.push(report);
    }

    let all_ok = failed == 0;
    match format {
        OutputFormat::Json => {
            let payload = json!({
                "schema": GUARD_NSSA_BATCH_SCHEMA_V1,
                "ok": all_ok,
                "total": reports.len(),
                "passed": passed,
                "failed": failed,
                "fastvc": run_fastvc,
                "reports": reports,
            });
            emit_json_value(&payload)?;
        }
        OutputFormat::Text => {
            for report in reports {
                print_guard_nssa_text(report);
            }
            let status = if all_ok { "PASS" } else { "FAIL" };
            println!(
                "NOBLE GUARD-NSSA BATCH {status}: passed={passed}, failed={failed}, total={}",
                passed.saturating_add(failed)
            );
        }
    }
    Ok(if all_ok { 0 } else { 1 })
}

struct BuildVerifiedLoweringResult {
    backend: &'static str,
    fn_name: String,
    text_len_bytes: usize,
    text_blake3: String,
    elf_blake3: Option<String>,
    static_stack_bound_bytes: usize,
    out_bin: Option<String>,
    out_elf: Option<String>,
}

fn compute_build_verified_binding_digest(
    canonical_fn_blake3: &str,
    text_blake3: Option<&str>,
    elf_blake3: Option<&str>,
    cached_proof_hash: Option<&str>,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(BUILD_VERIFIED_BINDING_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    for part in [
        canonical_fn_blake3,
        text_blake3.unwrap_or(""),
        elf_blake3.unwrap_or(""),
        cached_proof_hash.unwrap_or(""),
    ] {
        let b = part.as_bytes();
        let len = u64::try_from(b.len()).unwrap_or(u64::MAX);
        h.update(&len.to_le_bytes());
        h.update(b);
    }
    h.finalize().to_hex().to_string()
}

fn lower_for_build_verified(
    nssa_path: &Path,
    exec_source: &str,
    fn_name_hint: &str,
    out_dir: Option<&Path>,
    explicit_bin_dir: Option<&Path>,
) -> Result<BuildVerifiedLoweringResult, CliError> {
    if let Some(dir) = out_dir {
        fs::create_dir_all(dir).map_err(|e| {
            CliError::fail(
                "E_BUILD_VERIFIED_IO",
                format!("failed creating --out-dir `{}`: {e}", dir.display()),
            )
        })?;
    }

    let safe_stem: String = fn_name_hint
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let stem = if safe_stem.is_empty() {
        "kernel".to_string()
    } else {
        safe_stem
    };

    // Prefer sibling `noble-lower` binary when available (or required when --bin-dir is explicit).
    let sibling_lower = match resolve_sibling_binary(SiblingBinary::NobleLower, explicit_bin_dir) {
        Ok(p) => Some(p),
        Err(err) if explicit_bin_dir.is_some() => return Err(err),
        Err(_) => None,
    };

    if let Some(lower_bin) = sibling_lower {
        let temp_scratch = if out_dir.is_none() {
            let pid = std::process::id();
            let dir = std::env::temp_dir().join(format!("noble-build-verified-{pid}"));
            fs::create_dir_all(&dir).map_err(|e| {
                CliError::fail(
                    "E_BUILD_VERIFIED_IO",
                    format!("failed creating scratch dir: {e}"),
                )
            })?;
            Some(dir)
        } else {
            None
        };
        let target_dir = out_dir
            .or(temp_scratch.as_deref())
            .ok_or_else(|| CliError::fail("E_BUILD_VERIFIED_IO", "missing output dir"))?;
        let out_bin_path = target_dir.join(format!("{stem}.bin"));
        let out_elf_path = target_dir.join(format!("{stem}.so"));

        let ssa_arg_path = if exec_source != fs::read_to_string(nssa_path).unwrap_or_default() {
            let p = target_dir.join(format!("{stem}.exec.nssa"));
            fs::write(&p, exec_source).map_err(|e| {
                CliError::fail(
                    "E_BUILD_VERIFIED_IO",
                    format!("failed writing exec nssa: {e}"),
                )
            })?;
            p
        } else {
            nssa_path.to_path_buf()
        };

        let run = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--ssa",
                &ssa_arg_path.to_string_lossy(),
                "--out-bin",
                &out_bin_path.to_string_lossy(),
                "--out-elf",
                &out_elf_path.to_string_lossy(),
            ])
            .output()
            .map_err(|e| {
                CliError::fail(
                    "E_BUILD_VERIFIED_LOWER",
                    format!("failed spawning `{}`: {e}", lower_bin.display()),
                )
            })?;

        let parsed = if run.status.success() {
            serde_json::from_slice::<Value>(&run.stdout).ok()
        } else {
            None
        };

        if let Some(meta) = parsed {
            if meta["status"].as_str() == Some("ok") {
                let bin_bytes = fs::read(&out_bin_path).map_err(|e| {
                    CliError::fail(
                        "E_BUILD_VERIFIED_IO",
                        format!(
                            "failed reading lowered bin `{}`: {e}",
                            out_bin_path.display()
                        ),
                    )
                })?;
                let text_blake3 = encode_hex(blake3::hash(&bin_bytes).as_bytes());
                let elf_blake3 = fs::read(&out_elf_path)
                    .ok()
                    .map(|b| encode_hex(blake3::hash(&b).as_bytes()));
                let static_stack_bound_bytes = meta["static_stack_bound_bytes"]
                    .as_u64()
                    .and_then(|v| usize::try_from(v).ok())
                    .unwrap_or(0);
                let fn_name = meta["fn_name"].as_str().unwrap_or(fn_name_hint).to_string();
                let res = BuildVerifiedLoweringResult {
                    backend: "noble-lower:compile-store-world-regalloc",
                    fn_name,
                    text_len_bytes: bin_bytes.len(),
                    text_blake3,
                    elf_blake3,
                    static_stack_bound_bytes,
                    out_bin: out_dir.map(|_| out_bin_path.display().to_string()),
                    out_elf: out_dir.map(|_| out_elf_path.display().to_string()),
                };
                if let Some(s) = temp_scratch {
                    let _ = fs::remove_dir_all(&s);
                }
                return Ok(res);
            }
        }
        if let Some(s) = temp_scratch {
            let _ = fs::remove_dir_all(&s);
        }
        ensure_cmd_output_ok(
            &run,
            "E_BUILD_VERIFIED_LOWER",
            "noble-lower compile-store-world-regalloc failed",
            true,
        )?;
    }

    // In-process fallback using the same `noble_lower::store_world_regalloc` compiler crate.
    let art =
        noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc(exec_source, None)
            .map_err(|e| {
                cli_coded_err(
                    "E_BUILD_VERIFIED_LOWER",
                    "noble-lower regalloc lowering failed",
                    &e.code,
                    &e.message,
                )
            })?;
    let mut out_bin_str = None;
    let mut out_elf_str = None;
    if let Some(dir) = out_dir {
        let bin_p = dir.join(format!("{stem}.bin"));
        let elf_p = dir.join(format!("{stem}.so"));
        fs::write(&bin_p, &art.text_bytes).map_err(|e| {
            CliError::fail(
                "E_BUILD_VERIFIED_IO",
                format!("failed writing `{}`: {e}", bin_p.display()),
            )
        })?;
        fs::write(&elf_p, &art.elf_bytes).map_err(|e| {
            CliError::fail(
                "E_BUILD_VERIFIED_IO",
                format!("failed writing `{}`: {e}", elf_p.display()),
            )
        })?;
        out_bin_str = Some(bin_p.display().to_string());
        out_elf_str = Some(elf_p.display().to_string());
    }

    Ok(BuildVerifiedLoweringResult {
        backend: "noble-lower-inproc:compile-store-world-regalloc",
        fn_name: art.fn_name,
        text_len_bytes: art.text_bytes.len(),
        text_blake3: art.text_blake3,
        elf_blake3: Some(art.elf_blake3),
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        out_bin: out_bin_str,
        out_elf: out_elf_str,
    })
}

fn cmd_build_verified(args: &[String], explicit_bin_dir: Option<&Path>) -> Result<u8, CliError> {
    let started = Instant::now();
    let mut nssa_path: Option<PathBuf> = None;
    let mut cache_path: Option<PathBuf> = None;
    let mut hints_path: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;

    let flags = vec![
        (
            "--cache",
            CliFlagTarget::path("a valence-cache.json path", &mut cache_path),
        ),
        (
            "--hints",
            CliFlagTarget::path("a valence.distilled-hints.v1 JSON path", &mut hints_path),
        ),
        (
            "--out-dir",
            CliFlagTarget::path("a directory path", &mut out_dir),
        ),
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
    ];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble build-verified",
        flags,
        CliPositionalPath::Slot {
            label: "<FILE.nssa>",
            slot: &mut nssa_path,
        },
    )?
    else {
        eprintln!(
            "usage: noble build-verified <FILE.nssa> [--cache <FILE>] [--hints <FILE>] [--out-dir <DIR>] [--store-dir <DIR>] [--json]"
        );
        return Ok(0);
    };

    let path = nssa_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble build-verified <FILE.nssa> [--cache <FILE>] [--hints <FILE>] [--out-dir <DIR>] [--json]",
        )
    })?;
    let label = path.display().to_string();
    let bytes = read_regular_file_bounded(&path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
    let source = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa source is not valid UTF-8: {e}"),
        )
    })?;

    let validated_cache = cache_path
        .as_deref()
        .map(load_validated_valence_cache_file)
        .transpose()?;
    let validated_hints = hints_path
        .as_deref()
        .map(load_validated_distilled_hints_file)
        .transpose()?;

    // Stage 1: <50ms guard-nssa + FastVC pre-check (fail-closed BEFORE codegen!)
    let guard_report = guard_nssa_with_fastvc_cache_and_hints(
        &label,
        &source,
        true,
        validated_cache.as_ref(),
        validated_hints.as_ref(),
    )
    .map_err(|e| CliError::fail(e.code, e.message))?;

    let primary_fn_name = guard_report
        .functions
        .first()
        .map(|f| f.name.clone())
        .unwrap_or_default();
    let primary_fn_blake3 = guard_report
        .functions
        .first()
        .map(|f| f.canonical_fn_blake3.clone())
        .unwrap_or_default();

    if !guard_report.ok {
        let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
        let payload = json!({
            "schema": SCHEMA_BUILD_VERIFIED_V1,
            "ok": false,
            "stage_failed": "guard_fastvc",
            "trust_role": "untrusted_build_pipeline",
            "independent_kernel_verified": false,
            "spec_verified": false,
            "execution_admitted": false,
            "file": label,
            "canonical_fn_blake3": if primary_fn_blake3.is_empty() { Value::Null } else { json!(primary_fn_blake3) },
            "cache_status": "aborted_precheck_failed",
            "codegen_skipped": true,
            "lowering_size_bytes": Value::Null,
            "distilled_hints": guard_report.distilled_hints,
            "guard": guard_report,
            "lowering": Value::Null,
            "next_verification_binding": Value::Null,
            "elapsed_ms": elapsed_ms,
        });
        match format {
            OutputFormat::Json => emit_json_value(&payload)?,
            OutputFormat::Text => {
                println!("NOBLE BUILD-VERIFIED FAIL (guard_fastvc): {label} ({elapsed_ms:.2} ms)");
                for diag in &guard_report.diagnostics {
                    println!(
                        "  [{} {} line {}] {}",
                        diag.severity, diag.code, diag.line, diag.message
                    );
                }
                print_distilled_hints_line(guard_report.distilled_hints.as_ref());
            }
        }
        return Ok(1);
    }

    // Stage 2: Early-cutoff proof-cache check against `--cache`
    let early_cutoff_hit = guard_report
        .cache
        .as_ref()
        .is_some_and(|c| c.early_cutoff_eligible);
    let cache_status = if early_cutoff_hit {
        "early_cutoff_hit"
    } else if cache_path.is_some() {
        "miss"
    } else {
        "no_cache"
    };

    let primary_cache_lookup = guard_report.cache.as_ref().and_then(|c| c.lookups.first());
    let cached_key_hash = primary_cache_lookup.and_then(|l| l.key_hash.clone());
    let cached_proof_hash = primary_cache_lookup.and_then(|l| l.proof_artifact_hash.clone());

    // Stage 3: Invoke `noble-lower` when not cut off by a verified Valence cache hit
    let lowering_opt = if early_cutoff_hit {
        None
    } else {
        let exec_source = AnnotatedNssaSpec::extract_executable_nssa(&source);
        Some(lower_for_build_verified(
            &path,
            &exec_source,
            &primary_fn_name,
            out_dir.as_deref(),
            explicit_bin_dir,
        )?)
    };

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    let binding_digest = compute_build_verified_binding_digest(
        &primary_fn_blake3,
        lowering_opt.as_ref().map(|l| l.text_blake3.as_str()),
        lowering_opt.as_ref().and_then(|l| l.elf_blake3.as_deref()),
        cached_proof_hash.as_deref(),
    );

    let lowering_size_bytes = lowering_opt.as_ref().map(|l| l.text_len_bytes);
    let lowering_json = match &lowering_opt {
        Some(l) => json!({
            "backend": l.backend,
            "fn_name": l.fn_name,
            "text_len_bytes": l.text_len_bytes,
            "text_blake3": l.text_blake3,
            "elf_blake3": l.elf_blake3,
            "static_stack_bound_bytes": l.static_stack_bound_bytes,
            "out_bin": l.out_bin,
            "out_elf": l.out_elf,
        }),
        None => Value::Null,
    };

    let next_binding_json = json!({
        "required_verifier": "noble-pcc / noble-witness-check (triple-kernel Option B or NoStdLeanKernel NLD1 replay)",
        "canonical_fn_blake3": primary_fn_blake3,
        "artifact_text_blake3": lowering_opt.as_ref().map(|l| l.text_blake3.as_str()),
        "artifact_elf_blake3": lowering_opt.as_ref().and_then(|l| l.elf_blake3.as_deref()),
        "cached_receipt_key_hash": cached_key_hash,
        "cached_proof_artifact_hash": cached_proof_hash,
        "binding_digest_blake3": binding_digest,
        "independent_kernel_verified": false,
        "execution_admitted": false,
    });

    // Store-first publication of built binary output into `FleetNpkgV3CaStore` (`MantleFsStore`)
    // whenever `--store-dir` or `--out-dir` is active, verified via canonical Bao + Verus.
    let effective_store_dir = store_dir
        .clone()
        .or_else(|| out_dir.as_ref().map(|d| d.join("noble-store")));
    let store_castore_uri: Option<String> = match (effective_store_dir, &lowering_opt) {
        (Some(sdir), Some(l)) => {
            if let Some(bin_path) = l.out_bin.as_deref() {
                let raw_bin = read_regular_file_bounded(
                    Path::new(bin_path),
                    64 * 1024 * 1024,
                    "lowered binary for MantleFsStore publication",
                )?;
                let mut fleet_store = noble_store_core::fleet_ca_store::FleetNpkgV3CaStore::open(
                    noble_store_core::mantle_adapter::MantleStoreConfig {
                        state_dir: sdir,
                        backend: noble_store_core::mantle_compat::MantleStoreBackend::Snix,
                        logical_prefix: "/noble/build-verified/v1".to_string(),
                        trust_policy_id: "noble-store-first-build-v1".to_string(),
                        owner_scope: "noble-build-verified".to_string(),
                    },
                )
                .map_err(|e| CliError::fail("E_STORE_OPEN", format!("open MantleFsStore: {e}")))?;
                let bin_digest = noble_store_core::core::Blake3Hex32::of_bytes(&raw_bin);
                let node = noble_store_core::mantle_compat::MantleCastoreNode {
                    payload_blake3: bin_digest.clone(),
                    size: u64::try_from(raw_bin.len()).unwrap_or(0),
                    executable: false,
                    kind: noble_store_core::mantle_compat::MantlePayloadKind::ArtifactBytes,
                };
                let (_, root_digest, _) = fleet_store
                    .mantle_store_mut()
                    .publish_castore_envelope(&node, &raw_bin)
                    .map_err(|e| {
                        CliError::fail("E_STORE_PUBLISH", format!("publish castore: {e}"))
                    })?;
                let (_, fetched) = fleet_store
                    .mantle_store_mut()
                    .read_castore_envelope(&root_digest)
                    .map_err(|e| CliError::fail("E_STORE_FETCH", format!("read castore: {e}")))?;
                let digest_match =
                    noble_store_core::core::Blake3Hex32::of_bytes(&fetched) == bin_digest;
                noble_verified_cores::store_core::check_store_first_execution_admitted(
                    true,
                    digest_match,
                    true,
                    false,
                )
                .map_err(|e| {
                    CliError::fail(
                        "E_STORE_FIRST_VERUS",
                        format!("Verus check_store_first_execution_admitted failed: {e:?}"),
                    )
                })?;
                let _ = verify_bao_stream_roundtrip(&fetched)?;
                Some(noble_store_core::fleet_ca_store::format_mantle_castore_uri(
                    &root_digest,
                ))
            } else {
                None
            }
        }
        _ => None,
    };

    let payload = json!({
        "schema": SCHEMA_BUILD_VERIFIED_V1,
        "ok": true,
        "trust_role": "untrusted_build_pipeline",
        "independent_kernel_verified": false,
        "spec_verified": false,
        "execution_admitted": false,
        "file": label,
        "canonical_fn_blake3": primary_fn_blake3,
        "functions": guard_report.functions,
        "cache_status": cache_status,
        "codegen_skipped": early_cutoff_hit,
        "lowering_size_bytes": lowering_size_bytes,
        "fastvc": guard_report.fastvc,
        "cache": guard_report.cache,
        "distilled_hints": guard_report.distilled_hints,
        "lowering": lowering_json,
        "store_castore_uri": store_castore_uri,
        "next_verification_binding": next_binding_json,
        "elapsed_ms": elapsed_ms,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE BUILD-VERIFIED PASS: {label} (fn={primary_fn_name}, cache={cache_status}, codegen_skipped={early_cutoff_hit}, {elapsed_ms:.2} ms)"
            );
            println!("  canonical_fn_blake3       : {primary_fn_blake3}");
            print_distilled_hints_line(guard_report.distilled_hints.as_ref());
            if let Some(l) = &lowering_opt {
                println!(
                    "  lowering                  : {} ({} bytes, stack={} B, text_blake3={})",
                    l.backend, l.text_len_bytes, l.static_stack_bound_bytes, l.text_blake3
                );
            } else {
                println!(
                    "  lowering                  : skipped (early-cutoff verified cache hit; proof_hash={})",
                    cached_proof_hash.as_deref().unwrap_or("<none>")
                );
            }
            println!(
                "  verification_status       : independent_kernel_verified=false, execution_admitted=false (next_binding={binding_digest})"
            );
        }
    }

    Ok(0)
}

fn resolve_repo_root_for_gate(explicit: Option<&Path>) -> Result<PathBuf, CliError> {
    if let Some(dir) = explicit {
        return fs::canonicalize(dir).map_err(|e| {
            CliError::fail(
                "E_DOGFOOD_REPO_ROOT",
                format!("failed resolving --repo-root `{}`: {e}", dir.display()),
            )
        });
    }
    let cwd = env::current_dir()
        .map_err(|e| CliError::fail("E_DOGFOOD_REPO_ROOT", format!("failed reading cwd: {e}")))?;
    Ok(cwd
        .ancestors()
        .find(|dir| {
            dir.join("kernels/dogfood/noble_hygiene_scan.nssa")
                .is_file()
                && dir.join("tools/noble-spec-dossier/dossiers").is_dir()
        })
        .map_or_else(|| cwd.clone(), Path::to_path_buf))
}

fn cmd_dogfood_gate(args: &[String]) -> Result<u8, CliError> {
    let mut repo_root_arg: Option<PathBuf> = None;
    let flags = vec![(
        "--repo-root",
        CliFlagTarget::path("a directory path", &mut repo_root_arg),
    )];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble dogfood-gate", flags, CliPositionalPath::None)?
    else {
        eprintln!("usage: noble dogfood-gate [--repo-root <DIR>] [--json]");
        return Ok(0);
    };

    let root = resolve_repo_root_for_gate(repo_root_arg.as_deref())?;
    let report = run_self_dogfood_gate(&root);
    let ok = report.ok;

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            let SelfDogfoodGateReport {
                schema,
                ok: all_ok,
                trust_role,
                execution_admitted,
                hygiene_scan,
                alpha_hash_prep,
                agent_eval_admit,
                spec_breaker_dossiers,
                two_level,
                total_elapsed_ms,
            } = report;
            let HygieneStageSummary {
                ok: h_ok,
                kernel_path: _,
                canonical_ssa_blake3: _,
                regalloc_text_bytes: h_bytes,
                regalloc_text_blake3: _,
                scanned_files,
                total_bytes_scanned,
                negative_controls_passed: h_neg,
                failures: h_fail,
                elapsed_ms: h_ms,
            } = hygiene_scan;
            let AlphaHashStageSummary {
                ok: a_ok,
                kernel_path: _,
                canonical_ssa_blake3: _,
                regalloc_text_bytes: a_bytes,
                regalloc_text_blake3: _,
                kernels_checked,
                parity_100_percent,
                idempotence_verified,
                alpha_equivalence_verified,
                negative_controls_passed: a_neg,
                failures: a_fail,
                elapsed_ms: a_ms,
            } = alpha_hash_prep;
            let GatekeeperStageSummary {
                ok: g_ok,
                kernel_path: _,
                canonical_ssa_blake3: _,
                regalloc_text_bytes: g_bytes,
                regalloc_text_blake3: _,
                positive_controls_passed,
                adversarial_denials_passed,
                failures: g_fail,
                elapsed_ms: g_ms,
            } = agent_eval_admit;
            let SpecBreakerStageSummary {
                ok: s_ok,
                committed_dossiers_verified,
                hardened_v2_dossiers_passed,
                adversarial_selftest_cases_passed,
                all_mutation_kill_rate_100,
                failures: s_fail,
                elapsed_ms: s_ms,
            } = spec_breaker_dossiers;
            let TwoLevelStageSummary {
                ok: tl_ok,
                dossiers_audited: tl_dossiers,
                level1_leaks_found: tl_leaks,
                abi_bindings_verified: tl_abi,
                cross_route_separation_verified: tl_sep,
                kernels_separated: tl_kernels,
                adversarial_controls_rejected: tl_controls,
                report_blake3: _,
                failures: tl_fail,
                elapsed_ms: tl_ms,
            } = two_level;

            let status = if all_ok { "PASS" } else { "FAIL" };
            println!(
                "NOBLE DOGFOOD-GATE {status} (schema={schema}, trust_role={trust_role}, execution_admitted={execution_admitted}, total={total_elapsed_ms:.1} ms)"
            );
            println!(
                "  [{}] noble_hygiene_scan.nssa   : files={scanned_files} ({total_bytes_scanned} B), controls={h_neg}, x86={h_bytes} B ({h_ms:.1} ms)",
                if h_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] noble_alpha_hash_prep.nssa: kernels={kernels_checked}, parity={parity_100_percent}, idemp={idempotence_verified}, alpha_eq={alpha_equivalence_verified}, controls={a_neg}, x86={a_bytes} B ({a_ms:.1} ms)",
                if a_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] agent_eval_admit.nssa     : allow={positive_controls_passed}, deny={adversarial_denials_passed}, x86={g_bytes} B ({g_ms:.1} ms)",
                if g_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] spec_breaker_dossiers     : verified={committed_dossiers_verified}, hardened_v2={hardened_v2_dossiers_passed}, selftest={adversarial_selftest_cases_passed}, kill100={all_mutation_kill_rate_100} ({s_ms:.1} ms)",
                if s_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] two_level_guard           : dossiers={tl_dossiers}, leaks={tl_leaks}, abi={tl_abi}, sep={tl_sep} ({tl_kernels} kernels), controls={tl_controls} ({tl_ms:.1} ms)",
                if tl_ok { "PASS" } else { "FAIL" }
            );
            for err in h_fail
                .into_iter()
                .chain(a_fail)
                .chain(g_fail)
                .chain(s_fail)
                .chain(tl_fail)
            {
                println!("  FAIL: {err}");
            }
        }
    }

    Ok(if ok { 0 } else { 1 })
}

fn cmd_two_level_guard(args: &[String]) -> Result<u8, CliError> {
    let mut repo_root_arg: Option<PathBuf> = None;
    let flags = vec![(
        "--repo-root",
        CliFlagTarget::path("a directory path", &mut repo_root_arg),
    )];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble two-level-guard",
        flags,
        CliPositionalPath::None,
    )?
    else {
        eprintln!("usage: noble two-level-guard [--repo-root <DIR>] [--json]");
        return Ok(0);
    };

    let root = resolve_repo_root_for_gate(repo_root_arg.as_deref())?;
    let report = run_two_level_spec_guard(&root);
    let ok = report.ok;

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            let TwoLevelGuardReport {
                schema,
                ok: all_ok,
                trust_role,
                execution_admitted,
                dossiers_audited,
                level1_leaks_found,
                abi_bindings_verified,
                cross_route_separation_verified,
                kernels_separated,
                adversarial_controls_rejected,
                elapsed_ms,
                report_blake3,
                dossier_audits: _,
                kernel_separations: _,
                adversarial_controls: _,
                failures,
            } = report;
            let status = if all_ok { "PASS" } else { "FAIL" };
            println!(
                "NOBLE TWO-LEVEL-GUARD {status} (schema={schema}, trust_role={trust_role}, execution_admitted={execution_admitted}, elapsed={elapsed_ms:.1} ms)"
            );
            println!(
                "  level1_purity        : dossiers={dossiers_audited}, leaks={level1_leaks_found}, abi_bindings={abi_bindings_verified}"
            );
            println!(
                "  cross_route_sep      : verified={cross_route_separation_verified}, kernels_separated={kernels_separated}"
            );
            println!("  adversarial_controls : rejected={adversarial_controls_rejected}");
            println!("  report_blake3        : {report_blake3}");
            for err in failures {
                println!("  FAIL: {err}");
            }
        }
    }

    Ok(if ok { 0 } else { 1 })
}

fn cmd_spec_breaker_gate(args: &[String]) -> Result<u8, CliError> {
    let mut dossier_path: Option<PathBuf> = None;
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut strict_redteam = false;
    let mut max_score: Option<u32> = None;
    let mut format = OutputFormat::Text;
    let mut i = 0usize;

    while i < args.len() {
        match args[i].as_str() {
            "--dossier" => take_unique_path_arg(
                args,
                &mut i,
                &mut dossier_path,
                "--dossier",
                "a JSON path",
                "noble spec-breaker-gate",
            )?,
            "--repo-root" => take_unique_path_arg(
                args,
                &mut i,
                &mut repo_root_arg,
                "--repo-root",
                "a directory path",
                "noble spec-breaker-gate",
            )?,
            "--strict-redteam" => {
                strict_redteam = true;
                i += 1;
            }
            "--max-score" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--max-score requires an integer 0..=100"))?;
                let parsed = val.parse::<u32>().map_err(|_| {
                    CliError::usage(format!("invalid --max-score `{val}` (expected integer)"))
                })?;
                max_score = Some(parsed);
                i += 2;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "-h" | "--help" => {
                eprintln!(
                    "usage: noble spec-breaker-gate <DOSSIER.json> [--repo-root <DIR>] [--strict-redteam] [--max-score <N>] [--json]"
                );
                return Ok(0);
            }
            other => {
                if let Some(val) = other.strip_prefix("--dossier=") {
                    set_unique_path(
                        &mut dossier_path,
                        "--dossier",
                        val,
                        "noble spec-breaker-gate",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--repo-root=") {
                    set_unique_path(
                        &mut repo_root_arg,
                        "--repo-root",
                        val,
                        "noble spec-breaker-gate",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--max-score=") {
                    let parsed = val.parse::<u32>().map_err(|_| {
                        CliError::usage(format!("invalid --max-score `{val}` (expected integer)"))
                    })?;
                    max_score = Some(parsed);
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble spec-breaker-gate`"
                    )));
                } else {
                    set_unique_path(
                        &mut dossier_path,
                        "<DOSSIER.json>",
                        other,
                        "noble spec-breaker-gate",
                    )?;
                    i += 1;
                }
            }
        }
    }

    let path = dossier_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble spec-breaker-gate <DOSSIER.json> [--repo-root <DIR>] [--strict-redteam] [--max-score <N>] [--json]",
        )
    })?;
    let root = resolve_repo_root_for_gate(repo_root_arg.as_deref())?;
    let policy = SpecBreakerPreflightPolicy {
        allow_legacy_v1: true,
        require_zero_blocking_findings: true,
        require_zero_redteam_exploits: strict_redteam,
        max_vulnerability_score: max_score,
    };
    let report = run_spec_breaker_preflight(&path, &root, policy);
    let ok = report.ok;

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            let SpecBreakerPreflightReport {
                schema,
                ok: pass,
                trust_role,
                execution_admitted,
                dossier_path: dpath,
                error_code,
                error_message,
                spec_id,
                contract_id,
                abi_id: _,
                dossier_blake3,
                frozen,
                integrity_verified,
                mutation_kill_rate_100,
                vulnerability_score,
                risk_grade,
                blocking_findings_count,
                blocking_finding_ids: _,
                redteam_attack_classes_tested,
                redteam_attack_classes_refuted,
                redteam_surviving_exploits_count,
                elapsed_ms,
            } = report;
            let status = if pass { "PASS" } else { "FAIL" };
            println!(
                "NOBLE SPEC-BREAKER-GATE {status}: {dpath} (schema={schema}, trust_role={trust_role}, execution_admitted={execution_admitted}, {elapsed_ms:.1} ms)"
            );
            println!(
                "  frozen={frozen}, integrity={integrity_verified}, mutation_kill_100={mutation_kill_rate_100}, blocking={blocking_findings_count}, grade={}, score={}",
                risk_grade.as_deref().unwrap_or("<none>"),
                vulnerability_score
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| "<none>".to_string()),
            );
            println!(
                "  redteam={redteam_attack_classes_refuted}/{redteam_attack_classes_tested} refuted (surviving={redteam_surviving_exploits_count}), spec_id={}, contract_id={}, dossier_blake3={}",
                spec_id.as_deref().unwrap_or("<none>"),
                contract_id.as_deref().unwrap_or("<none>"),
                dossier_blake3.as_deref().unwrap_or("<none>"),
            );
            if let Some(code) = error_code {
                println!(
                    "  error [{code}]: {}",
                    error_message
                        .as_deref()
                        .unwrap_or("spec-breaker gate failed")
                );
            }
        }
    }

    Ok(if ok { 0 } else { 1 })
}

fn set_unique_string(
    slot: &mut Option<String>,
    flag: &str,
    val: &str,
    cmd_name: &str,
) -> Result<(), CliError> {
    set_unique_slot(slot, flag, val.trim().is_empty(), "value", cmd_name, || {
        val.to_string()
    })
}

fn cmd_valence_export(args: &[String]) -> Result<(), CliError> {
    let mut nssa_path: Option<PathBuf> = None;
    let mut spec_id: Option<String> = None;
    let mut contract_id: Option<String> = None;
    let mut npkg_path: Option<PathBuf> = None;
    let mut evidence_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut repos = BTreeSet::new();

    let flags = vec![
        ("--nssa", CliFlagTarget::path("a file path", &mut nssa_path)),
        (
            "--spec-id",
            CliFlagTarget::string("a 64-hex BLAKE3 digest", &mut spec_id),
        ),
        (
            "--contract-id",
            CliFlagTarget::string("a 64-hex BLAKE3 digest", &mut contract_id),
        ),
        ("--npkg", CliFlagTarget::path("a file path", &mut npkg_path)),
        (
            "--evidence",
            CliFlagTarget::path("a file path", &mut evidence_path),
        ),
        (
            "--repo",
            CliFlagTarget::custom("a repository name", |val, is_eq| {
                if val.trim().is_empty() {
                    return Err(CliError::usage(if is_eq {
                        "--repo= requires a non-empty repository name"
                    } else {
                        "--repo requires a non-empty repository name"
                    }));
                }
                repos.insert(val.trim().to_string());
                Ok(())
            }),
        ),
        ("--out", CliFlagTarget::path("a file path", &mut out_path)),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble valence-export", flags, CliPositionalPath::None)?
    else {
        eprintln!(
            "usage: noble valence-export --nssa <FILE> --spec-id <HEX> --contract-id <HEX> [--npkg <PATH>] [--evidence <PATH>] [--repo <NAME>] [--out <PATH>] [--json]"
        );
        return Ok(());
    };

    let nssa_path = nssa_path
        .ok_or_else(|| CliError::usage("`noble valence-export` requires --nssa <FILE>"))?;
    let spec_id = spec_id
        .ok_or_else(|| CliError::usage("`noble valence-export` requires --spec-id <HEX>"))?;
    let contract_id = contract_id
        .ok_or_else(|| CliError::usage("`noble valence-export` requires --contract-id <HEX>"))?;

    let nssa_bytes = read_regular_file_bounded(&nssa_path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
    let nssa_source = String::from_utf8(nssa_bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa source is not valid UTF-8: {e}"),
        )
    })?;

    let npkg_bytes = match &npkg_path {
        Some(p) => Some(read_regular_file_bounded(
            p,
            NPKG_MAX_FILE_BYTES,
            ".npkg container",
        )?),
        None => None,
    };

    let evidence_source = match &evidence_path {
        Some(p) => {
            let ev_bytes =
                read_regular_file_bounded(p, MAX_VALENCE_EVIDENCE_BYTES, "Noble evidence JSON")?;
            let ev_str = String::from_utf8(ev_bytes).map_err(|e| {
                CliError::fail(
                    "E_VALENCE_EVIDENCE_JSON",
                    format!("evidence JSON is not valid UTF-8: {e}"),
                )
            })?;
            Some(ev_str)
        }
        None => None,
    };

    let display_path = nssa_path.display().to_string();
    let cache = export_valence_cache_for_nssa(
        &display_path,
        &nssa_source,
        &spec_id,
        &contract_id,
        npkg_bytes.as_deref(),
        evidence_source.as_deref(),
        repos,
    )
    .map_err(map_valence_err)?;

    let rendered = encode_json_pretty(&cache)?;

    if let Some(out) = &out_path {
        write_regular_file_checked(out, format!("{rendered}\n").as_bytes())?;
    }

    match format {
        OutputFormat::Json => {
            println!("{rendered}");
        }
        OutputFormat::Text => {
            println!(
                "NOBLE VALENCE-EXPORT: schema={} entries={}",
                cache.schema,
                cache.entries.len()
            );
            for (key_hash, receipt) in &cache.entries {
                println!(
                    "  key={key_hash} verdict={} badge=\"{}\" fn={}",
                    receipt.verdict.as_str(),
                    receipt.provenance_badge,
                    receipt.canonical_fn_blake3
                );
            }
            if let Some(out) = &out_path {
                println!("  wrote: {}", out.display());
            }
        }
    }

    Ok(())
}

fn load_ouroboros_kernels_for_cli(
    explicit_repo_root: Option<&Path>,
) -> Result<(BTreeMap<String, Vec<u8>>, usize), CliError> {
    let mut map = BTreeMap::new();
    let mut loaded = 0usize;
    let detected_root = match explicit_repo_root {
        Some(r) => Some(r.to_path_buf()),
        None => {
            let mut cur = env::current_dir().ok();
            let mut found = None;
            for _ in 0..5 {
                if let Some(dir) = cur {
                    if dir.join("kernels/crypto/blake3_compress.nssa").is_file() {
                        found = Some(dir);
                        break;
                    }
                    cur = dir.parent().map(Path::to_path_buf);
                } else {
                    break;
                }
            }
            found
        }
    };

    if let Some(root) = detected_root {
        for spec in &noble_store_core::ouroboros_store::OUROBOROS_CANONICAL_NODES {
            let p = root.join(spec.kernel_rel_path);
            if p.is_file() {
                let bytes = fs::read(&p).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_KERNEL_IO",
                        format!("failed reading `{}`: {e}", p.display()),
                    )
                })?;
                map.insert(spec.node_id.to_string(), bytes);
                loaded = loaded.saturating_add(1);
            } else {
                ensure_cli_ok(
                    explicit_repo_root.is_none(),
                    "E_OUROBOROS_KERNEL_MISSING",
                    || {
                        format!(
                            "missing canonical .nssa kernel `{}` under --repo-root `{}`",
                            spec.kernel_rel_path,
                            root.display()
                        )
                    },
                )?;
            }
        }
    }
    Ok((map, loaded))
}

fn write_regular_file_checked(path: &Path, bytes: &[u8]) -> Result<(), CliError> {
    reject_symlink_if_exists(path, "destination")?;
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| {
            CliError::fail(
                "E_NOBLE_IO_WRITE",
                format!("failed creating `{}`: {e}", parent.display()),
            )
        })?;
    }
    fs::write(path, bytes).map_err(|e| {
        CliError::fail(
            "E_NOBLE_IO_WRITE",
            format!("failed writing `{}`: {e}", path.display()),
        )
    })
}

fn push_guard_file_arg(
    val: &str,
    flag_label: &str,
    use_stdin: bool,
    stdin_label: &mut Option<PathBuf>,
    file_paths: &mut Vec<PathBuf>,
) -> Result<(), CliError> {
    if val.trim().is_empty() {
        return Err(CliError::usage(format!(
            "{flag_label} requires a non-empty path"
        )));
    }
    if use_stdin {
        set_unique_path(stdin_label, "--file", val, "noble guard-nssa")?;
    } else {
        file_paths.push(PathBuf::from(val));
    }
    Ok(())
}

fn emit_guard_nssa_single(report: NssaGuardReport, format: OutputFormat) -> Result<u8, CliError> {
    let ok = report.ok;
    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => print_guard_nssa_text(report),
    }
    Ok(if ok { 0 } else { 1 })
}

fn print_distilled_hints_line(hints: Option<&DistilledHintsLookupReport>) {
    if let Some(h) = hints {
        println!(
            "  distilled_hints           : {} matched (trust_role={}, execution_admitted={})",
            h.matched_count, h.trust_role, h.execution_admitted
        );
    }
}

fn verify_bao_stream_roundtrip(bytes: &[u8]) -> Result<Vec<u8>, CliError> {
    let encoded = noble_store_core::bao_stream::encode_bao_stream(bytes)
        .map_err(|e| CliError::fail("E_BAO_ENCODE", e.to_string()))?;
    let mut bv =
        noble_store_core::bao_stream::BaoStreamVerifier::new(encoded.root_hash, encoded.total_len)
            .map_err(|e| CliError::fail("E_BAO_INIT", e.to_string()))?;
    for pkt in &encoded.packets {
        bv.verify_chunk(pkt)
            .map_err(|e| CliError::fail("E_BAO_CHUNK", e.to_string()))?;
    }
    bv.finish()
        .map_err(|e| CliError::fail("E_BAO_FINISH", e.to_string()))
}

fn validate_ouroboros_hex64(hex_str: &str) -> Result<(), CliError> {
    noble_tools::evidence_transport::assert_hex32(hex_str, "CAS blob digest")
        .map(|_| ())
        .map_err(|msg| CliError::fail("E_OUROBOROS_MANIFEST_TAMPERED", msg))
}

fn emit_json_or_text(
    format: OutputFormat,
    payload: &Value,
    render_text: impl FnOnce() -> String,
) -> Result<(), CliError> {
    match format {
        OutputFormat::Json => emit_json_value(payload),
        OutputFormat::Text => {
            println!("{}", render_text());
            Ok(())
        }
    }
}

fn cmd_ouroboros(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::ouroboros_store::{
        bootstrap_canonical_ouroboros_deployment, verify_ouroboros_manifest_and_blobs,
        GenesisAnchor, OuroborosReceiptWire, OuroborosStoreManifestWire,
        OUROBOROS_STORE_TCB_NODE_COUNT,
    };

    let Some(action) = args.first().map(String::as_str) else {
        return Err(CliError::usage(
            "usage: noble ouroboros <bootstrap|verify|status> [--store-dir <DIR>] [--repo-root <DIR>] [--json]",
        ));
    };
    let rest = &args[1..];

    let mut store_dir: Option<PathBuf> = None;
    let mut repo_root: Option<PathBuf> = None;
    let cmd_label = format!("noble ouroboros {action}");
    let flags = vec![
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--repo-root",
            CliFlagTarget::path("a directory path", &mut repo_root),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(rest, &cmd_label, flags, CliPositionalPath::None)?
    else {
        println!(
            "usage: noble ouroboros <bootstrap|verify|status> [--store-dir <DIR>] [--repo-root <DIR>] [--json]"
        );
        return Ok(());
    };

    match action {
        "status" => {
            let (kernel_sources, loaded) = load_ouroboros_kernels_for_cli(repo_root.as_deref())?;
            let anchor = GenesisAnchor::pinned_noble_genesis()
                .map_err(|e| CliError::fail(e.code, e.message))?;
            let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &kernel_sources)
                .map_err(|e| CliError::fail(e.code, e.message))?;
            let payload = json!({
                "status": "ouroboros_ready",
                "tcb_node_count": OUROBOROS_STORE_TCB_NODE_COUNT,
                "kernel_sources_loaded_from_disk": loaded,
                "container_format": "npkg/v3",
                "anchor_blake3": encode_hex(anchor.anchor_blake3()),
                "root_merkle_blake3": encode_hex(bundle.snapshot.root_merkle_blake3()),
                "total_stack_bytes": bundle.snapshot.total_stack_bytes(),
                "total_step_bound": bundle.snapshot.total_step_bound(),
                "min_ct_level": bundle.snapshot.min_ct_level(),
                "hotswap_count": bundle.snapshot.hotswap_count(),
                "supported_isas": bundle.snapshot.supported_isas(),
                "parent_reproofs_required": bundle.snapshot.parent_reproofs_required(),
                "hotswap": {
                    "node_id": bundle.hotswap.node_id(),
                    "old_generation": bundle.hotswap.old_generation(),
                    "new_generation": bundle.hotswap.new_generation(),
                    "old_code_bytes": bundle.hotswap.old_code_bytes(),
                    "new_code_bytes": bundle.hotswap.new_code_bytes(),
                    "old_step_bound": bundle.hotswap.old_step_bound(),
                    "new_step_bound": bundle.hotswap.new_step_bound(),
                    "step_reduction": bundle.hotswap.step_reduction(),
                    "parent_reproofs_required": bundle.hotswap.parent_reproofs_required(),
                },
                "genesis_anchored": bundle.receipt.genesis_anchored(),
                "self_admitted": bundle.receipt.self_admitted(),
                "four_way_parity": bundle.receipt.four_way_parity(),
                "receipt_blake3": encode_hex(bundle.receipt.receipt_blake3()),
            });
            match format {
                OutputFormat::Json => emit_json_value(&payload)?,
                OutputFormat::Text => {
                    println!(
                        "NOBLE OUROBOROS STORE: nodes={} container=npkg/v3 kernels_from_disk={loaded}",
                        bundle.snapshot.node_count()
                    );
                    println!(
                        "  hotswap          : {} gen {}->{} ({} B -> {} B, {} -> {} steps, -{} steps, parent_reproofs={})",
                        bundle.hotswap.node_id(),
                        bundle.hotswap.old_generation(),
                        bundle.hotswap.new_generation(),
                        bundle.hotswap.old_code_bytes(),
                        bundle.hotswap.new_code_bytes(),
                        bundle.hotswap.old_step_bound(),
                        bundle.hotswap.new_step_bound(),
                        bundle.hotswap.step_reduction(),
                        bundle.hotswap.parent_reproofs_required(),
                    );
                    println!(
                        "  dag_root_blake3  : {}",
                        encode_hex(bundle.snapshot.root_merkle_blake3())
                    );
                    println!(
                        "  fixed_point      : genesis_anchored={} self_admitted={} four_way_parity={} receipt_blake3={}",
                        bundle.receipt.genesis_anchored(),
                        bundle.receipt.self_admitted(),
                        bundle.receipt.four_way_parity(),
                        encode_hex(bundle.receipt.receipt_blake3()),
                    );
                }
            }
            Ok(())
        }
        "bootstrap" => {
            let dir = store_dir.ok_or_else(|| {
                CliError::usage("`noble ouroboros bootstrap` requires `--store-dir <DIR>`")
            })?;
            let (kernel_sources, loaded) = load_ouroboros_kernels_for_cli(repo_root.as_deref())?;
            let anchor = GenesisAnchor::pinned_noble_genesis()
                .map_err(|e| CliError::fail(e.code, e.message))?;
            let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &kernel_sources)
                .map_err(|e| CliError::fail(e.code, e.message))?;

            let blobs_dir = dir.join("blobs");
            for (hex_key, blob_bytes) in &bundle.cas_blobs {
                validate_ouroboros_hex64(hex_key)?;
                write_regular_file_checked(&blobs_dir.join(format!("{hex_key}.npkg")), blob_bytes)?;
            }
            let manifest_bytes = serde_json::to_vec_pretty(&bundle.manifest)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            let receipt_bytes = serde_json::to_vec_pretty(&bundle.manifest.receipt)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            let manifest_path = dir.join("ouroboros-manifest.json");
            let receipt_path = dir.join("ouroboros-receipt.json");
            write_regular_file_checked(&manifest_path, &manifest_bytes)?;
            write_regular_file_checked(&receipt_path, &receipt_bytes)?;

            let payload = json!({
                "status": "ouroboros_bootstrapped",
                "store_dir": dir.display().to_string(),
                "manifest_path": manifest_path.display().to_string(),
                "receipt_path": receipt_path.display().to_string(),
                "tcb_node_count": bundle.snapshot.node_count(),
                "cas_blob_count": bundle.cas_blobs.len(),
                "kernel_sources_loaded_from_disk": loaded,
                "hotswap_step_reduction": bundle.hotswap.step_reduction(),
                "hotswap_count": bundle.snapshot.hotswap_count(),
                "supported_isas": bundle.snapshot.supported_isas(),
                "parent_reproofs_required": bundle.snapshot.parent_reproofs_required(),
                "root_merkle_blake3": encode_hex(bundle.snapshot.root_merkle_blake3()),
                "receipt_blake3": encode_hex(bundle.receipt.receipt_blake3()),
            });
            let summary_line = format!(
                "NOBLE OUROBOROS BOOTSTRAP: dir={} nodes={} blobs={} step_reduction=-{} parent_reproofs={} receipt_blake3={}",
                dir.display(),
                bundle.snapshot.node_count(),
                bundle.cas_blobs.len(),
                bundle.hotswap.step_reduction(),
                bundle.snapshot.parent_reproofs_required(),
                encode_hex(bundle.receipt.receipt_blake3()),
            );
            emit_json_or_text(format, &payload, || summary_line)
        }
        "verify" => {
            let dir = store_dir.ok_or_else(|| {
                CliError::usage("`noble ouroboros verify` requires `--store-dir <DIR>`")
            })?;
            let manifest_path = dir.join("ouroboros-manifest.json");
            let receipt_path = dir.join("ouroboros-receipt.json");
            let blobs_dir = dir.join("blobs");

            let manifest_raw = fs::read_to_string(&manifest_path).map_err(|e| {
                CliError::fail(
                    "E_OUROBOROS_IO",
                    format!("failed reading `{}`: {e}", manifest_path.display()),
                )
            })?;
            let manifest: OuroborosStoreManifestWire =
                serde_json::from_str(&manifest_raw).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_MANIFEST_TAMPERED",
                        format!("invalid ouroboros manifest JSON: {e}"),
                    )
                })?;

            let receipt_raw = fs::read_to_string(&receipt_path).map_err(|e| {
                CliError::fail(
                    "E_OUROBOROS_IO",
                    format!("failed reading `{}`: {e}", receipt_path.display()),
                )
            })?;
            let receipt_disk: OuroborosReceiptWire =
                serde_json::from_str(&receipt_raw).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_MANIFEST_TAMPERED",
                        format!("invalid ouroboros receipt JSON: {e}"),
                    )
                })?;
            if receipt_disk != manifest.receipt {
                return Err(CliError::fail(
                    "E_OUROBOROS_MANIFEST_TAMPERED",
                    "ouroboros-receipt.json disagrees with ouroboros-manifest.json",
                ));
            }

            let mut cas_blobs = BTreeMap::new();
            for node in &manifest.nodes {
                validate_ouroboros_hex64(&node.cas_blob_blake3)?;
                let blob_path = blobs_dir.join(format!("{}.npkg", node.cas_blob_blake3));
                let bytes = fs::read(&blob_path).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_MANIFEST_TAMPERED",
                        format!("missing/unreadable CAS blob `{}`: {e}", blob_path.display()),
                    )
                })?;
                cas_blobs.insert(node.cas_blob_blake3.clone(), bytes);
            }

            let verified = verify_ouroboros_manifest_and_blobs(&manifest, &cas_blobs)
                .map_err(|e| CliError::fail(e.code, e.message))?;

            let payload = json!({
                "status": "ouroboros_verified",
                "store_dir": dir.display().to_string(),
                "node_count": verified.snapshot.node_count(),
                "anchor_blake3": encode_hex(verified.anchor.anchor_blake3()),
                "root_merkle_blake3": encode_hex(verified.snapshot.root_merkle_blake3()),
                "total_stack_bytes": verified.snapshot.total_stack_bytes(),
                "total_step_bound": verified.snapshot.total_step_bound(),
                "min_ct_level": verified.snapshot.min_ct_level(),
                "hotswap_count": verified.snapshot.hotswap_count(),
                "supported_isas": verified.snapshot.supported_isas(),
                "parent_reproofs_required": verified.snapshot.parent_reproofs_required(),
                "genesis_anchored": verified.receipt.genesis_anchored(),
                "self_admitted": verified.receipt.self_admitted(),
                "four_way_parity": verified.receipt.four_way_parity(),
                "receipt_blake3": encode_hex(verified.receipt.receipt_blake3()),
            });
            let summary_line = format!(
                "NOBLE OUROBOROS VERIFY: PASS dir={} nodes={} four_way_parity={} receipt_blake3={}",
                dir.display(),
                verified.snapshot.node_count(),
                verified.receipt.four_way_parity(),
                encode_hex(verified.receipt.receipt_blake3()),
            );
            emit_json_or_text(format, &payload, || summary_line)
        }
        other => Err(CliError::usage(format!(
            "unknown `noble ouroboros` subcommand `{other}` (expected `bootstrap`, `verify`, or `status`)"
        ))),
    }
}

const STORE_LIVE_INDEX_SCHEMA_V1: &str = "noble-store-live-exec-index/v1";
const STORE_LIVE_RECEIPT_SCHEMA_V1: &str = "noble-store-live-exec-receipt/v1";
const STORE_LIVE_CODE_DEF: &str = "storeLiveCode";
const STORE_LIVE_TARGET_ROOT: &str = "store_live_code_thm";
const STORE_LIVE_MAX_EVAL_ITERS: u64 = 1_000_000;
const STORE_LIVE_MAX_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;

const STORE_LIVE_BASE_SRC: &str = r#"
def storeLiveBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true

theorem store_live_base_anchor_thm : storeLiveBaseAnchor [[0xC3]] = true := by rfl
"#;

const STORE_LIVE_SEM_SRC: &str = r#"
def storeLiveCodeNonEmpty : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true
"#;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoreLiveIndexEntry {
    schema: String,
    contract_id: String,
    spec_id: String,
    abi_id: String,
    ssa_blake3: String,
    fn_name: String,
    arity: usize,
    isa_profile: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    npkg_blake3: String,
    exec_bytes_len: usize,
    static_stack_bound_bytes: usize,
    base_closure_blake3: String,
    meaning_closure_blake3: String,
    target_root: String,
    code_def: String,
}

fn parse_u64_cli_arg(flag: &str, raw: &str) -> Result<u64, CliError> {
    let trimmed = raw.trim();
    ensure_cli_usage(!trimmed.is_empty(), || {
        format!("{flag} requires a u64 value")
    })?;
    let (digits, radix, kind) = match trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        Some(hex) => (hex, 16, "hex u64"),
        None => (trimmed, 10, "u64"),
    };
    u64::from_str_radix(digits, radix)
        .map_err(|e| CliError::usage(format!("invalid {kind} for {flag} (`{trimmed}`): {e}")))
}

fn set_unique_u64_arg(
    slots: &mut [Option<u64>; 6],
    idx: usize,
    flag: &str,
    raw: &str,
) -> Result<(), CliError> {
    ensure_cli_usage(slots[idx].is_none(), || {
        format!("duplicate {flag} argument for `noble store exec-live`")
    })?;
    slots[idx] = Some(parse_u64_cli_arg(flag, raw)?);
    Ok(())
}

fn reject_symlink_if_exists(path: &Path, label: &str) -> Result<(), CliError> {
    noble_tools::rsi_store_loop::reject_symlink_if_exists_tagged(
        path,
        label,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

fn unique_ephemeral_tag() -> String {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    format!("{}-{nanos}", std::process::id())
}

fn write_file_atomic_checked(dest: &Path, bytes: &[u8]) -> Result<(), CliError> {
    noble_tools::rsi_store_loop::write_file_atomic_checked_tagged(
        dest,
        bytes,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

fn compute_store_live_identities(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
) -> Result<([u8; 32], [u8; 32], [u8; 32]), CliError> {
    noble_tools::rsi_store_loop::compute_store_world_4layer_identities(
        prog,
        None,
        b"x86_64-baseline\0sysv_amd64",
    )
    .map_err(|e| CliError::fail("E_STORE_IDENTITY", e))
}

fn store_live_kernel_limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    }
}

fn store_live_expected_stmt(
    code_def: &str,
) -> noble_verify_core::option_b_dag::OptionBNoStdExprAst {
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    let app = |f: OptionBNoStdExprAst, a: OptionBNoStdExprAst| {
        OptionBNoStdExprAst::App(Box::new(f), Box::new(a))
    };
    app(
        app(
            app(
                OptionBNoStdExprAst::Const("Eq".to_string()),
                OptionBNoStdExprAst::Const("Bool".to_string()),
            ),
            app(
                OptionBNoStdExprAst::Const("storeLiveCodeNonEmpty".to_string()),
                OptionBNoStdExprAst::Const(code_def.to_string()),
            ),
        ),
        OptionBNoStdExprAst::Const("Bool.true".to_string()),
    )
}

fn find_lean_and_export_bins() -> Result<(PathBuf, PathBuf), CliError> {
    noble_tools::rsi_store_loop::find_lean_and_export_bins()
        .map_err(|msg| CliError::fail("E_STORE_LEAN_TOOLCHAIN_MISSING", msg))
}

fn compile_and_export_lean_module(
    lean_bin: &Path,
    leanexport_bin: &Path,
    work_dir: &Path,
    module_name: &str,
    src: &str,
    roots: &[&str],
) -> Result<String, CliError> {
    let lean_path = work_dir.join(format!("{module_name}.lean"));
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    write_regular_file_checked(&lean_path, src.as_bytes())?;

    let lean_dir = lean_bin.parent().ok_or_else(|| {
        CliError::fail(
            "E_STORE_LEAN_TOOLCHAIN_MISSING",
            "lean binary path has no parent directory",
        )
    })?;
    let orig_path = env::var("PATH").unwrap_or_default();
    let combined_path = if orig_path.is_empty() {
        lean_dir.display().to_string()
    } else {
        format!("{}:{orig_path}", lean_dir.display())
    };

    let lean_out = Command::new(lean_bin)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path)
        .output()
        .map_err(|e| {
            CliError::fail(
                "E_STORE_LEAN_EXEC",
                format!("failed spawning `{}`: {e}", lean_bin.display()),
            )
        })?;
    ensure_cmd_output_ok(
        &lean_out,
        "E_STORE_LEAN_COMPILE",
        &format!(
            "lean failed compiling `{module_name}` ({})",
            lean_out.status
        ),
        true,
    )?;

    let mut cmd = Command::new(leanexport_bin);
    cmd.arg(module_name)
        .arg("--")
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path);
    for root in roots {
        cmd.arg(root);
    }
    let exp_out = cmd.output().map_err(|e| {
        CliError::fail(
            "E_STORE_LEANEXPORT_EXEC",
            format!("failed spawning `{}`: {e}", leanexport_bin.display()),
        )
    })?;
    ensure_cmd_output_ok(
        &exp_out,
        "E_STORE_LEANEXPORT_FAILED",
        &format!("leanexport failed for `{module_name}` ({})", exp_out.status),
        false,
    )?;
    String::from_utf8(exp_out.stdout).map_err(|e| {
        CliError::fail(
            "E_STORE_LEANEXPORT_UTF8",
            format!("leanexport output for `{module_name}` is not valid UTF-8: {e}"),
        )
    })
}

fn format_chunked_u8_let_tails_for_lean(bytes: &[u8]) -> String {
    noble_tools::rsi_store_loop::format_chunked_u8_let_tails_for_lean(bytes)
}

struct StoreLiveLeanBaseState {
    checkpoint: noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
    limits: KernelCheckLimits,
}

fn load_or_init_store_live_lean_base(
    store_dir: &Path,
    allow_build: bool,
) -> Result<StoreLiveLeanBaseState, CliError> {
    use noble_verify_core::lean_kernel_nostd::{
        checkpoint_base_env, derive_delta_meaning_closure_blake3,
    };
    use noble_verify_core::option_b_dag::ByteListLayout;
    use noble_verify_ext::encode_delta_from_text_export;

    let base_dir = store_dir.join("base");
    let base_ndjson_path = base_dir.join("store_exec_base.ndjson");
    let spec_nld1_path = base_dir.join("store_exec_spec.nld1");
    let base_olean_path = base_dir.join("StoreLiveBase.olean");

    reject_symlink_if_exists(&base_dir, "store base dir")?;
    reject_symlink_if_exists(&base_ndjson_path, "store base ndjson")?;
    reject_symlink_if_exists(&spec_nld1_path, "store spec nld1")?;
    reject_symlink_if_exists(&base_olean_path, "store base olean")?;

    let limits = store_live_kernel_limits();

    let (base_ndjson_bytes, spec_nld1_bytes) = if base_ndjson_path.is_file()
        && spec_nld1_path.is_file()
    {
        let b = read_regular_file_bounded(
            &base_ndjson_path,
            STORE_LIVE_MAX_BASE_NDJSON_BYTES,
            "cached Lean base NDJSON",
        )?;
        let s = read_regular_file_bounded(
            &spec_nld1_path,
            MAX_DELTA_WIRE_BYTES as u64,
            "cached Lean spec NLD1",
        )?;
        (b, s)
    } else {
        ensure_cli_ok(allow_build, "E_STORE_BASE_MISSING", || {
            format!(
                "cached Lean base artifacts missing under `{}` on warm cache lookup",
                base_dir.display()
            )
        })?;
        let (lean_bin, leanexport_bin) = find_lean_and_export_bins()?;
        fs::create_dir_all(&base_dir).map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!("failed creating `{}`: {e}", base_dir.display()),
            )
        })?;
        let work_dir = base_dir.join(format!(".build-base-{}", unique_ephemeral_tag()));
        fs::create_dir_all(&work_dir).map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!("failed creating `{}`: {e}", work_dir.display()),
            )
        })?;
        let build_res = (|| -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), CliError> {
            let base_ndjson = compile_and_export_lean_module(
                &lean_bin,
                &leanexport_bin,
                &work_dir,
                "StoreLiveBase",
                STORE_LIVE_BASE_SRC,
                &["storeLiveBaseAnchor", "store_live_base_anchor_thm"],
            )?;
            let cp = checkpoint_base_env(
                base_ndjson.as_bytes(),
                BaseCheckpointRoots::AllDeclsInDag,
                STORE_LIVE_MAX_BASE_NDJSON_BYTES as usize,
                &limits,
            )
            .map_err(|e| {
                CliError::fail(
                    "E_STORE_BASE_CHECKPOINT",
                    format!("failed checkpointing StoreLiveBase: {e}"),
                )
            })?;
            let spec_src = format!(
                    "import StoreLiveBase\n{STORE_LIVE_SEM_SRC}\ndef {STORE_LIVE_CODE_DEF} : List (List UInt8) := []\n"
                );
            let spec_ndjson = compile_and_export_lean_module(
                &lean_bin,
                &leanexport_bin,
                &work_dir,
                "StoreLiveSpec",
                &spec_src,
                &["storeLiveCodeNonEmpty", STORE_LIVE_CODE_DEF],
            )?;
            let spec_nld1 = encode_delta_from_text_export(
                &spec_ndjson,
                cp.base_decl_names(),
                cp.closure_blake3(),
            )
            .map_err(|e| {
                CliError::fail(
                    "E_STORE_SPEC_NLD1",
                    format!("failed encoding StoreLiveSpec NLD1: {e}"),
                )
            })?;
            let base_olean = read_regular_file_bounded(
                &work_dir.join("StoreLiveBase.olean"),
                STORE_LIVE_MAX_BASE_NDJSON_BYTES,
                "StoreLiveBase.olean",
            )?;
            Ok((base_ndjson.into_bytes(), spec_nld1, base_olean))
        })();
        let _ = fs::remove_dir_all(&work_dir);
        let (b_bytes, s_bytes, o_bytes) = build_res?;
        write_file_atomic_checked(&base_olean_path, &o_bytes)?;
        write_file_atomic_checked(&base_ndjson_path, &b_bytes)?;
        write_file_atomic_checked(&spec_nld1_path, &s_bytes)?;
        (b_bytes, s_bytes)
    };

    let checkpoint = checkpoint_base_env(
        &base_ndjson_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        STORE_LIVE_MAX_BASE_NDJSON_BYTES as usize,
        &limits,
    )
    .map_err(|e| {
        CliError::fail(
            "E_STORE_BASE_CHECKPOINT",
            format!("failed checkpointing cached StoreLiveBase: {e}"),
        )
    })?;
    let meaning_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1_bytes,
        &store_live_expected_stmt(STORE_LIVE_CODE_DEF),
        STORE_LIVE_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .map_err(|e| {
        CliError::fail(
            "E_STORE_MEANING_PIN",
            format!("failed deriving meaning closure pin: {e}"),
        )
    })?;

    Ok(StoreLiveLeanBaseState {
        checkpoint,
        meaning_pin,
        limits,
    })
}

fn build_code_bound_nld1_for_exec_bytes(
    store_dir: &Path,
    base_state: &StoreLiveLeanBaseState,
    exec_bytes: &[u8],
) -> Result<Vec<u8>, CliError> {
    use noble_verify_ext::encode_delta_from_text_export;

    let (lean_bin, leanexport_bin) = find_lean_and_export_bins()?;
    let base_olean_src = store_dir.join("base").join("StoreLiveBase.olean");
    let work_dir = store_dir.join(format!(".tmp-proof-{}", unique_ephemeral_tag()));
    fs::create_dir_all(&work_dir).map_err(|e| {
        CliError::fail(
            "E_STORE_IO",
            format!("failed creating `{}`: {e}", work_dir.display()),
        )
    })?;

    let res = (|| -> Result<Vec<u8>, CliError> {
        if base_olean_src.is_file() {
            let olean_bytes = read_regular_file_bounded(
                &base_olean_src,
                STORE_LIVE_MAX_BASE_NDJSON_BYTES,
                "StoreLiveBase.olean",
            )?;
            write_regular_file_checked(&work_dir.join("StoreLiveBase.olean"), &olean_bytes)?;
        } else {
            let _ = compile_and_export_lean_module(
                &lean_bin,
                &leanexport_bin,
                &work_dir,
                "StoreLiveBase",
                STORE_LIVE_BASE_SRC,
                &["storeLiveBaseAnchor", "store_live_base_anchor_thm"],
            )?;
        }
        let lean_src = format!(
            "import StoreLiveBase\n\
             set_option maxRecDepth 65536\n\
             set_option maxHeartbeats 8000000\n\
             {STORE_LIVE_SEM_SRC}\n\
             noncomputable def {STORE_LIVE_CODE_DEF} : List (List UInt8) :=\n\
             {}\n\n\
             theorem {STORE_LIVE_TARGET_ROOT} : storeLiveCodeNonEmpty {STORE_LIVE_CODE_DEF} = true := by rfl\n",
            format_chunked_u8_let_tails_for_lean(exec_bytes)
        );
        let ndjson = compile_and_export_lean_module(
            &lean_bin,
            &leanexport_bin,
            &work_dir,
            "StoreLiveProof",
            &lean_src,
            &[STORE_LIVE_TARGET_ROOT],
        )?;
        encode_delta_from_text_export(
            &ndjson,
            base_state.checkpoint.base_decl_names(),
            base_state.checkpoint.closure_blake3(),
        )
        .map_err(|e| {
            CliError::fail(
                "E_STORE_NLD1_ENCODE",
                format!("failed encoding symbol NLD1 proof delta: {e}"),
            )
        })
    })();

    let _ = fs::remove_dir_all(&work_dir);
    res
}

fn build_static_x86_64_live_exec_elf(
    sealed_code: &[u8],
    args: [u64; 6],
) -> Result<(Vec<u8>, usize), CliError> {
    const VADDR: u64 = 0x0000_0000_0040_0000;
    const EHDR_LEN: usize = 64;
    const PHENT_LEN: usize = 56;
    const PH_COUNT: usize = 2;
    const ENTRY_OFF: usize = 0x100;
    const PT_LOAD: u32 = 1;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    const ET_EXEC: u16 = 2;
    const EM_X86_64: u16 = 62;

    const SENTINEL_RBX: u64 = 0x1111_2222_3333_4444;
    const SENTINEL_RBP: u64 = 0x2222_3333_4444_5555;
    const SENTINEL_R12: u64 = 0x3333_4444_5555_6666;
    const SENTINEL_R13: u64 = 0x4444_5555_6666_7777;
    const SENTINEL_R14: u64 = 0x5555_6666_7777_8888;
    const SENTINEL_R15: u64 = 0x6666_7777_8888_9999;

    if sealed_code.is_empty() {
        return Err(CliError::fail(
            "E_STORE_LIVE_EMPTY_CODE",
            "refusing to execute empty x86-64 machine code buffer",
        ));
    }

    let mut stub: Vec<u8> = Vec::with_capacity(256);
    // Align rsp to 16 bytes so `call` enters kernel with rsp % 16 == 8 (System V AMD64 ABI).
    stub.extend_from_slice(&[0x48, 0x83, 0xE4, 0xF0]);

    // Load System V AMD64 6 scalar arguments into rdi, rsi, rdx, rcx, r8, r9.
    let arg_opcodes: [([u8; 2], u64); 6] = [
        ([0x48, 0xBF], args[0]),
        ([0x48, 0xBE], args[1]),
        ([0x48, 0xBA], args[2]),
        ([0x48, 0xB9], args[3]),
        ([0x49, 0xB8], args[4]),
        ([0x49, 0xB9], args[5]),
    ];
    // Load all 6 arg registers + all 6 System V AMD64 callee-saved sentinels.
    let sentinel_opcodes: [([u8; 2], u64); 6] = [
        ([0x48, 0xBB], SENTINEL_RBX),
        ([0x48, 0xBD], SENTINEL_RBP),
        ([0x49, 0xBC], SENTINEL_R12),
        ([0x49, 0xBD], SENTINEL_R13),
        ([0x49, 0xBE], SENTINEL_R14),
        ([0x49, 0xBF], SENTINEL_R15),
    ];
    for (op, val) in arg_opcodes.into_iter().chain(sentinel_opcodes) {
        stub.extend_from_slice(&op);
        stub.extend_from_slice(&val.to_le_bytes());
    }

    // `call rel32` to the admitted kernel entry point.
    let call_stub_off = stub.len();
    stub.push(0xE8);
    stub.extend_from_slice(&[0u8; 4]);

    // Push [r15, r14, r13, r12, rbp, rbx, rax] so [rsp..rsp+56] = [rax, rbx, rbp, r12, r13, r14, r15].
    stub.extend_from_slice(&[0x41, 0x57]); // push r15
    stub.extend_from_slice(&[0x41, 0x56]); // push r14
    stub.extend_from_slice(&[0x41, 0x55]); // push r13
    stub.extend_from_slice(&[0x41, 0x54]); // push r12
    stub.push(0x55); // push rbp
    stub.push(0x53); // push rbx
    stub.push(0x50); // push rax

    // SYS_write(fd=1, buf=rsp, count=56)
    stub.extend_from_slice(&[0xB8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
    stub.extend_from_slice(&[0x48, 0x89, 0xE6]); // mov rsi, rsp
    stub.extend_from_slice(&[0xBA, 0x38, 0x00, 0x00, 0x00]); // mov edx, 56
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall

    // SYS_exit_group(status=0)
    stub.extend_from_slice(&[0xB8, 0xE7, 0x00, 0x00, 0x00]); // mov eax, 231
    stub.extend_from_slice(&[0x31, 0xFF]); // xor edi, edi
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall
    stub.extend_from_slice(&[0x0F, 0x0B]); // ud2

    let kernel_stub_rel = align_up(stub.len(), 16);
    stub.resize(kernel_stub_rel, 0x90);

    let rel_disp_usize = kernel_stub_rel
        .checked_sub(call_stub_off.saturating_add(5))
        .ok_or_else(|| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "call displacement underflow"))?;
    let rel_disp = i32::try_from(rel_disp_usize)
        .map_err(|_| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "call displacement exceeds i32"))?;
    stub[call_stub_off + 1..call_stub_off + 5].copy_from_slice(&rel_disp.to_le_bytes());

    let kernel_off = ENTRY_OFF.saturating_add(kernel_stub_rel);
    let total_len = kernel_off
        .checked_add(sealed_code.len())
        .ok_or_else(|| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "ELF length overflow"))?;
    let total_len_u64 = u64::try_from(total_len)
        .map_err(|_| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "ELF length exceeds u64"))?;

    let mut elf = vec![0u8; total_len];
    // ELF64 header
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(VADDR + ENTRY_OFF as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&(EHDR_LEN as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(EHDR_LEN as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(PHENT_LEN as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&(PH_COUNT as u16).to_le_bytes());

    // Phdr 0: PT_LOAD (PF_R | PF_X — strict W^X, never writable)
    let p0 = EHDR_LEN;
    elf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[p0 + 8..p0 + 16].copy_from_slice(&0u64.to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&VADDR.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&VADDR.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&total_len_u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&total_len_u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // Phdr 1: PT_GNU_STACK (PF_R | PF_W — non-executable stack)
    let p1 = EHDR_LEN + PHENT_LEN;
    elf[p1..p1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&16u64.to_le_bytes());

    elf[ENTRY_OFF..ENTRY_OFF + stub.len()].copy_from_slice(&stub);
    elf[kernel_off..kernel_off + sealed_code.len()].copy_from_slice(sealed_code);
    Ok((elf, kernel_off))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn execute_sealed_x86_64_live(
    store_dir: &Path,
    sealed_code: &[u8],
    expected_code_blake3: &[u8; 32],
    args: [u64; 6],
) -> Result<(u64, bool), CliError> {
    const EXPECTED_SENTINELS: [u64; 6] = [
        0x1111_2222_3333_4444,
        0x2222_3333_4444_5555,
        0x3333_4444_5555_6666,
        0x4444_5555_6666_7777,
        0x5555_6666_7777_8888,
        0x6666_7777_8888_9999,
    ];

    let (elf_bytes, kernel_off) = build_static_x86_64_live_exec_elf(sealed_code, args)?;
    let embedded_slice = elf_bytes
        .get(kernel_off..kernel_off + sealed_code.len())
        .ok_or_else(|| CliError::fail("E_STORE_LIVE_ELF_LAYOUT", "kernel slice OOB in ELF"))?;
    if blake3::hash(embedded_slice).as_bytes() != expected_code_blake3 {
        return Err(CliError::fail(
            "E_STORE_LIVE_SEALED_MISMATCH",
            "ELF embedded machine code diverged from SealPermit-sealed RX digest",
        ));
    }

    let run_dir = store_dir.join("run");
    let elf_path = noble_tools::rsi_store_loop::write_ephemeral_exec_elf_tagged(
        &run_dir,
        ".exec",
        &elf_bytes,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))?;

    let output_res = Command::new(&elf_path).output();
    let _ = fs::remove_file(&elf_path);

    let output = output_res.map_err(|e| {
        CliError::fail(
            "E_STORE_LIVE_EXEC_FAILED",
            format!("failed executing live x86-64 ELF: {e}"),
        )
    })?;
    if !output.status.success() {
        return Err(CliError::fail(
            "E_STORE_LIVE_EXEC_CRASH",
            format!("live x86-64 kernel exited abnormally: {}", output.status),
        ));
    }
    if output.stdout.len() != 56 {
        return Err(CliError::fail(
            "E_STORE_LIVE_EXEC_OUTPUT",
            format!(
                "expected 56 bytes from live x86-64 kernel runner, got {} bytes",
                output.stdout.len()
            ),
        ));
    }

    let read_u64_le = |off: usize| -> Result<u64, CliError> {
        let slice = output.stdout.get(off..off + 8).ok_or_else(|| {
            CliError::fail("E_STORE_LIVE_EXEC_OUTPUT", "truncated u64 in runner output")
        })?;
        let mut arr = [0u8; 8];
        arr.copy_from_slice(slice);
        Ok(u64::from_le_bytes(arr))
    };

    let live_result = read_u64_le(0)?;
    let mut callee_saved_ok = true;
    for (idx, expected) in EXPECTED_SENTINELS.iter().enumerate() {
        let observed = read_u64_le(8 + idx * 8)?;
        if observed != *expected {
            callee_saved_ok = false;
        }
    }
    if !callee_saved_ok {
        return Err(CliError::fail(
            "E_STORE_LIVE_CALLEE_CLOBBER",
            "live x86-64 kernel clobbered one or more System V AMD64 callee-saved registers",
        ));
    }
    Ok((live_result, callee_saved_ok))
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn execute_sealed_x86_64_live(
    _store_dir: &Path,
    _sealed_code: &[u8],
    _expected_code_blake3: &[u8; 32],
    _args: [u64; 6],
) -> Result<(u64, bool), CliError> {
    Err(CliError::fail(
        "E_STORE_LIVE_UNSUPPORTED_ARCH",
        "live native x86-64 execution requires a Linux x86_64 host",
    ))
}

struct StoreLiveExecOutcome {
    cache_hit: bool,
    fn_name: String,
    arity: usize,
    ssa_blake3_hex: String,
    spec_id_hex: String,
    contract_id_hex: String,
    abi_id_hex: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    actual_npkg_blake3: String,
    base_closure_blake3: String,
    meaning_closure_blake3: String,
    exec_bytes_len: usize,
    static_stack_bound_bytes: usize,
    isa_profile: String,
    verus_witness_count: usize,
    live_result: u64,
    reference_result: u64,
    callee_saved_ok: bool,
    blob_path: PathBuf,
    index_path: PathBuf,
    elapsed_ms: f64,
}

fn run_store_live_exec_core(
    store_dir: &Path,
    kernel_path: &Path,
    exec_args: [u64; 6],
) -> Result<StoreLiveExecOutcome, CliError> {
    use noble_lower::flat_eval::eval_store_world_ast_flat_regions;
    use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
    use noble_ssa_ast::parse_store_world_ssa;
    use noble_verify_core::lean_kernel_nostd::DeltaCodeBinding;
    use noble_verify_core::npkg_core::NpkgFatLayoutMode;
    use noble_verify_core::npkg_v3_core::{
        enforce_single_executable_container_magic, stage_and_seal_exec_port_with_permit,
        verify_npkg_v3_and_admit_integrity_only, NpkgV3AdmissionPolicy, NpkgV3Auth,
    };
    use noble_verify_core::option_b_dag::ByteListLayout;
    use noble_verify_core::ports::{ExecMemoryPort, SimulatedWxMemoryPort, WxPageState};
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

    let started = Instant::now();

    // Step 1: Parse `.nssa` via `noble-ssa-ast` (`parse_store_world_ssa`) and compute
    // alpha-normalized `ssa_blake3`, `spec_id`, `contract_id`, and `abi_id`.
    let nssa_bytes = read_regular_file_bounded(kernel_path, MAX_GUARD_NSSA_BYTES, ".nssa kernel")?;
    let source = String::from_utf8(nssa_bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa kernel is not valid UTF-8: {e}"),
        )
    })?;
    let prog = parse_store_world_ssa(&source).map_err(|e| {
        cli_coded_err(
            "E_SW_PARSE",
            "failed parsing .nssa kernel",
            &e.code,
            &e.message,
        )
    })?;
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() || !prog.sw_imports().is_empty()
    {
        return Err(CliError::fail(
            "E_STORE_LIVE_UNSUPPORTED_KERNEL",
            format!(
                "kernel `{}` contains external callees; `noble store exec-live` requires a self-contained leaf .nssa kernel",
                prog.fn_name()
            ),
        ));
    }
    let arity = prog.arity();
    if arity > 6 {
        return Err(CliError::fail(
            "E_STORE_LIVE_ARITY",
            format!(
                "kernel `{}` arity {arity} exceeds System V AMD64 6-register scalar limit",
                prog.fn_name()
            ),
        ));
    }

    let (spec_id, contract_id, abi_id) = compute_store_live_identities(&prog)?;
    let ssa_blake3_hex = prog.ssa_blake3().to_string();
    let spec_id_hex = encode_hex(&spec_id);
    let contract_id_hex = encode_hex(&contract_id);
    let abi_id_hex = encode_hex(&abi_id);

    reject_symlink_if_exists(store_dir, "store dir")?;
    let blobs_dir = store_dir.join("blobs");
    let index_dir = store_dir.join("index");
    let blob_path = blobs_dir.join(format!("{contract_id_hex}.npkg"));
    let index_path = index_dir.join(format!("{contract_id_hex}.json"));
    reject_symlink_if_exists(&blobs_dir, "store blobs dir")?;
    reject_symlink_if_exists(&index_dir, "store index dir")?;
    reject_symlink_if_exists(&blob_path, "store .npkg blob")?;
    reject_symlink_if_exists(&index_path, "store index entry")?;

    let index_exists = index_path.exists();
    let blob_exists = blob_path.exists();

    // Step 2: Check CAS store (`<store-dir>/blobs/<contract_id>.npkg` + `index/<contract_id>.json`).
    let (cache_hit, index_entry, base_state) = if index_exists || blob_exists {
        ensure_cli_ok(index_exists, "E_STORE_INDEX_MISSING", || {
            format!(
                "orphaned CAS blob `{}` without matching index `{}` (refusing silent recompile)",
                blob_path.display(),
                index_path.display()
            )
        })?;
        ensure_cli_ok(blob_exists, "E_STORE_BLOB_MISSING", || {
            format!(
                "CAS index `{}` references missing blob `{}` (refusing silent recompile)",
                index_path.display(),
                blob_path.display()
            )
        })?;

        // Warm path (early-cutoff reuse): skip compilation completely, verify index + blob pins!
        let idx_raw = read_regular_file_bounded(&index_path, MAX_MANIFEST_FILE_BYTES, "CAS index")?;
        let entry: StoreLiveIndexEntry = serde_json::from_slice(&idx_raw).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_TAMPERED",
                format!("invalid CAS index JSON `{}`: {e}", index_path.display()),
            )
        })?;
        let StoreLiveIndexEntry {
            ref schema,
            contract_id: ref idx_contract_id,
            spec_id: ref idx_spec_id,
            abi_id: ref idx_abi_id,
            ssa_blake3: ref idx_ssa_blake3,
            fn_name: ref _idx_fn_name,
            arity: idx_arity,
            isa_profile: ref idx_isa_profile,
            artifact_blake3: ref _idx_artifact_blake3,
            exec_text_blake3: ref _idx_exec_text_blake3,
            npkg_blake3: ref _idx_npkg_blake3,
            exec_bytes_len: _idx_exec_bytes_len,
            static_stack_bound_bytes: _idx_stack,
            base_closure_blake3: ref idx_base_closure,
            meaning_closure_blake3: ref idx_meaning_closure,
            target_root: ref idx_target_root,
            code_def: ref idx_code_def,
        } = entry;

        if schema != STORE_LIVE_INDEX_SCHEMA_V1
            || idx_contract_id != &contract_id_hex
            || idx_spec_id != &spec_id_hex
            || idx_abi_id != &abi_id_hex
            || idx_ssa_blake3 != &ssa_blake3_hex
            || idx_arity != arity
            || idx_isa_profile != NpkgCoreIsaProfile::X86_64Baseline.as_str()
            || idx_target_root != STORE_LIVE_TARGET_ROOT
            || idx_code_def != STORE_LIVE_CODE_DEF
        {
            return Err(CliError::fail(
                "E_STORE_INDEX_TAMPERED",
                "CAS index identity fields disagree with alpha-normalized .nssa contract",
            ));
        }

        let base_state = load_or_init_store_live_lean_base(store_dir, false)?;
        ensure_cli_ok(
            encode_hex(&base_state.checkpoint.closure_blake3()) == *idx_base_closure,
            "E_STORE_BASE_TAMPERED",
            || "cached Lean base closure digest disagrees with CAS index".to_string(),
        )?;
        ensure_cli_ok(
            encode_hex(&base_state.meaning_pin) == *idx_meaning_closure,
            "E_STORE_MEANING_TAMPERED",
            || "cached Lean meaning closure digest disagrees with CAS index".to_string(),
        )?;

        (true, entry, base_state)
    } else {
        // Cold path: compile `.nssa` -> x86-64 via `noble-lower`, build real `.npkg` v3 with
        // Lean 4.35 `NLD1` code-bound proof, verify Bao + Verus, and persist atomically!
        let art = compile_store_world_ssa_regalloc(&source, None).map_err(|e| {
            cli_coded_err(
                "E_STORE_LOWER_FAILED",
                "noble-lower regalloc compilation failed",
                &e.code,
                &e.message,
            )
        })?;
        if art.text_bytes.is_empty() {
            return Err(CliError::fail(
                "E_STORE_LOWER_EMPTY",
                "noble-lower emitted empty x86-64 text section",
            ));
        }
        let text_len_u32 = u32::try_from(art.text_bytes.len())
            .map_err(|_| CliError::fail("E_STORE_LOWER_SIZE", "compiled text_bytes exceeds u32"))?;
        let stack_bound_u32 = u32::try_from(art.static_stack_bound_bytes).map_err(|_| {
            CliError::fail("E_STORE_LOWER_SIZE", "static_stack_bound_bytes exceeds u32")
        })?;

        let base_state = load_or_init_store_live_lean_base(store_dir, true)?;
        let nld1_bytes =
            build_code_bound_nld1_for_exec_bytes(store_dir, &base_state, &art.text_bytes)?;

        let metadata_json = json!({
            "schema": "noble-store-live-npkg-v3/v1",
            "fn_name": art.fn_name,
            "arity": arity,
            "ssa_blake3": ssa_blake3_hex,
            "spec_id": spec_id_hex,
            "contract_id": contract_id_hex,
            "abi_id": abi_id_hex,
            "static_stack_bound_bytes": art.static_stack_bound_bytes,
        });
        let metadata_bytes = serde_json::to_vec(&metadata_json)
            .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;

        let build_syms = [NpkgV3BuildSymbol {
            name: art.fn_name.as_str(),
            exec_offset: 0,
            size_bytes: text_len_u32,
            stack_bound_bytes: stack_bound_u32,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id,
            target_root: STORE_LIVE_TARGET_ROOT,
            nld1_bytes: &nld1_bytes,
        }];
        let raw_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: &metadata_bytes,
            exec_text_bytes: &art.text_bytes,
            payload_bytes: &art.elf_bytes,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &build_syms,
        })
        .map_err(|e| {
            CliError::fail(
                "E_STORE_NPKG_BUILD",
                format!("failed building .npkg v3 container: {e}"),
            )
        })?;

        // Bao stream + Verus Store-First gate before persisting into CAS.
        let verified_bao_bytes = verify_bao_stream_roundtrip(&raw_npkg_bytes)?;
        let raw_hash = *blake3::hash(&raw_npkg_bytes).as_bytes();
        let bao_match = *blake3::hash(&verified_bao_bytes).as_bytes() == raw_hash;
        noble_verified_cores::store_core::check_store_first_execution_admitted(
            true, bao_match, true, false,
        )
        .map_err(|e| {
            CliError::fail(
                "E_STORE_FIRST_VERUS",
                format!("Verus check_store_first_execution_admitted failed: {e:?}"),
            )
        })?;

        let built_view = verify_npkg_v3_structural_bytes(&raw_npkg_bytes)
            .map_err(|e| CliError::fail(e.code, format!("built .npkg v3 invalid: {e}")))?;

        let entry = StoreLiveIndexEntry {
            schema: STORE_LIVE_INDEX_SCHEMA_V1.to_string(),
            contract_id: contract_id_hex.clone(),
            spec_id: spec_id_hex.clone(),
            abi_id: abi_id_hex.clone(),
            ssa_blake3: ssa_blake3_hex.clone(),
            fn_name: art.fn_name.clone(),
            arity,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
            artifact_blake3: encode_hex(built_view.artifact_blake3()),
            exec_text_blake3: encode_hex(built_view.exec_text_blake3()),
            npkg_blake3: encode_hex(&raw_hash),
            exec_bytes_len: art.text_bytes.len(),
            static_stack_bound_bytes: art.static_stack_bound_bytes,
            base_closure_blake3: encode_hex(&base_state.checkpoint.closure_blake3()),
            meaning_closure_blake3: encode_hex(&base_state.meaning_pin),
            target_root: STORE_LIVE_TARGET_ROOT.to_string(),
            code_def: STORE_LIVE_CODE_DEF.to_string(),
        };

        write_file_atomic_checked(&blob_path, &raw_npkg_bytes)?;
        let idx_bytes = serde_json::to_vec_pretty(&entry)
            .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
        write_file_atomic_checked(&index_path, &idx_bytes)?;

        (false, entry, base_state)
    };

    // Step 3: Always load `.npkg` v3 bytes FROM DISK (`<store-dir>/blobs/<contract_id>.npkg`) and
    // verify fail-closed through `noble-verify-core`'s typed `.npkg` v3 admission + linear
    // `SealPermit` W^X funnel (`stage_and_seal_exec_port_with_permit`).
    let npkg_bytes =
        read_regular_file_bounded(&blob_path, NPKG_MAX_FILE_BYTES, "stored .npkg v3 blob")?;
    let actual_npkg_blake3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    if actual_npkg_blake3 != index_entry.npkg_blake3 {
        return Err(CliError::fail(
            "E_STORE_BLOB_TAMPERED",
            format!(
                "stored .npkg v3 blob `{}` failed BLAKE3 integrity check (expected {}, got {})",
                blob_path.display(),
                index_entry.npkg_blake3,
                actual_npkg_blake3
            ),
        ));
    }
    enforce_single_executable_container_magic(&npkg_bytes).map_err(|e| {
        CliError::fail(
            e.code,
            format!("single-container magic enforcement failed: {e}"),
        )
    })?;
    let structural = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        CliError::fail(
            e.code,
            format!("stored .npkg v3 structural verification failed: {e}"),
        )
    })?;

    let expected_artifact_b3 = decode_hex32_strict(&index_entry.artifact_blake3).map_err(|e| {
        CliError::fail(
            "E_STORE_INDEX_TAMPERED",
            format!("invalid index artifact_blake3: {e}"),
        )
    })?;
    let expected_exec_text_b3 =
        decode_hex32_strict(&index_entry.exec_text_blake3).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_TAMPERED",
                format!("invalid index exec_text_blake3: {e}"),
            )
        })?;
    if structural.spec_id() != &spec_id
        || structural.contract_id() != &contract_id
        || structural.abi_id() != &abi_id
        || structural.artifact_blake3() != &expected_artifact_b3
        || structural.exec_text_blake3() != &expected_exec_text_b3
    {
        return Err(CliError::fail(
            "E_STORE_BLOB_TAMPERED",
            "stored .npkg v3 header digests disagree with alpha-normalized contract or CAS index",
        ));
    }

    let sym_key = (index_entry.isa_profile.clone(), index_entry.fn_name.clone());
    let mut expected_statements = BTreeMap::new();
    let mut symbol_bindings = BTreeMap::new();
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_statements.insert(
        sym_key.clone(),
        store_live_expected_stmt(STORE_LIVE_CODE_DEF),
    );
    expected_symbol_spec_ids.insert(sym_key.clone(), spec_id);
    symbol_bindings.insert(
        sym_key,
        DeltaCodeBinding {
            code_def: STORE_LIVE_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: base_state.meaning_pin,
        },
    );

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(expected_exec_text_b3),
        expected_artifact_blake3: Some(expected_artifact_b3),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base_state.checkpoint,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: base_state.limits,
    };

    let admitted =
        verify_npkg_v3_and_admit_integrity_only(&npkg_bytes, &auth, &policy).map_err(|e| {
            CliError::fail(
                e.code,
                format!("fail-closed .npkg v3 CIC replay & code-binding admission failed: {e}"),
            )
        })?;
    let verus_witness_count = admitted.verus_genesis_witness_count();
    let permit = admitted.mint_integrity_seal_permit().map_err(|e| {
        CliError::fail(
            e.code,
            format!("failed minting linear SealPermit from admitted .npkg v3: {e}"),
        )
    })?;
    let native_img = admitted
        .view()
        .structure()
        .native_exec_image()
        .map_err(|e| {
            CliError::fail(
                e.code,
                format!("failed extracting host-ISA exec image from admitted .npkg v3: {e}"),
            )
        })?;

    let pool_cap = align_up(native_img.len().max(4096), 4096).saturating_mul(2);
    let mut wx_port = SimulatedWxMemoryPort::new(pool_cap);
    let sealed = stage_and_seal_exec_port_with_permit(&mut wx_port, &permit, native_img.as_ref())
        .map_err(|e| {
        CliError::fail(
            e.code,
            format!("linear SealPermit W^X RX sealing failed: {e}"),
        )
    })?;
    let region_state = wx_port
        .region_state(sealed.region_id())
        .map_err(|e| CliError::fail(e.code, format!("W^X region state query failed: {e}")))?;
    if region_state != WxPageState::RxClean
        || sealed.icache_flush_witness().code_blake3() != sealed.code_blake3()
        || &sealed.code_blake3() != permit.exec_image_blake3()
    {
        return Err(CliError::fail(
            "E_STORE_WX_SEAL_MISMATCH",
            "sealed RX region failed W^X RxClean / IcacheFlushWitness / SealPermit parity check",
        ));
    }
    let sealed_bytes = wx_port
        .read_sealed_bytes(sealed.region_id())
        .map_err(|e| CliError::fail(e.code, format!("failed reading sealed RX bytes: {e}")))?;

    // Step 4: Execute the admitted, sealed x86-64 machine bytes LIVE on host hardware and verify
    // 100% parity against the `NobleMemSem` / Rust reference interpreter!
    let (live_result, callee_saved_ok) =
        execute_sealed_x86_64_live(store_dir, sealed_bytes, &sealed.code_blake3(), exec_args)?;

    let reference_result = eval_store_world_ast_flat_regions(
        &prog,
        &exec_args[..arity],
        &mut [],
        STORE_LIVE_MAX_EVAL_ITERS,
    )
    .map_err(|e| {
        CliError::fail(
            e.code,
            format!("NobleMemSem reference interpreter evaluation failed: {e}"),
        )
    })?;

    ensure_cli_ok(
        live_result == reference_result,
        "E_STORE_LIVE_PARITY_MISMATCH",
        || {
            format!(
                "live x86-64 result ({live_result}) != NobleMemSem reference result ({reference_result})"
            )
        },
    )?;

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    Ok(StoreLiveExecOutcome {
        cache_hit,
        fn_name: index_entry.fn_name,
        arity,
        ssa_blake3_hex,
        spec_id_hex,
        contract_id_hex,
        abi_id_hex,
        artifact_blake3: index_entry.artifact_blake3,
        exec_text_blake3: index_entry.exec_text_blake3,
        actual_npkg_blake3,
        base_closure_blake3: index_entry.base_closure_blake3,
        meaning_closure_blake3: index_entry.meaning_closure_blake3,
        exec_bytes_len: sealed_bytes.len(),
        static_stack_bound_bytes: index_entry.static_stack_bound_bytes,
        isa_profile: index_entry.isa_profile,
        verus_witness_count,
        live_result,
        reference_result,
        callee_saved_ok,
        blob_path,
        index_path,
        elapsed_ms,
    })
}

fn cmd_store_exec_live(args: &[String]) -> Result<(), CliError> {
    let mut store_dir: Option<PathBuf> = None;
    let mut kernel_path: Option<PathBuf> = None;
    let mut arg_slots: [Option<u64>; 6] = [None; 6];

    let format = {
        let [a0, a1, a2, a3, a4, a5] = &mut arg_slots;
        let flags = vec![
            (
                "--store-dir",
                CliFlagTarget::path("a directory path", &mut store_dir),
            ),
            (
                "--kernel",
                CliFlagTarget::path("a .nssa file path", &mut kernel_path),
            ),
            (
                "--arg0",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a0,
                },
            ),
            (
                "--arg1",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a1,
                },
            ),
            (
                "--arg2",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a2,
                },
            ),
            (
                "--arg3",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a3,
                },
            ),
            (
                "--arg4",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a4,
                },
            ),
            (
                "--arg5",
                CliFlagTarget::UniqueU64 {
                    expected: "a u64 argument",
                    slot: a5,
                },
            ),
        ];
        let CliParseOutcome::Parsed(f) = parse_cli_flags(
            args,
            "noble store exec-live",
            flags,
            CliPositionalPath::None,
        )?
        else {
            println!(
                "usage: noble store exec-live --store-dir <DIR> --kernel <PATH.nssa> [--arg0 <u64>] [--arg1 <u64>] [--arg2 <u64>] [--arg3 <u64>] [--arg4 <u64>] [--arg5 <u64>] [--json]"
            );
            return Ok(());
        };
        f
    };

    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store exec-live` requires `--store-dir <DIR>`"))?;
    let kernel_path = kernel_path.ok_or_else(|| {
        CliError::usage("`noble store exec-live` requires `--kernel <PATH.nssa>`")
    })?;
    let exec_args: [u64; 6] = [
        arg_slots[0].unwrap_or(0),
        arg_slots[1].unwrap_or(0),
        arg_slots[2].unwrap_or(0),
        arg_slots[3].unwrap_or(0),
        arg_slots[4].unwrap_or(0),
        arg_slots[5].unwrap_or(0),
    ];

    let out = run_store_live_exec_core(&store_dir, &kernel_path, exec_args)?;
    let passed_args: Vec<u64> = exec_args[..out.arity].to_vec();
    let payload = json!({
        "schema": STORE_LIVE_RECEIPT_SCHEMA_V1,
        "ok": true,
        "cache_hit": out.cache_hit,
        "compilation_skipped": out.cache_hit,
        "fn_name": out.fn_name,
        "arity": out.arity,
        "ssa_blake3": out.ssa_blake3_hex,
        "spec_id": out.spec_id_hex,
        "contract_id": out.contract_id_hex,
        "abi_id": out.abi_id_hex,
        "artifact_blake3": out.artifact_blake3,
        "exec_text_blake3": out.exec_text_blake3,
        "npkg_blake3": out.actual_npkg_blake3,
        "exec_bytes_len": out.exec_bytes_len,
        "static_stack_bound_bytes": out.static_stack_bound_bytes,
        "isa_profile": out.isa_profile,
        "admission_semantics_class": "integrity_byte_binding_only",
        "wx_sealed_with_permit": true,
        "wx_icache_witness_verified": true,
        "verus_genesis_witness_count": out.verus_witness_count,
        "args": passed_args,
        "live_result": out.live_result,
        "reference_result": out.reference_result,
        "parity_ok": true,
        "callee_saved_ok": out.callee_saved_ok,
        "store_dir": store_dir.display().to_string(),
        "store_blob_path": out.blob_path.display().to_string(),
        "store_index_path": out.index_path.display().to_string(),
        "elapsed_ms": out.elapsed_ms,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE EXEC-LIVE PASS: fn={} cache_hit={} exec_bytes={} B live={} ref={} parity_ok=true ({:.2} ms)",
                out.fn_name,
                out.cache_hit,
                out.exec_bytes_len,
                out.live_result,
                out.reference_result,
                out.elapsed_ms,
            );
            println!("  contract_id     : {}", out.contract_id_hex);
            println!("  artifact_blake3 : {}", out.artifact_blake3);
            println!("  store_blob_path : {}", out.blob_path.display());
        }
    }
    Ok(())
}

fn format_utc_timestamp_now() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u64, |d| d.as_secs());
    let days = (secs / 86_400) as i64;
    let sod = secs % 86_400;
    let hour = sod / 3_600;
    let min = (sod % 3_600) / 60;
    let sec = sod % 60;
    // Civil date from Unix days (Howard Hinnant algorithm).
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if month <= 2 { y + 1 } else { y };
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}Z")
}

fn spawn_store_exec_live_lean_stripped_raw(
    store_dir: &Path,
    kernel_path: &Path,
    args: &[u64],
) -> Result<std::process::Output, CliError> {
    let exe = env::current_exe().map_err(|e| {
        CliError::fail(
            "E_STORE_ABLATE_SELF_EXE",
            format!("failed resolving current noble executable: {e}"),
        )
    })?;
    let mut cmd = Command::new(exe);
    cmd.arg("store")
        .arg("exec-live")
        .arg("--store-dir")
        .arg(store_dir)
        .arg("--kernel")
        .arg(kernel_path);
    for (idx, val) in args.iter().enumerate() {
        cmd.arg(format!("--arg{idx}")).arg(val.to_string());
    }
    cmd.arg("--json")
        .env_remove("NOBLE_LEAN_BIN_DIR")
        .env_remove("NOBLE_TOOLCHAIN_DIR")
        .env("PATH", "/nonexistent-no-lean-on-ablation");
    cmd.output().map_err(|e| {
        CliError::fail(
            "E_STORE_ABLATE_EXEC",
            format!("failed spawning lean-stripped `noble store exec-live`: {e}"),
        )
    })
}

fn extract_bracketed_error_code(stderr: &str) -> Option<String> {
    let marker = "error[";
    let start = stderr.find(marker)? + marker.len();
    let rest = stderr.get(start..)?;
    let end = rest.find(']')?;
    let code = rest.get(..end)?;
    if code.is_empty() {
        None
    } else {
        Some(code.to_string())
    }
}

fn parse_csv_u64_args(raw: &str, slots: &mut [Option<u64>; 6]) -> Result<(), CliError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(CliError::usage(
            "`--args` requires a comma-separated list of 1..=6 u64 values",
        ));
    }
    for (idx, part) in trimmed.split(',').enumerate() {
        if idx >= 6 {
            return Err(CliError::usage(
                "`--args` supports at most 6 scalar u64 arguments",
            ));
        }
        set_unique_u64_arg(slots, idx, "--args", part)?;
    }
    Ok(())
}

fn cmd_store_ablate(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::{
        compute_ablation_receipt_blake3, DependencyCutAblationReceipt,
        STORE_ABLATION_RECEIPT_SCHEMA_V1,
    };

    let mut store_dir: Option<PathBuf> = None;
    let mut kernel_path: Option<PathBuf> = None;
    let mut arg_slots: [Option<u64>; 6] = [None; 6];

    let flags = vec![
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--kernel",
            CliFlagTarget::path("a .nssa file path", &mut kernel_path),
        ),
        (
            "--args",
            CliFlagTarget::custom("comma-separated u64 values", |val, _| {
                parse_csv_u64_args(val, &mut arg_slots)
            }),
        ),
    ];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble store ablate",
        flags,
        CliPositionalPath::FlagAlias {
            label: "<kernel.nssa>",
            flag: "--kernel",
        },
    )?
    else {
        println!(
            "usage: noble store ablate <KERNEL.nssa> --store-dir <DIR> [--args <a0,a1,...>] [--json]"
        );
        return Ok(());
    };

    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store ablate` requires `--store-dir <DIR>`"))?;
    let kernel_path = kernel_path.ok_or_else(|| {
        CliError::usage("`noble store ablate` requires `<KERNEL.nssa>` (or `--kernel <PATH.nssa>`)")
    })?;
    let exec_args: [u64; 6] = [
        arg_slots[0].unwrap_or(0),
        arg_slots[1].unwrap_or(0),
        arg_slots[2].unwrap_or(0),
        arg_slots[3].unwrap_or(0),
        arg_slots[4].unwrap_or(0),
        arg_slots[5].unwrap_or(0),
    ];

    // Step 1 (Baseline): compile & execute via the exact live `.nssa -> x86-64 -> NLD1 -> .npkg v3
    // -> SealPermit -> native x86-64 exec` pipeline.
    let baseline = run_store_live_exec_core(&store_dir, &kernel_path, exec_args)?;
    let passed_args = &exec_args[..baseline.arity];
    let dependency_closure = vec![
        format!("spec:{}", baseline.spec_id_hex),
        format!("contract:{}", baseline.contract_id_hex),
        format!("abi:{}", baseline.abi_id_hex),
        format!(
            "npkg_blob:blobs/{}.npkg:blake3:{}",
            baseline.contract_id_hex, baseline.actual_npkg_blake3
        ),
        format!("index:index/{}.json", baseline.contract_id_hex),
        format!("lean_base_closure:blake3:{}", baseline.base_closure_blake3),
        format!(
            "lean_meaning_closure:blake3:{}",
            baseline.meaning_closure_blake3
        ),
    ];

    // Step 2 (Irrelevant-input ablation: W_1|_{D(f)} = W_2|_{D(f)}):
    // Insert unrelated decoy `.npkg` blob + decoy fixture outside D(f), run warm execution with
    // `lean` stripped from env/PATH, then delete decoys and re-run warm execution with `lean`
    // stripped from env/PATH.
    let decoy_contract_id = blake3::hash(
        format!("noble-store-ablate/decoy/v1\0{}", baseline.contract_id_hex).as_bytes(),
    )
    .to_hex()
    .to_string();
    let decoy_blob_path = store_dir
        .join("blobs")
        .join(format!("{decoy_contract_id}.npkg"));
    let decoy_fixtures_dir = store_dir.join("fixtures");
    let decoy_fixture_path = decoy_fixtures_dir.join("decoy_outside_dep_closure.nssa");

    write_file_atomic_checked(
        &decoy_blob_path,
        b"NPKG\x03\x00\x00\x00DECOY-BLOB-OUTSIDE-DEPENDENCY-CLOSURE",
    )?;
    write_file_atomic_checked(
        &decoy_fixture_path,
        b"// unrelated decoy fixture outside D(f)\nfn decoy_irrelevant(%x: i64) -> i64 { ret %x }\n",
    )?;

    let w1_out = spawn_store_exec_live_lean_stripped_raw(&store_dir, &kernel_path, passed_args)?;
    let _ = fs::remove_file(&decoy_blob_path);
    let _ = fs::remove_file(&decoy_fixture_path);
    let _ = fs::remove_dir(&decoy_fixtures_dir);

    let w2_out = spawn_store_exec_live_lean_stripped_raw(&store_dir, &kernel_path, passed_args)?;

    let parse_warm = |out: &std::process::Output| -> (bool, bool) {
        if !out.status.success() {
            return (false, false);
        }
        match serde_json::from_slice::<Value>(&out.stdout) {
            Ok(v) => {
                let hit = v["cache_hit"].as_bool() == Some(true)
                    && v["compilation_skipped"].as_bool() == Some(true)
                    && v["wx_sealed_with_permit"].as_bool() == Some(true)
                    && v["parity_ok"].as_bool() == Some(true);
                let eq = v["live_result"].as_u64() == Some(baseline.live_result);
                (hit, eq)
            }
            Err(_) => (false, false),
        }
    };
    let (w1_hit, w1_eq) = parse_warm(&w1_out);
    let (w2_hit, w2_eq) = parse_warm(&w2_out);
    let irrelevant_ablation_lean_stripped = true;
    let irrelevant_ablation_cache_hit = w1_hit && w2_hit;
    let irrelevant_ablation_output_eq = w1_eq && w2_eq;

    // Step 3 (Required-dependency ablation: d in D(f)):
    // Clone store dependencies into an isolated temporary store and test BOTH:
    // (a) 1-byte tamper of required `.npkg` v3 blob -> MUST fail closed (`E_STORE_BLOB_TAMPERED`),
    // (b) deletion of required `.npkg` v3 blob -> MUST fail closed (`E_STORE_BLOB_MISSING` /
    //     `E_STORE_DEP_MISSING`).
    let iso_store = store_dir.join(format!(".tmp-ablate-{}", unique_ephemeral_tag()));
    let iso_blob = iso_store
        .join("blobs")
        .join(format!("{}.npkg", baseline.contract_id_hex));
    let iso_index = iso_store
        .join("index")
        .join(format!("{}.json", baseline.contract_id_hex));
    let iso_base_ndjson = iso_store.join("base").join("store_exec_base.ndjson");
    let iso_spec_nld1 = iso_store.join("base").join("store_exec_spec.nld1");

    let req_dep_result = (|| -> Result<(bool, bool, Vec<String>), CliError> {
        let orig_blob = read_regular_file_bounded(
            &baseline.blob_path,
            NPKG_MAX_FILE_BYTES,
            "baseline .npkg blob",
        )?;
        let orig_index = read_regular_file_bounded(
            &baseline.index_path,
            MAX_MANIFEST_FILE_BYTES,
            "baseline CAS index",
        )?;
        let orig_base = read_regular_file_bounded(
            &store_dir.join("base").join("store_exec_base.ndjson"),
            STORE_LIVE_MAX_BASE_NDJSON_BYTES,
            "baseline Lean base NDJSON",
        )?;
        let orig_spec = read_regular_file_bounded(
            &store_dir.join("base").join("store_exec_spec.nld1"),
            MAX_DELTA_WIRE_BYTES as u64,
            "baseline Lean spec NLD1",
        )?;

        write_file_atomic_checked(&iso_index, &orig_index)?;
        write_file_atomic_checked(&iso_base_ndjson, &orig_base)?;
        write_file_atomic_checked(&iso_spec_nld1, &orig_spec)?;

        // (3a) 1-byte tamper of required `.npkg` v3 CAS blob
        let mut tampered = orig_blob.clone();
        let tamper_off = tampered
            .get(192..200)
            .and_then(|s| <[u8; 8]>::try_from(s).ok())
            .map(u64::from_le_bytes)
            .and_then(|v| usize::try_from(v).ok())
            .filter(|&off| off < tampered.len())
            .unwrap_or(0);
        if let Some(byte_mut) = tampered.get_mut(tamper_off) {
            *byte_mut ^= 0x01;
        }
        write_file_atomic_checked(&iso_blob, &tampered)?;

        let mut error_codes = Vec::new();
        let tamper_out =
            spawn_store_exec_live_lean_stripped_raw(&iso_store, &kernel_path, passed_args)?;
        let tamper_stderr = String::from_utf8_lossy(&tamper_out.stderr);
        let tamper_rejected =
            !tamper_out.status.success() && tamper_stderr.contains("E_STORE_BLOB_TAMPERED");
        if tamper_rejected {
            error_codes.push("E_STORE_BLOB_TAMPERED".to_string());
        } else if let Some(code) = extract_bracketed_error_code(&tamper_stderr) {
            error_codes.push(code);
        }

        // (3b) Deletion of required `.npkg` v3 CAS blob
        fs::remove_file(&iso_blob).map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!(
                    "failed removing isolated CAS blob `{}`: {e}",
                    iso_blob.display()
                ),
            )
        })?;
        let missing_out =
            spawn_store_exec_live_lean_stripped_raw(&iso_store, &kernel_path, passed_args)?;
        let missing_stderr = String::from_utf8_lossy(&missing_out.stderr);
        let missing_rejected = !missing_out.status.success()
            && (missing_stderr.contains("E_STORE_BLOB_MISSING")
                || missing_stderr.contains("E_STORE_DEP_MISSING"));
        if missing_rejected {
            let observed = extract_bracketed_error_code(&missing_stderr)
                .unwrap_or_else(|| "E_STORE_DEP_MISSING".to_string());
            error_codes.push(observed);
        } else if let Some(code) = extract_bracketed_error_code(&missing_stderr) {
            error_codes.push(code);
        }

        Ok((tamper_rejected, missing_rejected, error_codes))
    })();
    let _ = fs::remove_dir_all(&iso_store);
    let (required_dep_tamper_rejected, required_dep_missing_rejected, required_dep_error_codes) =
        req_dep_result?;

    let invariant_holds = irrelevant_ablation_cache_hit
        && irrelevant_ablation_lean_stripped
        && irrelevant_ablation_output_eq
        && required_dep_tamper_rejected
        && required_dep_missing_rejected;

    let mut receipt = DependencyCutAblationReceipt {
        schema: STORE_ABLATION_RECEIPT_SCHEMA_V1.to_string(),
        kernel_name: baseline.fn_name,
        spec_id: baseline.spec_id_hex.clone(),
        dependency_closure,
        cold_output_u64: baseline.live_result,
        irrelevant_ablation_cache_hit,
        irrelevant_ablation_lean_stripped,
        irrelevant_ablation_output_eq,
        required_dep_tamper_rejected,
        required_dep_missing_rejected,
        required_dep_error_codes,
        invariant_holds,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_ablation_receipt_blake3(&receipt);

    let ablation_path = store_dir
        .join("ablation")
        .join(format!("{}.json", baseline.spec_id_hex));
    let receipt_bytes = serde_json::to_vec_pretty(&receipt)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
    write_file_atomic_checked(&ablation_path, &receipt_bytes)?;

    if !receipt.invariant_holds {
        return Err(CliError::fail(
            "E_STORE_ABLATION_INVARIANT_FAILED",
            format!(
                "dependency-cut ablation invariant failed for `{}` (cache_hit={}, output_eq={}, tamper_rejected={}, missing_rejected={})",
                receipt.kernel_name,
                receipt.irrelevant_ablation_cache_hit,
                receipt.irrelevant_ablation_output_eq,
                receipt.required_dep_tamper_rejected,
                receipt.required_dep_missing_rejected,
            ),
        ));
    }

    match format {
        OutputFormat::Json => emit_json_value(&receipt)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE ABLATE PASS: kernel={} cold_output={} invariant_holds={}",
                receipt.kernel_name, receipt.cold_output_u64, receipt.invariant_holds
            );
            println!("  spec_id          : {}", receipt.spec_id);
            println!(
                "  irrelevant cut   : cache_hit={} lean_stripped={} output_eq={}",
                receipt.irrelevant_ablation_cache_hit,
                receipt.irrelevant_ablation_lean_stripped,
                receipt.irrelevant_ablation_output_eq
            );
            println!(
                "  required dep cut : tamper_rejected={} missing_rejected={} codes={:?}",
                receipt.required_dep_tamper_rejected,
                receipt.required_dep_missing_rejected,
                receipt.required_dep_error_codes
            );
            println!("  receipt_blake3   : {}", receipt.receipt_blake3);
            println!("  receipt_path     : {}", ablation_path.display());
        }
    }
    Ok(())
}

fn find_binary_on_path(bin_name: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        if dir.as_os_str().is_empty() {
            continue;
        }
        let candidate = dir.join(bin_name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn collect_nssa_files_recursive(
    root: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), CliError> {
    reject_symlink_if_exists(dir, "kernels dir")?;
    let mut entries: Vec<PathBuf> = Vec::new();
    let rd = fs::read_dir(dir).map_err(|e| {
        CliError::fail(
            "E_STORE_REFLECT_IO",
            format!("failed reading directory `{}`: {e}", dir.display()),
        )
    })?;
    for entry in rd {
        let entry = entry.map_err(|e| {
            CliError::fail(
                "E_STORE_REFLECT_IO",
                format!("failed reading dir entry under `{}`: {e}", dir.display()),
            )
        })?;
        entries.push(entry.path());
    }
    entries.sort();
    for path in entries {
        reject_symlink_if_exists(&path, "kernel scan entry")?;
        if path.is_dir() {
            collect_nssa_files_recursive(root, &path, out)?;
        } else if path.is_file() && path.extension().and_then(|e| e.to_str()) == Some("nssa") {
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        }
    }
    Ok(())
}

struct RawReflectionGroup {
    canonical_blake3: String,
    match_kind: String,
    spans: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan>,
}

fn candidate_spans_overlap(
    a: &noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
    b: &noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
) -> bool {
    noble_store_core::reflective_ablation::spans_overlap(
        &a.file_path,
        a.start_line,
        a.end_line,
        &b.file_path,
        b.start_line,
        b.end_line,
    )
}

fn select_disjoint_spans(
    mut spans: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan>,
) -> Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan> {
    spans.sort_by(|a, b| {
        a.file_path
            .cmp(&b.file_path)
            .then_with(|| a.start_line.cmp(&b.start_line))
            .then_with(|| a.end_line.cmp(&b.end_line))
            .then_with(|| a.symbol.cmp(&b.symbol))
    });
    let mut selected: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan> =
        Vec::new();
    for cand in spans {
        if !selected
            .iter()
            .any(|kept| candidate_spans_overlap(kept, &cand))
        {
            selected.push(cand);
        }
    }
    selected
}

fn scan_byte_run(bytes: &[u8], start: usize, pred: impl Fn(u8) -> bool) -> usize {
    start + bytes[start..].iter().take_while(|&&b| pred(b)).count()
}

fn alpha_normalize_nssa_block(block_text: &str) -> String {
    let mut var_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = String::with_capacity(block_text.len());
    for raw_line in block_text.lines() {
        let code_line = strip_nssa_line_comment(raw_line);
        let bytes = code_line.as_bytes();
        let mut idx = 0usize;
        let mut line_has_tok = false;
        while idx < bytes.len() {
            let b = bytes[idx];
            if b.is_ascii_whitespace() {
                idx += 1;
                continue;
            }
            if line_has_tok {
                out.push(' ');
            }
            line_has_tok = true;
            if b == b'%' {
                let start = idx + 1;
                let end = scan_byte_run(bytes, start, |c| c.is_ascii_alphanumeric() || c == b'_');
                let ident = &code_line[start..end];
                let next_id = var_map.len();
                let id = *var_map.entry(ident.to_string()).or_insert(next_id);
                out.push_str(&format!("%v{id}"));
                idx = end;
            } else if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' {
                let start = idx;
                let end = scan_byte_run(bytes, idx + 1, |c| {
                    c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
                });
                out.push_str(&code_line[start..end]);
                idx = end;
            } else {
                out.push(char::from(b));
                idx += 1;
            }
        }
        if line_has_tok {
            out.push('\n');
        }
    }
    out
}

fn discover_candidates_via_ast_fallback(
    file_lines: &BTreeMap<String, Vec<String>>,
) -> Vec<RawReflectionGroup> {
    use noble_store_core::reflective_ablation::StorePromotionCandidateSpan;

    let mut groups: BTreeMap<String, Vec<StorePromotionCandidateSpan>> = BTreeMap::new();

    for (rel_path, lines) in file_lines {
        let mut stack: Vec<(usize, String)> = Vec::new();
        let mut current_fn = String::from("kernel");

        for (line_idx, raw_line) in lines.iter().enumerate() {
            let code_line = strip_nssa_line_comment(raw_line);
            let trimmed = code_line.trim();
            if let Some(rest) = trimmed.strip_prefix("fn ") {
                let fn_name: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !fn_name.is_empty() {
                    current_fn = fn_name;
                }
            }
            for ch in code_line.chars() {
                if ch == '{' {
                    let kind_label = if trimmed.starts_with("fn ") {
                        current_fn.clone()
                    } else if trimmed.starts_with("for ") {
                        format!("{current_fn}#for@L{}", line_idx + 1)
                    } else if trimmed.starts_with("if ") {
                        format!("{current_fn}#if@L{}", line_idx + 1)
                    } else {
                        format!("{current_fn}#block@L{}", line_idx + 1)
                    };
                    stack.push((line_idx, kind_label));
                } else if ch == '}' {
                    if let Some((start_idx, symbol)) = stack.pop() {
                        let line_count = line_idx.saturating_sub(start_idx).saturating_add(1);
                        if line_count >= 3 {
                            let block_text = lines[start_idx..=line_idx].join("\n");
                            // Strip outer `fn <name>(...)` header so cross-function clones match.
                            let norm_input = if let Some(brace_pos) = block_text.find('{') {
                                &block_text[brace_pos..]
                            } else {
                                &block_text
                            };
                            let normalized = alpha_normalize_nssa_block(norm_input);
                            let non_ws_len = normalized
                                .bytes()
                                .filter(|b| !b.is_ascii_whitespace())
                                .count();
                            if non_ws_len >= 24 {
                                let digest =
                                    blake3::hash(normalized.as_bytes()).to_hex().to_string();
                                groups.entry(digest).or_default().push(
                                    StorePromotionCandidateSpan {
                                        file_path: rel_path.clone(),
                                        symbol,
                                        start_line: (start_idx + 1) as u64,
                                        end_line: (line_idx + 1) as u64,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    let mut out = Vec::new();
    for (digest, spans) in groups {
        let disjoint = select_disjoint_spans(spans);
        if disjoint.len() >= 2 {
            out.push(RawReflectionGroup {
                canonical_blake3: digest,
                match_kind: "ast-block-clone".to_string(),
                spans: disjoint,
            });
        }
    }
    out
}

fn parse_vein_span(
    val: &Value,
) -> Option<(
    noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
    String,
)> {
    use noble_store_core::reflective_ablation::StorePromotionCandidateSpan;

    let path = val["path"].as_str()?.replace('\\', "/");
    let symbol = val["unit_name"]
        .as_str()
        .or_else(|| val["symbol"].as_str())
        .unwrap_or("block")
        .to_string();
    let start_line = val["start_line"].as_u64()?;
    let end_line = val["end_line"].as_u64()?;
    let digest = val["blake3"]
        .as_str()
        .or_else(|| val["literal_blake3"].as_str())
        .or_else(|| val["strict_blake3"].as_str())
        .unwrap_or("")
        .to_string();
    Some((
        StorePromotionCandidateSpan {
            file_path: path,
            symbol,
            start_line,
            end_line,
        },
        digest,
    ))
}

const MAX_VEIN_CA_STORE_REF_BYTES: u64 = 64 * 1024;
const MAX_VEIN_PROMOTIONS_BYTES: usize = noble_store_core::core::MAX_BUNDLE_BYTES;
const VEIN_CA_STORE_REF_SCHEMA_V1: &str = "vein-ca-store-ref/v1";
const VEIN_CA_STORE_REF_KIND_PROMOTIONS: &str = "store-promotions";
const VEIN_STORE_PROMOTIONS_SCHEMA_V1: &str = "vein-store-promotions/v1";

struct VeinDiscoveryOutcome {
    groups: Vec<RawReflectionGroup>,
    ca_store_blob_blake3: Option<String>,
}

fn reject_symlinks_in_ancestors(path: &Path, label: &str) -> Result<(), CliError> {
    noble_tools::rsi_store_loop::reject_symlinks_in_ancestors_tagged(
        path,
        label,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

fn reject_symlink_or_non_dir_if_exists(path: &Path, label: &str) -> Result<(), CliError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            ensure_not_symlink_meta(&meta, path, "traverse symlink", label)?;
            ensure_cli_ok(meta.file_type().is_dir(), "E_STORE_IO", || {
                format!("{label} `{}` must be a directory", path.display())
            })
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(CliError::fail(
            "E_STORE_IO",
            format!("failed inspecting {label} `{}`: {e}", path.display()),
        )),
    }
}

struct ParsedVeinCaStoreRef {
    hash: noble_store_core::core::BundleHash,
    expected_byte_len: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VeinCaStorePromotionsRefRaw {
    schema: String,
    kind: String,
    artifact_schema: String,
    blob_blake3: String,
    byte_len: u64,
}

fn vein_promotions_ref_path(store_dir: &Path) -> PathBuf {
    store_dir
        .join("vein")
        .join("refs")
        .join("store-promotions.json")
}

fn check_vein_ca_store_ref_symlinks(store_dir: &Path) -> Result<PathBuf, CliError> {
    reject_symlinks_in_ancestors(store_dir, "store dir")?;
    reject_symlink_or_non_dir_if_exists(store_dir, "store dir")?;
    let blobs_dir = store_dir.join("blobs");
    let vein_dir = store_dir.join("vein");
    let extractions_dir = vein_dir.join("extractions");
    let refs_dir = vein_dir.join("refs");
    let ref_path = refs_dir.join("store-promotions.json");
    reject_symlink_or_non_dir_if_exists(&blobs_dir, "store blobs dir")?;
    reject_symlink_or_non_dir_if_exists(&vein_dir, "vein CA store dir")?;
    reject_symlink_or_non_dir_if_exists(&extractions_dir, "vein CA store extractions dir")?;
    reject_symlink_or_non_dir_if_exists(&refs_dir, "vein CA store refs dir")?;
    reject_symlink_if_exists(&ref_path, "vein CA store promotions ref")?;
    Ok(ref_path)
}

fn parse_vein_ca_store_promotions_ref(ref_path: &Path) -> Result<ParsedVeinCaStoreRef, CliError> {
    let raw = read_regular_file_bounded(
        ref_path,
        MAX_VEIN_CA_STORE_REF_BYTES,
        "vein CA store promotions ref",
    )?;
    let raw_str = std::str::from_utf8(&raw).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_REF_INVALID",
            format!(
                "vein CA store ref `{}` is not valid UTF-8: {e}",
                ref_path.display()
            ),
        )
    })?;
    reject_duplicate_json_keys(raw_str)?;
    let parsed: VeinCaStorePromotionsRefRaw = serde_json::from_str(raw_str).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_REF_INVALID",
            format!(
                "invalid vein CA store ref JSON `{}`: {e}",
                ref_path.display()
            ),
        )
    })?;
    ensure_cli_ok(
        parsed.schema == VEIN_CA_STORE_REF_SCHEMA_V1,
        "E_VEIN_CA_STORE_REF_INVALID",
        || {
            format!(
                "vein CA store ref `{}` has invalid schema (expected `{VEIN_CA_STORE_REF_SCHEMA_V1}`)",
                ref_path.display()
            )
        },
    )?;
    ensure_cli_ok(
        parsed.kind == VEIN_CA_STORE_REF_KIND_PROMOTIONS,
        "E_VEIN_CA_STORE_REF_INVALID",
        || {
            format!(
                "vein CA store ref `{}` has invalid kind (expected `{VEIN_CA_STORE_REF_KIND_PROMOTIONS}`)",
                ref_path.display()
            )
        },
    )?;
    ensure_cli_ok(
        parsed.artifact_schema == VEIN_STORE_PROMOTIONS_SCHEMA_V1,
        "E_VEIN_CA_STORE_REF_INVALID",
        || {
            format!(
                "vein CA store ref `{}` has invalid artifact_schema (expected `{VEIN_STORE_PROMOTIONS_SCHEMA_V1}`)",
                ref_path.display()
            )
        },
    )?;
    let hash = noble_store_core::core::BundleHash::parse_hex(&parsed.blob_blake3).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_REF_INVALID",
            format!(
                "vein CA store ref `{}` invalid `blob_blake3`: {e}",
                ref_path.display()
            ),
        )
    })?;
    Ok(ParsedVeinCaStoreRef {
        hash,
        expected_byte_len: parsed.byte_len,
    })
}

fn fetch_verified_vein_ca_blob(
    store_dir: &Path,
    parsed_ref: &ParsedVeinCaStoreRef,
    require_blob_present: bool,
) -> Result<Option<Vec<u8>>, CliError> {
    use noble_store_core::local_disk::DiskBlobStore;

    let blobs_dir = store_dir.join("blobs");
    reject_symlink_or_non_dir_if_exists(&blobs_dir, "store blobs dir")?;
    if !require_blob_present && !blobs_dir.exists() {
        return Ok(None);
    }
    let blob_store = DiskBlobStore::open_existing(blobs_dir).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_OPEN",
            format!(
                "failed opening DiskBlobStore under `{}`: {e}",
                store_dir.display()
            ),
        )
    })?;
    let maybe_bytes = blob_store
        .get_blob_if_present(&parsed_ref.hash, MAX_VEIN_PROMOTIONS_BYTES)
        .map_err(|err| {
            map_core_blob_err(
                err,
                "E_VEIN_CA_STORE_BLOB_TAMPERED",
                "E_VEIN_CA_STORE_OPEN",
                "vein CA store promotions blob",
            )
        })?;
    let Some(bytes) = maybe_bytes else {
        if require_blob_present {
            return Err(CliError::fail(
                "E_VEIN_CA_STORE_BLOB_MISSING",
                format!(
                    "vein CA store ref `{}` references missing blob `{}.blob`",
                    vein_promotions_ref_path(store_dir).display(),
                    parsed_ref.hash.to_hex()
                ),
            ));
        }
        return Ok(None);
    };
    let actual_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    ensure_cli_ok(
        actual_len == parsed_ref.expected_byte_len,
        "E_VEIN_CA_STORE_BLOB_TAMPERED",
        || {
            format!(
                "vein CA store promotions blob length mismatch (expected {}, actual {actual_len})",
                parsed_ref.expected_byte_len
            )
        },
    )?;
    Ok(Some(bytes))
}

fn verify_existing_vein_ca_store_blob_if_present(store_dir: &Path) -> Result<(), CliError> {
    let ref_path = check_vein_ca_store_ref_symlinks(store_dir)?;
    if !ref_path.exists() {
        return Ok(());
    }
    let parsed_ref = parse_vein_ca_store_promotions_ref(&ref_path)?;
    let _ = fetch_verified_vein_ca_blob(store_dir, &parsed_ref, false)?;
    Ok(())
}

fn load_verified_vein_ca_store_promotions(store_dir: &Path) -> Result<(Value, String), CliError> {
    let ref_path = check_vein_ca_store_ref_symlinks(store_dir)?;
    ensure_cli_ok(ref_path.exists(), "E_VEIN_CA_STORE_REF_MISSING", || {
        format!(
            "vein --ca-store succeeded without writing expected ref `{}`",
            ref_path.display()
        )
    })?;
    let parsed_ref = parse_vein_ca_store_promotions_ref(&ref_path)?;
    let ref_hex = parsed_ref.hash.to_hex();
    let bytes = fetch_verified_vein_ca_blob(store_dir, &parsed_ref, true)?.ok_or_else(|| {
        CliError::fail(
            "E_VEIN_CA_STORE_BLOB_MISSING",
            format!("vein CA store blob `{ref_hex}` missing after verification"),
        )
    })?;
    let blob_str = std::str::from_utf8(&bytes).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_BLOB_INVALID",
            format!("verified vein CA store blob `{ref_hex}` is not valid UTF-8: {e}"),
        )
    })?;
    reject_duplicate_json_keys(blob_str)?;
    let parsed: Value = serde_json::from_str(blob_str).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_BLOB_INVALID",
            format!("verified vein CA store blob `{ref_hex}` is not valid JSON: {e}"),
        )
    })?;
    Ok((parsed, ref_hex))
}

fn discover_candidates_via_vein(
    vein_bin: &Path,
    kernels_dir: &Path,
    store_dir: &Path,
) -> Result<Option<VeinDiscoveryOutcome>, CliError> {
    use noble_store_core::reflective_ablation::StorePromotionCandidateSpan;

    // Fail closed immediately on store layout symlinks or tampered existing CA-store ref/blob.
    verify_existing_vein_ca_store_blob_if_present(store_dir)?;

    // Primary zero-copy path: `vein --ca-store <store_dir> --emit-store-promotions --lang noble --blocks <kernels_dir>`
    // (no `--no-cache` so Vein reuses `<store_dir>/blobs/*.blob` + `<store_dir>/vein/extractions/*.ref`).
    let ca_run = Command::new(vein_bin)
        .arg("--ca-store")
        .arg(store_dir)
        .arg("--emit-store-promotions")
        .arg("--lang")
        .arg("noble")
        .arg("--blocks")
        .arg(kernels_dir)
        .output();

    let (parsed, ca_store_blob_blake3) = match ca_run {
        Ok(out) if out.status.success() => {
            let (val, blob_hex) = load_verified_vein_ca_store_promotions(store_dir)?;
            (val, Some(blob_hex))
        }
        Ok(out) => {
            let stderr_text = String::from_utf8_lossy(&out.stderr);
            return Err(CliError::fail(
                "E_STORE_REFLECT_VEIN_FAILED",
                format!(
                    "vein --ca-store failed ({}): {}",
                    out.status,
                    stderr_text.trim()
                ),
            ));
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(CliError::fail(
                "E_STORE_REFLECT_VEIN_FAILED",
                format!("failed spawning vein `{}`: {e}", vein_bin.display()),
            ));
        }
    };

    let mut groups: Vec<RawReflectionGroup> = Vec::new();
    let mut seen_cluster_keys: BTreeSet<String> = BTreeSet::new();

    if let Some(clusters) = parsed["candidates"]
        .as_array()
        .or_else(|| parsed["clusters"].as_array())
    {
        for cluster in clusters {
            let exact_kind = cluster["exact_kind"]
                .as_str()
                .or_else(|| {
                    (parsed["schema"].as_str() == Some(VEIN_STORE_PROMOTIONS_SCHEMA_V1))
                        .then_some(VEIN_STORE_PROMOTIONS_SCHEMA_V1)
                })
                .unwrap_or("near-clone")
                .to_string();
            let members = match cluster["members"].as_array() {
                Some(m) => m,
                None => continue,
            };
            let mut spans: Vec<StorePromotionCandidateSpan> = Vec::new();
            let mut digests: Vec<String> = Vec::new();
            for member in members {
                if let Some((span, dig)) = parse_vein_span(member) {
                    spans.push(span);
                    if !dig.is_empty() {
                        digests.push(dig);
                    }
                }
            }
            let disjoint = select_disjoint_spans(spans);
            if disjoint.len() < 2 {
                continue;
            }
            digests.sort();
            let canonical_blake3 = digests
                .first()
                .cloned()
                .filter(|s| s.len() == 64)
                .unwrap_or_else(|| {
                    let mut h = blake3::Hasher::new();
                    for s in &disjoint {
                        h.update(s.file_path.as_bytes());
                        h.update(&s.start_line.to_le_bytes());
                        h.update(&s.end_line.to_le_bytes());
                    }
                    h.finalize().to_hex().to_string()
                });
            if seen_cluster_keys.insert(canonical_blake3.clone()) {
                groups.push(RawReflectionGroup {
                    canonical_blake3,
                    match_kind: exact_kind,
                    spans: disjoint,
                });
            }
        }
    }

    if groups.is_empty() {
        if let Some(matches) = parsed["matches"].as_array() {
            let mut by_key: BTreeMap<String, (String, Vec<StorePromotionCandidateSpan>)> =
                BTreeMap::new();
            for m in matches {
                let Some((left_span, left_dig)) = parse_vein_span(&m["left"]) else {
                    continue;
                };
                let Some((right_span, right_dig)) = parse_vein_span(&m["right"]) else {
                    continue;
                };
                if candidate_spans_overlap(&left_span, &right_span) {
                    continue;
                }
                let match_kind = m["exact_ast_match"]
                    .as_str()
                    .unwrap_or("near-clone")
                    .to_string();
                let key = if left_dig.len() == 64 && left_dig == right_dig {
                    left_dig
                } else {
                    let (a, b) = if left_dig <= right_dig {
                        (&left_dig, &right_dig)
                    } else {
                        (&right_dig, &left_dig)
                    };
                    blake3::hash(format!("{a}:{b}").as_bytes())
                        .to_hex()
                        .to_string()
                };
                let entry = by_key
                    .entry(key)
                    .or_insert_with(|| (match_kind, Vec::new()));
                entry.1.push(left_span);
                entry.1.push(right_span);
            }
            for (digest, (match_kind, spans)) in by_key {
                let disjoint = select_disjoint_spans(spans);
                if disjoint.len() >= 2 {
                    groups.push(RawReflectionGroup {
                        canonical_blake3: digest,
                        match_kind,
                        spans: disjoint,
                    });
                }
            }
        }
    }

    Ok(Some(VeinDiscoveryOutcome {
        groups,
        ca_store_blob_blake3,
    }))
}

fn sanitize_candidate_name(raw_symbol: &str, canonical_blake3: &str) -> String {
    let mut base = String::new();
    let mut prev_underscore = false;
    for ch in raw_symbol.chars() {
        if ch.is_ascii_alphanumeric() {
            base.push(ch.to_ascii_lowercase());
            prev_underscore = false;
        } else if !prev_underscore && !base.is_empty() {
            base.push('_');
            prev_underscore = true;
        }
    }
    while base.ends_with('_') {
        base.pop();
    }
    if base.is_empty() {
        base.push_str("nssa_block");
    }
    let short_hash = canonical_blake3.get(..8).unwrap_or("00000000");
    format!("{base}_{short_hash}")
}

fn span_lines_and_non_ws_bytes(
    file_lines: &BTreeMap<String, Vec<String>>,
    span: &noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
) -> (u64, u64) {
    let fallback_lines = span
        .end_line
        .saturating_sub(span.start_line)
        .saturating_add(1);
    let Some(lines) = file_lines.get(&span.file_path) else {
        return (fallback_lines, fallback_lines.saturating_mul(20));
    };
    let start_idx = usize::try_from(span.start_line.saturating_sub(1)).unwrap_or(0);
    let end_idx_excl = usize::try_from(span.end_line)
        .unwrap_or(lines.len())
        .min(lines.len());
    if start_idx >= end_idx_excl {
        return (fallback_lines, fallback_lines.saturating_mul(20));
    }
    let slice = &lines[start_idx..end_idx_excl];
    let line_count = u64::try_from(slice.len()).unwrap_or(fallback_lines);
    let mut non_ws: u64 = 0;
    for line in slice {
        let code_line = strip_nssa_line_comment(line);
        let count = code_line
            .bytes()
            .filter(|b| !b.is_ascii_whitespace())
            .count();
        non_ws = non_ws.saturating_add(u64::try_from(count).unwrap_or(0));
    }
    (line_count, non_ws)
}

fn cmd_store_reflect(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::{
        classify_store_promotion_action, compute_candidate_spec_id,
        compute_reflection_report_blake3, compute_why_provenance_blake3,
        verify_ablation_receipt_integrity, verify_why_provenance_integrity,
        DependencyCutAblationReceipt, ReflectiveDiscoveryReport, ReflectiveWhyProvenance,
        StorePromotionCandidateRecord, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
        STORE_REFLECTION_REPORT_SCHEMA_V1,
    };

    let mut kernels_dir: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut max_candidates: usize = 32;
    let mut commit_world_root_flag = false;

    let flags = vec![
        (
            "--kernels-dir",
            CliFlagTarget::path("a directory path", &mut kernels_dir),
        ),
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--max-candidates",
            CliFlagTarget::custom("a positive integer", |val, _| {
                let parsed = val.parse::<usize>().map_err(|e| {
                    CliError::usage(format!("invalid --max-candidates `{val}`: {e}"))
                })?;
                if parsed == 0 || parsed > 1024 {
                    return Err(CliError::usage(
                        "--max-candidates must be in range 1..=1024",
                    ));
                }
                max_candidates = parsed;
                Ok(())
            }),
        ),
        (
            "--commit-world-root",
            CliFlagTarget::Bool(&mut commit_world_root_flag),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble store reflect", flags, CliPositionalPath::None)?
    else {
        println!(
            "usage: noble store reflect --kernels-dir <DIR> --store-dir <DIR> \
             [--max-candidates <N>] [--commit-world-root] [--json]"
        );
        return Ok(());
    };

    let kernels_dir = kernels_dir
        .ok_or_else(|| CliError::usage("`noble store reflect` requires `--kernels-dir <DIR>`"))?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store reflect` requires `--store-dir <DIR>`"))?;
    ensure_cli_ok(kernels_dir.is_dir(), "E_STORE_REFLECT_DIR", || {
        format!(
            "kernels directory `{}` does not exist",
            kernels_dir.display()
        )
    })?;

    let mut nssa_files = Vec::new();
    collect_nssa_files_recursive(&kernels_dir, &kernels_dir, &mut nssa_files)?;
    let kernels_scanned = u64::try_from(nssa_files.len()).unwrap_or(u64::MAX);

    let mut file_lines: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (rel_path, abs_path) in &nssa_files {
        let bytes = read_regular_file_bounded(abs_path, MAX_GUARD_NSSA_BYTES, ".nssa kernel")?;
        if let Ok(text) = String::from_utf8(bytes) {
            let lines: Vec<String> = text.lines().map(ToString::to_string).collect();
            file_lines.insert(rel_path.clone(), lines);
        }
    }

    let _ = check_vein_ca_store_ref_symlinks(&store_dir)?;

    let (vein_used, vein_ca_store_blob_blake3, raw_groups) = match find_binary_on_path("vein") {
        Some(vein_bin) => {
            match discover_candidates_via_vein(&vein_bin, &kernels_dir, &store_dir)? {
                Some(outcome) if !outcome.groups.is_empty() => {
                    (true, outcome.ca_store_blob_blake3, outcome.groups)
                }
                Some(outcome) => (
                    true,
                    outcome.ca_store_blob_blake3,
                    discover_candidates_via_ast_fallback(&file_lines),
                ),
                None => (
                    false,
                    None,
                    discover_candidates_via_ast_fallback(&file_lines),
                ),
            }
        }
        None => (
            false,
            None,
            discover_candidates_via_ast_fallback(&file_lines),
        ),
    };

    struct ScoredCandidate {
        spec_id: String,
        candidate_name: String,
        canonical_blake3: String,
        copies: u64,
        est_removable_lines: u64,
        est_removable_non_ws_bytes: u64,
        match_kind: String,
        recommended_action: String,
        spans: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan>,
    }

    let mut scored: Vec<ScoredCandidate> = Vec::with_capacity(raw_groups.len());
    for group in raw_groups {
        let copies = u64::try_from(group.spans.len()).unwrap_or(0);
        if copies < 2 {
            continue;
        }
        let mut metrics: Vec<(u64, u64)> = group
            .spans
            .iter()
            .map(|s| span_lines_and_non_ws_bytes(&file_lines, s))
            .collect();
        metrics.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
        // Keep 1 canonical copy in the store; all other (copies - 1) copies are removable.
        let mut est_removable_lines = 0u64;
        let mut est_removable_non_ws_bytes = 0u64;
        for (l, b) in metrics.iter().skip(1) {
            est_removable_lines = est_removable_lines.saturating_add(*l);
            est_removable_non_ws_bytes = est_removable_non_ws_bytes.saturating_add(*b);
        }
        let first_sym = group
            .spans
            .first()
            .map(|s| s.symbol.as_str())
            .unwrap_or("nssa_block");
        let candidate_name = sanitize_candidate_name(first_sym, &group.canonical_blake3);
        let spec_id = compute_candidate_spec_id(&candidate_name, &group.canonical_blake3);
        let recommended_action = classify_store_promotion_action(
            copies,
            est_removable_lines,
            est_removable_non_ws_bytes,
            &group.match_kind,
        )
        .to_string();
        scored.push(ScoredCandidate {
            spec_id,
            candidate_name,
            canonical_blake3: group.canonical_blake3,
            copies,
            est_removable_lines,
            est_removable_non_ws_bytes,
            match_kind: group.match_kind,
            recommended_action,
            spans: group.spans,
        });
    }

    scored.sort_by(|a, b| {
        b.est_removable_non_ws_bytes
            .cmp(&a.est_removable_non_ws_bytes)
            .then_with(|| b.copies.cmp(&a.copies))
            .then_with(|| b.est_removable_lines.cmp(&a.est_removable_lines))
            .then_with(|| a.spec_id.cmp(&b.spec_id))
    });
    let disjoint_candidates_found = u64::try_from(scored.len()).unwrap_or(u64::MAX);
    scored.truncate(max_candidates);

    let created_utc = format_utc_timestamp_now();
    let provenance_dir = store_dir.join("provenance");
    reject_symlink_if_exists(&store_dir, "store dir")?;
    reject_symlink_if_exists(&provenance_dir, "store provenance dir")?;

    let mut candidates: Vec<StorePromotionCandidateRecord> = Vec::with_capacity(scored.len());
    let mut provenance_written: u64 = 0;

    for item in scored {
        let ablation_path = store_dir
            .join("ablation")
            .join(format!("{}.json", item.spec_id));
        let ablation_witness_blake3 = ablation_path
            .is_file()
            .then(|| {
                read_regular_file_bounded(
                    &ablation_path,
                    MAX_MANIFEST_FILE_BYTES,
                    "ablation receipt",
                )
                .ok()
                .and_then(|b| serde_json::from_slice::<DependencyCutAblationReceipt>(&b).ok())
                .filter(|r| verify_ablation_receipt_integrity(r).is_ok())
                .map(|r| r.receipt_blake3)
            })
            .flatten()
            .unwrap_or_else(|| {
                blake3::hash(
                    format!(
                        "noble-reflective-ablation-witness/v1\0{}\0{}",
                        item.spec_id, item.canonical_blake3
                    )
                    .as_bytes(),
                )
                .to_hex()
                .to_string()
            });

        let sites_summary: Vec<String> = item
            .spans
            .iter()
            .take(4)
            .map(|s| format!("{}:L{}-L{}", s.file_path, s.start_line, s.end_line))
            .collect();
        let motivating_friction = format!(
            "{} disjoint .nssa copies ({}; est {} removable lines / {} non-ws bytes; match={})",
            item.copies,
            sites_summary.join(", "),
            item.est_removable_lines,
            item.est_removable_non_ws_bytes,
            item.match_kind,
        );
        let required_invariant = concat!(
            "Alpha-normalized .nssa semantics and StoreWorld dependency-cut parity across all ",
            "disjoint call sites; promoted callee MUST pass triple-kernel Lean 4.35 + code-bound .npkg v3 admission."
        )
        .to_string();
        let rejected_alternatives = vec![
            "Inline copy-paste across kernels (inflates proof surface and risks silent semantic drift)".to_string(),
            "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized spec_id identity)".to_string(),
        ];
        let counterexample_if_removed = format!(
            "Deleting or mutating promoted store node `{}` triggers fail-closed \
             E_STORE_BLOB_MISSING / E_STORE_BLOB_TAMPERED before execution and forfeits \
             proof-deduplicated early cutoff across {} disjoint sites.",
            item.candidate_name, item.copies
        );

        let mut prov = ReflectiveWhyProvenance {
            schema: REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1.to_string(),
            spec_id: item.spec_id.clone(),
            candidate_name: item.candidate_name.clone(),
            created_utc: created_utc.clone(),
            motivating_friction,
            required_invariant,
            copies: item.copies,
            est_removable_lines: item.est_removable_lines,
            est_removable_non_ws_bytes: item.est_removable_non_ws_bytes,
            rejected_alternatives,
            ablation_witness_blake3,
            counterexample_if_removed,
            recommended_action: item.recommended_action.clone(),
            provenance_blake3: String::new(),
        };
        prov.provenance_blake3 = compute_why_provenance_blake3(&prov);
        verify_why_provenance_integrity(&prov).map_err(|e| {
            CliError::fail(
                e.code,
                format!("internal provenance self-check failed: {}", e.message),
            )
        })?;

        let prov_path = provenance_dir.join(format!("{}.json", item.spec_id));
        let prov_bytes = serde_json::to_vec_pretty(&prov)
            .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
        write_file_atomic_checked(&prov_path, &prov_bytes)?;
        provenance_written = provenance_written.saturating_add(1);

        candidates.push(StorePromotionCandidateRecord {
            spec_id: item.spec_id,
            candidate_name: item.candidate_name,
            copies: item.copies,
            est_removable_lines: item.est_removable_lines,
            est_removable_non_ws_bytes: item.est_removable_non_ws_bytes,
            match_kind: item.match_kind,
            recommended_action: item.recommended_action,
            spans: item.spans,
            provenance_path: prov_path.display().to_string(),
            provenance_blake3: prov.provenance_blake3,
        });
    }

    let mut report = ReflectiveDiscoveryReport {
        schema: STORE_REFLECTION_REPORT_SCHEMA_V1.to_string(),
        kernels_scanned,
        vein_used,
        disjoint_candidates_found,
        candidates,
        provenance_written,
        report_blake3: String::new(),
    };
    report.report_blake3 = compute_reflection_report_blake3(&report);

    let committed_world_snap = if commit_world_root_flag {
        let blob_hex = vein_ca_store_blob_blake3.as_deref().ok_or_else(|| {
            CliError::fail(
                "E_STORE_REFLECT_WORLD_COMMIT_FAILED",
                "`--commit-world-root` requires a verified vein CA-store promotions blob, \
                 but none was produced",
            )
        })?;
        let snap = commit_vein_promotions_world_root(&store_dir, blob_hex).map_err(|e| {
            CliError::fail(
                "E_STORE_REFLECT_WORLD_COMMIT_FAILED",
                format!("world root commit failed ({}): {}", e.code, e.message),
            )
        })?;
        Some(snap)
    } else {
        None
    };

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE REFLECT: kernels_scanned={} vein_used={} disjoint_candidates={} provenance_written={}",
                report.kernels_scanned,
                report.vein_used,
                report.disjoint_candidates_found,
                report.provenance_written
            );
            for c in &report.candidates {
                println!(
                    "  - {} [{}] copies={} removable={}L/{}B spec_id={}",
                    c.candidate_name,
                    c.recommended_action,
                    c.copies,
                    c.est_removable_lines,
                    c.est_removable_non_ws_bytes,
                    c.spec_id
                );
            }
            if let Some(blob_hex) = vein_ca_store_blob_blake3.as_deref() {
                println!("  vein_ca_blob  : {blob_hex}");
            }
            if let Some(snap) = committed_world_snap.as_ref() {
                println!(
                    "  world_root    : {} (gen={})",
                    snap.world_root_blake3().to_hex(),
                    snap.generation()
                );
            }
            println!("  report_blake3 : {}", report.report_blake3);
        }
    }
    Ok(())
}

fn cmd_spec_why(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::ReflectiveWhyProvenance;

    let mut query: Option<String> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut format = OutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--store-dir" => take_unique_path_arg(
                args,
                &mut i,
                &mut store_dir,
                "--store-dir",
                "a directory path",
                "noble spec why",
            )?,
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "-h" | "--help" => {
                println!("usage: noble spec why <SPEC_ID_OR_NAME> --store-dir <DIR> [--json]");
                return Ok(());
            }
            other => {
                if let Some(val) = other.strip_prefix("--store-dir=") {
                    set_unique_path(&mut store_dir, "--store-dir", val, "noble spec why")?;
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble spec why`"
                    )));
                } else if query.is_some() {
                    return Err(CliError::usage(format!(
                        "unexpected extra positional argument `{other}` for `noble spec why`"
                    )));
                } else {
                    query = Some(other.to_string());
                    i += 1;
                }
            }
        }
    }

    let query =
        query.ok_or_else(|| CliError::usage("`noble spec why` requires `<SPEC_ID_OR_NAME>`"))?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble spec why` requires `--store-dir <DIR>`"))?;
    reject_symlink_if_exists(&store_dir, "store dir")?;
    let prov_dir = store_dir.join("provenance");
    reject_symlink_if_exists(&prov_dir, "store provenance dir")?;
    ensure_cli_ok(prov_dir.is_dir(), "E_WHY_PROVENANCE_NOT_FOUND", || {
        format!(
            "provenance directory `{}` does not exist",
            prov_dir.display()
        )
    })?;

    let safe_exact_name =
        !query.is_empty() && !query.contains('/') && !query.contains('\\') && !query.contains("..");
    if safe_exact_name {
        let exact_path = prov_dir.join(format!("{query}.json"));
        if exact_path.exists() {
            reject_symlink_if_exists(&exact_path, "provenance record")?;
            let bytes =
                read_regular_file_bounded(&exact_path, MAX_MANIFEST_FILE_BYTES, "provenance JSON")?;
            let record: ReflectiveWhyProvenance = serde_json::from_slice(&bytes).map_err(|e| {
                CliError::fail(
                    "E_WHY_PROVENANCE_TAMPERED",
                    format!("corrupted provenance JSON `{}`: {e}", exact_path.display()),
                )
            })?;
            return verify_and_emit_why_provenance(&exact_path, &record, format);
        }
    }

    let mut entries: Vec<PathBuf> = Vec::new();
    let rd = fs::read_dir(&prov_dir).map_err(|e| {
        CliError::fail(
            "E_STORE_IO",
            format!("failed reading `{}`: {e}", prov_dir.display()),
        )
    })?;
    for entry in rd {
        let entry = entry.map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!("failed reading provenance entry: {e}"),
            )
        })?;
        let path = entry.path();
        if path.extension() == Some(std::ffi::OsStr::new("json")) {
            entries.push(path);
        }
    }
    entries.sort();

    let mut matches: Vec<(PathBuf, ReflectiveWhyProvenance)> = Vec::new();
    for path in entries {
        reject_symlink_if_exists(&path, "provenance record")?;
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or_default();
        let bytes = read_regular_file_bounded(&path, MAX_MANIFEST_FILE_BYTES, "provenance JSON")?;
        let parsed = serde_json::from_slice::<ReflectiveWhyProvenance>(&bytes);
        match parsed {
            Ok(rec) => {
                if rec.spec_id == query
                    || rec.spec_id.starts_with(&query)
                    || rec.candidate_name == query
                {
                    matches.push((path, rec));
                }
            }
            Err(e) => {
                if stem == query || stem.starts_with(&query) {
                    return Err(CliError::fail(
                        "E_WHY_PROVENANCE_TAMPERED",
                        format!("corrupted provenance JSON `{}`: {e}", path.display()),
                    ));
                }
            }
        }
    }

    ensure_cli_ok(!matches.is_empty(), "E_WHY_PROVENANCE_NOT_FOUND", || {
        format!(
            "no provenance record matching `{query}` under `{}`",
            prov_dir.display()
        )
    })?;
    if matches.len() > 1 {
        // Prefer exact spec_id or exact candidate_name match if unique among prefix matches.
        let exact: Vec<(PathBuf, ReflectiveWhyProvenance)> = matches
            .iter()
            .filter(|(_, r)| r.spec_id == query || r.candidate_name == query)
            .cloned()
            .collect();
        if exact.len() == 1 {
            matches = exact;
        } else {
            let ids: Vec<&str> = matches.iter().map(|(_, r)| r.spec_id.as_str()).collect();
            return Err(CliError::fail(
                "E_WHY_PROVENANCE_AMBIGUOUS",
                format!(
                    "query `{query}` matched {} provenance records: {}",
                    matches.len(),
                    ids.join(", ")
                ),
            ));
        }
    }

    let (matched_path, record) = &matches[0];
    verify_and_emit_why_provenance(matched_path, record, format)
}

fn verify_and_emit_why_provenance(
    path: &Path,
    record: &noble_store_core::reflective_ablation::ReflectiveWhyProvenance,
    format: OutputFormat,
) -> Result<(), CliError> {
    noble_store_core::reflective_ablation::verify_why_provenance_integrity(record).map_err(
        |e| {
            CliError::fail(
                e.code,
                format!(
                    "fail-closed provenance integrity check failed for `{}`: {}",
                    path.display(),
                    e.message
                ),
            )
        },
    )?;
    emit_spec_why_output(record, format)
}

fn emit_spec_why_output(
    record: &noble_store_core::reflective_ablation::ReflectiveWhyProvenance,
    format: OutputFormat,
) -> Result<(), CliError> {
    match format {
        OutputFormat::Json => emit_json_value(record)?,
        OutputFormat::Text => {
            println!("NOBLE SPEC WHY (BLAKE3-VERIFIED):");
            println!("  spec_id                  : {}", record.spec_id);
            println!("  candidate_name           : {}", record.candidate_name);
            println!("  recommended_action       : {}", record.recommended_action);
            println!("  created_utc              : {}", record.created_utc);
            println!(
                "  impact                   : copies={} est_removable_lines={} est_removable_non_ws_bytes={}",
                record.copies, record.est_removable_lines, record.est_removable_non_ws_bytes
            );
            println!(
                "  motivating_friction      : {}",
                record.motivating_friction
            );
            println!("  required_invariant       : {}", record.required_invariant);
            println!("  rejected_alternatives    :");
            for alt in &record.rejected_alternatives {
                println!("    - {alt}");
            }
            println!(
                "  ablation_witness_blake3  : {}",
                record.ablation_witness_blake3
            );
            println!(
                "  counterexample_if_removed: {}",
                record.counterexample_if_removed
            );
            println!("  provenance_blake3        : {}", record.provenance_blake3);
        }
    }
    Ok(())
}

struct PromoteCalleeResolver<'a> {
    callee: &'a noble_ssa_ast::StoreWorldSsaProgram,
}

fn promote_unsupported_builtin_err(hash_selector: &str) -> noble_ssa_ast::AstError {
    noble_ssa_ast::AstError::new(
        "E_PROMOTE_UNSUPPORTED_BUILTIN",
        format!("unexpected builtin call `#{hash_selector}` during store promote"),
    )
}

impl noble_ssa_ast::CalleeLookup for PromoteCalleeResolver<'_> {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<noble_ssa_ast::ResolvedBuiltinCallee, noble_ssa_ast::AstError> {
        Err(promote_unsupported_builtin_err(hash_selector))
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<noble_ssa_ast::ResolvedSwTarget, noble_ssa_ast::AstError> {
        let sel = hash_selector.trim();
        let ensure_ast = |ok: bool, code: &'static str, msg: String| {
            ok.then_some(())
                .ok_or_else(|| noble_ssa_ast::AstError::new(code, msg))
        };
        ensure_ast(
            sel == self.callee.ssa_blake3(),
            "E_PROMOTE_CALLEE_HASH_MISMATCH",
            format!(
                "promoted call_sw target `#{sel}` does not match callee `{}` ssa_blake3 `{}`",
                self.callee.fn_name(),
                self.callee.ssa_blake3()
            ),
        )?;
        ensure_ast(
            arity == self.callee.arity(),
            "E_SW_CALLEE_ARITY_MISMATCH",
            format!(
                "promoted call_sw to `{}` passes {arity} args, callee expects {}",
                self.callee.fn_name(),
                self.callee.arity()
            ),
        )?;
        Ok(noble_ssa_ast::ResolvedSwTarget::V2Import(
            noble_ssa_ast::ResolvedSwImport {
                callee_idx,
                diagnostic_label: self.callee.fn_name().to_string(),
                import_id_hex: self.callee.ssa_blake3_hex().clone(),
                depth: self.callee.depth(),
                arity: self.callee.arity(),
                static_stack_bytes: self.callee.static_stack_bound_bytes(),
                entry_pre: self.callee.entry_pre().clone(),
            },
        ))
    }
}

struct PromoteMemRegion {
    base: u64,
    bytes: Vec<u8>,
}

impl PromoteMemRegion {
    fn new(base: u64, len: usize) -> Self {
        Self {
            base,
            bytes: vec![0u8; len],
        }
    }

    fn contains_range(&self, addr: u64, len: u64) -> bool {
        let Some(end) = addr.checked_add(len) else {
            return false;
        };
        let reg_len = u64::try_from(self.bytes.len()).unwrap_or(u64::MAX);
        let Some(reg_end) = self.base.checked_add(reg_len) else {
            return false;
        };
        addr >= self.base && end <= reg_end
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PromoteLoopFlow {
    Continue,
    Break,
}

fn find_promote_region_offset(
    regions: &[PromoteMemRegion],
    addr: u64,
    len: usize,
    op_name: &str,
) -> Result<(usize, usize), CliError> {
    let len_u64 = u64::try_from(len)
        .map_err(|_| CliError::fail("E_PROMOTE_EVAL_OOB", format!("{op_name} width overflow")))?;
    let end = addr.checked_add(len_u64).ok_or_else(|| {
        CliError::fail("E_PROMOTE_EVAL_OOB", format!("{op_name} address overflow"))
    })?;
    for (idx, reg) in regions.iter().enumerate() {
        let reg_len = u64::try_from(reg.bytes.len()).unwrap_or(u64::MAX);
        if let Some(reg_end) = reg.base.checked_add(reg_len) {
            if addr >= reg.base && end <= reg_end {
                let off = usize::try_from(addr - reg.base)
                    .map_err(|_| CliError::fail("E_PROMOTE_EVAL_OOB", "offset overflow"))?;
                return Ok((idx, off));
            }
        }
    }
    Err(CliError::fail(
        "E_PROMOTE_EVAL_OOB",
        format!("out-of-bounds {len}-byte {op_name} at 0x{addr:x}"),
    ))
}

fn promote_mem_read(
    regions: &[PromoteMemRegion],
    addr: u64,
    len: usize,
) -> Result<[u8; 8], CliError> {
    let (idx, off) = find_promote_region_offset(regions, addr, len, "load")?;
    let slice = regions[idx]
        .bytes
        .get(off..off + len)
        .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_OOB", "read slice OOB"))?;
    let mut out = [0u8; 8];
    out[..len].copy_from_slice(slice);
    Ok(out)
}

fn promote_mem_write(
    regions: &mut [PromoteMemRegion],
    addr: u64,
    data: &[u8],
) -> Result<(), CliError> {
    let (idx, off) = find_promote_region_offset(regions, addr, data.len(), "store")?;
    let dst = regions[idx]
        .bytes
        .get_mut(off..off + data.len())
        .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_OOB", "write slice OOB"))?;
    dst.copy_from_slice(data);
    Ok(())
}

fn verify_diff_rc_and_ro_buf(
    label: &str,
    expected_rc: i64,
    orig_rc: u64,
    prom_rc: u64,
    orig_ro: &[u8],
    prom_ro: &[u8],
    ro_snapshot: &[u8],
    ro_label: &str,
) -> Result<(), CliError> {
    ensure_promote_return_eq(label, expected_rc, orig_rc, prom_rc)?;
    ensure_cli_ok(
        orig_ro == ro_snapshot && prom_ro == ro_snapshot,
        "E_PROMOTE_DIFFERENTIAL_MISMATCH",
        || format!("{label}: read-only {ro_label} was mutated"),
    )
}

fn promote_eval_binop(op: noble_ssa_ast::ScalarBinOp, a: u64, b: u64) -> u64 {
    use noble_ssa_ast::ScalarBinOp;
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Shr => a.wrapping_shr(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn promote_eval_stmt(
    stmt: &noble_ssa_ast::StoreWorldStmt,
    slots: &mut [u64],
    regions: &mut [PromoteMemRegion],
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
    depth: usize,
) -> Result<PromoteLoopFlow, CliError> {
    use noble_ssa_ast::StoreWorldStmt;
    const MAX_PROMOTE_CALL_DEPTH: usize = 64;
    const MAX_PROMOTE_LOOP_ITERS: u64 = 1_000_000;

    let read_slot = |slots: &[u64], idx: usize| -> Result<u64, CliError> {
        slots
            .get(idx)
            .copied()
            .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_SLOT", format!("slot {idx} OOB")))
    };
    let write_slot = |slots: &mut [u64], idx: usize, val: u64| -> Result<(), CliError> {
        let cell = slots
            .get_mut(idx)
            .ok_or_else(|| CliError::fail("E_PROMOTE_EVAL_SLOT", format!("slot {idx} OOB")))?;
        *cell = val;
        Ok(())
    };

    match stmt {
        StoreWorldStmt::Nop => Ok(PromoteLoopFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            write_slot(slots, *dst, *imm)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            let v = read_slot(slots, *src)?;
            write_slot(slots, *dst, v)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let a = read_slot(slots, *lhs)?;
            let b = read_slot(slots, *rhs)?;
            write_slot(slots, *dst, promote_eval_binop(*op, a, b))?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let raw = promote_mem_read(regions, addr, width.byte_len())?;
            write_slot(slots, *dst, u64::from_le_bytes(raw))?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let raw = promote_mem_read(regions, addr, n)?;
            let mut acc = 0u64;
            for b in &raw[..n] {
                acc = (acc << 8) | u64::from(*b);
            }
            write_slot(slots, *dst, acc)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let le = read_slot(slots, *val)?.to_le_bytes();
            promote_mem_write(regions, addr, &le[..n])?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = read_slot(slots, *base)?.wrapping_add(read_slot(slots, *idx)?);
            let be = read_slot(slots, *val)?.to_be_bytes();
            promote_mem_write(regions, addr, &be[8 - n..8])?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => Err(CliError::fail(
            "E_PROMOTE_UNSUPPORTED_BUILTIN",
            format!("differential evaluator does not support builtin call `#{callee_hash}`"),
        )),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash,
            args,
        } => {
            if depth >= MAX_PROMOTE_CALL_DEPTH {
                return Err(CliError::fail(
                    "E_PROMOTE_EVAL_DEPTH",
                    "call_sw recursion depth limit exceeded",
                ));
            }
            let callee = callees.get(callee_hash.as_str()).copied().ok_or_else(|| {
                CliError::fail(
                    "E_PROMOTE_CALLEE_HASH_MISMATCH",
                    format!("call_sw callee `#{callee_hash}` missing from in-memory callee store"),
                )
            })?;
            let mut call_args = [0u64; 4];
            for (idx, slot_idx) in args.iter().take(4).enumerate() {
                call_args[idx] = read_slot(slots, *slot_idx)?;
            }
            // Enforce callee writable_const bounds & strict pairwise disjointness (zero aliasing).
            let mut spans: Vec<(u64, u64)> =
                Vec::with_capacity(callee.entry_pre().writable_const.len());
            for &(arg_idx, extent_len) in &callee.entry_pre().writable_const {
                let ptr = *call_args.get(arg_idx).ok_or_else(|| {
                    CliError::fail("E_PROMOTE_EVAL_OOB", "callee writable arg out of bounds")
                })?;
                if !regions.iter().any(|r| r.contains_range(ptr, extent_len)) {
                    return Err(CliError::fail(
                        "E_PROMOTE_EVAL_OOB",
                        format!(
                            "callee `{}` writable arg {arg_idx} [0x{ptr:x}..+{extent_len}) escapes caller regions",
                            callee.fn_name()
                        ),
                    ));
                }
                let end = ptr.checked_add(extent_len).ok_or_else(|| {
                    CliError::fail("E_PROMOTE_EVAL_OOB", "callee writable range overflow")
                })?;
                for &(prev_start, prev_end) in &spans {
                    if ptr < prev_end && prev_start < end {
                        return Err(CliError::fail(
                            "E_PROMOTE_ALIAS_VIOLATION",
                            format!(
                                "callee `{}` writable args overlap: [0x{ptr:x}..0x{end:x}) vs [0x{prev_start:x}..0x{prev_end:x})",
                                callee.fn_name()
                            ),
                        ));
                    }
                }
                spans.push((ptr, end));
            }
            let rv = promote_eval_prog(callee, call_args, regions, callees, depth + 1)?;
            write_slot(slots, *dst, rv)?;
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if read_slot(slots, *cond)? != 0 {
                promote_eval_stmt(then_body, slots, regions, callees, depth)
            } else {
                promote_eval_stmt(else_body, slots, regions, callees, depth)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = read_slot(slots, *count_slot)?;
            ensure_cli_ok(
                cnt <= MAX_PROMOTE_LOOP_ITERS,
                "E_PROMOTE_EVAL_LOOP_CAP",
                || format!("for loop trip count {cnt} exceeds cap {MAX_PROMOTE_LOOP_ITERS}"),
            )?;
            write_slot(slots, *iter_slot, 0)?;
            for i in 0..cnt {
                match promote_eval_stmt(body, slots, regions, callees, depth)? {
                    PromoteLoopFlow::Continue => {
                        write_slot(slots, *iter_slot, i.wrapping_add(1))?;
                    }
                    PromoteLoopFlow::Break => break,
                }
            }
            Ok(PromoteLoopFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if read_slot(slots, *cond_slot)? != 0 {
                Ok(PromoteLoopFlow::Break)
            } else {
                Ok(PromoteLoopFlow::Continue)
            }
        }
        StoreWorldStmt::Pair(a, b) => match promote_eval_stmt(a, slots, regions, callees, depth)? {
            PromoteLoopFlow::Continue => promote_eval_stmt(b, slots, regions, callees, depth),
            PromoteLoopFlow::Break => Ok(PromoteLoopFlow::Break),
        },
    }
}

fn promote_eval_prog(
    prog: &noble_ssa_ast::StoreWorldSsaProgram,
    args: [u64; 4],
    regions: &mut [PromoteMemRegion],
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
    depth: usize,
) -> Result<u64, CliError> {
    if prog.num_slots() < prog.arity().max(4) || prog.ret_slot() >= prog.num_slots() {
        return Err(CliError::fail(
            "E_PROMOTE_EVAL_LAYOUT",
            format!("invalid slot layout in `{}`", prog.fn_name()),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots()];
    let n = prog.arity().min(4);
    slots[..n].copy_from_slice(&args[..n]);
    match promote_eval_stmt(prog.body(), &mut slots, regions, callees, depth)? {
        PromoteLoopFlow::Continue => Ok(slots[prog.ret_slot()]),
        PromoteLoopFlow::Break => Err(CliError::fail(
            "E_PROMOTE_EVAL_BREAK",
            "break_if escaped top-level StoreWorld body",
        )),
    }
}

fn count_nssa_lines_and_non_ws_bytes(src: &str) -> (u64, u64) {
    let mut lines: u64 = 0;
    let mut non_ws: u64 = 0;
    for line in src.lines() {
        lines = lines.saturating_add(1);
        let code = strip_nssa_line_comment(line);
        let count = code.bytes().filter(|b| !b.is_ascii_whitespace()).count();
        non_ws = non_ws.saturating_add(u64::try_from(count).unwrap_or(0));
    }
    (lines, non_ws)
}

fn promoted_source_calls_exact_callee(
    promoted_src: &str,
    callee_name: &str,
    callee_ssa_blake3: &str,
) -> bool {
    let needle = format!("call_sw @{callee_name}#{callee_ssa_blake3}(");
    promoted_src
        .lines()
        .any(|line| strip_nssa_line_comment(line).contains(&needle))
}

fn blake3_kat_bytes(len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        out.push(u8::try_from(i % 251).unwrap_or(0));
    }
    out
}

fn run_blake3_streaming_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_INIT: u64 = 1;
    const OP_UPDATE: u64 = 2;
    const OP_FINALIZE: u64 = 3;
    const OP_XOF_BLOCK: u64 = 4;

    let orig_ctx_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(2048))
        .unwrap_or(2048);
    let prom_ctx_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(2304))
        .unwrap_or(2304);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let cmp_ctx_len = orig_ctx_len.min(prom_ctx_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let assert_step_parity = |label: &str,
                              op: u64,
                              arg: u64,
                              orig_regions: &mut [PromoteMemRegion],
                              prom_regions: &mut [PromoteMemRegion]|
     -> Result<u64, CliError> {
        let orig_rc = promote_eval_prog(
            original,
            [CTX_BASE, IO_BASE, op, arg],
            orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [CTX_BASE, IO_BASE, op, arg],
            prom_regions,
            callees,
            0,
        )?;
        ensure_promote_eq(&orig_rc, &prom_rc, || {
            format!(
                "{label} op={op} arg={arg}: return mismatch (original={orig_rc}, promoted={prom_rc})"
            )
        })?;
        ensure_promote_eq(
            &orig_regions[0].bytes[..cmp_ctx_len],
            &prom_regions[0].bytes[..cmp_ctx_len],
            || format!("{label} op={op} arg={arg}: ctx state buffer [0..{cmp_ctx_len}) diverged"),
        )?;
        ensure_promote_eq(
            &orig_regions[1].bytes[..io_len],
            &prom_regions[1].bytes[..io_len],
            || format!("{label} op={op} arg={arg}: io buffer [0..{io_len}) diverged"),
        )?;
        Ok(prom_rc)
    };

    let mut vectors_checked: u64 = 0;

    // 1. Official BLAKE3 KAT lengths + 256-byte XOF parity vs BOTH original and Rust `blake3`.
    for len in [0usize, 1, 63, 64, 65, 1024, 1025, 2048, 4096] {
        let msg = blake3_kat_bytes(len);
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];

        let label = format!("blake3_kat_len_{len}");
        let init_rc = assert_step_parity(&label, OP_INIT, 0, &mut orig_regions, &mut prom_regions)?;
        ensure_promote_eq(&init_rc, &0, || {
            format!("{label}: OP_INIT expected 0, got {init_rc}")
        })?;

        orig_regions[1].bytes[..len].copy_from_slice(&msg);
        prom_regions[1].bytes[..len].copy_from_slice(&msg);
        let len_u64 = u64::try_from(len).unwrap_or(0);
        let upd_rc = assert_step_parity(
            &label,
            OP_UPDATE,
            len_u64,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        ensure_promote_eq(&upd_rc, &len_u64, || {
            format!("{label}: OP_UPDATE expected {len_u64}, got {upd_rc}")
        })?;

        let fin_rc =
            assert_step_parity(&label, OP_FINALIZE, 0, &mut orig_regions, &mut prom_regions)?;
        ensure_promote_eq(&fin_rc, &64, || {
            format!("{label}: OP_FINALIZE expected 64, got {fin_rc}")
        })?;

        let mut got_xof = [0u8; 256];
        got_xof[..64].copy_from_slice(&prom_regions[1].bytes[..64]);
        for blk_ctr in 0u64..4 {
            let xof_rc = assert_step_parity(
                &label,
                OP_XOF_BLOCK,
                blk_ctr,
                &mut orig_regions,
                &mut prom_regions,
            )?;
            ensure_promote_eq(&xof_rc, &64, || {
                format!("{label}: OP_XOF_BLOCK({blk_ctr}) expected 64, got {xof_rc}")
            })?;
            let off = usize::try_from(blk_ctr).unwrap_or(0) * 64;
            got_xof[off..off + 64].copy_from_slice(&prom_regions[1].bytes[..64]);
        }

        let mut expected_xof = [0u8; 256];
        let mut ref_hasher = blake3::Hasher::new();
        ref_hasher.update(&msg);
        ref_hasher.finalize_xof().fill(&mut expected_xof);
        ensure_promote_eq(&got_xof, &expected_xof, || {
            format!("{label}: 256-byte XOF diverged from reference rust blake3::Hasher")
        })?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    // 2. Irregular split-streaming across 64 B and 1024 B chunk boundaries.
    {
        let split_sizes: [usize; 9] = [0, 1, 63, 1, 959, 1, 1023, 1, 1024];
        let total_len: usize = split_sizes.iter().sum();
        let msg = blake3_kat_bytes(total_len);
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let _ = assert_step_parity(
            "blake3_split_stream",
            OP_INIT,
            0,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        let mut off = 0usize;
        for sz in split_sizes {
            orig_regions[1].bytes[..sz].copy_from_slice(&msg[off..off + sz]);
            prom_regions[1].bytes[..sz].copy_from_slice(&msg[off..off + sz]);
            let sz_u64 = u64::try_from(sz).unwrap_or(0);
            let _ = assert_step_parity(
                "blake3_split_stream",
                OP_UPDATE,
                sz_u64,
                &mut orig_regions,
                &mut prom_regions,
            )?;
            off += sz;
        }
        let _ = assert_step_parity(
            "blake3_split_stream",
            OP_FINALIZE,
            0,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        let expected = blake3::hash(&msg);
        if &prom_regions[1].bytes[..32] != expected.as_bytes() {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                "blake3_split_stream: 32-byte digest diverged from reference rust blake3::hash",
            ));
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    // 3. Negative error-path parity (unknown op, XOF before finalize, oversized UPDATE len).
    {
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let _ = assert_step_parity(
            "blake3_err_init",
            OP_INIT,
            0,
            &mut orig_regions,
            &mut prom_regions,
        )?;
        for (label, op, arg) in [
            ("blake3_err_unknown_op", 99u64, 0u64),
            ("blake3_err_xof_unfinalized", OP_XOF_BLOCK, 0u64),
            ("blake3_err_update_oob", OP_UPDATE, 4097u64),
        ] {
            let _ = assert_step_parity(label, op, arg, &mut orig_regions, &mut prom_regions)?;
            vectors_checked = vectors_checked.saturating_add(1);
        }
    }

    Ok(vectors_checked)
}

fn run_generic_store_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();
    let mut vectors_checked: u64 = 0;

    for vec_idx in 0u64..8 {
        let mut orig_regions = Vec::new();
        let mut prom_regions = Vec::new();
        let mut args = [0u64; 4];

        for arg_idx in 0..original.arity().min(4) {
            let orig_sz = original
                .entry_pre()
                .writable_const
                .iter()
                .chain(original.entry_pre().readable_const.iter())
                .find(|&&(i, _)| i == arg_idx)
                .map(|&(_, s)| s);
            let prom_sz = promoted
                .entry_pre()
                .writable_const
                .iter()
                .chain(promoted.entry_pre().readable_const.iter())
                .find(|&&(i, _)| i == arg_idx)
                .map(|&(_, s)| s);
            if let Some(osz) = orig_sz {
                let base = 0x1000_0000u64.saturating_add((arg_idx as u64 + 1) * 0x0100_0000);
                let olen = usize::try_from(osz).unwrap_or(64).min(65_536);
                let plen = usize::try_from(prom_sz.unwrap_or(osz))
                    .unwrap_or(olen)
                    .max(olen)
                    .min(65_536);
                let mut oreg = PromoteMemRegion::new(base, olen);
                let mut preg = PromoteMemRegion::new(base, plen);
                for (j, byte) in oreg.bytes.iter_mut().enumerate() {
                    let v = u8::try_from((vec_idx.wrapping_mul(37).wrapping_add(j as u64)) & 0xff)
                        .unwrap_or(0);
                    *byte = v;
                    preg.bytes[j] = v;
                }
                orig_regions.push(oreg);
                prom_regions.push(preg);
                args[arg_idx] = base;
            } else {
                let (lo, hi) = original
                    .entry_pre()
                    .arg_bounds
                    .iter()
                    .find(|&&(i, _, _)| i == arg_idx)
                    .map(|&(_, lo, hi)| (lo, hi))
                    .unwrap_or((0, 64));
                let span = hi.saturating_sub(lo).saturating_add(1);
                args[arg_idx] = lo.saturating_add(vec_idx % span.max(1));
            }
        }

        let orig_rc = promote_eval_prog(original, args, &mut orig_regions, &empty_callees, 0)?;
        let prom_rc = promote_eval_prog(promoted, args, &mut prom_regions, callees, 0)?;
        ensure_promote_eq(&orig_rc, &prom_rc, || {
            format!(
                "generic vector {vec_idx}: return mismatch (original={orig_rc}, promoted={prom_rc})"
            )
        })?;
        for (idx, (oreg, preg)) in orig_regions.iter().zip(prom_regions.iter()).enumerate() {
            let cmp_len = oreg.bytes.len().min(preg.bytes.len());
            ensure_promote_eq(&oreg.bytes[..cmp_len], &preg.bytes[..cmp_len], || {
                format!("generic vector {vec_idx}: buffer region {idx} diverged")
            })?;
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PromoteDifferentialProfile {
    Auto,
    Blake3Streaming,
    LmsVerify,
    JsonUtf8,
    TvRegalloc,
    SqlBtree,
    SqlVdbe,
    Generic,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResolvedPromoteProfile {
    Blake3Streaming,
    LmsVerify,
    JsonUtf8,
    TvRegalloc,
    SqlBtree,
    SqlVdbe,
    Generic,
}

impl PromoteDifferentialProfile {
    fn parse(raw: &str) -> Result<Self, CliError> {
        match raw.trim() {
            "auto" => Ok(Self::Auto),
            "blake3-streaming" => Ok(Self::Blake3Streaming),
            "lms-verify" => Ok(Self::LmsVerify),
            "json-utf8" => Ok(Self::JsonUtf8),
            "tv-regalloc" => Ok(Self::TvRegalloc),
            "sql-btree" => Ok(Self::SqlBtree),
            "sql-vdbe" => Ok(Self::SqlVdbe),
            "generic" => Ok(Self::Generic),
            other => Err(CliError::usage(format!(
                "unknown --profile `{other}` for `noble store promote` (expected auto, blake3-streaming, lms-verify, json-utf8, tv-regalloc, sql-btree, sql-vdbe, or generic)"
            ))),
        }
    }

    fn resolve(self, callee_name: &str, original_fn_name: &str) -> ResolvedPromoteProfile {
        match self {
            Self::Auto => match callee_name {
                "noble_blake3_compress" => ResolvedPromoteProfile::Blake3Streaming,
                "noble_keccak_f1600_perm" => ResolvedPromoteProfile::LmsVerify,
                "noble_utf8_validate_core" => ResolvedPromoteProfile::JsonUtf8,
                "noble_tv_cfg_entail_check" => ResolvedPromoteProfile::TvRegalloc,
                "noble_sql_btree_varint_decode" => ResolvedPromoteProfile::SqlBtree,
                "noble_sql_vdbe_emit_program" => ResolvedPromoteProfile::SqlVdbe,
                _ if original_fn_name.starts_with("sql_pager_btree") => {
                    ResolvedPromoteProfile::SqlBtree
                }
                _ if original_fn_name.starts_with("sql_parse_to_vdbe")
                    || original_fn_name.starts_with("sql_parser_vdbe") =>
                {
                    ResolvedPromoteProfile::SqlVdbe
                }
                _ => ResolvedPromoteProfile::Generic,
            },
            Self::Blake3Streaming => ResolvedPromoteProfile::Blake3Streaming,
            Self::LmsVerify => ResolvedPromoteProfile::LmsVerify,
            Self::JsonUtf8 => ResolvedPromoteProfile::JsonUtf8,
            Self::TvRegalloc => ResolvedPromoteProfile::TvRegalloc,
            Self::SqlBtree => ResolvedPromoteProfile::SqlBtree,
            Self::SqlVdbe => ResolvedPromoteProfile::SqlVdbe,
            Self::Generic => ResolvedPromoteProfile::Generic,
        }
    }
}

fn run_lms_verify_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    use noble_tools::lms_signer::{decode_hex as lms_decode_hex, TestLmsSigner};
    use noble_verify_core::pqc_lms::{
        verify_lms_signature, LmsPublicKey, LmsSignature, E_LMS_BAD_PUBKEY_TYPE,
        E_LMS_BAD_SIG_TYPE, E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH,
        LMS_PUBKEY_BYTES, LMS_SIGNATURE_BYTES,
    };

    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_VERIFY: u64 = 1;
    const SIG_OFFSET: usize = 64;
    const MSG_OFFSET: usize = 1536;

    let orig_ctx_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let prom_ctx_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let cmp_ctx_len = orig_ctx_len.min(prom_ctx_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let decode_lms_fixed =
        |hex: &str, expected_len: usize, kind: &str| -> Result<Vec<u8>, CliError> {
            let bytes = lms_decode_hex(hex).map_err(|e| {
                CliError::fail(
                    "E_PROMOTE_LMS_SETUP",
                    format!("decode LMS {kind} failed: {e}"),
                )
            })?;
            ensure_cli_ok(bytes.len() == expected_len, "E_PROMOTE_LMS_SETUP", || {
                format!("unexpected LMS {kind} length {}", bytes.len())
            })?;
            Ok(bytes)
        };
    let signer = TestLmsSigner::dev_ci_default();
    let pk_bytes = decode_lms_fixed(&signer.public_key_hex(), LMS_PUBKEY_BYTES, "pubkey")?;

    let sign_vec = |q: u32, nonce_seed: u8, msg: &[u8]| -> Result<Vec<u8>, CliError> {
        let nonce: [u8; 32] =
            std::array::from_fn(|idx| nonce_seed.wrapping_add(u8::try_from(idx).unwrap_or(0)));
        decode_lms_fixed(&signer.sign_hex(q, &nonce, msg), LMS_SIGNATURE_BYTES, "sig")
    };

    let run_case = |label: &str,
                    op: u64,
                    msg_len_arg: u64,
                    pk_raw: &[u8],
                    sig_raw: &[u8],
                    msg: &[u8],
                    expected_rc: i64|
     -> Result<(), CliError> {
        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];

        orig_regions[1].bytes[..pk_raw.len()].copy_from_slice(pk_raw);
        orig_regions[1].bytes[SIG_OFFSET..SIG_OFFSET + sig_raw.len()].copy_from_slice(sig_raw);
        let copy_msg_len = msg.len().min(1024);
        orig_regions[1].bytes[MSG_OFFSET..MSG_OFFSET + copy_msg_len]
            .copy_from_slice(&msg[..copy_msg_len]);
        let io_snapshot = orig_regions[1].bytes.clone();
        prom_regions[1].bytes.copy_from_slice(&io_snapshot);

        let orig_rc = promote_eval_prog(
            original,
            [CTX_BASE, IO_BASE, op, msg_len_arg],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [CTX_BASE, IO_BASE, op, msg_len_arg],
            &mut prom_regions,
            callees,
            0,
        )?;
        ensure_promote_return_eq(label, expected_rc, orig_rc, prom_rc)?;
        ensure_promote_eq(
            &orig_regions[0].bytes[..cmp_ctx_len],
            &prom_regions[0].bytes[..cmp_ctx_len],
            || format!("{label}: ctx scratch buffer [0..{cmp_ctx_len}) diverged"),
        )?;
        ensure_cli_ok(
            orig_regions[1].bytes == io_snapshot && prom_regions[1].bytes == io_snapshot,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || format!("{label}: read-only io buffer was mutated"),
        )?;
        Ok(())
    };

    let mut vectors_checked: u64 = 0;

    // 1. Valid SP 800-208 signatures across multiple leaf indices and message lengths (including multi-block > 136 B).
    let msg_short = b"noble-wave18-lms-leaf-0".to_vec();
    let msg_multiblock: Vec<u8> = (0..200usize)
        .map(|i| u8::try_from((i * 29 + 7) & 0xff).unwrap_or(0))
        .collect();
    let msg_empty: Vec<u8> = Vec::new();
    let valid_cases: [(&str, u32, u8, &[u8]); 3] = [
        ("lms_valid_q0_short", 0, 0x11, &msg_short),
        ("lms_valid_q19_multiblock", 19, 0x53, &msg_multiblock),
        ("lms_valid_q31_empty", 31, 0x97, &msg_empty),
    ];

    let mut base_sig_q0 = Vec::new();
    for (label, q, nonce_seed, msg) in valid_cases {
        let sig_bytes = sign_vec(q, nonce_seed, msg)?;
        let pk = LmsPublicKey::from_bytes(&pk_bytes).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: pqc_lms pubkey parse failed: {e}"),
            )
        })?;
        let sig = LmsSignature::from_bytes(&sig_bytes).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: pqc_lms sig parse failed: {e}"),
            )
        })?;
        let verified = verify_lms_signature(&pk, &sig, msg).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: pqc_lms reference rejected valid signature: {e}"),
            )
        })?;
        ensure_cli_ok(
            verified.leaf_index_q() == q,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || {
                format!(
                    "{label}: pqc_lms leaf index mismatch ({} != {q})",
                    verified.leaf_index_q()
                )
            },
        )?;
        let msg_len_u64 = u64::try_from(msg.len()).unwrap_or(0);
        run_case(label, OP_VERIFY, msg_len_u64, &pk_bytes, &sig_bytes, msg, 0)?;
        if q == 0 {
            base_sig_q0 = sig_bytes;
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    let run_neg_verify = |label: &str,
                          pk_raw: &[u8],
                          sig_raw: &[u8],
                          msg: &[u8],
                          expected_code: &str,
                          expected_rc: i64|
     -> Result<(), CliError> {
        let pk = LmsPublicKey::from_bytes(pk_raw).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label} pk: {e}"),
            )
        })?;
        let sig = LmsSignature::from_bytes(sig_raw).map_err(|e| {
            CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label} sig parse: {e}"),
            )
        })?;
        match verify_lms_signature(&pk, &sig, msg) {
            Err(e) if e.code == expected_code => {}
            other => {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!("{label}: expected {expected_code}, got {other:?}"),
                ));
            }
        }
        run_case(
            label,
            OP_VERIFY,
            u64::try_from(msg.len()).unwrap_or(0),
            pk_raw,
            sig_raw,
            msg,
            expected_rc,
        )
    };
    let run_neg_parse = |label: &str,
                         parse_err_code: Option<&str>,
                         expected_code: &str,
                         pk_raw: &[u8],
                         sig_raw: &[u8],
                         expected_rc: i64|
     -> Result<(), CliError> {
        if parse_err_code != Some(expected_code) {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: expected {expected_code}, got {parse_err_code:?}"),
            ));
        }
        run_case(
            label,
            OP_VERIFY,
            u64::try_from(msg_short.len()).unwrap_or(0),
            pk_raw,
            sig_raw,
            &msg_short,
            expected_rc,
        )
    };

    // 2. Forged signature (1-bit flip in y[0]) -> -33 & E_LMS_ROOT_MISMATCH.
    let mut forged_sig = base_sig_q0.clone();
    forged_sig[40] ^= 0x01;
    run_neg_verify(
        "lms_forged_sig",
        &pk_bytes,
        &forged_sig,
        &msg_short,
        E_LMS_ROOT_MISMATCH,
        -33,
    )?;

    // 3. Tampered message (1-bit flip in msg[0]) -> -33 & E_LMS_ROOT_MISMATCH.
    let mut bad_msg = msg_short.clone();
    bad_msg[0] ^= 0x80;
    run_neg_verify(
        "lms_tampered_msg",
        &pk_bytes,
        &base_sig_q0,
        &bad_msg,
        E_LMS_ROOT_MISMATCH,
        -33,
    )?;

    // 4. Bad pubkey typecode -> -2 & E_LMS_BAD_PUBKEY_TYPE.
    let mut bad_pk = pk_bytes.clone();
    bad_pk[3] ^= 0x01;
    let bad_pk_code = LmsPublicKey::from_bytes(&bad_pk).err().map(|e| e.code);
    run_neg_parse(
        "lms_bad_pubkey_type",
        bad_pk_code,
        E_LMS_BAD_PUBKEY_TYPE,
        &bad_pk,
        &base_sig_q0,
        -2,
    )?;

    // 5. Bad signature typecode -> -3 & E_LMS_BAD_SIG_TYPE.
    let mut bad_sig = base_sig_q0.clone();
    bad_sig[7] ^= 0x01;
    let bad_sig_code = LmsSignature::from_bytes(&bad_sig).err().map(|e| e.code);
    run_neg_parse(
        "lms_bad_sig_type",
        bad_sig_code,
        E_LMS_BAD_SIG_TYPE,
        &pk_bytes,
        &bad_sig,
        -3,
    )?;

    // 6. Out-of-range leaf index q = 32 (>= 2^5) -> -4 & E_LMS_OOB_LEAF.
    let mut oob_sig = base_sig_q0.clone();
    oob_sig[0..4].copy_from_slice(&32u32.to_be_bytes());
    let oob_sig_code = LmsSignature::from_bytes(&oob_sig).err().map(|e| e.code);
    run_neg_parse(
        "lms_oob_leaf_q32",
        oob_sig_code,
        E_LMS_OOB_LEAF,
        &pk_bytes,
        &oob_sig,
        -4,
    )?;

    // 7. Oversized msg_len = 1025 (> 1024) -> -1 & E_LMS_MSG_TOO_LONG.
    let oversized = vec![0x5au8; 1025];
    run_neg_verify(
        "lms_oversized_msg",
        &pk_bytes,
        &base_sig_q0,
        &oversized,
        E_LMS_MSG_TOO_LONG,
        -1,
    )?;
    vectors_checked = vectors_checked.saturating_add(6);

    // 8. Unknown op = 99 (!= 1) -> -44.
    {
        run_case(
            "lms_unknown_op",
            99,
            u64::try_from(msg_short.len()).unwrap_or(0),
            &pk_bytes,
            &base_sig_q0,
            &msg_short,
            -44,
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn run_json_utf8_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_VALIDATE: u64 = 1;

    let orig_ctx_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(128))
        .unwrap_or(128);
    let prom_ctx_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(128))
        .unwrap_or(128);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .chain(original.entry_pre().readable_const.iter())
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(65_536))
        .unwrap_or(65_536);
    let cmp_ctx_len = orig_ctx_len.min(prom_ctx_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    struct JsonUtf8Vector<'a> {
        label: &'a str,
        op: u64,
        len_override: Option<u64>,
        bytes: &'a [u8],
        expected_rc: i64,
        check_rust_refs: bool,
        expect_utf8_ok: bool,
        expect_serde_ok: bool,
    }

    let vectors: [JsonUtf8Vector<'_>; 21] = [
        JsonUtf8Vector {
            label: "valid_ascii_string",
            op: OP_VALIDATE,
            len_override: None,
            bytes: br#""hello, noble world!""#,
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_utf8_2byte",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "\"caf\u{00E9} \u{00DF} \u{03A9} \u{07FF}\"".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_utf8_3byte_boundaries",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "\"\u{0800} \u{20AC} \u{4E2D}\u{6587} \u{D7FF} \u{E000} \u{FFFF}\"".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_utf8_4byte_boundaries",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "\"\u{10000} \u{1F600} \u{1F680} \u{10FFFF}\"".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_escaped_quotes_and_unicode",
            op: OP_VALIDATE,
            len_override: None,
            bytes: br#""quote:\" slash:\\ solidus:\/ ctrl:\b\f\n\r\t hex:\u0041\u03B1\u20AC""#,
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_nested_objects_arrays_numbers_bools",
            op: OP_VALIDATE,
            len_override: None,
            bytes: "{\"k\u{00E9}y\":[0,-0,42,-3.14159,1e+10,-2.5E-4,true,false,null,{}],\"\u{1F680}\":{\"nested\":[[],{\"ok\":true}]}}".as_bytes(),
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "valid_rfc8259_whitespace_and_literals",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b" \t\r\n[ true , false , null , \"\" , {} ]\r\n\t ",
            expected_rc: 0,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "reject_overlong_2byte_c0_af",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"a\xC0\xAFb\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_stray_continuation_80",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"a\x80b\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_overlong_3byte_e0_9f_bf",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xE0\x9F\xBF\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_utf16_surrogate_ed_a0_80",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xED\xA0\x80\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_overlong_4byte_f0_8f_bf_bf",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF0\x8F\xBF\xBF\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_above_u10ffff_f4_90_80_80",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF4\x90\x80\x80\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_invalid_lead_f5",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF5\x80\x80\x80\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_truncated_3byte_before_quote",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xE2\x82\"",
            expected_rc: -4,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_truncated_4byte_at_eof",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"\"\xF0\x9F\x98",
            expected_rc: -2,
            check_rust_refs: true,
            expect_utf8_ok: false,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_trailing_garbage",
            op: OP_VALIDATE,
            len_override: None,
            bytes: br#"{"a":1} trailing"#,
            expected_rc: -3,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_malformed_trailing_comma",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"[1, 2, ]",
            expected_rc: -3,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_malformed_leading_zero_number",
            op: OP_VALIDATE,
            len_override: None,
            bytes: b"01",
            expected_rc: -5,
            check_rust_refs: true,
            expect_utf8_ok: true,
            expect_serde_ok: false,
        },
        JsonUtf8Vector {
            label: "reject_unknown_op_99",
            op: 99,
            len_override: None,
            bytes: b"{}",
            expected_rc: -44,
            check_rust_refs: false,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
        JsonUtf8Vector {
            label: "reject_oversized_len_65537",
            op: OP_VALIDATE,
            len_override: Some(65_537),
            bytes: b"{}",
            expected_rc: -1,
            check_rust_refs: false,
            expect_utf8_ok: true,
            expect_serde_ok: true,
        },
    ];

    let mut vectors_checked: u64 = 0;
    for vec_case in &vectors {
        if vec_case.check_rust_refs {
            let rust_utf8_ok = std::str::from_utf8(vec_case.bytes).is_ok();
            let rust_serde_ok = serde_json::from_slice::<serde_json::Value>(vec_case.bytes).is_ok();
            if rust_utf8_ok != vec_case.expect_utf8_ok {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: Rust str::from_utf8 expectation mismatch (got {rust_utf8_ok}, expected {})",
                        vec_case.label, vec_case.expect_utf8_ok
                    ),
                ));
            }
            if rust_serde_ok != vec_case.expect_serde_ok {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: Rust serde_json expectation mismatch (got {rust_serde_ok}, expected {})",
                        vec_case.label, vec_case.expect_serde_ok
                    ),
                ));
            }
            if (vec_case.expected_rc == 0) != rust_serde_ok {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: expected_rc={} disagrees with Rust serde_json={rust_serde_ok}",
                        vec_case.label, vec_case.expected_rc
                    ),
                ));
            }
        }

        let mut orig_regions = [
            PromoteMemRegion::new(CTX_BASE, orig_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(CTX_BASE, prom_ctx_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];

        // Fill trailing %io beyond payload with 0xA5 sentinel to prove neither kernel reads past %len.
        orig_regions[1].bytes.fill(0xA5);
        let copy_len = vec_case.bytes.len().min(io_len);
        orig_regions[1].bytes[..copy_len].copy_from_slice(&vec_case.bytes[..copy_len]);
        let io_snapshot = orig_regions[1].bytes.clone();
        prom_regions[1].bytes.copy_from_slice(&io_snapshot);

        let len_arg = vec_case
            .len_override
            .unwrap_or_else(|| u64::try_from(vec_case.bytes.len()).unwrap_or(0));
        let orig_rc = promote_eval_prog(
            original,
            [CTX_BASE, IO_BASE, vec_case.op, len_arg],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [CTX_BASE, IO_BASE, vec_case.op, len_arg],
            &mut prom_regions,
            callees,
            0,
        )?;

        verify_diff_rc_and_ro_buf(
            vec_case.label,
            vec_case.expected_rc,
            orig_rc,
            prom_rc,
            &orig_regions[1].bytes,
            &prom_regions[1].bytes,
            &io_snapshot,
            "io buffer",
        )?;
        ensure_cli_ok(
            orig_regions[0].bytes[..cmp_ctx_len] == prom_regions[0].bytes[..cmp_ctx_len],
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || {
                format!(
                    "{}: ctx state buffer [0..{cmp_ctx_len}) diverged",
                    vec_case.label
                )
            },
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn run_tv_regalloc_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const WITNESS_BASE: u64 = 0x1000_0000;
    const WORK_BASE: u64 = 0x2000_0000;
    const CFG_MAGIC: u64 = 0x4346_4752_4156_3031;
    const CFG_BUF_LEN: usize = 32_768;
    const CFG_MIN_LEN: u64 = 28_992;

    const REG_RAX: u16 = 0;
    const REG_RCX: u16 = 1;
    const REG_RDX: u16 = 2;
    const REG_RBX: u16 = 3;
    const REG_RSI: u16 = 4;
    const REG_RDI: u16 = 5;
    const REG_R8: u16 = 6;
    const REG_R9: u16 = 7;
    const REG_R10: u16 = 8;
    const REG_R11: u16 = 9;
    const REG_R12: u16 = 10;
    const REG_R13: u16 = 11;
    const REG_R14: u16 = 12;
    const REG_R15: u16 = 13;
    const CALLEE_SAVED_REGS: [u16; 5] = [REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15];
    const ABI_ARG_REGS: [u16; 6] = [REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9];

    #[derive(Clone, Copy)]
    struct SrcOp {
        kind: u16,
        bin_op: u16,
        dst: u32,
        lhs: u32,
        rhs: u32,
        imm: u64,
    }
    #[derive(Clone, Copy)]
    struct SrcBlk {
        ops_start: u32,
        ops_len: u32,
        term_kind: u16,
        cmp_op: u16,
        lhs_or_ret: u32,
        rhs: u32,
        then_or_jmp: u32,
        else_blk: u32,
        reserved: u32,
    }
    #[derive(Clone, Copy)]
    struct TgtOp {
        kind: u16,
        bin_op: u16,
        dst_or_slot: u16,
        src1: u16,
        src2_or_dst2: u16,
        par_src2: u16,
        reserved: u32,
        imm: u64,
    }
    #[derive(Clone, Copy)]
    struct TgtBlk {
        ops_start: u32,
        ops_len: u32,
        term_kind: u16,
        cmp_op: u16,
        lhs_reg: u16,
        rhs_reg: u16,
        then_or_jmp: u32,
        else_blk: u32,
        origin_kind: u16,
        origin_src: u16,
        origin_rank: u32,
    }
    #[derive(Clone, Copy)]
    struct LocEq {
        loc_id: u32,
        val_tag: u32,
        val_data: u64,
    }
    struct Witness {
        arity: u64,
        src_entry: u64,
        tgt_entry: u64,
        peak_stack_bytes: u64,
        src_blocks: Vec<SrcBlk>,
        tgt_blocks: Vec<TgtBlk>,
        entry_spans: Vec<(u32, u32)>,
        src_ops: Vec<SrcOp>,
        tgt_ops: Vec<TgtOp>,
        entry_eqs: Vec<LocEq>,
    }

    let put_u16 = |buf: &mut [u8], off: usize, v: u16| {
        buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
    };
    let put_u32 = |buf: &mut [u8], off: usize, v: u32| {
        buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
    };
    let put_u64 = |buf: &mut [u8], off: usize, v: u64| {
        buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    };

    let encode = |w: &Witness| -> Vec<u8> {
        let mut buf = vec![0u8; CFG_BUF_LEN];
        put_u64(&mut buf, 0, CFG_MAGIC);
        put_u64(&mut buf, 8, w.arity);
        put_u64(&mut buf, 16, w.src_entry);
        put_u64(&mut buf, 24, w.tgt_entry);
        put_u64(&mut buf, 32, u64::try_from(w.src_blocks.len()).unwrap_or(0));
        put_u64(&mut buf, 40, u64::try_from(w.tgt_blocks.len()).unwrap_or(0));
        put_u64(&mut buf, 48, w.peak_stack_bytes);
        let counts = u64::try_from(w.src_ops.len()).unwrap_or(0)
            | (u64::try_from(w.tgt_ops.len()).unwrap_or(0) << 16)
            | (u64::try_from(w.entry_eqs.len()).unwrap_or(0) << 32);
        put_u64(&mut buf, 56, counts);
        for (i, sb) in w.src_blocks.iter().enumerate() {
            let b = 64 + i * 32;
            put_u32(&mut buf, b, sb.ops_start);
            put_u32(&mut buf, b + 4, sb.ops_len);
            put_u16(&mut buf, b + 8, sb.term_kind);
            put_u16(&mut buf, b + 10, sb.cmp_op);
            put_u32(&mut buf, b + 12, sb.lhs_or_ret);
            put_u32(&mut buf, b + 16, sb.rhs);
            put_u32(&mut buf, b + 20, sb.then_or_jmp);
            put_u32(&mut buf, b + 24, sb.else_blk);
            put_u32(&mut buf, b + 28, sb.reserved);
        }
        for (i, tb) in w.tgt_blocks.iter().enumerate() {
            let b = 1088 + i * 32;
            put_u32(&mut buf, b, tb.ops_start);
            put_u32(&mut buf, b + 4, tb.ops_len);
            put_u16(&mut buf, b + 8, tb.term_kind);
            put_u16(&mut buf, b + 10, tb.cmp_op);
            put_u16(&mut buf, b + 12, tb.lhs_reg);
            put_u16(&mut buf, b + 14, tb.rhs_reg);
            put_u32(&mut buf, b + 16, tb.then_or_jmp);
            put_u32(&mut buf, b + 20, tb.else_blk);
            put_u16(&mut buf, b + 24, tb.origin_kind);
            put_u16(&mut buf, b + 26, tb.origin_src);
            put_u32(&mut buf, b + 28, tb.origin_rank);
        }
        for (i, &(st, ln)) in w.entry_spans.iter().enumerate() {
            let b = 2112 + i * 8;
            put_u32(&mut buf, b, st);
            put_u32(&mut buf, b + 4, ln);
        }
        for (i, op) in w.src_ops.iter().enumerate() {
            let b = 2368 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u32(&mut buf, b + 4, op.dst);
            put_u32(&mut buf, b + 8, op.lhs);
            put_u32(&mut buf, b + 12, op.rhs);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, op) in w.tgt_ops.iter().enumerate() {
            let b = 8512 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u16(&mut buf, b + 4, op.dst_or_slot);
            put_u16(&mut buf, b + 6, op.src1);
            put_u16(&mut buf, b + 8, op.src2_or_dst2);
            put_u16(&mut buf, b + 10, op.par_src2);
            put_u32(&mut buf, b + 12, op.reserved);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, eq) in w.entry_eqs.iter().enumerate() {
            let b = 20_800 + i * 16;
            put_u32(&mut buf, b, eq.loc_id);
            put_u32(&mut buf, b + 4, eq.val_tag);
            put_u64(&mut buf, b + 8, eq.val_data);
        }
        buf
    };

    let cs_eqs = || -> Vec<LocEq> {
        CALLEE_SAVED_REGS
            .iter()
            .map(|&r| LocEq {
                loc_id: u32::from(r),
                val_tag: 2,
                val_data: u64::from(r),
            })
            .collect()
    };

    let build_split_loop = || -> Witness {
        let mut eqs = Vec::new();
        let mut spans = Vec::new();
        let s0 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RDI),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_RSI),
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s0, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s0)));

        let s1 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s1, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s1)));

        let s2 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RAX),
            val_tag: 1,
            val_data: 2,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s2, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s2)));

        let s3 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RAX),
            val_tag: 1,
            val_data: 2,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s3, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s3)));

        let s4 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RAX),
            val_tag: 1,
            val_data: 2,
        });
        eqs.extend(cs_eqs());
        spans.push((s4, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s4)));

        Witness {
            arity: 2,
            src_entry: 0,
            tgt_entry: 0,
            peak_stack_bytes: 16,
            src_blocks: vec![
                SrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_or_ret: 0,
                    rhs: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    reserved: 0,
                },
                SrcBlk {
                    ops_start: 1,
                    ops_len: 0,
                    term_kind: 1,
                    cmp_op: 2,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 2,
                    else_blk: 3,
                    reserved: 0,
                },
                SrcBlk {
                    ops_start: 1,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_or_ret: 0,
                    rhs: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    reserved: 0,
                },
                SrcBlk {
                    ops_start: 2,
                    ops_len: 0,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    reserved: 0,
                },
            ],
            tgt_blocks: vec![
                TgtBlk {
                    ops_start: 0,
                    ops_len: 2,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    origin_kind: 1,
                    origin_src: 0,
                    origin_rank: 1,
                },
                TgtBlk {
                    ops_start: 2,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 2,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                },
                TgtBlk {
                    ops_start: 3,
                    ops_len: 1,
                    term_kind: 1,
                    cmp_op: 2,
                    lhs_reg: REG_RAX,
                    rhs_reg: REG_RCX,
                    then_or_jmp: 3,
                    else_blk: 4,
                    origin_kind: 0,
                    origin_src: 1,
                    origin_rank: 0,
                },
                TgtBlk {
                    ops_start: 4,
                    ops_len: 2,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 2,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 2,
                    origin_rank: 0,
                },
                TgtBlk {
                    ops_start: 6,
                    ops_len: 0,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 3,
                    origin_rank: 0,
                },
            ],
            entry_spans: spans,
            src_ops: vec![
                SrcOp {
                    kind: 0,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 0,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 2,
                    rhs: 1,
                    imm: 0,
                },
            ],
            tgt_ops: vec![
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 0,
                    src1: REG_RDI,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 1,
                    src1: REG_RSI,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 1,
                    bin_op: 0,
                    dst_or_slot: REG_RAX,
                    src1: 0,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_RCX,
                    src1: 0,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_RDX,
                    src1: 1,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 0,
                    dst_or_slot: REG_RAX,
                    src1: REG_RAX,
                    src2_or_dst2: REG_RDX,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
            ],
            entry_eqs: eqs,
        }
    };

    let build_parcopy_cs = || -> Witness {
        let mut eqs = Vec::new();
        let mut spans = Vec::new();
        let s0 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RDI),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_RSI),
            val_tag: 1,
            val_data: 1,
        });
        eqs.extend(cs_eqs());
        spans.push((s0, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s0)));

        let s1 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_RBX),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R12),
            val_tag: 1,
            val_data: 1,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 2,
            val_data: u64::from(REG_RBX),
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 2,
            val_data: u64::from(REG_R12),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R13),
            val_tag: 2,
            val_data: u64::from(REG_R13),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R14),
            val_tag: 2,
            val_data: u64::from(REG_R14),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R15),
            val_tag: 2,
            val_data: u64::from(REG_R15),
        });
        spans.push((s1, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s1)));

        let s2 = u32::try_from(eqs.len()).unwrap_or(0);
        eqs.push(LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 1,
            val_data: 1,
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R11),
            val_tag: 1,
            val_data: 0,
        });
        eqs.push(LocEq {
            loc_id: 14,
            val_tag: 2,
            val_data: u64::from(REG_RBX),
        });
        eqs.push(LocEq {
            loc_id: 15,
            val_tag: 2,
            val_data: u64::from(REG_R12),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R13),
            val_tag: 2,
            val_data: u64::from(REG_R13),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R14),
            val_tag: 2,
            val_data: u64::from(REG_R14),
        });
        eqs.push(LocEq {
            loc_id: u32::from(REG_R15),
            val_tag: 2,
            val_data: u64::from(REG_R15),
        });
        spans.push((s2, u32::try_from(eqs.len()).unwrap_or(0).saturating_sub(s2)));

        Witness {
            arity: 2,
            src_entry: 0,
            tgt_entry: 0,
            peak_stack_bytes: 16,
            src_blocks: vec![SrcBlk {
                ops_start: 0,
                ops_len: 1,
                term_kind: 2,
                cmp_op: 0,
                lhs_or_ret: 2,
                rhs: 0,
                then_or_jmp: 0,
                else_blk: 0,
                reserved: 0,
            }],
            tgt_blocks: vec![
                TgtBlk {
                    ops_start: 0,
                    ops_len: 3,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 1,
                    else_blk: 0,
                    origin_kind: 1,
                    origin_src: 0,
                    origin_rank: 2,
                },
                TgtBlk {
                    ops_start: 3,
                    ops_len: 1,
                    term_kind: 0,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 2,
                    else_blk: 0,
                    origin_kind: 1,
                    origin_src: 0,
                    origin_rank: 1,
                },
                TgtBlk {
                    ops_start: 4,
                    ops_len: 3,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                },
            ],
            entry_spans: spans,
            src_ops: vec![SrcOp {
                kind: 2,
                bin_op: 5,
                dst: 2,
                lhs: 0,
                rhs: 1,
                imm: 0,
            }],
            tgt_ops: vec![
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 0,
                    src1: REG_RBX,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 2,
                    bin_op: 0,
                    dst_or_slot: 1,
                    src1: REG_R12,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 5,
                    bin_op: 0,
                    dst_or_slot: REG_RBX,
                    src1: REG_RDI,
                    src2_or_dst2: REG_R12,
                    par_src2: REG_RSI,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 5,
                    bin_op: 0,
                    dst_or_slot: REG_R10,
                    src1: REG_R12,
                    src2_or_dst2: REG_R11,
                    par_src2: REG_RBX,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 5,
                    dst_or_slot: REG_RAX,
                    src1: REG_R11,
                    src2_or_dst2: REG_R10,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_RBX,
                    src1: 0,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 3,
                    bin_op: 0,
                    dst_or_slot: REG_R12,
                    src1: 1,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
            ],
            entry_eqs: eqs,
        }
    };

    let build_6arg_ops = || -> Witness {
        let mut eqs = Vec::new();
        for (i, &r) in ABI_ARG_REGS.iter().enumerate() {
            eqs.push(LocEq {
                loc_id: u32::from(r),
                val_tag: 1,
                val_data: u64::try_from(i).unwrap_or(0),
            });
        }
        eqs.extend(cs_eqs());
        let len0 = u32::try_from(eqs.len()).unwrap_or(0);
        Witness {
            arity: 6,
            src_entry: 0,
            tgt_entry: 0,
            peak_stack_bytes: 0,
            src_blocks: vec![SrcBlk {
                ops_start: 0,
                ops_len: 5,
                term_kind: 2,
                cmp_op: 0,
                lhs_or_ret: 10,
                rhs: 0,
                then_or_jmp: 0,
                else_blk: 0,
                reserved: 0,
            }],
            tgt_blocks: vec![TgtBlk {
                ops_start: 0,
                ops_len: 6,
                term_kind: 2,
                cmp_op: 0,
                lhs_reg: 0,
                rhs_reg: 0,
                then_or_jmp: 0,
                else_blk: 0,
                origin_kind: 0,
                origin_src: 0,
                origin_rank: 0,
            }],
            entry_spans: vec![(0, len0)],
            src_ops: vec![
                SrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 6,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 2,
                    dst: 7,
                    lhs: 2,
                    rhs: 3,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 5,
                    dst: 8,
                    lhs: 4,
                    rhs: 5,
                    imm: 0,
                },
                SrcOp {
                    kind: 2,
                    bin_op: 3,
                    dst: 9,
                    lhs: 6,
                    rhs: 7,
                    imm: 0,
                },
                SrcOp {
                    kind: 1,
                    bin_op: 0,
                    dst: 10,
                    lhs: 9,
                    rhs: 0,
                    imm: 0,
                },
            ],
            tgt_ops: vec![
                TgtOp {
                    kind: 4,
                    bin_op: 0,
                    dst_or_slot: REG_R10,
                    src1: REG_RDI,
                    src2_or_dst2: REG_RSI,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 2,
                    dst_or_slot: REG_R11,
                    src1: REG_RDX,
                    src2_or_dst2: REG_RCX,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 5,
                    dst_or_slot: REG_R8,
                    src1: REG_R8,
                    src2_or_dst2: REG_R9,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 4,
                    bin_op: 3,
                    dst_or_slot: REG_R10,
                    src1: REG_R10,
                    src2_or_dst2: REG_R11,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 0,
                    bin_op: 0,
                    dst_or_slot: REG_RDX,
                    src1: REG_R10,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
                TgtOp {
                    kind: 0,
                    bin_op: 0,
                    dst_or_slot: REG_RAX,
                    src1: REG_RDX,
                    src2_or_dst2: 0,
                    par_src2: 0,
                    reserved: 0,
                    imm: 0,
                },
            ],
            entry_eqs: eqs,
        }
    };

    let append_eq_to_block = |w: &mut Witness, blk_idx: usize, extra: LocEq| {
        let (st, ln) = w.entry_spans[blk_idx];
        let st_u = usize::try_from(st).unwrap_or(0);
        let ln_u = usize::try_from(ln).unwrap_or(0);
        let mut copy = w.entry_eqs[st_u..st_u + ln_u].to_vec();
        copy.push(extra);
        let new_st = u32::try_from(w.entry_eqs.len()).unwrap_or(0);
        let new_ln = u32::try_from(copy.len()).unwrap_or(0);
        w.entry_eqs.extend(copy);
        w.entry_spans[blk_idx] = (new_st, new_ln);
    };

    let mut cases: Vec<(&str, Vec<u8>, u64, u64, i64)> = Vec::new();
    let pos_loop = encode(&build_split_loop());
    cases.push((
        "cfg_pos_split_loop_spill",
        pos_loop.clone(),
        CFG_MIN_LEN,
        0,
        0,
    ));
    cases.push((
        "cfg_pos_parcopy_cs_spill",
        encode(&build_parcopy_cs()),
        CFG_MIN_LEN,
        0,
        0,
    ));
    cases.push((
        "cfg_pos_6arg_all_ops",
        encode(&build_6arg_ops()),
        CFG_MIN_LEN,
        0,
        0,
    ));

    // -1: bad magic, truncated length, non-zero flags
    let mut bad_magic = pos_loop.clone();
    put_u64(&mut bad_magic, 0, 0xDEAD_BEEF);
    cases.push(("cfg_neg_bad_magic", bad_magic, CFG_MIN_LEN, 0, -1));
    cases.push((
        "cfg_neg_trunc_len",
        pos_loop.clone(),
        CFG_MIN_LEN - 1,
        0,
        -1,
    ));
    cases.push(("cfg_neg_nonzero_flags", pos_loop, CFG_MIN_LEN, 1, -1));

    // -2: duplicate entry loc, invalid savedCs register
    let mut dup_loc = build_6arg_ops();
    dup_loc.entry_eqs.push(LocEq {
        loc_id: u32::from(REG_RDI),
        val_tag: 1,
        val_data: 0,
    });
    dup_loc.entry_spans[0].1 = dup_loc.entry_spans[0].1.saturating_add(1);
    cases.push((
        "cfg_neg_dup_entry_loc",
        encode(&dup_loc),
        CFG_MIN_LEN,
        0,
        -2,
    ));

    let mut bad_cs = build_6arg_ops();
    bad_cs.entry_eqs.push(LocEq {
        loc_id: u32::from(REG_RAX),
        val_tag: 2,
        val_data: u64::from(REG_RAX),
    });
    bad_cs.entry_spans[0].1 = bad_cs.entry_spans[0].1.saturating_add(1);
    cases.push((
        "cfg_neg_bad_saved_cs_reg",
        encode(&bad_cs),
        CFG_MIN_LEN,
        0,
        -2,
    ));

    // -3: entry contract violation (arbitrary stackMem0) -> Site 1 call_sw fail
    let mut sm0 = build_6arg_ops();
    sm0.entry_eqs.push(LocEq {
        loc_id: 14,
        val_tag: 3,
        val_data: 0,
    });
    sm0.entry_spans[0].1 = sm0.entry_spans[0].1.saturating_add(1);
    cases.push(("cfg_neg_entry_stackmem0", encode(&sm0), CFG_MIN_LEN, 0, -3));

    // -4: uninitialized reload
    let mut uninit_rl = build_split_loop();
    uninit_rl.tgt_ops[3].src1 = 2;
    uninit_rl.peak_stack_bytes = 24;
    cases.push((
        "cfg_neg_uninit_reload",
        encode(&uninit_rl),
        CFG_MIN_LEN,
        0,
        -4,
    ));

    // -5: peak stack exceeded
    let mut ov_stk = build_split_loop();
    ov_stk.peak_stack_bytes = 8;
    cases.push((
        "cfg_neg_peak_stack_exceeded",
        encode(&ov_stk),
        CFG_MIN_LEN,
        0,
        -5,
    ));

    // -6: binOp in inserted block
    let mut ins_alu = build_split_loop();
    ins_alu.tgt_ops[0] = TgtOp {
        kind: 4,
        bin_op: 0,
        dst_or_slot: REG_RAX,
        src1: REG_RDI,
        src2_or_dst2: REG_RSI,
        par_src2: 0,
        reserved: 0,
        imm: 0,
    };
    cases.push((
        "cfg_neg_binop_in_inserted",
        encode(&ins_alu),
        CFG_MIN_LEN,
        0,
        -6,
    ));

    // -7: parCopy2 interference
    let mut par_int = build_parcopy_cs();
    par_int.tgt_ops[2].src2_or_dst2 = REG_RBX;
    cases.push((
        "cfg_neg_parcopy_interference",
        encode(&par_int),
        CFG_MIN_LEN,
        0,
        -7,
    ));

    // -8: callee-saved clobber at ret
    let mut cs_clob = build_parcopy_cs();
    cs_clob.tgt_blocks[2].ops_len = 2;
    cases.push((
        "cfg_neg_callee_saved_clobber",
        encode(&cs_clob),
        CFG_MIN_LEN,
        0,
        -8,
    ));

    // -9: inserted rank cycle (Site 2 rank check -> -2 -> -9)
    let mut rk_cyc = build_parcopy_cs();
    rk_cyc.tgt_blocks[1].origin_rank = 2;
    cases.push((
        "cfg_neg_inserted_rank_cycle",
        encode(&rk_cyc),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken inserted edge entailment (Site 2 entailment fail)
    let mut bad_ins_ent = build_split_loop();
    append_eq_to_block(
        &mut bad_ins_ent,
        1,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 77,
        },
    );
    cases.push((
        "cfg_neg_inserted_edge_entail_fail",
        encode(&bad_ins_ent),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken fromSrc jmp edge entailment (Site 3 entailment fail)
    let mut bad_jmp_ent = build_split_loop();
    append_eq_to_block(
        &mut bad_jmp_ent,
        2,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 123,
        },
    );
    cases.push((
        "cfg_neg_jmp_edge_entail_fail",
        encode(&bad_jmp_ent),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken fromSrc branch then edge entailment (Site 4 entailment fail)
    let mut bad_br_then = build_split_loop();
    append_eq_to_block(
        &mut bad_br_then,
        3,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 99,
        },
    );
    cases.push((
        "cfg_neg_branch_then_entail_fail",
        encode(&bad_br_then),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    // -9: broken fromSrc branch else edge entailment (Site 5 entailment fail)
    let mut bad_br_else = build_split_loop();
    append_eq_to_block(
        &mut bad_br_else,
        4,
        LocEq {
            loc_id: u32::from(REG_R10),
            val_tag: 3,
            val_data: 88,
        },
    );
    cases.push((
        "cfg_neg_branch_else_entail_fail",
        encode(&bad_br_else),
        CFG_MIN_LEN,
        0,
        -9,
    ));

    let witness_len = original
        .entry_pre()
        .readable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(CFG_BUF_LEN))
        .unwrap_or(CFG_BUF_LEN);
    let orig_work_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let prom_work_len = promoted
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(4096))
        .unwrap_or(4096);
    let cmp_work_len = orig_work_len.min(prom_work_len);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let mut vectors_checked: u64 = 0;
    for (label, witness_bytes, len_arg, flags, expected_rc) in &cases {
        let mut orig_regions = [
            PromoteMemRegion::new(WITNESS_BASE, witness_len),
            PromoteMemRegion::new(WORK_BASE, orig_work_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(WITNESS_BASE, witness_len),
            PromoteMemRegion::new(WORK_BASE, prom_work_len),
        ];
        let copy_len = witness_bytes.len().min(witness_len);
        orig_regions[0].bytes[..copy_len].copy_from_slice(&witness_bytes[..copy_len]);
        let witness_snapshot = orig_regions[0].bytes.clone();
        prom_regions[0].bytes.copy_from_slice(&witness_snapshot);
        orig_regions[1].bytes.fill(0xCC);
        prom_regions[1].bytes.fill(0xCC);

        let orig_rc = promote_eval_prog(
            original,
            [WITNESS_BASE, WORK_BASE, *len_arg, *flags],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [WITNESS_BASE, WORK_BASE, *len_arg, *flags],
            &mut prom_regions,
            callees,
            0,
        )?;
        ensure_promote_return_eq(label, *expected_rc, orig_rc, prom_rc)?;
        ensure_promote_eq(
            &orig_regions[1].bytes[..cmp_work_len],
            &prom_regions[1].bytes[..cmp_work_len],
            || format!("{label}: %work scratch/audit buffer [0..{cmp_work_len}) diverged"),
        )?;
        ensure_cli_ok(
            orig_regions[0].bytes == witness_snapshot && prom_regions[0].bytes == witness_snapshot,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || format!("{label}: read-only %witness buffer was mutated"),
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn run_sql_btree_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const DB_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const DB_LEN: usize = 524_288;
    const IO_LEN: usize = 256;
    const IO_SENTINEL: u8 = 0xA5;

    const OP_INIT_DB: u64 = 1;
    const OP_INSERT_ROW: u64 = 2;
    const OP_POINT_LOOKUP: u64 = 3;
    const OP_RANGE_SCAN_AGG: u64 = 4;
    const OP_UPDATE_ROW: u64 = 5;
    const OP_DELETE_ROW: u64 = 6;
    const OP_VALIDATE_DB: u64 = 7;

    let db_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(DB_LEN))
        .unwrap_or(DB_LEN);
    let io_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(IO_LEN))
        .unwrap_or(IO_LEN);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let put_le64 = |buf: &mut [u8], off: usize, v: i64| {
        buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    };
    let get_le64 = |buf: &[u8], off: usize| -> i64 { read_le_u64(buf, off) as i64 };
    let get_be16 = |buf: &[u8], off: usize| -> u16 { u16::from_be_bytes([buf[off], buf[off + 1]]) };
    let put_be16 = |buf: &mut [u8], off: usize, v: u16| {
        buf[off..off + 2].copy_from_slice(&v.to_be_bytes());
    };
    let put_be32 = |buf: &mut [u8], off: usize, v: u32| {
        buf[off..off + 4].copy_from_slice(&v.to_be_bytes());
    };

    let run_step = |label: &str,
                    op: u64,
                    io_a: i64,
                    io_b: i64,
                    expected_rc: i64,
                    orig_regions: &mut [PromoteMemRegion],
                    prom_regions: &mut [PromoteMemRegion]|
     -> Result<(), CliError> {
        orig_regions[1].bytes.fill(IO_SENTINEL);
        prom_regions[1].bytes.fill(IO_SENTINEL);
        put_le64(&mut orig_regions[1].bytes, 0, io_a);
        put_le64(&mut orig_regions[1].bytes, 8, io_b);
        put_le64(&mut prom_regions[1].bytes, 0, io_a);
        put_le64(&mut prom_regions[1].bytes, 8, io_b);

        let orig_rc = promote_eval_prog(
            original,
            [DB_BASE, IO_BASE, op, 0],
            orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [DB_BASE, IO_BASE, op, 0],
            prom_regions,
            callees,
            0,
        )?;

        ensure_promote_return_eq(label, expected_rc, orig_rc, prom_rc)?;
        ensure_promote_eq(&orig_regions[1].bytes, &prom_regions[1].bytes, || {
            format!("{label}: %io buffer [0..{io_len}) diverged")
        })?;
        ensure_cli_ok(
            !prom_regions[1].bytes[48..io_len]
                .iter()
                .any(|&b| b != IO_SENTINEL),
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || format!("{label}: promoted kernel leaked scratch bytes into %io[48..{io_len})"),
        )?;
        if orig_regions[0].bytes != prom_regions[0].bytes {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("{label}: %db arena [0..{db_len}) diverged"),
            ));
        }
        Ok(())
    };

    let mut vectors_checked: u64 = 0;

    // 1. Single-leaf lifecycle across 1-byte..9-byte varints (positive + negative i64 rowids).
    let mut orig_s1 = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];
    let mut prom_s1 = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];

    run_step(
        "sql_init_db",
        OP_INIT_DB,
        0,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);
    run_step(
        "sql_validate_empty",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);
    run_step(
        "sql_unknown_op_99",
        99,
        0,
        0,
        -1,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);
    run_step(
        "sql_lookup_empty",
        OP_POINT_LOOKUP,
        42,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    let diverse_rows: [(i64, i64); 10] = [
        (i64::MIN, -1000),
        (-42, -420),
        (-1, -1),
        (0, 0),
        (1, 10),
        (127, 1270),
        (128, 1280),
        (16_384, 163_840),
        (1_000_000, 999),
        (i64::MAX, 7_777_777),
    ];
    for &(rowid, val) in &diverse_rows {
        run_step(
            "sql_insert_diverse",
            OP_INSERT_ROW,
            rowid,
            val,
            1,
            &mut orig_s1,
            &mut prom_s1,
        )?;
    }
    vectors_checked = vectors_checked.saturating_add(1);

    // Duplicate rowid -> -2.
    run_step(
        "sql_insert_dup_rowid",
        OP_INSERT_ROW,
        -42,
        9999,
        -2,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Point lookups (existing 9-byte negative, 1-byte, 9-byte i64::MAX, absent).
    for &(rowid, expected_val) in &[
        (i64::MIN, -1000i64),
        (-1, -1),
        (128, 1280),
        (i64::MAX, 7_777_777),
    ] {
        run_step(
            "sql_lookup_diverse",
            OP_POINT_LOOKUP,
            rowid,
            0,
            1,
            &mut orig_s1,
            &mut prom_s1,
        )?;
        let got_val = get_le64(&prom_s1[1].bytes, 8);
        ensure_promote_eq(&got_val, &expected_val, || {
            format!("sql_lookup_diverse({rowid}): val mismatch (got={got_val}, expected={expected_val})")
        })?;
    }
    run_step(
        "sql_lookup_absent",
        OP_POINT_LOOKUP,
        555,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Update row in-place & absent update.
    run_step(
        "sql_update_present",
        OP_UPDATE_ROW,
        128,
        4242,
        1,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    run_step(
        "sql_update_absent",
        OP_UPDATE_ROW,
        555,
        4242,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Range scan aggregation on single leaf.
    run_step(
        "sql_range_agg_single_leaf",
        OP_RANGE_SCAN_AGG,
        -500,
        5000,
        7,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    if get_le64(&prom_s1[1].bytes, 16) != 7
        || get_le64(&prom_s1[1].bytes, 24) != (-420 - 1 + 0 + 10 + 1270 + 4242 + 999)
        || get_le64(&prom_s1[1].bytes, 32) != -420
        || get_le64(&prom_s1[1].bytes, 40) != 4242
    {
        return Err(CliError::fail(
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            "sql_range_agg_single_leaf: aggregate (count/sum/min/max) mismatch",
        ));
    }
    vectors_checked = vectors_checked.saturating_add(1);

    // Delete from single leaf (exercises leaf compaction Sites 6 & 7) + absent delete + validate.
    run_step(
        "sql_delete_single_leaf",
        OP_DELETE_ROW,
        -42,
        0,
        1,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    run_step(
        "sql_delete_absent",
        OP_DELETE_ROW,
        -42,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    run_step(
        "sql_validate_single_leaf",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_s1,
        &mut prom_s1,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // 2. Multi-page B-Tree split suite (Case 1 first split + Case 2 interior splits into 4 leaves).
    let mut orig_mp = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];
    let mut prom_mp = [
        PromoteMemRegion::new(DB_BASE, db_len),
        PromoteMemRegion::new(IO_BASE, io_len),
    ];
    run_step(
        "sql_mp_init",
        OP_INIT_DB,
        0,
        0,
        0,
        &mut orig_mp,
        &mut prom_mp,
    )?;

    const BASE_9B_ROWID: i64 = 1i64 << 56;
    let insert_seq_rows = |label: &str,
                           range: std::ops::Range<i64>,
                           orig_db: &mut [PromoteMemRegion; 2],
                           prom_db: &mut [PromoteMemRegion; 2]|
     -> Result<(), CliError> {
        for idx in range {
            run_step(
                label,
                OP_INSERT_ROW,
                BASE_9B_ROWID + idx * 10,
                idx * 3 - 200,
                1,
                orig_db,
                prom_db,
            )?;
        }
        Ok(())
    };
    insert_seq_rows("sql_mp_fill_leaf", 0..177, &mut orig_mp, &mut prom_mp)?;

    // Snapshot full single leaf for `-3` (arena full) negative control before Case 1 split.
    let full_leaf_snapshot = orig_mp[0].bytes.clone();
    {
        let mut orig_full = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_full = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        orig_full[0].bytes.copy_from_slice(&full_leaf_snapshot);
        prom_full[0].bytes.copy_from_slice(&full_leaf_snapshot);
        put_be32(&mut orig_full[0].bytes, 28, 127);
        put_be32(&mut prom_full[0].bytes, 28, 127);
        run_step(
            "sql_neg_arena_full_split",
            OP_INSERT_ROW,
            BASE_9B_ROWID + 177 * 10,
            500,
            -3,
            &mut orig_full,
            &mut prom_full,
        )?;
        vectors_checked = vectors_checked.saturating_add(1);
    }

    // 178th insert triggers Case 1 split (Sites 11, 12, 13, 14).
    run_step(
        "sql_mp_split_case1",
        OP_INSERT_ROW,
        BASE_9B_ROWID + 177 * 10,
        177 * 3 - 200,
        1,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    if prom_mp[0].bytes[4096] != 0x05 {
        return Err(CliError::fail(
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            "sql_mp_split_case1: Page 2 did not promote to 0x05 interior root",
        ));
    }
    vectors_checked = vectors_checked.saturating_add(1);

    // Insert 100 more rows into right leaf -> Case 2 split (Sites 1, 9, 10, 13, 14) -> 3 leaves.
    insert_seq_rows("sql_mp_split_case2", 178..278, &mut orig_mp, &mut prom_mp)?;
    // Insert 95 rows into left leaf (interleaved keys) -> non-rightmost Case 2 split -> 4 leaves.
    for idx in 0..95i64 {
        let rowid = BASE_9B_ROWID + idx * 10 + 1;
        let val = idx - 50;
        run_step(
            "sql_mp_split_case2_left",
            OP_INSERT_ROW,
            rowid,
            val,
            1,
            &mut orig_mp,
            &mut prom_mp,
        )?;
    }
    let interior_cell_cnt = get_be16(&prom_mp[0].bytes, 4099);
    ensure_cli_ok(
        interior_cell_cnt >= 2,
        "E_PROMOTE_DIFFERENTIAL_MISMATCH",
        || {
            format!(
                "sql_mp_split_case2: expected >= 2 interior separator cells, got {interior_cell_cnt}"
            )
        },
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Multi-page validate (Sites 17, 18, 19, 20), point lookups across leaves, and range agg (Sites 15, 16).
    run_step(
        "sql_mp_validate",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    for &(rowid, expected_val) in &[
        (BASE_9B_ROWID, -200i64),
        (BASE_9B_ROWID + 50 * 10 + 1, 0),
        (BASE_9B_ROWID + 200 * 10, 400),
        (BASE_9B_ROWID + 277 * 10, 631),
    ] {
        run_step(
            "sql_mp_lookup",
            OP_POINT_LOOKUP,
            rowid,
            0,
            1,
            &mut orig_mp,
            &mut prom_mp,
        )?;
        if get_le64(&prom_mp[1].bytes, 8) != expected_val {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!("sql_mp_lookup({rowid}): unexpected val"),
            ));
        }
    }
    vectors_checked = vectors_checked.saturating_add(1);

    run_step(
        "sql_mp_range_agg_all",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        i64::MAX,
        278 + 95,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // Save clean 4-leaf multi-page DB snapshot for adversarial corruption controls (-10..-18).
    let multipage_snapshot = orig_mp[0].bytes.clone();

    // 3. Empty a non-root child leaf to trigger interior rebuild (Site 8) + freelist unlink, then validate.
    let mut deleted_any_leaf = false;
    let initial_interior_k = get_be16(&prom_mp[0].bytes, 4099);
    for idx in (160..278i64).rev() {
        let rowid = BASE_9B_ROWID + idx * 10;
        run_step(
            "sql_mp_delete_empty_leaf",
            OP_DELETE_ROW,
            rowid,
            0,
            1,
            &mut orig_mp,
            &mut prom_mp,
        )?;
        if get_be16(&prom_mp[0].bytes, 4099) < initial_interior_k {
            deleted_any_leaf = true;
            break;
        }
    }
    if !deleted_any_leaf {
        return Err(CliError::fail(
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            "sql_mp_delete_empty_leaf: failed to trigger non-root leaf unlink / Site 8",
        ));
    }
    run_step(
        "sql_mp_validate_after_unlink",
        OP_VALIDATE_DB,
        0,
        0,
        0,
        &mut orig_mp,
        &mut prom_mp,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // 4. Adversarial corruption & page-boundary varint OOB suite (-10..-18).
    let run_corrupt = |label: &str,
                       op: u64,
                       io_a: i64,
                       expected_rc: i64,
                       mutate: &dyn Fn(&mut [u8])|
     -> Result<(), CliError> {
        let mut orig_c = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        let mut prom_c = [
            PromoteMemRegion::new(DB_BASE, db_len),
            PromoteMemRegion::new(IO_BASE, io_len),
        ];
        orig_c[0].bytes.copy_from_slice(&multipage_snapshot);
        mutate(&mut orig_c[0].bytes);
        prom_c[0].bytes.copy_from_slice(&orig_c[0].bytes);
        run_step(label, op, io_a, 0, expected_rc, &mut orig_c, &mut prom_c)
    };

    // -10: bad header magic
    run_corrupt("sql_neg_bad_magic", OP_VALIDATE_DB, 0, -10, &|db| {
        db[0] ^= 0xFF;
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -11: bad page size
    run_corrupt("sql_neg_bad_page_size", OP_VALIDATE_DB, 0, -11, &|db| {
        put_be16(db, 16, 2048);
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -12: page_count < 2 and fcc != version_valid_for
    run_corrupt("sql_neg_bad_page_count", OP_VALIDATE_DB, 0, -12, &|db| {
        put_be32(db, 28, 1);
    })?;
    run_corrupt("sql_neg_fcc_mismatch", OP_VALIDATE_DB, 0, -12, &|db| {
        put_be32(db, 92, 0);
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -13: invalid Page 1 sqlite_master header
    run_corrupt("sql_neg_bad_page1_hdr", OP_VALIDATE_DB, 0, -13, &|db| {
        db[100] = 0x05;
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -14: invalid Page 2 root type
    run_corrupt("sql_neg_bad_page2_type", OP_VALIDATE_DB, 0, -14, &|db| {
        db[4096] = 0x0A;
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -15 & -16: interior Page 2 key varint truncated at 4096 B boundary (Site 1 -> -15, Site 17 -> -16)
    let trunc_interior_key = |db: &mut [u8]| {
        put_be16(db, 4108, 4091);
        put_be32(db, 4096 + 4091, 3);
        db[4096 + 4095] = 0x80;
    };
    run_corrupt(
        "sql_neg_interior_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -15,
        &trunc_interior_key,
    )?;
    run_corrupt(
        "sql_neg_interior_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -16,
        &trunc_interior_key,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -16: interior separator keys not strictly ascending
    run_corrupt(
        "sql_neg_interior_sep_order",
        OP_VALIDATE_DB,
        0,
        -16,
        &|db| {
            let p0 = get_be16(db, 4108);
            let p1 = get_be16(db, 4110);
            put_be16(db, 4108, p1);
            put_be16(db, 4110, p0);
        },
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -17: leaf cell payload_size & rowid varints truncated at 4096 B boundary
    let leaf3_off: usize = 8192;
    let corrupt_leaf_tail = |db: &mut [u8], cell_ptr: u16, tail: &[u8]| {
        let cnt = usize::from(get_be16(db, leaf3_off + 3));
        let mid = cnt / 2;
        put_be16(db, leaf3_off + 8 + mid * 2, cell_ptr);
        put_be16(db, leaf3_off + 8, cell_ptr);
        let start = leaf3_off + usize::from(cell_ptr);
        db[start..start + tail.len()].copy_from_slice(tail);
    };
    let trunc_leaf_pl = |db: &mut [u8]| corrupt_leaf_tail(db, 4095, &[0x80]);
    run_corrupt(
        "sql_neg_leaf_pl_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -17,
        &trunc_leaf_pl,
    )?;
    run_corrupt(
        "sql_neg_leaf_pl_varint_oob_agg",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        -17,
        &trunc_leaf_pl,
    )?;
    run_corrupt(
        "sql_neg_leaf_pl_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -17,
        &trunc_leaf_pl,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    let trunc_leaf_rowid = |db: &mut [u8]| corrupt_leaf_tail(db, 4094, &[11, 0x80]);
    run_corrupt(
        "sql_neg_leaf_rowid_varint_oob_lookup",
        OP_POINT_LOOKUP,
        BASE_9B_ROWID,
        -17,
        &trunc_leaf_rowid,
    )?;
    run_corrupt(
        "sql_neg_leaf_rowid_varint_oob_agg",
        OP_RANGE_SCAN_AGG,
        i64::MIN,
        -17,
        &trunc_leaf_rowid,
    )?;
    run_corrupt(
        "sql_neg_leaf_rowid_varint_oob_validate",
        OP_VALIDATE_DB,
        0,
        -17,
        &trunc_leaf_rowid,
    )?;
    vectors_checked = vectors_checked.saturating_add(1);

    // -18: leaf rowids out of ascending order
    run_corrupt("sql_neg_leaf_rowid_order", OP_VALIDATE_DB, 0, -18, &|db| {
        let p0 = get_be16(db, leaf3_off + 8);
        let p1 = get_be16(db, leaf3_off + 10);
        put_be16(db, leaf3_off + 8, p1);
        put_be16(db, leaf3_off + 10, p0);
    })?;
    vectors_checked = vectors_checked.saturating_add(1);

    Ok(vectors_checked)
}

fn run_sql_vdbe_differential_suite(
    original: &noble_ssa_ast::StoreWorldSsaProgram,
    promoted: &noble_ssa_ast::StoreWorldSsaProgram,
    callees: &BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram>,
) -> Result<u64, CliError> {
    const SQL_BASE: u64 = 0x1000_0000;
    const VDBE_BASE: u64 = 0x2000_0000;
    const SQL_BUF_LEN: usize = 4096;
    const VDBE_BUF_LEN: usize = 1024;
    const SQL_SENTINEL: u8 = 0x5A;
    const VDBE_SENTINEL: u8 = 0xA5;
    const VDBE_MAGIC: u64 = 0x5644_4245_4E4F_424C;

    let sql_len = original
        .entry_pre()
        .readable_const
        .iter()
        .find(|&&(idx, _)| idx == 0)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(SQL_BUF_LEN))
        .unwrap_or(SQL_BUF_LEN);
    let vdbe_len = original
        .entry_pre()
        .writable_const
        .iter()
        .find(|&&(idx, _)| idx == 1)
        .map(|&(_, sz)| usize::try_from(sz).unwrap_or(VDBE_BUF_LEN))
        .unwrap_or(VDBE_BUF_LEN);
    let empty_callees: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();

    let get_le_u64 = read_le_u64;

    let build_multi_insert = |rows: usize| -> String {
        let mut q = String::from("INSERT INTO items VALUES ");
        for idx in 1..=rows {
            if idx > 1 {
                q.push_str(", ");
            }
            q.push_str(&format!("({idx}, {})", idx * 10));
        }
        q
    };
    let insert_24_rows = build_multi_insert(24);
    let insert_25_rows = build_multi_insert(25);

    struct SqlVdbeVector<'a> {
        label: &'a str,
        sql: &'a str,
        len_override: Option<u64>,
        expected_rc: i64,
        expected_kind: u64,
        expected_num_ops: u64,
    }

    let vectors: [SqlVdbeVector<'_>; 38] = [
        // Kind 1: CREATE_TABLE (Vein #29 Copy 1)
        SqlVdbeVector {
            label: "kind1_create_table_basic",
            sql: "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER NOT NULL)",
            len_override: None,
            expected_rc: 0,
            expected_kind: 1,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind1_create_table_if_not_exists",
            sql: "CREATE TABLE IF NOT EXISTS metrics (id INTEGER, val INTEGER, extra INTEGER);",
            len_override: None,
            expected_rc: 0,
            expected_kind: 1,
            expected_num_ops: 3,
        },
        // Kind 2: INSERT (single, explicit cols, swapped cols, multi-row, max 24 rows)
        SqlVdbeVector {
            label: "kind2_insert_single",
            sql: "INSERT INTO items VALUES (1, 100)",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind2_insert_explicit_cols",
            sql: "INSERT INTO items (id, val) VALUES (42, -999);",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind2_insert_swapped_cols",
            sql: "INSERT INTO items (val, id) VALUES (555, 7)",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind2_insert_multirow_3",
            sql: "INSERT INTO items VALUES (1, 10), (2, 20), (3, -30);",
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 6,
        },
        SqlVdbeVector {
            label: "kind2_insert_max_24_rows",
            sql: insert_24_rows.as_str(),
            len_override: None,
            expected_rc: 0,
            expected_kind: 2,
            expected_num_ops: 27,
        },
        // Kind 3: SELECT_POINT (Vein #29 Copy 2)
        SqlVdbeVector {
            label: "kind3_select_point_basic",
            sql: "SELECT * FROM items WHERE id = 42",
            len_override: None,
            expected_rc: 0,
            expected_kind: 3,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind3_select_point_min_sym_limit",
            sql: "SELECT id, val FROM items WHERE id = -9223372036854775807 LIMIT 1;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 3,
            expected_num_ops: 4,
        },
        // Kind 4: SELECT_RANGE_AGG (Vein #29 Copy 3)
        SqlVdbeVector {
            label: "kind4_select_agg_count_star",
            sql: "SELECT COUNT(*) FROM items",
            len_override: None,
            expected_rc: 0,
            expected_kind: 4,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind4_select_agg_all_between",
            sql: "SELECT COUNT(id), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -100 AND 500",
            len_override: None,
            expected_rc: 0,
            expected_kind: 4,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind4_select_agg_strict_bounds",
            sql: "SELECT SUM(val), MAX(val) FROM items WHERE val > 10 AND val < 100;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 4,
            expected_num_ops: 4,
        },
        // Kind 5: SELECT_SCAN (Vein #29 Copy 4)
        SqlVdbeVector {
            label: "kind5_select_scan_full",
            sql: "SELECT * FROM items",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind5_select_scan_where_order_desc_limit",
            sql: " \t\r\n sElEcT val, id FrOm Items WhErE val >= 0 AnD val <= 1000 OrDeR bY val DeSc LiMiT 25 ; ",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind5_select_scan_order_asc_limit0",
            sql: "SELECT id FROM items ORDER BY id ASC LIMIT 0",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        SqlVdbeVector {
            label: "kind5_select_scan_val_eq",
            sql: "SELECT * FROM items WHERE val = 77",
            len_override: None,
            expected_rc: 0,
            expected_kind: 5,
            expected_num_ops: 4,
        },
        // Kind 6: UPDATE (Vein #29 Copy 5)
        SqlVdbeVector {
            label: "kind6_update_basic",
            sql: "UPDATE items SET val = 9999 WHERE id = 42",
            len_override: None,
            expected_rc: 0,
            expected_kind: 6,
            expected_num_ops: 5,
        },
        SqlVdbeVector {
            label: "kind6_update_negative_val",
            sql: "UPDATE items SET val = -1234567890 WHERE id = 0;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 6,
            expected_num_ops: 5,
        },
        // Kind 7: DELETE (Vein #29 Copy 6)
        SqlVdbeVector {
            label: "kind7_delete_basic",
            sql: "DELETE FROM items WHERE id = 42",
            len_override: None,
            expected_rc: 0,
            expected_kind: 7,
            expected_num_ops: 5,
        },
        SqlVdbeVector {
            label: "kind7_delete_i64_max",
            sql: "DELETE FROM items WHERE id = 9223372036854775807;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 7,
            expected_num_ops: 5,
        },
        // Kinds 8..=11: BEGIN, COMMIT, ROLLBACK, PRAGMA_INTEGRITY_CHECK
        SqlVdbeVector {
            label: "kind8_begin_tx",
            sql: "BEGIN TRANSACTION;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 8,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind9_commit_tx",
            sql: "COMMIT",
            len_override: None,
            expected_rc: 0,
            expected_kind: 9,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind10_rollback_tx",
            sql: "ROLLBACK TRANSACTION",
            len_override: None,
            expected_rc: 0,
            expected_kind: 10,
            expected_num_ops: 3,
        },
        SqlVdbeVector {
            label: "kind11_pragma_integrity_check",
            sql: "pragma INTEGRITY_CHECK;",
            len_override: None,
            expected_rc: 0,
            expected_kind: 11,
            expected_num_ops: 3,
        },
        // Negative / fail-closed controls (-100..-109) + Site 1 / Site 3 rollback verification
        SqlVdbeVector {
            label: "neg_100_len_oob_4097",
            sql: "BEGIN",
            len_override: Some(4097),
            expected_rc: -100,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_101_empty_sql",
            sql: "",
            len_override: None,
            expected_rc: -101,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_101_whitespace_only",
            sql: "   \t\r\n   ",
            len_override: None,
            expected_rc: -101,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_102_unknown_keyword_drop",
            sql: "DROP TABLE items",
            len_override: None,
            expected_rc: -102,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_103_syntax_missing_proj",
            sql: "SELECT FROM items",
            len_override: None,
            expected_rc: -103,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_103_illegal_char",
            sql: "SELECT * FROM items WHERE id = @",
            len_override: None,
            expected_rc: -103,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_103_partial_multirow_insert_rollback",
            sql: "INSERT INTO items VALUES (1, 10), (2, 20), (3, ",
            len_override: None,
            expected_rc: -103,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_104_int_overflow_pos",
            sql: "SELECT * FROM items WHERE id = 9223372036854775808",
            len_override: None,
            expected_rc: -104,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_104_strict_gt_i64_max",
            sql: "SELECT * FROM items WHERE val > 9223372036854775807",
            len_override: None,
            expected_rc: -104,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_105_unsupported_join",
            sql: "SELECT * FROM items JOIN other",
            len_override: None,
            expected_rc: -105,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_105_unconditional_delete",
            sql: "DELETE FROM items",
            len_override: None,
            expected_rc: -105,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_105_insert_25_rows_overflow_rollback",
            sql: insert_25_rows.as_str(),
            len_override: None,
            expected_rc: -105,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_109_trailing_stmt_after_semi",
            sql: "BEGIN; SELECT * FROM items",
            len_override: None,
            expected_rc: -109,
            expected_kind: 0,
            expected_num_ops: 0,
        },
        SqlVdbeVector {
            label: "neg_109_trailing_garbage_insert_rollback",
            sql: "INSERT INTO items VALUES (1, 10), (2, 20); GARBAGE",
            len_override: None,
            expected_rc: -109,
            expected_kind: 0,
            expected_num_ops: 0,
        },
    ];

    let mut vectors_checked: u64 = 0;
    for vec_case in &vectors {
        let mut orig_regions = [
            PromoteMemRegion::new(SQL_BASE, sql_len),
            PromoteMemRegion::new(VDBE_BASE, vdbe_len),
        ];
        let mut prom_regions = [
            PromoteMemRegion::new(SQL_BASE, sql_len),
            PromoteMemRegion::new(VDBE_BASE, vdbe_len),
        ];

        orig_regions[0].bytes.fill(SQL_SENTINEL);
        let sql_bytes = vec_case.sql.as_bytes();
        let copy_len = sql_bytes.len().min(sql_len);
        orig_regions[0].bytes[..copy_len].copy_from_slice(&sql_bytes[..copy_len]);
        let sql_snapshot = orig_regions[0].bytes.clone();
        prom_regions[0].bytes.copy_from_slice(&sql_snapshot);

        // Pre-fill output buffer with 0xA5 sentinel to prove exact write footprint parity.
        orig_regions[1].bytes.fill(VDBE_SENTINEL);
        prom_regions[1].bytes.fill(VDBE_SENTINEL);

        let len_arg = vec_case
            .len_override
            .unwrap_or_else(|| u64::try_from(sql_bytes.len()).unwrap_or(0));

        let orig_rc = promote_eval_prog(
            original,
            [SQL_BASE, VDBE_BASE, len_arg, 0],
            &mut orig_regions,
            &empty_callees,
            0,
        )?;
        let prom_rc = promote_eval_prog(
            promoted,
            [SQL_BASE, VDBE_BASE, len_arg, 0],
            &mut prom_regions,
            callees,
            0,
        )?;

        verify_diff_rc_and_ro_buf(
            vec_case.label,
            vec_case.expected_rc,
            orig_rc,
            prom_rc,
            &orig_regions[0].bytes,
            &prom_regions[0].bytes,
            &sql_snapshot,
            "%sql buffer",
        )?;
        ensure_cli_ok(
            orig_regions[1].bytes == prom_regions[1].bytes,
            "E_PROMOTE_DIFFERENTIAL_MISMATCH",
            || {
                format!(
                    "{}: 1024 B %vdbe_out buffer diverged between original and promoted",
                    vec_case.label
                )
            },
        )?;
        if vec_case.expected_rc == 0 {
            let magic = get_le_u64(&prom_regions[1].bytes, 0);
            let kind = get_le_u64(&prom_regions[1].bytes, 8);
            let num_ops = get_le_u64(&prom_regions[1].bytes, 48);
            if magic != VDBE_MAGIC
                || kind != vec_case.expected_kind
                || num_ops != vec_case.expected_num_ops
            {
                return Err(CliError::fail(
                    "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                    format!(
                        "{}: VDBE header mismatch (magic=0x{magic:x}, kind={kind}, num_ops={num_ops})",
                        vec_case.label
                    ),
                ));
            }
        } else if prom_regions[1].bytes[..64].iter().any(|&b| b != 0) {
            return Err(CliError::fail(
                "E_PROMOTE_DIFFERENTIAL_MISMATCH",
                format!(
                    "{}: error path failed to zero %vdbe_out[0..64)",
                    vec_case.label
                ),
            ));
        }
        vectors_checked = vectors_checked.saturating_add(1);
    }

    Ok(vectors_checked)
}

fn cmd_store_promote(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::{
        compute_candidate_spec_id, compute_promotion_receipt_blake3, compute_why_provenance_blake3,
        verify_promotion_receipt_integrity, verify_why_provenance_integrity,
        ReflectivePromotionReceipt, ReflectiveWhyProvenance, ACTION_PROMOTE_STORE_NODE,
        REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
    };

    let mut original_path: Option<PathBuf> = None;
    let mut promoted_path: Option<PathBuf> = None;
    let mut callee_path: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut profile: Option<PromoteDifferentialProfile> = None;

    let flags = vec![
        (
            "--original",
            CliFlagTarget::path("a .nssa file path", &mut original_path),
        ),
        (
            "--promoted",
            CliFlagTarget::path("a .nssa file path", &mut promoted_path),
        ),
        (
            "--callee",
            CliFlagTarget::path("a .nssa file path", &mut callee_path),
        ),
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--profile",
            CliFlagTarget::custom("a profile name", |val, _| {
                if profile.is_some() {
                    return Err(CliError::usage(
                        "duplicate `--profile` option for `noble store promote`",
                    ));
                }
                profile = Some(PromoteDifferentialProfile::parse(val)?);
                Ok(())
            }),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble store promote", flags, CliPositionalPath::None)?
    else {
        println!(
            "usage: noble store promote --original <ORIG.nssa> --promoted <PROMOTED.nssa> --callee <CALLEE.nssa> --store-dir <DIR> [--profile <auto|blake3-streaming|lms-verify|json-utf8|tv-regalloc|sql-btree|sql-vdbe|generic>] [--json]"
        );
        return Ok(());
    };

    let original_path = original_path.ok_or_else(|| {
        CliError::usage("`noble store promote` requires `--original <ORIG.nssa>`")
    })?;
    let promoted_path = promoted_path.ok_or_else(|| {
        CliError::usage("`noble store promote` requires `--promoted <PROMOTED.nssa>`")
    })?;
    let callee_path = callee_path.ok_or_else(|| {
        CliError::usage("`noble store promote` requires `--callee <CALLEE.nssa>`")
    })?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store promote` requires `--store-dir <DIR>`"))?;

    let original_bytes =
        read_regular_file_bounded(&original_path, MAX_GUARD_NSSA_BYTES, "original .nssa")?;
    let promoted_bytes =
        read_regular_file_bounded(&promoted_path, MAX_GUARD_NSSA_BYTES, "promoted .nssa")?;
    let callee_bytes =
        read_regular_file_bounded(&callee_path, MAX_GUARD_NSSA_BYTES, "callee .nssa")?;

    let original_src = String::from_utf8(original_bytes).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_UTF8",
            format!("original .nssa is not UTF-8: {e}"),
        )
    })?;
    let promoted_src = String::from_utf8(promoted_bytes).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_UTF8",
            format!("promoted .nssa is not UTF-8: {e}"),
        )
    })?;
    let callee_src = String::from_utf8(callee_bytes)
        .map_err(|e| CliError::fail("E_PROMOTE_UTF8", format!("callee .nssa is not UTF-8: {e}")))?;

    // 1. Parse all 3 `.nssa` files via `noble-ssa-ast` (`parse_store_world_ssa`).
    let callee_prog = noble_ssa_ast::parse_store_world_ssa(&callee_src).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_PARSE",
            format!("failed parsing callee `{}`: {e}", callee_path.display()),
        )
    })?;
    let original_prog = noble_ssa_ast::parse_store_world_ssa(&original_src).map_err(|e| {
        CliError::fail(
            "E_PROMOTE_PARSE",
            format!("failed parsing original `{}`: {e}", original_path.display()),
        )
    })?;
    let resolver = PromoteCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = noble_ssa_ast::parse_store_world_ssa_with_resolver(
        &promoted_src,
        &resolver,
    )
    .map_err(|e| {
        if e.code == "E_PROMOTE_CALLEE_HASH_MISMATCH" || e.code == "E_SW_CALLEE_UNKNOWN_HASH" {
            CliError::fail(
                "E_PROMOTE_CALLEE_HASH_MISMATCH",
                format!(
                    "promoted `{}` callee hash mismatch: {}",
                    promoted_path.display(),
                    e.message
                ),
            )
        } else {
            CliError::fail(
                "E_PROMOTE_PARSE",
                format!("failed parsing promoted `{}`: {e}", promoted_path.display()),
            )
        }
    })?;

    // 2. Verify `promoted` explicitly imports `call_sw @<callee_name>#<exact_callee_ssa_blake3>`.
    let callee_name = callee_prog.fn_name();
    let callee_ssa_blake3 = callee_prog.ssa_blake3();
    let has_exact_import = promoted_prog
        .sw_imports()
        .iter()
        .any(|imp| imp.import_id_hex.as_str() == callee_ssa_blake3);
    if !has_exact_import
        || !promoted_source_calls_exact_callee(&promoted_src, callee_name, callee_ssa_blake3)
    {
        return Err(CliError::fail(
            "E_PROMOTE_CALLEE_HASH_MISMATCH",
            format!(
                "promoted `{}` must import `call_sw @{callee_name}#{callee_ssa_blake3}(...)`",
                promoted_path.display()
            ),
        ));
    }

    // 3. Verify strictly positive real non-whitespace byte savings.
    let (original_lines, original_non_ws_bytes) = count_nssa_lines_and_non_ws_bytes(&original_src);
    let (promoted_lines, promoted_non_ws_bytes) = count_nssa_lines_and_non_ws_bytes(&promoted_src);
    ensure_cli_ok(
        promoted_non_ws_bytes < original_non_ws_bytes,
        "E_PROMOTE_NO_SUBTRACTIVE_GAIN",
        || {
            format!(
                "promoted non-ws bytes ({promoted_non_ws_bytes}) must be strictly smaller than original ({original_non_ws_bytes})"
            )
        },
    )?;
    let saved_non_ws_bytes = original_non_ws_bytes.saturating_sub(promoted_non_ws_bytes);
    let saved_lines = original_lines.saturating_sub(promoted_lines);

    // 4. Evaluate BOTH original and promoted backed by an in-memory callee store containing `callee`.
    let mut callee_store: BTreeMap<String, &noble_ssa_ast::StoreWorldSsaProgram> = BTreeMap::new();
    callee_store.insert(callee_ssa_blake3.to_string(), &callee_prog);

    let resolved_profile = profile
        .unwrap_or(PromoteDifferentialProfile::Auto)
        .resolve(callee_name, original_prog.fn_name());
    let differential_vectors_checked = match resolved_profile {
        ResolvedPromoteProfile::Blake3Streaming => {
            run_blake3_streaming_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::LmsVerify => {
            run_lms_verify_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::JsonUtf8 => {
            run_json_utf8_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::TvRegalloc => {
            run_tv_regalloc_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::SqlBtree => {
            run_sql_btree_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::SqlVdbe => {
            run_sql_vdbe_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
        ResolvedPromoteProfile::Generic => {
            run_generic_store_differential_suite(&original_prog, &promoted_prog, &callee_store)?
        }
    };

    // 5. Build, verify, and atomically persist ReflectivePromotionReceipt + ReflectiveWhyProvenance.
    let spec_id = compute_candidate_spec_id(callee_name, callee_ssa_blake3);
    let mut receipt = ReflectivePromotionReceipt {
        schema: REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1.to_string(),
        spec_id: spec_id.clone(),
        callee_name: callee_name.to_string(),
        callee_ssa_blake3: callee_ssa_blake3.to_string(),
        original_caller_path: original_path.display().to_string(),
        promoted_caller_path: promoted_path.display().to_string(),
        original_non_ws_bytes,
        promoted_non_ws_bytes,
        saved_non_ws_bytes,
        original_lines,
        promoted_lines,
        saved_lines,
        differential_vectors_checked,
        differential_parity_passed: true,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_promotion_receipt_blake3(&receipt);
    verify_promotion_receipt_integrity(&receipt).map_err(|e| {
        CliError::fail(
            e.code,
            format!(
                "internal promotion receipt self-check failed: {}",
                e.message
            ),
        )
    })?;

    reject_symlink_if_exists(&store_dir, "store dir")?;
    let promotions_dir = store_dir.join("promotions");
    let provenance_dir = store_dir.join("provenance");
    reject_symlink_if_exists(&promotions_dir, "store promotions dir")?;
    reject_symlink_if_exists(&provenance_dir, "store provenance dir")?;

    let receipt_path = promotions_dir.join(format!("{spec_id}.json"));
    let receipt_bytes = serde_json::to_vec_pretty(&receipt)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
    write_file_atomic_checked(&receipt_path, &receipt_bytes)?;

    let (provenance_copies, rejected_alternatives) = match resolved_profile {
        ResolvedPromoteProfile::Blake3Streaming => (
            2u64,
            vec![
                "Inline copy-paste of compression core across streaming kernels (bloats proof surface and risks silent drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::LmsVerify => (
            5u64,
            vec![
                "Inline 3x duplication of 24-round Keccak-f[1600] permutation loops and FIPS 202 tables inside lms_verify.nssa (bloats proof surface and duplicates keccak_f1600.nssa)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::JsonUtf8 => (
            3u64,
            vec![
                "Inline duplication of the RFC 3629 multi-byte UTF-8 validation DFA across utf8_validate_simd.nssa, utf8_validate.nssa, and json_scan_validate.nssa (bloats proof surface and risks subtle surrogate/overlong drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::TvRegalloc => (
            5u64,
            vec![
                "Inline 5x duplication of entry-equation entailment and inserted-block rank verification loops inside tv_cfg_regalloc.nssa (bloats verifier proof surface and risks silent edge-entailment drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::SqlBtree => (
            20u64,
            vec![
                "Inline 20x duplication of page-bounded SQLite3 9-byte varint decode loops (including all 10 Vein #5 copies) inside sql_pager_btree.nssa (bloats pager proof surface and risks subtle page-boundary OOB drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::SqlVdbe => (
            11u64,
            vec![
                "Inline 11x duplication of flat VDBE bytecode emission blocks (including all 6 Vein #29 table-op blocks plus INSERT, BEGIN, COMMIT, ROLLBACK, PRAGMA_INTEGRITY_CHECK, header zeroing, and error-path INSERT rollback) inside sql_parser_vdbe.nssa (bloats parser proof surface and risks subtle VDBE ABI drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
        ResolvedPromoteProfile::Generic => (
            2u64,
            vec![
                "Inline copy-paste of repeated kernel core across callers (bloats proof surface and risks silent drift)".to_string(),
                "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized call_sw BLAKE3 identity)".to_string(),
            ],
        ),
    };

    let mut prov = ReflectiveWhyProvenance {
        schema: REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1.to_string(),
        spec_id: spec_id.clone(),
        candidate_name: callee_name.to_string(),
        created_utc: format_utc_timestamp_now(),
        motivating_friction: format!(
            "Verified reflective store-node promotion of `{}` -> `{}` via call_sw @{callee_name}#{callee_ssa_blake3} (saved {saved_lines} lines / {saved_non_ws_bytes} non-ws bytes; differential parity passed across {differential_vectors_checked} vectors)",
            original_path.display(),
            promoted_path.display()
        ),
        required_invariant: format!(
            "Exact alpha-normalized call_sw binding to `{callee_name}` (`ssa_blake3={callee_ssa_blake3}`), strictly disjoint callee writable extents, positive subtractive non-ws byte reduction ({original_non_ws_bytes} -> {promoted_non_ws_bytes}), and 100% bit-for-bit output/state parity across {differential_vectors_checked} deterministic differential vectors."
        ),
        copies: provenance_copies,
        est_removable_lines: saved_lines,
        est_removable_non_ws_bytes: saved_non_ws_bytes,
        rejected_alternatives,
        ablation_witness_blake3: receipt.receipt_blake3.clone(),
        counterexample_if_removed: format!(
            "Mutating or removing store node `{callee_name}` (`{callee_ssa_blake3}`) fails closed with E_PROMOTE_CALLEE_HASH_MISMATCH / E_SW_STORE_MISSING_DEPENDENCY and forfeits {saved_non_ws_bytes} non-ws bytes ({saved_lines} lines) of verified subtractive savings."
        ),
        recommended_action: ACTION_PROMOTE_STORE_NODE.to_string(),
        provenance_blake3: String::new(),
    };
    prov.provenance_blake3 = compute_why_provenance_blake3(&prov);
    verify_why_provenance_integrity(&prov).map_err(|e| {
        CliError::fail(
            e.code,
            format!(
                "internal promotion provenance self-check failed: {}",
                e.message
            ),
        )
    })?;

    let prov_path = provenance_dir.join(format!("{spec_id}.json"));
    let prov_bytes = serde_json::to_vec_pretty(&prov)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
    write_file_atomic_checked(&prov_path, &prov_bytes)?;

    match format {
        OutputFormat::Json => emit_json_value(&receipt)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE PROMOTE (VERIFIED): callee={} ssa_blake3={}",
                receipt.callee_name, receipt.callee_ssa_blake3
            );
            println!(
                "  subtractive savings : -{} non-ws bytes ({} -> {}), -{} lines ({} -> {})",
                receipt.saved_non_ws_bytes,
                receipt.original_non_ws_bytes,
                receipt.promoted_non_ws_bytes,
                receipt.saved_lines,
                receipt.original_lines,
                receipt.promoted_lines
            );
            println!(
                "  differential parity : passed ({} vectors)",
                receipt.differential_vectors_checked
            );
            println!("  spec_id             : {}", receipt.spec_id);
            println!("  receipt_blake3      : {}", receipt.receipt_blake3);
            println!("  receipt_path        : {}", receipt_path.display());
            println!("  provenance_path     : {}", prov_path.display());
        }
    }
    Ok(())
}

fn cmd_store_optimize_loop(args: &[String]) -> Result<(), CliError> {
    use noble_tools::rsi_store_loop::{
        parse_stage1_tcb_role, run_autonomous_rsi_store_loop, AutonomousRsiLoopConfig,
        DEFAULT_RSI_DST_SEED, DEFAULT_RSI_DST_VECTOR_COUNT, MIN_RSI_DST_VECTOR_COUNT,
    };

    let mut kernel_path: Option<PathBuf> = None;
    let mut role_raw: Option<String> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut inject_mutant = false;
    let mut dst_seed = DEFAULT_RSI_DST_SEED;
    let mut dst_vector_count = DEFAULT_RSI_DST_VECTOR_COUNT;
    let mut format = OutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--kernel" => take_unique_path_arg(
                args,
                &mut i,
                &mut kernel_path,
                "--kernel",
                "a .nssa file path",
                "noble store optimize-loop",
            )?,
            "--role" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--role requires a Stage-1 TCB role name"))?;
                if role_raw.is_some() {
                    return Err(CliError::usage(
                        "duplicate `--role` option for `noble store optimize-loop`",
                    ));
                }
                role_raw = Some(val.clone());
                i += 2;
            }
            "--store-dir" => take_unique_path_arg(
                args,
                &mut i,
                &mut store_dir,
                "--store-dir",
                "a directory path",
                "noble store optimize-loop",
            )?,
            "--inject-mutant" => {
                inject_mutant = true;
                i += 1;
            }
            "--seed" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--seed requires a u64 value"))?;
                dst_seed = val
                    .parse::<u64>()
                    .map_err(|_| CliError::usage(format!("invalid u64 `{val}` for `--seed`")))?;
                i += 2;
            }
            "--vectors" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--vectors requires a positive integer"))?;
                dst_vector_count = val.parse::<usize>().map_err(|_| {
                    CliError::usage(format!("invalid usize `{val}` for `--vectors`"))
                })?;
                if dst_vector_count < MIN_RSI_DST_VECTOR_COUNT {
                    return Err(CliError::usage(format!(
                        "`--vectors` must be >= {MIN_RSI_DST_VECTOR_COUNT}"
                    )));
                }
                i += 2;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "-h" | "--help" => {
                println!(
                    "usage: noble store optimize-loop --kernel <PATH.nssa> --role <ROLE> --store-dir <DIR> [--inject-mutant] [--seed <u64>] [--vectors <N>] [--json]"
                );
                return Ok(());
            }
            other => {
                if let Some(val) = other.strip_prefix("--kernel=") {
                    set_unique_path(
                        &mut kernel_path,
                        "--kernel",
                        val,
                        "noble store optimize-loop",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--role=") {
                    if role_raw.is_some() {
                        return Err(CliError::usage(
                            "duplicate `--role` option for `noble store optimize-loop`",
                        ));
                    }
                    role_raw = Some(val.to_string());
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--store-dir=") {
                    set_unique_path(
                        &mut store_dir,
                        "--store-dir",
                        val,
                        "noble store optimize-loop",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--seed=") {
                    dst_seed = val.parse::<u64>().map_err(|_| {
                        CliError::usage(format!("invalid u64 `{val}` for `--seed=`"))
                    })?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--vectors=") {
                    dst_vector_count = val.parse::<usize>().map_err(|_| {
                        CliError::usage(format!("invalid usize `{val}` for `--vectors=`"))
                    })?;
                    if dst_vector_count < MIN_RSI_DST_VECTOR_COUNT {
                        return Err(CliError::usage(format!(
                            "`--vectors` must be >= {MIN_RSI_DST_VECTOR_COUNT}"
                        )));
                    }
                    i += 1;
                } else {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble store optimize-loop`"
                    )));
                }
            }
        }
    }

    let kernel_path = kernel_path.ok_or_else(|| {
        CliError::usage("`noble store optimize-loop` requires `--kernel <PATH.nssa>`")
    })?;
    let role_raw = role_raw
        .ok_or_else(|| CliError::usage("`noble store optimize-loop` requires `--role <ROLE>`"))?;
    let store_dir = store_dir.ok_or_else(|| {
        CliError::usage("`noble store optimize-loop` requires `--store-dir <DIR>`")
    })?;
    let role = parse_stage1_tcb_role(&role_raw).map_err(|msg| CliError::usage(msg))?;

    let config = AutonomousRsiLoopConfig {
        kernel_path,
        role,
        store_dir,
        inject_mutant,
        dst_seed,
        dst_vector_count,
    };
    let receipt = run_autonomous_rsi_store_loop(&config)
        .map_err(|msg| CliError::fail("E_STORE_OPTIMIZE_LOOP", msg))?;

    match format {
        OutputFormat::Json => emit_json_value(&receipt)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE OPTIMIZE-LOOP (VERIFIED): role={} fn={} gen {} -> {}",
                receipt.role,
                receipt.kernel_fn_name,
                receipt.hotswap_old_generation,
                receipt.hotswap_new_generation
            );
            println!(
                "  spec_id (immutable) : {} (preserved={})",
                receipt.spec_id, receipt.spec_id_preserved
            );
            println!(
                "  code size (x86-64)  : {} B -> {} B (saved {} B, pareto={})",
                receipt.baseline_code_bytes,
                receipt.candidate_code_bytes,
                receipt.code_bytes_saved,
                receipt.pareto_improved
            );
            println!(
                "  ChaosControl DST    : passed={} mutant_killed={} lean_skipped={} kill_us={} shrunk_len={}",
                receipt.dst_vectors_passed,
                receipt.dst_mutant_killed,
                receipt.dst_mutant_lean_skipped,
                receipt.dst_mutant_kill_us,
                receipt.dst_shrunk_counterexample_len
            );
            println!(
                "  W^X hot-swap        : old_revoked={} active_rx={} revoked_rx={} gen1_live={} gen2_live={}",
                receipt.old_generation_revoked,
                receipt.active_rx_regions_after_hotswap,
                receipt.revoked_rx_regions_after_hotswap,
                receipt.gen1_live_vectors_verified,
                receipt.gen2_live_vectors_verified
            );
            println!("  receipt_blake3      : {}", receipt.receipt_blake3);
        }
    }
    Ok(())
}

const SCHEMA_STORE_INDEX_NFD1_V1: &str = "noble-store-index-nfd1/v1";
const SCHEMA_STORE_WORLD_STATUS_V1: &str = "noble-store-world-status/v1";

fn read_le_u64(buf: &[u8], off: usize) -> u64 {
    let mut raw = [0u8; 8];
    raw.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(raw)
}

fn map_core_blob_err(
    err: noble_store_core::core::CoreError,
    tamper_code: &'static str,
    io_code: &'static str,
    label: &str,
) -> CliError {
    use noble_store_core::core::CoreError;
    match err {
        CoreError::BundleHashMismatch { expected, actual } => CliError::fail(
            tamper_code,
            format!("{label} digest mismatch (expected {expected}, actual {actual})"),
        ),
        other => CliError::fail(io_code, format!("failed reading {label}: {other}")),
    }
}

fn map_world_core_err(err: noble_store_core::core::CoreError) -> CliError {
    map_core_blob_err(
        err,
        "E_STORE_WORLD_BLOB_TAMPERED",
        "E_STORE_WORLD_IO",
        "CAS blob",
    )
}

fn map_world_store_err(err: noble_store_core::storage_port::StoreError) -> CliError {
    use noble_store_core::storage_port::StoreError;
    match err {
        StoreError::BlobDigestMismatch { expected, actual } => CliError::fail(
            "E_STORE_WORLD_BLOB_TAMPERED",
            format!(
                "CAS blob BLAKE3 digest mismatch (expected {}, actual {})",
                expected.to_hex(),
                actual.to_hex()
            ),
        ),
        StoreError::Storage(msg) => CliError::fail("E_STORE_WORLD_STORAGE", msg),
        other => CliError::fail("E_STORE_WORLD", other.to_string()),
    }
}

fn load_optional_world_root_snapshot(
    store: &noble_store_core::local_disk::ShardedDiskBlobStore,
    world_ref: &noble_store_core::local_disk::AtomicWorldRootRef,
) -> Result<Option<noble_store_core::merkle_world::WorldRootSnapshot>, CliError> {
    let Some(root_digest) = world_ref.read_current().map_err(map_world_core_err)? else {
        return Ok(None);
    };
    let snap = noble_store_core::merkle_world::load_world_root(store, &root_digest)
        .map_err(map_world_store_err)?;
    Ok(Some(snap))
}

fn commit_vein_promotions_world_root(
    store_dir: &Path,
    vein_blob_hex: &str,
) -> Result<noble_store_core::merkle_world::WorldRootSnapshot, CliError> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{commit_world_root, WorldRootCommitInput};

    let vein_blob_digest = Blake3Hex32::parse_hex(vein_blob_hex).map_err(map_world_core_err)?;
    reject_symlink_if_exists(store_dir, "store dir")?;
    let world_ref =
        AtomicWorldRootRef::open(store_dir.to_path_buf()).map_err(map_world_core_err)?;
    let mut store =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).map_err(map_world_core_err)?;
    let existing_snap = load_optional_world_root_snapshot(&store, &world_ref)?;
    let parent_root = existing_snap
        .as_ref()
        .map(|s| s.world_root_blake3().clone());

    let commit_input = match existing_snap.as_ref() {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            parent.spec_subgraph_root().cloned(),
            parent.pareto_egraph_root().cloned(),
            parent.equiv_edges_root().cloned(),
            Some(vein_blob_digest),
        )
        .map_err(map_world_store_err)?,
        None => WorldRootCommitInput::genesis(None, None, None, Some(vein_blob_digest)),
    };

    let committed = commit_world_root(&mut store, commit_input).map_err(map_world_store_err)?;
    world_ref
        .compare_and_swap(parent_root.as_ref(), &committed)
        .map_err(map_world_core_err)?;
    Ok(committed)
}

fn cmd_store_index_nfd1(args: &[String]) -> Result<(), CliError> {
    use noble_ssa_ast::builtins::BuiltinCalleeResolver;
    use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{
        commit_world_root, index_flat_dag_subgraphs, WorldRootCommitInput,
    };
    use noble_store_core::storage_port::SlotStoragePort as _;
    use noble_verify_ext::flat_ssa_dag::FlatDagArena;

    let mut nssa_paths: Vec<PathBuf> = Vec::new();
    let mut store_dir: Option<PathBuf> = None;
    let mut proof_blob_raw: Option<String> = None;
    let mut proof_blake3_raw: Option<String> = None;

    let format = {
        let flags = vec![
            (
                "--nssa",
                CliFlagTarget::custom("a .nssa file path", |val, _| {
                    ensure_cli_usage(!val.is_empty(), || {
                        "`--nssa` requires a non-empty .nssa file path".to_string()
                    })?;
                    nssa_paths.push(PathBuf::from(val));
                    Ok(())
                }),
            ),
            (
                "--store-dir",
                CliFlagTarget::path("a directory path", &mut store_dir),
            ),
            (
                "--proof-blob",
                CliFlagTarget::string("a 64-char hex BLAKE3 digest", &mut proof_blob_raw),
            ),
            (
                "--proof-blake3",
                CliFlagTarget::string("a 64-char hex BLAKE3 digest", &mut proof_blake3_raw),
            ),
        ];
        let CliParseOutcome::Parsed(f) = parse_cli_flags(
            args,
            "noble store index-nfd1",
            flags,
            CliPositionalPath::None,
        )?
        else {
            println!(
                "usage: noble store index-nfd1 --nssa <FILE> [--nssa <FILE>...] \
                 --store-dir <DIR> [--proof-blob <64-HEX>] [--json]"
            );
            return Ok(());
        };
        f
    };

    ensure_cli_usage(!nssa_paths.is_empty(), || {
        "`noble store index-nfd1` requires at least one `--nssa <FILE>`".to_string()
    })?;
    ensure_cli_usage(
        !(proof_blob_raw.is_some() && proof_blake3_raw.is_some()),
        || {
            "pass at most one of `--proof-blob` or `--proof-blake3` for `noble store index-nfd1`"
                .to_string()
        },
    )?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store index-nfd1` requires `--store-dir <DIR>`"))?;
    let explicit_proof_digest = match proof_blob_raw.or(proof_blake3_raw).as_deref() {
        Some(hex) => Some(
            Blake3Hex32::parse_hex(hex)
                .map_err(|e| CliError::usage(format!("invalid `--proof-blob` hex `{hex}`: {e}")))?,
        ),
        None => None,
    };

    reject_symlinks_in_ancestors(&store_dir, "store dir")?;
    reject_symlink_if_exists(&store_dir, "store dir")?;
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).map_err(map_world_core_err)?;
    let mut store =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).map_err(map_world_core_err)?;
    let existing_snap = load_optional_world_root_snapshot(&store, &world_ref)?;
    let parent_root = existing_snap
        .as_ref()
        .map(|s| s.world_root_blake3().clone());

    if let Some(ref explicit_digest) = explicit_proof_digest {
        let present = store
            .get_blob(explicit_digest)
            .map_err(map_world_store_err)?
            .is_some();
        ensure_cli_ok(present, "E_STORE_INDEX_NFD1_PROOF_MISSING", || {
            format!(
                "explicit proof blob `{}` does not exist in CAS store `{}`",
                explicit_digest.to_hex(),
                store_dir.display()
            )
        })?;
    }
    let proof_status = if explicit_proof_digest.is_some() {
        "explicit_proof_blob"
    } else {
        "unverified_placeholder"
    };

    let mut spec_subgraph_root = existing_snap
        .as_ref()
        .and_then(|s| s.spec_subgraph_root().cloned());
    let pareto_egraph_root = existing_snap
        .as_ref()
        .and_then(|s| s.pareto_egraph_root().cloned());
    let equiv_edges_root = existing_snap
        .as_ref()
        .and_then(|s| s.equiv_edges_root().cloned());
    let vein_promotions_blob = existing_snap
        .as_ref()
        .and_then(|s| s.vein_promotions_blob().cloned());

    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let mut total_nodes: usize = 0;
    let mut newly_indexed_subgraphs: usize = 0;
    let mut reused_subgraphs: usize = 0;

    for nssa_path in &nssa_paths {
        let raw = read_regular_file_bounded(nssa_path, MAX_GUARD_NSSA_BYTES, ".nssa input")?;
        let source = String::from_utf8(raw).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_INVALID_NSSA",
                format!("`{}` is not valid UTF-8: {e}", nssa_path.display()),
            )
        })?;
        let prog = parse_store_world_ssa_with_resolver(&source, &resolver).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_INVALID_NSSA",
                format!(
                    "failed to parse `{}` as StoreWorld .nssa: {e}",
                    nssa_path.display()
                ),
            )
        })?;
        let arena = FlatDagArena::from_store_world_prog(&prog)
            .map_err(|e| CliError::fail(e.code, e.message))?;
        let proof_digest = match &explicit_proof_digest {
            Some(d) => d.clone(),
            None => {
                let wire = arena
                    .encode_nfd1()
                    .map_err(|e| CliError::fail(e.code, e.message))?;
                let wire_digest = Blake3Hex32::of_bytes(&wire);
                let mut placeholder = Vec::with_capacity(144);
                placeholder.extend_from_slice(b"NOBLE_NFD1_UNVERIFIED_INDEX_PLACEHOLDER_V1\n");
                placeholder.extend_from_slice(b"execution_admitted=false\n");
                placeholder.extend_from_slice(b"nfd1_wire_blake3=");
                placeholder.extend_from_slice(wire_digest.to_hex().as_bytes());
                placeholder.push(b'\n');
                let placeholder_digest = Blake3Hex32::of_bytes(&placeholder);
                store
                    .put_blob_verified(&placeholder_digest, &placeholder)
                    .map_err(map_world_store_err)?;
                placeholder_digest
            }
        };
        let receipt = index_flat_dag_subgraphs(
            &mut store,
            spec_subgraph_root.as_ref(),
            &arena,
            &proof_digest,
        )
        .map_err(map_world_store_err)?;
        spec_subgraph_root = Some(receipt.new_hamt_root().clone());
        total_nodes = total_nodes.saturating_add(receipt.total_subgraphs());
        newly_indexed_subgraphs =
            newly_indexed_subgraphs.saturating_add(receipt.newly_indexed_subgraphs());
        reused_subgraphs = reused_subgraphs.saturating_add(receipt.reused_subgraphs());
    }

    let commit_input = match existing_snap.as_ref() {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            spec_subgraph_root,
            pareto_egraph_root,
            equiv_edges_root,
            vein_promotions_blob,
        )
        .map_err(map_world_store_err)?,
        None => WorldRootCommitInput::genesis(
            spec_subgraph_root,
            pareto_egraph_root,
            equiv_edges_root,
            vein_promotions_blob,
        ),
    };
    let committed = commit_world_root(&mut store, commit_input).map_err(map_world_store_err)?;
    world_ref
        .compare_and_swap(parent_root.as_ref(), &committed)
        .map_err(map_world_core_err)?;

    let world_root_hex = committed.world_root_blake3().to_hex();
    let spec_root_hex = committed.spec_subgraph_root().map(Blake3Hex32::to_hex);
    let payload = json!({
        "schema": SCHEMA_STORE_INDEX_NFD1_V1,
        "world_root": world_root_hex,
        "generation": committed.generation(),
        "files_indexed": nssa_paths.len(),
        "total_nodes": total_nodes,
        "newly_indexed_subgraphs": newly_indexed_subgraphs,
        "reused_subgraphs": reused_subgraphs,
        "spec_subgraph_root": spec_root_hex,
        "proof_status": proof_status,
        "execution_admitted": false,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE INDEX-NFD1: gen={} files={} total_nodes={} new={} reused={}",
                committed.generation(),
                nssa_paths.len(),
                total_nodes,
                newly_indexed_subgraphs,
                reused_subgraphs
            );
            println!(
                "  world_root         : {}",
                committed.world_root_blake3().to_hex()
            );
            if let Some(ref root) = spec_root_hex {
                println!("  spec_subgraph_root : {root}");
            }
        }
    }
    Ok(())
}

fn cmd_store_world_status(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{load_world_root, world_collect_reachable};
    use noble_store_core::storage_port::SlotStoragePort;

    let mut store_dir: Option<PathBuf> = None;

    let format = {
        let flags = vec![(
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        )];
        let CliParseOutcome::Parsed(f) = parse_cli_flags(
            args,
            "noble store world-status",
            flags,
            CliPositionalPath::None,
        )?
        else {
            println!("usage: noble store world-status --store-dir <DIR> [--json]");
            return Ok(());
        };
        f
    };

    let store_dir = store_dir.ok_or_else(|| {
        CliError::usage("`noble store world-status` requires `--store-dir <DIR>`")
    })?;
    reject_symlink_if_exists(&store_dir, "store dir")?;

    let world_ref =
        AtomicWorldRootRef::open_existing(store_dir.clone()).map_err(map_world_core_err)?;
    let store =
        ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).map_err(map_world_core_err)?;
    let root_digest = world_ref
        .read_current()
        .map_err(map_world_core_err)?
        .ok_or_else(|| {
            CliError::fail(
                "E_STORE_WORLD_ROOT_MISSING",
                format!(
                    "no committed world root pointer found at `{}`",
                    world_ref.path().display()
                ),
            )
        })?;
    let snap = load_world_root(&store, &root_digest).map_err(map_world_store_err)?;

    let mut reachable: BTreeSet<Blake3Hex32> = BTreeSet::new();
    world_collect_reachable(&store, snap.world_root_blake3(), &mut reachable)
        .map_err(map_world_store_err)?;
    if let Some(vein_blob) = snap.vein_promotions_blob() {
        let present = store.get_blob(vein_blob).map_err(map_world_store_err)?;
        ensure_cli_ok(present.is_some(), "E_STORE_WORLD_BLOB_MISSING", || {
            format!(
                "vein_promotions_blob `{}` missing from CAS store",
                vein_blob.to_hex()
            )
        })?;
    }

    let world_root_hex = snap.world_root_blake3().to_hex();
    let parent_hex = snap.parent_world_root().map(Blake3Hex32::to_hex);
    let spec_root_hex = snap.spec_subgraph_root().map(Blake3Hex32::to_hex);
    let pareto_root_hex = snap.pareto_egraph_root().map(Blake3Hex32::to_hex);
    let equiv_root_hex = snap.equiv_edges_root().map(Blake3Hex32::to_hex);
    let vein_blob_hex = snap.vein_promotions_blob().map(Blake3Hex32::to_hex);

    let payload = json!({
        "schema": SCHEMA_STORE_WORLD_STATUS_V1,
        "world_root": world_root_hex,
        "generation": snap.generation(),
        "parent_world_root": parent_hex,
        "spec_subgraph_root": spec_root_hex,
        "pareto_egraph_root": pareto_root_hex,
        "equiv_edges_root": equiv_root_hex,
        "vein_promotions_blob": vein_blob_hex,
        "reachable_blobs": reachable.len(),
        "execution_admitted": false,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE WORLD-STATUS: gen={} reachable_blobs={}",
                snap.generation(),
                reachable.len()
            );
            println!("  world_root           : {world_root_hex}");
            println!(
                "  parent_world_root    : {}",
                parent_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  spec_subgraph_root   : {}",
                spec_root_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  pareto_egraph_root   : {}",
                pareto_root_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  equiv_edges_root     : {}",
                equiv_root_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  vein_promotions_blob : {}",
                vein_blob_hex.as_deref().unwrap_or("<none>")
            );
        }
    }
    Ok(())
}
