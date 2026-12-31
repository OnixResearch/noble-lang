use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

use noble_tools::spec_guide::{
    parse_spec_cli_args, render_spec_guide_json, render_spec_guide_text, SpecCliAction,
    SpecGuideFormat, SPEC_CLI_HELP,
};
use noble_tools::stdlib_ffi_pack::reject_duplicate_json_keys as scan_reject_duplicate_json_keys;
use noble_tools::valence_bridge::{DistilledHintsLookupReport, NssaGuardReport};
use noble_verify_core::npkg_core::NpkgElfKind;
use noble_verify_core::option_b_dag::{NOSTD_PERMITTED_AXIOMS, OPTB_BASE_DECL_DIGEST_DOMAIN};
use noble_verify_core::witness_envelope::WITNESS_ENVELOPE_SCHEMA_V1;
use noble_verify_ext::npkg_recipe::{
    NPKG_COMPACT_WITNESS_SCHEMA_V1, NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
};
use noble_verify_ext::recipe::NOBLE_RECIPE_SCHEMA_V1;
use serde::Serialize;
use serde_json::{json, Value};

use super::gates::print_guard_nssa_text;
use super::store_ablate_reflect::cmd_spec_why;

pub(crate) const SCHEMA_BUILD_VERIFIED_V1: &str = "noble.build-verified.v1";
pub(crate) const BUILD_VERIFIED_BINDING_DOMAIN_V1: &str = "noble.build-verified.binding.v1";

pub(crate) const NOBLE_VERSION: &str = env!("CARGO_PKG_VERSION");

pub(crate) const SCHEMA_NPKG_V2: &str = "npkg/v2";
pub(crate) const SCHEMA_WITNESS_ENVELOPE_V1: &str = WITNESS_ENVELOPE_SCHEMA_V1;
pub(crate) const SCHEMA_PINNED_SPEC_MANIFEST_V2: &str = "noble-pinned-spec-manifest/v2";
pub(crate) const SCHEMA_PINNED_SPEC_MANIFEST_V1: &str = "noble-pinned-spec-manifest/v1";
pub(crate) const SCHEMA_LEAN435_NESTED_DETAIL_V1: &str = "noble-lean435-nested-detail/v1";
pub(crate) const SCHEMA_MANTLE_STORE_STATE_V2: &str = "mantle-store-state-v2";
pub(crate) const SCHEMA_MANTLE_OUTPUT_PATHINFO_V1: &str = "noble-mantle-output-pathinfo/v1";
pub(crate) const SCHEMA_NOBLE_RECIPE_V1: &str = NOBLE_RECIPE_SCHEMA_V1;
pub(crate) const SCHEMA_NPKG_RECIPE_PROVENANCE_V1: &str = NPKG_RECIPE_PROVENANCE_SCHEMA_V1;
pub(crate) const SCHEMA_NPKG_COMPACT_WITNESS_V1: &str = NPKG_COMPACT_WITNESS_SCHEMA_V1;

pub(crate) const MAX_MANIFEST_FILE_BYTES: u64 = 4 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OutputFormat {
    Text,
    Json,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SiblingBinary {
    NobleLower,
    NobleWitnessCheck,
    NoblePcc,
    NoblePack,
    NobleIrohStore,
    NobleCiGates,
}

impl SiblingBinary {
    pub(crate) const fn exe_name(self) -> &'static str {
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
pub(crate) struct CliError {
    pub(crate) code: &'static str,
    pub(crate) message: String,
    pub(crate) exit_code: u8,
}

impl CliError {
    pub(crate) fn with_exit(code: &'static str, message: impl Into<String>, exit_code: u8) -> Self {
        Self {
            code,
            message: message.into(),
            exit_code,
        }
    }

    pub(crate) fn usage(message: impl Into<String>) -> Self {
        Self::with_exit("E_NOBLE_CLI_USAGE", message, 2)
    }

    pub(crate) fn fail(code: &'static str, message: impl Into<String>) -> Self {
        Self::with_exit(code, message, 1)
    }

    pub(crate) fn help(cmd: &str) -> Self {
        Self::with_exit("E_NOBLE_CLI_HELP", format!("see usage for `{cmd}`"), 0)
    }
}

pub(crate) fn ensure_cli_usage(cond: bool, msg: impl FnOnce() -> String) -> Result<(), CliError> {
    if cond {
        Ok(())
    } else {
        Err(CliError::usage(msg()))
    }
}

pub(crate) fn cli_coded_err(
    code: &'static str,
    context: &str,
    sub_code: &str,
    sub_msg: &str,
) -> CliError {
    CliError::fail(code, format!("{context} ({sub_code}): {sub_msg}"))
}

pub(crate) const fn npkg_elf_kind_upper(kind: NpkgElfKind) -> &'static str {
    match kind {
        NpkgElfKind::Exec => "ET_EXEC",
        NpkgElfKind::Dyn => "ET_DYN",
    }
}

pub(crate) fn strip_nssa_line_comment(line: &str) -> &str {
    line.split("//").next().unwrap_or(line)
}

pub(crate) fn run_workflow_subcmd(
    res: Result<(), noble_tools::workflow_cli::WorkflowError>,
) -> Result<u8, CliError> {
    res.map(|()| 0).map_err(map_workflow_err)
}

pub(crate) fn ensure_cli_ok(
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

pub(crate) fn ensure_promote_return_eq(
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

pub(crate) fn ensure_golden_tamper_rejected(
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

pub(crate) fn ensure_regular_file_type(
    meta: &fs::Metadata,
    path: &Path,
    desc: &str,
) -> Result<(), CliError> {
    ensure_cli_ok(
        meta.file_type().is_file(),
        "E_NOBLE_NOT_REGULAR_FILE",
        || format!("{desc}: `{}`", path.display()),
    )
}

pub(crate) fn ensure_cmd_output_ok(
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

pub(crate) fn ensure_promote_eq<T: PartialEq + ?Sized>(
    actual: &T,
    expected: &T,
    msg: impl FnOnce() -> String,
) -> Result<(), CliError> {
    ensure_cli_ok(actual == expected, "E_PROMOTE_DIFFERENTIAL_MISMATCH", msg)
}

pub(crate) fn print_usage() {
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
           dropin-pack <build|verify> [--suite crypto|parse|db-kernels] --out-dir <DIR> [--json]\n\
               Build or Gate-17-verify canonical ByteArrayRef-bound .npkg v3 drop-in packs\n\
               (noble-crypto.npkg, noble-parse.npkg, noble-db-kernels.npkg) with C/Rust/Go/Bun bindings.\n\
           playground (--file <PATH.nsrc|.nssa> [--args <a0,a1,...>] [--z3] | --html) [--json]\n\
               Run the zero-install WASM playground bridge (.nsrc/.nssa -> Z3 -> wasm32 -> Verus\n\
               wasm_interp_core parity + O(1) ByteArrayRef replay; T2_PORTABLE_BYTECODE, admitted=false).\n\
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
           ucm <init|add|update|move|alias|view|find|diff|merge|scratch|prove|test|remote-pack|remote-verify> [args...]\n\
               Unison-grade store-first namespace branches, zero-cost rename/alias, reverse-dep propagation,\n\
               3-way merge, hash-cached scratchpad, signature/hash search, prove/test, and .npkg v3 remote closures (execution_admitted=false).\n\
           evolve <FILE.nssa|.nsrc> --store <DIR> [--synthesize] [--max-rounds N] [--z3-triage] [--prove-admitted] [--candidates-dir <DIR>] [--iterations N] [--bench-iters M] [--json] [--inject-mutant] [--clang-compare]\n\
               Closed-loop verified superoptimization, O(1) ByteArrayRef Pareto & autonomous synthesis foundry.\n\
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

pub(crate) fn map_workflow_err(err: noble_tools::workflow_cli::WorkflowError) -> CliError {
    CliError {
        code: err.code,
        message: err.message,
        exit_code: err.exit_code,
    }
}

pub(crate) fn map_view_err(err: noble_tools::view::ViewError) -> CliError {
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

pub(crate) fn parse_format_only(args: &[String], cmd_name: &str) -> Result<OutputFormat, CliError> {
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

pub(crate) fn cmd_version(args: &[String]) -> Result<(), CliError> {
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

pub(crate) fn cmd_spec(args: &[String]) -> Result<(), CliError> {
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

pub(crate) fn ensure_not_symlink_meta(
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

pub(crate) fn apply_linux_nofollow(open_opts: &mut fs::OpenOptions) {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        open_opts.custom_flags(0x20000); // O_NOFOLLOW (zero symlink TOCTOU)
    }
    #[cfg(not(target_os = "linux"))]
    let _ = open_opts;
}

pub(crate) fn write_regular_file_no_symlink(
    path: &Path,
    bytes: &[u8],
    label: &str,
) -> Result<(), CliError> {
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

pub(crate) fn read_regular_file_bounded(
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

pub(crate) fn parse_single_path_cli(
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

pub(crate) fn dispatch_subcommand_table(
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

pub(crate) fn parse_flag_value(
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

pub(crate) fn encode_json_pretty<T: Serialize + ?Sized>(value: &T) -> Result<String, CliError> {
    serde_json::to_string_pretty(value)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))
}

pub(crate) fn emit_json_value<T: Serialize + ?Sized>(value: &T) -> Result<(), CliError> {
    let rendered = encode_json_pretty(value)?;
    println!("{rendered}");
    Ok(())
}

pub(crate) enum ValueFlagSlot<'a> {
    Path(&'a mut Option<PathBuf>),
    Str(&'a mut Option<String>),
}

pub(crate) fn parse_value_flags_and_json(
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

pub(crate) fn print_kv_report(header: &str, pad: usize, rows: &[(&str, String)]) {
    println!("{header}");
    for (k, v) in rows {
        println!("  {k:<pad$} : {v}");
    }
}

/// Zero-dependency strict JSON duplicate-key scanner (enforces unique keys at every object depth).
pub(crate) fn reject_duplicate_json_keys(input: &str) -> Result<(), CliError> {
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

pub(crate) fn set_unique_slot<T>(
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

pub(crate) fn set_unique_path(
    slot: &mut Option<PathBuf>,
    flag: &str,
    val: &str,
    cmd_name: &str,
) -> Result<(), CliError> {
    set_unique_slot(slot, flag, val.is_empty(), "path", cmd_name, || {
        PathBuf::from(val)
    })
}

pub(crate) fn next_flag_value<'a>(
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

pub(crate) fn take_unique_path_arg(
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

pub(crate) enum CliFlagTarget<'a> {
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
    pub(crate) fn path(expected: &'static str, slot: &'a mut Option<PathBuf>) -> Self {
        Self::UniquePath { expected, slot }
    }

    pub(crate) fn string(expected: &'static str, slot: &'a mut Option<String>) -> Self {
        Self::UniqueString { expected, slot }
    }

    pub(crate) fn expected_hint(&self) -> Option<&'static str> {
        match self {
            Self::Bool(_) => None,
            Self::UniquePath { expected, slot: _ }
            | Self::UniqueString { expected, slot: _ }
            | Self::UniqueU64 { expected, slot: _ }
            | Self::Custom { expected, apply: _ } => Some(expected),
        }
    }

    pub(crate) fn custom(
        expected: &'static str,
        apply: impl FnMut(&str, bool) -> Result<(), CliError> + 'a,
    ) -> Self {
        Self::Custom {
            expected,
            apply: Box::new(apply),
        }
    }
}

pub(crate) enum CliParseOutcome {
    Parsed(OutputFormat),
    Help,
}

pub(crate) enum CliPositionalPath<'a> {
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

pub(crate) fn strip_flag_eq<'a>(arg: &'a str, flag: &str) -> Option<&'a str> {
    arg.strip_prefix(flag)
        .and_then(|rest| rest.strip_prefix('='))
}

pub(crate) fn match_value_flag<'a>(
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

pub(crate) fn parse_cli_flags(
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

pub(crate) fn set_unique_string(
    slot: &mut Option<String>,
    flag: &str,
    val: &str,
    cmd_name: &str,
) -> Result<(), CliError> {
    set_unique_slot(slot, flag, val.trim().is_empty(), "value", cmd_name, || {
        val.to_string()
    })
}

pub(crate) fn write_regular_file_checked(path: &Path, bytes: &[u8]) -> Result<(), CliError> {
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

pub(crate) fn push_guard_file_arg(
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

pub(crate) fn emit_guard_nssa_single(
    report: NssaGuardReport,
    format: OutputFormat,
) -> Result<u8, CliError> {
    let ok = report.ok;
    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => print_guard_nssa_text(report),
    }
    Ok(if ok { 0 } else { 1 })
}

pub(crate) fn print_distilled_hints_line(hints: Option<&DistilledHintsLookupReport>) {
    if let Some(h) = hints {
        println!(
            "  distilled_hints           : {} matched (trust_role={}, execution_admitted={})",
            h.matched_count, h.trust_role, h.execution_admitted
        );
    }
}

pub(crate) fn verify_bao_stream_roundtrip(bytes: &[u8]) -> Result<Vec<u8>, CliError> {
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

pub(crate) fn validate_ouroboros_hex64(hex_str: &str) -> Result<(), CliError> {
    noble_tools::evidence_transport::assert_hex32(hex_str, "CAS blob digest")
        .map(|_| ())
        .map_err(|msg| CliError::fail("E_OUROBOROS_MANIFEST_TAMPERED", msg))
}

pub(crate) fn emit_json_or_text(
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

pub(crate) fn parse_u64_cli_arg(flag: &str, raw: &str) -> Result<u64, CliError> {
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

pub(crate) fn set_unique_u64_arg(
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

pub(crate) fn reject_symlink_if_exists(path: &Path, label: &str) -> Result<(), CliError> {
    noble_tools::rsi_store_loop::reject_symlink_if_exists_tagged(
        path,
        label,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

pub(crate) fn unique_ephemeral_tag() -> String {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    format!("{}-{nanos}", std::process::id())
}

pub(crate) fn write_file_atomic_checked(dest: &Path, bytes: &[u8]) -> Result<(), CliError> {
    noble_tools::rsi_store_loop::write_file_atomic_checked_tagged(
        dest,
        bytes,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

pub(crate) fn read_le_u64(buf: &[u8], off: usize) -> u64 {
    let mut raw = [0u8; 8];
    raw.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(raw)
}
