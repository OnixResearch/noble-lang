#![forbid(unsafe_code)]

use std::path::PathBuf;

use noble_pcc::cli::{
    cli_arg_val_checked, cli_arg_vals, cli_has_flag, parse_builtin_sw_manifest_write_flags,
    parse_lean_trust_options, try_dispatch_pcc_cli,
};
use noble_pcc::linkset::{authorize_now, check_locked, AdmitPolicy, LinksetManifest};
use noble_pcc::pcc_elf::{PccElfError, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR};
use noble_pcc::pcc_store_world::{
    run_verify_store_world_pcc_with_registration, StoreWorldProgram, StoreWorldVerifySpec,
    VerifyStoreWorldPccArgs, DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS,
};
use noble_pcc::pcc_store_world_regalloc::{
    run_verify_store_world_regalloc_pcc, VerifyStoreWorldRegallocPccArgs,
    DEFAULT_REGALLOC_LEAN_TIMEOUT_MS,
};

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\
         \n\
         Subcommands:\n\
           verify-elf-pcc          Verify scalar ELF64 PCC certificate in Lean 4.35\n\
           verify-leaf-pcc         Verify one of the 6 HW-56 proved leaf kernels directly against a final ELF64 (--vaddr or --symbol) + nanoda_bin 8MB + leanchecker-paranoid\n\
           verify-linked-pcc       Verify compositional linked ELF64 binary (validateLinkedBinary + checkProgSafe + nanoda_bin 8MB + --target-profile)\n\
           verify-store-world-pcc  Verify NSSA-2A StoreWorld linked ELF64 binary (validateStoreWorldLinked_sound + checkStoreWorldSafe_sound + nanoda_bin 8MB + leanchecker-paranoid / --certified-base-cache)\n\
           verify-store-world-regalloc-pcc Verify register-allocated leaf or linked StoreWorld ELF64 binary (X86_64RegAllocSem / X86_64RegAllocLinkedSem + nanoda_bin 8MB + con-ron + leanchecker-paranoid)\n\
           certify-sw-base         Build & certify X86_64StoreWorldSem base .olean closure ONCE with leanchecker-paranoid --fresh + nanoda_bin 8MB into --cache-dir <DIR>\n\
           check-linkset           Verify locked linkset manifest C1–C4, C6–C7 + noble-linkset/v1 BLAKE3 integrity\n\
           admit-linkset           Verify locked linkset + C5 runtime policy admission (--policy <POLICY.json> [--receipt-bundle <BUNDLE.json>]... [--trusted-commitments <COMMITMENTS.json>] [--require-independent-kernel]) without mutating linkset_blake3\n\
           list-contracts          List canonical content-addressed abstract contracts (contract_blake3) & admitted implementations\n\
           coverage-report         Emit canonical loader-view ELF64 PF_X coverage report from verified PCC receipts\n\
           check-coverage-gate     Fail-closed CI monotonicity gate on absolute unverified_text_bytes\n\
           verify-static-pvh-entry Verify a strictly file-backed, W^X-compliant StaticPvh ELF64 RX range via LoaderImage<StaticPvh>\n\
           verify-release-profile  Verify a compiled-in R5 static PVH release profile (`r5-hw-nvme-connected` | `r5-hw-full` | `r5-hw-composed-authorized-nvme` | `r5-hw-authorized-nvme-submit` [--candidate-nvme-ssa <PATH>]) via Verus static PVH boot/PT audit, bridge/graph/ratchet gates & optional `--require-live-replay`\n\
           verify-lms-envelope     Verify a CNSA 2.0 NIST SP 800-208 LMS (`LMS_SHAKE_M32_H5`) signed envelope (--kind <approval|receipt|raw> --input <JSON> --pubkey-hex <112_HEX>)\n\
           check-claim-registry    Evaluate closed ClaimRegistry release-kernel gates & emit deterministic AsciiDoc vault claim table\n\
           prove-elf-btv           Prove & embed scalar ELF64 BTV note\n\
           verify-mem-pcc          Verify memory/loop/SIMD ELF64 PCC certificate (+ nanoda_bin / leanchecker-paranoid)\n\
           prove-mem-btv           Prove & embed memory/loop/SIMD ELF64 BTV note\n\
           verify-nanoda-export    Independently verify a Lean NDJSON export with nanoda_bin\n\
           verify-elf              Verify FFI ELF64 `.note.noble.cert` integrity receipt\n\
           register-refinement     Register a verified SSA refinement in BLAKE3 store (pinned prover by default; --allow-unpinned-prover for unpinned-dev diagnostics)\n\
           resolve-pinned          Resolve a pinned implementation from BLAKE3 store\n\
           resolve-and-check-call  Resolve callee by BLAKE3 hash & check call preconditions (requires explicit --stack-bytes, --expected-store-blake3, and target ISA/XCR0 flags for AVX2/AVX-512)\n\
           refinement-store        Grouped store commands (register|resolve-pinned|resolve-and-check-call)"
    );
}

fn exit_json_err(
    status: &str,
    bool_key: &str,
    code: impl AsRef<str>,
    msg: &str,
    exit_code: i32,
) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert("status".to_string(), serde_json::json!(status));
    obj.insert(bool_key.to_string(), serde_json::json!(false));
    obj.insert("error_code".to_string(), serde_json::json!(code.as_ref()));
    obj.insert("error".to_string(), serde_json::json!(msg));
    let val = serde_json::Value::Object(obj);
    if exit_code == 1 {
        println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
    } else {
        println!("{val}");
    }
    std::process::exit(exit_code);
}

fn exit_pcc_rejected(err: &PccElfError) -> ! {
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "status": "rejected",
            "verified": false,
            "error_code": err.code,
            "error": err.message,
            "lean_ms": err.lean_ms.unwrap_or(0),
            "axioms": err.axioms,
            "lean_output": err.lean_output,
        }))
        .unwrap_or_default()
    );
    std::process::exit(1);
}

fn checked_arg_or_exit(rest: &[String], flag: &str, bool_key: &str) -> Option<String> {
    match cli_arg_val_checked(rest, flag) {
        Ok(v) => v,
        Err(err) => exit_json_err("error", bool_key, err.code, &err.message, 2),
    }
}

fn required_path_arg(rest: &[String], flag: &str, usage_msg: &str) -> PathBuf {
    match checked_arg_or_exit(rest, flag, "verified") {
        Some(p) => PathBuf::from(p),
        None => exit_json_err("error", "verified", "E_USAGE", usage_msg, 2),
    }
}

fn parse_timeout_or_exit(rest: &[String], default_ms: u64) -> u64 {
    match checked_arg_or_exit(rest, "--timeout-ms", "verified") {
        Some(s) => s.parse::<u64>().unwrap_or_else(|_| {
            exit_json_err(
                "error",
                "verified",
                "E_USAGE",
                &format!("invalid --timeout-ms `{s}` (expected unsigned integer)"),
                2,
            )
        }),
        None => default_ms,
    }
}

fn parse_trust_or_exit(rest: &[String]) -> noble_pcc::pcc_elf::LeanTrustOptions {
    match parse_lean_trust_options(rest) {
        Ok(t) => t,
        Err(err) => exit_json_err("rejected", "verified", err.code, &err.message, 2),
    }
}

fn parse_ssa_or_nssa_arg(rest: &[String], cmd_name: &str) -> Result<Option<PathBuf>, PccElfError> {
    let ssa = cli_arg_val_checked(rest, "--ssa")?;
    let nssa = cli_arg_val_checked(rest, "--nssa")?;
    match (ssa, nssa) {
        (Some(_), Some(_)) => Err(PccElfError::new(
            "E_USAGE",
            format!("{cmd_name}: --ssa and --nssa are mutually exclusive aliases"),
        )),
        (Some(p), None) | (None, Some(p)) => Ok(Some(PathBuf::from(p))),
        (None, None) => Ok(None),
    }
}

fn dispatch_check_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        exit_json_err("error", "verified", "E_USAGE", "check-linkset requires <MANIFEST.json>", 2);
    };
    let raw = std::fs::read_to_string(manifest_path).unwrap_or_else(|e| {
        exit_json_err(
            "error",
            "verified",
            "E_IO",
            &format!("failed reading `{manifest_path}`: {e}"),
            2,
        )
    });
    let manifest: LinksetManifest = serde_json::from_str(&raw).unwrap_or_else(|e| {
        exit_json_err(
            "rejected",
            "verified",
            "E_LINKSET_PARSE",
            &format!("invalid linkset manifest JSON: {e}"),
            1,
        )
    });
    match check_locked(&manifest) {
        Ok(receipt) => println!(
            "{}",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ),
        Err(err) => exit_json_err("rejected", "verified", err.code, &err.message, 1),
    }
}

fn read_file_or_admit_exit(path: &str, label: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| {
        exit_json_err(
            "error",
            "admitted",
            "E_IO",
            &format!("failed reading {label} `{path}`: {e}"),
            2,
        )
    })
}

fn dispatch_admit_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        exit_json_err(
            "error",
            "admitted",
            "E_USAGE",
            "admit-linkset requires <MANIFEST.json> --policy <POLICY.json>",
            2,
        );
    };
    let flags = &rest[1..];
    let policy_path = match checked_arg_or_exit(flags, "--policy", "admitted") {
        Some(p) => p,
        None => exit_json_err("error", "admitted", "E_USAGE", "admit-linkset requires --policy <POLICY.json>", 2),
    };
    let bundle_paths = cli_arg_vals(flags, "--receipt-bundle")
        .unwrap_or_else(|msg| exit_json_err("error", "admitted", "E_USAGE", &msg, 2));
    if !bundle_paths.is_empty() || checked_arg_or_exit(flags, "--trusted-commitments", "admitted").is_some() {
        exit_json_err(
            "error",
            "admitted",
            "E_USAGE",
            "legacy offline --receipt-bundle/--trusted-commitments linkset admission lives in `noble-pcc-legacy admit-linkset`",
            2,
        );
    }
    let raw_manifest = read_file_or_admit_exit(manifest_path, "manifest");
    let raw_policy = read_file_or_admit_exit(&policy_path, "policy");
    let manifest: LinksetManifest = serde_json::from_str(&raw_manifest).unwrap_or_else(|e| {
        exit_json_err("rejected", "admitted", "E_LINKSET_PARSE", &format!("invalid linkset manifest JSON: {e}"), 1)
    });
    let policy: AdmitPolicy = serde_json::from_str(&raw_policy).unwrap_or_else(|e| {
        exit_json_err("rejected", "admitted", "E_POLICY_PARSE", &format!("invalid policy JSON: {e}"), 1)
    });
    match authorize_now(&manifest, &policy) {
        Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
        Err(err) => exit_json_err("rejected", "admitted", err.code, &err.message, 1),
    }
}

#[cfg(test)]
fn parse_store_world_ssa_arg(rest: &[String]) -> Result<Option<PathBuf>, PccElfError> {
    parse_ssa_or_nssa_arg(rest, "verify-store-world-pcc")
}

fn dispatch_verify_store_world_pcc(rest: &[String]) {
    let ssa_path = parse_ssa_or_nssa_arg(rest, "verify-store-world-pcc")
        .unwrap_or_else(|err| exit_json_err("error", "verified", err.code, &err.message, 2));
    let program_raw = checked_arg_or_exit(rest, "--program", "verified");
    if ssa_path.is_some() == program_raw.is_some() {
        exit_json_err(
            "error",
            "verified",
            "E_USAGE",
            "verify-store-world-pcc requires exactly one of --ssa <FILE.nssa> or --program <wire_echo_be|kv_wire_tx>, plus --elf <LINKED.so> --witness <WITNESS.json> [--elf-symbol <SYM>] [--vaddr <ADDR>] [--callee-store <DIR_OR_JSON>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--allow-unpinned-callee-store] [--register-store <DIR_OR_JSON>] [--expected-dest-store-blake3 <HEX|absent>] [--write-builtin-manifest <PATH> --expected-builtin-sw-manifest-blake3 <HEX|absent>] [--proof-dir <DIR>] [--olean-dir <DIR> | --certified-base-cache <DIR>] [--independent-kernel] [--allow-unpinned-semantics]",
            2,
        );
    }
    let spec = if let Some(sp) = ssa_path {
        StoreWorldVerifySpec::SsaFile(sp)
    } else {
        StoreWorldProgram::parse_cli(program_raw.as_deref().unwrap_or(""))
            .map(StoreWorldVerifySpec::Builtin)
            .unwrap_or_else(|err| exit_json_err("rejected", "verified", err.code, &err.message, 2))
    };
    let elf_path = required_path_arg(rest, "--elf", "verify-store-world-pcc requires --elf <LINKED.so>");
    let witness_path = required_path_arg(
        rest,
        "--witness",
        "verify-store-world-pcc requires --witness <WITNESS.json>",
    );
    let elf_symbol = checked_arg_or_exit(rest, "--elf-symbol", "verified");
    let vaddr = checked_arg_or_exit(rest, "--vaddr", "verified").map(|raw| {
        noble_pcc::pcc_leaf::parse_vaddr_dec_or_hex(&raw)
            .unwrap_or_else(|err| exit_json_err("error", "verified", err.code, &err.message, 2))
    });
    if elf_symbol.is_some() && vaddr.is_some() {
        exit_json_err(
            "error",
            "verified",
            "E_USAGE",
            "verify-store-world-pcc: --elf-symbol and --vaddr are mutually exclusive",
            2,
        );
    }
    let (write_builtin_manifest, expected_builtin_sw_manifest_blake3) =
        parse_builtin_sw_manifest_write_flags(rest)
            .unwrap_or_else(|err| exit_json_err("rejected", "verified", err.code, &err.message, 2));
    let sw_args = VerifyStoreWorldPccArgs {
        spec,
        elf_path,
        witness_path,
        elf_symbol,
        vaddr,
        proof_dir: PathBuf::from(
            checked_arg_or_exit(rest, "--proof-dir", "verified")
                .unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        ),
        lean_bin: PathBuf::from(
            checked_arg_or_exit(rest, "--lean-bin", "verified")
                .unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        ),
        olean_dir: checked_arg_or_exit(rest, "--olean-dir", "verified").map(PathBuf::from),
        certified_base_cache: checked_arg_or_exit(rest, "--certified-base-cache", "verified")
            .map(PathBuf::from),
        callee_store: checked_arg_or_exit(rest, "--callee-store", "verified").map(PathBuf::from),
        expected_callee_store_blake3: checked_arg_or_exit(
            rest,
            "--expected-callee-store-blake3",
            "verified",
        ),
        require_pinned_store: cli_has_flag(rest, "--require-pinned-store"),
        allow_unpinned_callee_store: cli_has_flag(rest, "--allow-unpinned-callee-store"),
        register_store: checked_arg_or_exit(rest, "--register-store", "verified").map(PathBuf::from),
        expected_dest_store_blake3: checked_arg_or_exit(
            rest,
            "--expected-dest-store-blake3",
            "verified",
        ),
        write_builtin_manifest,
        expected_builtin_sw_manifest_blake3,
        independent_kernel: cli_has_flag(rest, "--independent-kernel"),
        timeout_ms: parse_timeout_or_exit(rest, DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS),
        trust: parse_trust_or_exit(rest),
    };
    match run_verify_store_world_pcc_with_registration(&sw_args) {
        Ok((receipt, registered)) => {
            let mut val = serde_json::to_value(&receipt).unwrap_or_default();
            if let (Some(obj), Some(reg)) = (val.as_object_mut(), registered) {
                obj.insert("registered_callee_module".to_string(), serde_json::Value::String(reg.lean_module));
                obj.insert("registered_callee_olean_blake3".to_string(), serde_json::Value::String(reg.olean_blake3));
                obj.insert("registered_callee_contract_digest".to_string(), serde_json::Value::String(reg.contract_digest));
                obj.insert("store_index_blake3".to_string(), serde_json::Value::String(reg.store_index_blake3));
            }
            if let (Some(obj), Some(ref b3)) = (val.as_object_mut(), &receipt.builtin_manifest_blake3) {
                obj.insert("builtin_manifest_blake3".to_string(), serde_json::Value::String(b3.clone()));
            }
            println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
        }
        Err(err) => exit_pcc_rejected(&err),
    }
}

fn dispatch_verify_store_world_regalloc_pcc(rest: &[String]) {
    let ssa_path = match parse_ssa_or_nssa_arg(rest, "verify-store-world-pcc") {
        Ok(Some(p)) => p,
        Ok(None) => exit_json_err(
            "error",
            "verified",
            "E_USAGE",
            "verify-store-world-regalloc-pcc requires --ssa <FILE.nssa> --elf <FILE.elf> --alloc-map <FILE.json> [--out-lean <FILE>] [--elf-symbol <SYM>] [--callee-store <FILE.json>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]",
            2,
        ),
        Err(err) => exit_json_err("error", "verified", err.code, &err.message, 2),
    };
    let rargs = VerifyStoreWorldRegallocPccArgs {
        ssa_path,
        elf_path: required_path_arg(rest, "--elf", "verify-store-world-regalloc-pcc requires --elf <FILE.elf>"),
        alloc_map_path: required_path_arg(
            rest,
            "--alloc-map",
            "verify-store-world-regalloc-pcc requires --alloc-map <FILE.json>",
        ),
        out_lean: checked_arg_or_exit(rest, "--out-lean", "verified").map(PathBuf::from),
        elf_symbol: checked_arg_or_exit(rest, "--elf-symbol", "verified"),
        callee_store: checked_arg_or_exit(rest, "--callee-store", "verified").map(PathBuf::from),
        expected_callee_store_blake3: checked_arg_or_exit(
            rest,
            "--expected-callee-store-blake3",
            "verified",
        ),
        require_pinned_store: cli_has_flag(rest, "--require-pinned-store"),
        proof_dir: PathBuf::from(
            checked_arg_or_exit(rest, "--proof-dir", "verified")
                .unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        ),
        lean_bin: PathBuf::from(
            checked_arg_or_exit(rest, "--lean-bin", "verified")
                .unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        ),
        olean_dir: checked_arg_or_exit(rest, "--olean-dir", "verified").map(PathBuf::from),
        independent_kernel: cli_has_flag(rest, "--independent-kernel"),
        timeout_ms: parse_timeout_or_exit(rest, DEFAULT_REGALLOC_LEAN_TIMEOUT_MS),
        trust: parse_trust_or_exit(rest),
    };
    match run_verify_store_world_regalloc_pcc(&rargs) {
        Ok(receipt) => match serde_json::to_string_pretty(&receipt) {
            Ok(json) => println!("{json}"),
            Err(err) => exit_json_err(
                "error",
                "verified",
                "E_SERIALIZE",
                &format!("failed serializing verify-store-world-regalloc-pcc receipt: {err}"),
                1,
            ),
        },
        Err(err) => exit_pcc_rejected(&err),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-pcc 0.1.0");
        return;
    }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        print_usage();
        return;
    }
    if args.get(1).map(String::as_str) == Some("check-linkset") {
        dispatch_check_linkset(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("admit-linkset") {
        dispatch_admit_linkset(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("list-contracts") {
        exit_json_err(
            "error",
            "verified",
            "E_USAGE",
            "legacy `list-contracts` lives in `noble-pcc-legacy list-contracts`",
            2,
        );
    }
    if args.get(1).map(String::as_str) == Some("verify-linked-pcc") {
        exit_json_err(
            "error",
            "verified",
            "E_USAGE",
            "legacy `verify-linked-pcc` lives in `noble-pcc-legacy verify-linked-pcc`",
            2,
        );
    }
    if args.get(1).map(String::as_str) == Some("verify-store-world-pcc") {
        dispatch_verify_store_world_pcc(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-store-world-regalloc-pcc") {
        dispatch_verify_store_world_regalloc_pcc(&args[2..]);
        return;
    }
    if try_dispatch_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn to_args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn store_world_ssa_and_nssa_validated_without_short_circuit() {
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa"]))
                .expect("valid --ssa"),
            Some(PathBuf::from("a.nssa"))
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--nssa", "b.nssa"]))
                .expect("valid --nssa"),
            Some(PathBuf::from("b.nssa"))
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--program", "wire_echo_be"]))
                .expect("neither --ssa nor --nssa"),
            None
        );

        // Both supplied -> E_USAGE
        let err_both = parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa", "--nssa", "b.nssa"]))
            .expect_err("supplying both --ssa and --nssa MUST fail with E_USAGE");
        assert_eq!(err_both.code, "E_USAGE");

        // Valid --ssa followed by malformed/trailing --nssa -> MUST NOT short-circuit!
        let err_trailing_nssa =
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa", "--nssa"]))
                .expect_err("trailing --nssa alongside valid --ssa MUST fail with E_USAGE");
        assert_eq!(err_trailing_nssa.code, "E_USAGE");

        // Valid --ssa followed by duplicate --nssa -> MUST fail with E_USAGE
        let err_dup_nssa = parse_store_world_ssa_arg(&to_args(&[
            "--ssa", "a.nssa", "--nssa", "b.nssa", "--nssa", "c.nssa",
        ]))
        .expect_err("duplicate --nssa alongside --ssa MUST fail with E_USAGE");
        assert_eq!(err_dup_nssa.code, "E_USAGE");
    }

}
