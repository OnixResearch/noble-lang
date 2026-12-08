#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::PathBuf;

use noble_pcc::cli::{
    cli_arg_val_checked, cli_arg_vals, cli_has_flag, parse_builtin_sw_manifest_write_flags,
    parse_lean_trust_options, run_register_refinement_cli, try_dispatch_pcc_cli,
};
use noble_pcc::linkset::{
    authorize_now, authorize_now_with_offline_bundles, authorize_now_with_receipts, check_locked,
    AdmitPolicy, LinksetManifest, NodeReceiptAttestation, OfflineNodeReceiptConsistency,
    PccReceiptBundle, TrustedBundleCommitmentEntry, E_LINKSET_RECEIPT_MISMATCH,
    E_LINKSET_UNVERIFIED_RECEIPT,
};
use noble_pcc::pcc_elf::{PccElfError, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR};
use noble_pcc::pcc_linked::{
    list_contracts_json, run_verify_linked_pcc_with_profile, VerifyLinkedPccArgs,
    DEFAULT_LINKED_LEAN_TIMEOUT_MS,
};
use noble_pcc::pcc_store_world::{
    run_verify_store_world_pcc_with_registration, StoreWorldProgram, StoreWorldVerifySpec,
    VerifyStoreWorldPccArgs, DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS,
};
use noble_pcc::pcc_store_world_regalloc::{
    run_verify_store_world_regalloc_pcc, VerifyStoreWorldRegallocPccArgs,
    DEFAULT_REGALLOC_LEAN_TIMEOUT_MS,
};
use noble_ssa::nssa_call_ir::TargetIsaProfile;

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

fn parse_linked_ssa_arg(rest: &[String]) -> Result<Option<PathBuf>, PccElfError> {
    let ssa = cli_arg_val_checked(rest, "--ssa")?;
    let nssa = cli_arg_val_checked(rest, "--nssa")?;
    match (ssa, nssa) {
        (Some(_), Some(_)) => Err(PccElfError::new(
            "E_USAGE",
            "verify-linked-pcc: --ssa and --nssa are mutually exclusive aliases",
        )),
        (Some(p), None) | (None, Some(p)) => Ok(Some(PathBuf::from(p))),
        (None, None) => Ok(None),
    }
}

fn dispatch_verify_linked_pcc(rest: &[String]) {
    let checked_arg = |flag: &str| -> Option<String> {
        match cli_arg_val_checked(rest, flag) {
            Ok(v) => v,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let ssa_path = match parse_linked_ssa_arg(rest) {
        Ok(Some(p)) => p,
        Ok(None) => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --ssa <FILE.nssa> --elf <LINKED.so> --witness <WITNESS.json> [--target-profile x86_64-baseline|x86_64-avx2|x86_64-avx512] [--callee-store <STORE.json>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--allow-unpinned-callee-store] [--register-store <STORE.json>] [--expected-dest-store-blake3 <HEX|absent>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]"})
            );
            std::process::exit(2);
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message})
            );
            std::process::exit(2);
        }
    };
    let elf_path = match checked_arg("--elf") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --elf <LINKED.so>"})
            );
            std::process::exit(2);
        }
    };
    let witness_path = match checked_arg("--witness") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --witness <WITNESS.json>"})
            );
            std::process::exit(2);
        }
    };
    let target_profile = match checked_arg("--target-profile") {
        Some(s) => match TargetIsaProfile::parse_cli(&s) {
            Ok(p) => p,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        },
        None => TargetIsaProfile::X86_64Avx512,
    };
    let elf_symbol = checked_arg("--elf-symbol");
    let proof_dir = PathBuf::from(
        checked_arg("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        checked_arg("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = checked_arg("--olean-dir").map(PathBuf::from);
    let callee_store = checked_arg("--callee-store").map(PathBuf::from);
    let expected_callee_store_blake3 = checked_arg("--expected-callee-store-blake3");
    let require_pinned_store = cli_has_flag(rest, "--require-pinned-store");
    let allow_unpinned_callee_store = cli_has_flag(rest, "--allow-unpinned-callee-store");
    let register_store = checked_arg("--register-store").map(PathBuf::from);
    let expected_dest_store_blake3 = checked_arg("--expected-dest-store-blake3");
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = match checked_arg("--timeout-ms") {
        Some(s) => match s.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": "E_USAGE",
                        "error": format!("invalid --timeout-ms `{s}` (expected unsigned integer)")
                    })
                );
                std::process::exit(2);
            }
        },
        None => DEFAULT_LINKED_LEAN_TIMEOUT_MS,
    };
    let trust = match parse_lean_trust_options(rest) {
        Ok(t) => t,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
            );
            std::process::exit(2);
        }
    };
    let largs = VerifyLinkedPccArgs {
        ssa_path,
        elf_path,
        witness_path,
        elf_symbol,
        proof_dir,
        lean_bin,
        olean_dir,
        callee_store,
        expected_callee_store_blake3,
        require_pinned_store,
        allow_unpinned_callee_store,
        register_store,
        expected_dest_store_blake3,
        independent_kernel,
        timeout_ms,
        trust,
    };
    match run_verify_linked_pcc_with_profile(&largs, target_profile) {
        Ok(receipt) => {
            let mut val = serde_json::to_value(&receipt).unwrap_or_default();
            if let Some(obj) = val.as_object_mut() {
                obj.insert(
                    "target_profile".to_string(),
                    serde_json::Value::String(target_profile.as_str().to_string()),
                );
                obj.insert(
                    "binding_model".to_string(),
                    serde_json::Value::String("verified-late-binding".to_string()),
                );
            }
            println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
        }
        Err(err) => {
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
    }
}

fn dispatch_check_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": "check-linkset requires <MANIFEST.json>"
            })
        );
        std::process::exit(2);
    };
    let raw = match std::fs::read_to_string(manifest_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_IO",
                    "error": format!("failed reading `{manifest_path}`: {e}")
                })
            );
            std::process::exit(2);
        }
    };
    let manifest: LinksetManifest = match serde_json::from_str(&raw) {
        Ok(m) => m,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": "E_LINKSET_PARSE",
                    "error": format!("invalid linkset manifest JSON: {e}")
                })
            );
            std::process::exit(1);
        }
    };
    match check_locked(&manifest) {
        Ok(receipt) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            );
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                }))
                .unwrap_or_default()
            );
            std::process::exit(1);
        }
    }
}

fn execute_admit_linkset_bundles(
    manifest: &LinksetManifest,
    policy: &AdmitPolicy,
    raw_bundles: &[String],
    trusted_commitments: Option<&[TrustedBundleCommitmentEntry]>,
    require_independent_kernel: bool,
) -> Result<noble_pcc::linkset::AdmitReceipt, noble_pcc::linkset::LinksetError> {
    if raw_bundles.is_empty() {
        // Structural/policy-only check: NEVER returns `admitted: true` or
        // `certificate_bundles_verified: true`.
        return authorize_now(manifest, policy);
    }

    let Some(commitments) = trusted_commitments else {
        // Unanchored offline JSON bundles MUST NEVER establish live admission!
        // Returns `admitted: false, certificate_bundles_verified: false,
        // offline_receipt_consistency_ok: true, admission_authority: "offline-json-consistency-only"`.
        let mut offline = Vec::with_capacity(raw_bundles.len());
        for raw_bundle in raw_bundles {
            offline.push(
                OfflineNodeReceiptConsistency::verify_offline_receipt_bundle_json(
                    raw_bundle,
                    require_independent_kernel,
                )?,
            );
        }
        return authorize_now_with_offline_bundles(
            manifest,
            policy,
            &offline,
            require_independent_kernel,
        );
    };

    // Consumer-trusted external commitment admission: every bundle MUST match a unique
    // consumer-trusted commitment entry (required `expected_receipt_envelope_blake3` +
    // required `TrustedNodeCommitment`).
    let mut by_impl: BTreeMap<String, &TrustedBundleCommitmentEntry> = BTreeMap::new();
    for entry in commitments {
        if entry.node.impl_id.trim().is_empty() {
            return Err(noble_pcc::linkset::LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                "trusted commitment entry has empty node.impl_id",
            ));
        }
        if by_impl.insert(entry.node.impl_id.clone(), entry).is_some() {
            return Err(noble_pcc::linkset::LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "duplicate trusted commitment entry for impl_id `{}`",
                    entry.node.impl_id
                ),
            ));
        }
    }

    let mut attestations = Vec::with_capacity(raw_bundles.len());
    for raw_bundle in raw_bundles {
        let parsed: PccReceiptBundle = serde_json::from_str(raw_bundle).map_err(|e| {
            noble_pcc::linkset::LinksetError::new(
                E_LINKSET_UNVERIFIED_RECEIPT,
                format!("invalid PCC receipt bundle JSON: {e}"),
            )
        })?;
        let Some(entry) = by_impl.remove(parsed.impl_id.as_str()) else {
            return Err(noble_pcc::linkset::LinksetError::new(
                E_LINKSET_RECEIPT_MISMATCH,
                format!(
                    "no unused consumer-trusted commitment entry found for receipt bundle impl_id `{}`",
                    parsed.impl_id
                ),
            ));
        };
        let TrustedBundleCommitmentEntry {
            expected_receipt_envelope_blake3,
            node,
        } = entry;
        let att = NodeReceiptAttestation::verify_from_trusted_commitment_bundle_json(
            raw_bundle,
            expected_receipt_envelope_blake3,
            node,
            require_independent_kernel,
        )?;
        attestations.push(att);
    }

    if !by_impl.is_empty() {
        let unused: Vec<&String> = by_impl.keys().collect();
        return Err(noble_pcc::linkset::LinksetError::new(
            E_LINKSET_RECEIPT_MISMATCH,
            format!(
                "consumer-trusted commitments contain unmatched impl_id entries: {unused:?}"
            ),
        ));
    }

    authorize_now_with_receipts(manifest, policy, &attestations, require_independent_kernel)
}

fn dispatch_admit_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "admitted": false,
                "error_code": "E_USAGE",
                "error": "admit-linkset requires <MANIFEST.json> --policy <POLICY.json> [--receipt-bundle <BUNDLE.json>]... [--trusted-commitments <COMMITMENTS.json>] [--require-independent-kernel]"
            })
        );
        std::process::exit(2);
    };
    let flags = &rest[1..];
    let policy_path = match cli_arg_val_checked(flags, "--policy") {
        Ok(Some(p)) => p,
        Ok(None) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_USAGE",
                    "error": "admit-linkset requires --policy <POLICY.json>"
                })
            );
            std::process::exit(2);
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let bundle_paths = match cli_arg_vals(flags, "--receipt-bundle") {
        Ok(v) => v,
        Err(msg) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_USAGE",
                    "error": msg,
                })
            );
            std::process::exit(2);
        }
    };
    let trusted_commitments_path = match cli_arg_val_checked(flags, "--trusted-commitments") {
        Ok(p) => p,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    if trusted_commitments_path.is_some() && bundle_paths.is_empty() {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "admitted": false,
                "error_code": "E_USAGE",
                "error": "admit-linkset: --trusted-commitments requires one or more --receipt-bundle <BUNDLE.json> inputs"
            })
        );
        std::process::exit(2);
    }
    let require_independent_kernel = cli_has_flag(flags, "--require-independent-kernel");

    let raw_manifest = match std::fs::read_to_string(manifest_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_IO",
                    "error": format!("failed reading `{manifest_path}`: {e}")
                })
            );
            std::process::exit(2);
        }
    };
    let raw_policy = match std::fs::read_to_string(&policy_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_IO",
                    "error": format!("failed reading `{policy_path}`: {e}")
                })
            );
            std::process::exit(2);
        }
    };
    let manifest: LinksetManifest = match serde_json::from_str(&raw_manifest) {
        Ok(m) => m,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "admitted": false,
                    "error_code": "E_LINKSET_PARSE",
                    "error": format!("invalid linkset manifest JSON: {e}")
                })
            );
            std::process::exit(1);
        }
    };
    let policy: AdmitPolicy = match serde_json::from_str(&raw_policy) {
        Ok(p) => p,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "admitted": false,
                    "error_code": "E_POLICY_PARSE",
                    "error": format!("invalid policy JSON: {e}")
                })
            );
            std::process::exit(1);
        }
    };

    let mut raw_bundles = Vec::with_capacity(bundle_paths.len());
    for bp in &bundle_paths {
        let raw_bundle = match std::fs::read_to_string(bp) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "admitted": false,
                        "error_code": "E_IO",
                        "error": format!("failed reading receipt bundle `{bp}`: {e}")
                    })
                );
                std::process::exit(2);
            }
        };
        raw_bundles.push(raw_bundle);
    }

    let trusted_commitments: Option<Vec<TrustedBundleCommitmentEntry>> =
        match trusted_commitments_path {
            None => None,
            Some(cp) => {
                let raw_commitments = match std::fs::read_to_string(&cp) {
                    Ok(s) => s,
                    Err(e) => {
                        println!(
                            "{}",
                            serde_json::json!({
                                "status": "error",
                                "admitted": false,
                                "error_code": "E_IO",
                                "error": format!("failed reading trusted commitments `{cp}`: {e}")
                            })
                        );
                        std::process::exit(2);
                    }
                };
                match serde_json::from_str::<Vec<TrustedBundleCommitmentEntry>>(&raw_commitments) {
                    Ok(v) => Some(v),
                    Err(e) => {
                        println!(
                            "{}",
                            serde_json::json!({
                                "status": "rejected",
                                "admitted": false,
                                "error_code": "E_COMMITMENTS_PARSE",
                                "error": format!("invalid trusted commitments JSON: {e}")
                            })
                        );
                        std::process::exit(1);
                    }
                }
            }
        };

    match execute_admit_linkset_bundles(
        &manifest,
        &policy,
        &raw_bundles,
        trusted_commitments.as_deref(),
        require_independent_kernel,
    ) {
        Ok(receipt) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            );
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "status": "rejected",
                    "admitted": false,
                    "error_code": err.code,
                    "error": err.message,
                }))
                .unwrap_or_default()
            );
            std::process::exit(1);
        }
    }
}

/// Validate BOTH `--ssa` and `--nssa` unconditionally via `cli_arg_val_checked` (R11 P2).
/// Never short-circuits `--nssa` validation when `--ssa` is present, and rejects when both
/// aliases are supplied or either is malformed/duplicated with `E_USAGE`.
fn parse_store_world_ssa_arg(rest: &[String]) -> Result<Option<PathBuf>, PccElfError> {
    let ssa = cli_arg_val_checked(rest, "--ssa")?;
    let nssa = cli_arg_val_checked(rest, "--nssa")?;
    match (ssa, nssa) {
        (Some(_), Some(_)) => Err(PccElfError::new(
            "E_USAGE",
            "verify-store-world-pcc: --ssa and --nssa are mutually exclusive aliases",
        )),
        (Some(p), None) | (None, Some(p)) => Ok(Some(PathBuf::from(p))),
        (None, None) => Ok(None),
    }
}

fn dispatch_verify_store_world_pcc(rest: &[String]) {
    let checked_arg = |flag: &str| -> Option<String> {
        match cli_arg_val_checked(rest, flag) {
            Ok(v) => v,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let ssa_path = match parse_store_world_ssa_arg(rest) {
        Ok(p) => p,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let program_raw = checked_arg("--program");
    if ssa_path.is_some() == program_raw.is_some() {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": "verify-store-world-pcc requires exactly one of --ssa <FILE.nssa> or --program <wire_echo_be|kv_wire_tx>, plus --elf <LINKED.so> --witness <WITNESS.json> [--elf-symbol <SYM>] [--vaddr <ADDR>] [--callee-store <DIR_OR_JSON>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--allow-unpinned-callee-store] [--register-store <DIR_OR_JSON>] [--expected-dest-store-blake3 <HEX|absent>] [--write-builtin-manifest <PATH> --expected-builtin-sw-manifest-blake3 <HEX|absent>] [--proof-dir <DIR>] [--olean-dir <DIR> | --certified-base-cache <DIR>] [--independent-kernel] [--allow-unpinned-semantics]"
            })
        );
        std::process::exit(2);
    }
    let spec = if let Some(sp) = ssa_path {
        StoreWorldVerifySpec::SsaFile(sp)
    } else {
        match StoreWorldProgram::parse_cli(program_raw.as_deref().unwrap_or("")) {
            Ok(p) => StoreWorldVerifySpec::Builtin(p),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "rejected",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let elf_path = match checked_arg("--elf") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-pcc requires --elf <LINKED.so>"
                })
            );
            std::process::exit(2);
        }
    };
    let witness_path = match checked_arg("--witness") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-pcc requires --witness <WITNESS.json>"
                })
            );
            std::process::exit(2);
        }
    };
    let elf_symbol = checked_arg("--elf-symbol");
    let vaddr = match checked_arg("--vaddr") {
        Some(raw) => match noble_pcc::pcc_leaf::parse_vaddr_dec_or_hex(&raw) {
            Ok(v) => Some(v),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        },
        None => None,
    };
    if elf_symbol.is_some() && vaddr.is_some() {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": "verify-store-world-pcc: --elf-symbol and --vaddr are mutually exclusive"
            })
        );
        std::process::exit(2);
    }
    let proof_dir = PathBuf::from(
        checked_arg("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        checked_arg("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = checked_arg("--olean-dir").map(PathBuf::from);
    let certified_base_cache = checked_arg("--certified-base-cache").map(PathBuf::from);
    let callee_store = checked_arg("--callee-store").map(PathBuf::from);
    let expected_callee_store_blake3 = checked_arg("--expected-callee-store-blake3");
    let require_pinned_store = cli_has_flag(rest, "--require-pinned-store");
    let allow_unpinned_callee_store = cli_has_flag(rest, "--allow-unpinned-callee-store");
    let register_store = checked_arg("--register-store").map(PathBuf::from);
    let expected_dest_store_blake3 = checked_arg("--expected-dest-store-blake3");
    let (write_builtin_manifest, expected_builtin_sw_manifest_blake3) =
        match parse_builtin_sw_manifest_write_flags(rest) {
            Ok(pair) => pair,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "rejected",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        };
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = match checked_arg("--timeout-ms") {
        Some(s) => match s.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": "E_USAGE",
                        "error": format!("invalid --timeout-ms `{s}` (expected unsigned integer)")
                    })
                );
                std::process::exit(2);
            }
        },
        None => DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS,
    };
    let trust = match parse_lean_trust_options(rest) {
        Ok(t) => t,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let sw_args = VerifyStoreWorldPccArgs {
        spec,
        elf_path,
        witness_path,
        elf_symbol,
        vaddr,
        proof_dir,
        lean_bin,
        olean_dir,
        certified_base_cache,
        callee_store,
        expected_callee_store_blake3,
        require_pinned_store,
        allow_unpinned_callee_store,
        register_store,
        expected_dest_store_blake3,
        write_builtin_manifest,
        expected_builtin_sw_manifest_blake3,
        independent_kernel,
        timeout_ms,
        trust,
    };
    match run_verify_store_world_pcc_with_registration(&sw_args) {
        Ok((receipt, registered)) => {
            let mut val = serde_json::to_value(&receipt).unwrap_or_default();
            if let (Some(obj), Some(reg)) = (val.as_object_mut(), registered) {
                obj.insert(
                    "registered_callee_module".to_string(),
                    serde_json::Value::String(reg.lean_module),
                );
                obj.insert(
                    "registered_callee_olean_blake3".to_string(),
                    serde_json::Value::String(reg.olean_blake3),
                );
                obj.insert(
                    "registered_callee_contract_digest".to_string(),
                    serde_json::Value::String(reg.contract_digest),
                );
                obj.insert(
                    "store_index_blake3".to_string(),
                    serde_json::Value::String(reg.store_index_blake3),
                );
            }
            if let (Some(obj), Some(ref b3)) =
                (val.as_object_mut(), &receipt.builtin_manifest_blake3)
            {
                obj.insert(
                    "builtin_manifest_blake3".to_string(),
                    serde_json::Value::String(b3.clone()),
                );
            }
            println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
        }
        Err(err) => {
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
    }
}

fn dispatch_verify_store_world_regalloc_pcc(rest: &[String]) {
    let checked_arg = |flag: &str| -> Option<String> {
        match cli_arg_val_checked(rest, flag) {
            Ok(v) => v,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let ssa_path = match parse_store_world_ssa_arg(rest) {
        Ok(Some(p)) => p,
        Ok(None) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-regalloc-pcc requires --ssa <FILE.nssa> --elf <FILE.elf> --alloc-map <FILE.json> [--out-lean <FILE>] [--elf-symbol <SYM>] [--callee-store <FILE.json>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]"
                })
            );
            std::process::exit(2);
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let elf_path = match checked_arg("--elf") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-regalloc-pcc requires --elf <FILE.elf>"
                })
            );
            std::process::exit(2);
        }
    };
    let alloc_map_path = match checked_arg("--alloc-map") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-regalloc-pcc requires --alloc-map <FILE.json>"
                })
            );
            std::process::exit(2);
        }
    };
    let out_lean = checked_arg("--out-lean").map(PathBuf::from);
    let elf_symbol = checked_arg("--elf-symbol");
    let callee_store = checked_arg("--callee-store").map(PathBuf::from);
    let expected_callee_store_blake3 = checked_arg("--expected-callee-store-blake3");
    let require_pinned_store = cli_has_flag(rest, "--require-pinned-store");
    let proof_dir = PathBuf::from(
        checked_arg("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        checked_arg("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = checked_arg("--olean-dir").map(PathBuf::from);
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = match checked_arg("--timeout-ms") {
        Some(s) => match s.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": "E_USAGE",
                        "error": format!("invalid --timeout-ms `{s}` (expected unsigned integer)")
                    })
                );
                std::process::exit(2);
            }
        },
        None => DEFAULT_REGALLOC_LEAN_TIMEOUT_MS,
    };
    let trust = match parse_lean_trust_options(rest) {
        Ok(t) => t,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let rargs = VerifyStoreWorldRegallocPccArgs {
        ssa_path,
        elf_path,
        alloc_map_path,
        out_lean,
        elf_symbol,
        callee_store,
        expected_callee_store_blake3,
        require_pinned_store,
        proof_dir,
        lean_bin,
        olean_dir,
        independent_kernel,
        timeout_ms,
        trust,
    };
    match run_verify_store_world_regalloc_pcc(&rargs) {
        Ok(receipt) => match serde_json::to_string_pretty(&receipt) {
            Ok(json) => println!("{json}"),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": "E_SERIALIZE",
                        "error": format!("failed serializing verify-store-world-regalloc-pcc receipt: {err}")
                    })
                );
                std::process::exit(1);
            }
        },
        Err(err) => {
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
        println!(
            "{}",
            serde_json::to_string_pretty(&list_contracts_json()).unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-linked-pcc") {
        dispatch_verify_linked_pcc(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-store-world-pcc") {
        dispatch_verify_store_world_pcc(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-store-world-regalloc-pcc") {
        dispatch_verify_store_world_regalloc_pcc(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("register-refinement") {
        run_register_refinement_cli(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("refinement-store")
        && matches!(
            args.get(2).map(String::as_str),
            Some("register" | "register-refinement")
        )
    {
        run_register_refinement_cli(&args[3..]);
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
    use noble_pcc::cli::parse_register_refinement_args;

    fn to_args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn register_refinement_cli_defaults_to_strict_pinned_prover() {
        let (args, opts) = parse_register_refinement_args(&to_args(&[
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "rwkv7_offset_poly",
            "--expected-prior-store-blake3",
            "absent",
        ]))
        .expect("valid register-refinement CLI args");
        assert_eq!(args.fn_name, "rwkv7_offset_poly");
        assert!(!opts.allow_unpinned_prover);

        let (_args2, opts2) = parse_register_refinement_args(&to_args(&[
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "rwkv7_offset_poly",
            "--expected-prior-store-blake3",
            "absent",
            "--allow-unpinned-prover",
        ]))
        .expect("diagnostic opt-in flag parsed");
        assert!(opts2.allow_unpinned_prover);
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

    #[test]
    fn cli_admit_linkset_separates_offline_bundles_from_trusted_commitment_admission() {
        use noble_pcc::linkset::{
            compute_linkset_blake3, compute_pcc_receipt_blake3, compute_receipt_envelope_blake3,
            LinkNode, NodeReceiptBinding, OomSuccessRegion, TargetFabric, TrustedNodeCommitment,
            VerifyTier, ADMISSION_AUTHORITY_LIVE_TRUSTED_COMMITMENT,
            ADMISSION_AUTHORITY_OFFLINE_CONSISTENCY_ONLY, ADMISSION_AUTHORITY_STRUCTURAL_ONLY,
            LINKSET_SCHEMA, PCC_CHECKER_ID_LEAN435_V1, PCC_RECEIPT_BUNDLE_SCHEMA,
            PCC_TRUST_MODEL_DUAL_KERNEL,
        };
        use noble_pcc::pcc_elf::{
            PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
            PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
        };
        use noble_pcc::pcc_linked::{
            LinkedNanodaReport, VerifyLinkedPccReceipt, PCC_LINKED_RECEIPT_SCHEMA,
            PINNED_CALL_LINK_SEMANTICS_BLAKE3,
        };
        use noble_pcc::pcc_report::REQUIRED_NANODA_STACK_BYTES;
        use noble_ssa::ir::blake3_domain;
        use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

        let code = &[0x48u8, 0x89, 0xf8, 0xc3];
        let code_blake3 = blake3::hash(code).to_hex().to_string();
        let node = LinkNode {
            impl_id: "impl_cli_root".to_string(),
            spec_id: None,
            contract_id: "ctr_cli_root".to_string(),
            abi_id: "abi_cli_root".to_string(),
            artifact_blake3: Some(code_blake3.clone()),
            receipt_blake3: None,
            target_fabric: TargetFabric::X86_64,
            tier: VerifyTier::T1NativeBytes,
            isa_required: vec!["avx2".to_string()],
            checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
            max_stack_bytes: 32,
            live_stack_bytes: 16,
            clobbers: vec!["r10".to_string()],
            step_grade: Some(16),
            caps: vec![],
            oom_success_region: OomSuccessRegion::Scalar(0),
            repr_id: None,
            repr_descriptor: None,
            rx_pages: vec![1],
            rx_bytes: 4,
            arena_bytes: 0,
            rank: 0,
            callee_assumptions: vec![],
        };
        let mut manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 0,
            nodes: vec![node.clone()],
            edges: vec![],
            rx_page_budget: 1,
            rx_page_size: None,
            rx_byte_budget: None,
            heap_budget: 0,
            max_instances: 1,
            root_max_stack_bytes: None,
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));

        let policy = AdmitPolicy {
            allowed_tiers: vec![VerifyTier::T1NativeBytes],
            banned_checkers: vec![],
            revoked_impls: vec![],
            isa_profile: vec!["avx2".to_string()],
        };

        let receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: PCC_TRUST_MODEL_DUAL_KERNEL.to_string(),
            fn_name: node.impl_id.clone(),
            depth: 1,
            ssa_blake3: blake3_domain("noble-test-cli-ssa/v1", b"cli_root"),
            stmt_blake3: blake3_domain("noble-test-cli-stmt/v1", code),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: code.len(),
            linked_text_len: code.len(),
            frame_bytes: 16,
            static_stack_bound_bytes: 32,
            linked_text_blake3: hash_pcc_text_bytes(code),
            raw_linked_text_blake3: code_blake3.clone(),
            verified_linked_text_hex: bytes_to_hex(code),
            vaddr_start: Some(0x20_0000),
            vaddr_end: Some(0x20_0000 + code.len() as u64),
            static_step_bound: Some(16),
            callees: vec![],
            call_sites: vec![],
            transitive_isa_required: vec![],
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 50,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 10,
                nanoda_declarations_checked: 16,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 40,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 5,
                exported_bytes: 512,
                export_blake3: blake3_domain("noble-test-cli-exp/v1", code),
                export_format_version: "3.1.2".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let pcc_receipt = serde_json::to_value(&receipt).expect("serialize receipt");
        let receipt_blake3 = compute_pcc_receipt_blake3(&pcc_receipt).expect("receipt hash");
        let impl_cert_blake3 = blake3_domain("noble-impl-cert/v1", b"cli-root-layer4");
        let binding = NodeReceiptBinding {
            impl_id: node.impl_id.clone(),
            contract_id: node.contract_id.clone(),
            abi_id: node.abi_id.clone(),
            target_fabric: node.target_fabric,
            expected_artifact_blake3: code_blake3.clone(),
            impl_cert_blake3: impl_cert_blake3.clone(),
            isa_required: node.isa_required.clone(),
            max_stack_bytes: node.max_stack_bytes,
            clobbers: node.clobbers.clone(),
            step_grade: node.step_grade,
        };
        let env_blake3 = compute_receipt_envelope_blake3(
            &binding,
            &code_blake3,
            PCC_LINKED_RECEIPT_SCHEMA,
            &receipt_blake3,
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )
        .expect("envelope hash");
        let bundle = PccReceiptBundle {
            schema: PCC_RECEIPT_BUNDLE_SCHEMA.to_string(),
            impl_id: node.impl_id.clone(),
            contract_id: node.contract_id.clone(),
            abi_id: node.abi_id.clone(),
            target_fabric: node.target_fabric,
            artifact_blake3: code_blake3.clone(),
            impl_cert_blake3,
            receipt_envelope_blake3: env_blake3.clone(),
            isa_required: node.isa_required.clone(),
            max_stack_bytes: node.max_stack_bytes,
            clobbers: node.clobbers.clone(),
            step_grade: node.step_grade,
            pcc_receipt,
        };
        let raw_bundle = serde_json::to_string(&bundle).expect("serialize bundle");

        // 1. Structural-only (no bundles)
        let r_struct =
            execute_admit_linkset_bundles(&manifest, &policy, &[], None, true).expect("structural");
        assert!(!r_struct.admitted);
        assert!(!r_struct.certificate_bundles_verified);
        assert!(!r_struct.offline_receipt_consistency_ok);
        assert_eq!(
            r_struct.admission_authority,
            ADMISSION_AUTHORITY_STRUCTURAL_ONLY
        );

        // 2. Unanchored `--receipt-bundle` WITHOUT `--trusted-commitments` -> NEVER `admitted: true`!
        let r_offline = execute_admit_linkset_bundles(
            &manifest,
            &policy,
            std::slice::from_ref(&raw_bundle),
            None,
            true,
        )
        .expect("offline consistency");
        assert_eq!(r_offline.status, "offline_receipt_consistency_ok");
        assert!(!r_offline.admitted);
        assert!(!r_offline.certificate_bundles_verified);
        assert!(r_offline.offline_receipt_consistency_ok);
        assert_eq!(
            r_offline.admission_authority,
            ADMISSION_AUTHORITY_OFFLINE_CONSISTENCY_ONLY
        );
        assert_eq!(r_offline.locked.receipt_backed_nodes, 0);
        assert_eq!(r_offline.locked.offline_consistent_nodes, 1);

        // 3. Consumer-trusted commitment -> live `admitted: true`!
        let commitments = vec![TrustedBundleCommitmentEntry {
            expected_receipt_envelope_blake3: env_blake3,
            node: TrustedNodeCommitment {
                impl_id: node.impl_id,
                contract_id: node.contract_id,
                abi_id: node.abi_id,
                artifact_blake3: code_blake3,
            },
        }];
        let r_live = execute_admit_linkset_bundles(
            &manifest,
            &policy,
            std::slice::from_ref(&raw_bundle),
            Some(&commitments),
            true,
        )
        .expect("trusted commitment live admission");
        assert_eq!(r_live.status, "admitted");
        assert!(r_live.admitted);
        assert!(r_live.certificate_bundles_verified);
        assert!(!r_live.offline_receipt_consistency_ok);
        assert_eq!(
            r_live.admission_authority,
            ADMISSION_AUTHORITY_LIVE_TRUSTED_COMMITMENT
        );
        assert_eq!(r_live.locked.receipt_backed_nodes, 1);
        assert_eq!(r_live.locked.offline_consistent_nodes, 0);

        // 4. Tampered commitment digest -> REJECTED!
        let mut bad_commitments = commitments;
        bad_commitments[0].expected_receipt_envelope_blake3 =
            blake3_domain("noble-test-bad-commit/v1", b"wrong");
        let err = execute_admit_linkset_bundles(
            &manifest,
            &policy,
            std::slice::from_ref(&raw_bundle),
            Some(&bad_commitments),
            true,
        )
        .unwrap_err();
        assert_eq!(err.code, E_LINKSET_RECEIPT_MISMATCH);
    }
}
