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

use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreIsaProfile, NpkgElfKind,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_MAX_FILE_BYTES, NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_NAME_MAX, NPKG_VERSION_V2,
};
use noble_verify_core::option_b_dag::{
    decode_hex32_strict, ExportDag, ExportDeclDetail, NOSTD_PERMITTED_AXIOMS,
    OPTB_BASE_DECL_DIGEST_DOMAIN,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::witness_envelope::{
    AllocationWitness, CalleeDependencyEntry, DependencyWitness, FragmentLayoutEntry,
    LayoutWitness, RewriteSite, RewriteWitness, SlotLocationKind, SlotWitnessEntry,
    WitnessEnvelopeV1, WITNESS_ENVELOPE_SCHEMA_V1,
};
use serde::Deserialize;
use serde_json::{json, Value};

const NOBLE_VERSION: &str = env!("CARGO_PKG_VERSION");

const SCHEMA_NPKG_V2: &str = "npkg/v2";
const SCHEMA_WITNESS_ENVELOPE_V1: &str = WITNESS_ENVELOPE_SCHEMA_V1;
const SCHEMA_PINNED_SPEC_MANIFEST_V2: &str = "noble-pinned-spec-manifest/v2";
const SCHEMA_PINNED_SPEC_MANIFEST_V1: &str = "noble-pinned-spec-manifest/v1";
const SCHEMA_LEAN435_NESTED_DETAIL_V1: &str = "noble-lean435-nested-detail/v1";
const SCHEMA_MANTLE_STORE_STATE_V2: &str = "mantle-store-state-v2";
const SCHEMA_MANTLE_OUTPUT_PATHINFO_V1: &str = "noble-mantle-output-pathinfo/v1";

const MAX_MANIFEST_FILE_BYTES: u64 = 4 * 1024 * 1024;
const MAX_JSON_SCAN_DEPTH: usize = 64;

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
    fn usage(message: impl Into<String>) -> Self {
        Self {
            code: "E_NOBLE_CLI_USAGE",
            message: message.into(),
            exit_code: 2,
        }
    }

    fn fail(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            exit_code: 1,
        }
    }
}

fn print_usage() {
    eprintln!(
        "usage: noble [--bin-dir <DIR>] <subcommand> [args...]\n\
         \n\
         Native subcommands:\n\
           version [--json]\n\
               Print Noble version, 4-layer identity scheme, default PQC/BLAKE3 posture, and frozen schemas.\n\
           schemas [--json]\n\
               Print the frozen wire/container schema table and validate embedded golden fixtures fail-closed.\n\
           inspect-npkg --npkg <PATH> [--json]\n\
               Read-only structural inspection of an .npkg v1/v2 container via noble-verify-core\n\
               (inspection is NOT authentication or execution admission).\n\
           verify-manifest --manifest <PATH> [--json]\n\
               Validate a strict-JSON noble-pinned-spec-manifest/v2 file (rejects v1 spec-only pins).\n\
         \n\
         Sibling-binary dispatchers (strict Command::new forwarding, never sh -c):\n\
           build [args...]          -> noble-lower [args...]\n\
           verify [pcc] [args...]   -> noble-witness-check [args...] (or noble-pcc when prefixed with `pcc`)\n\
           pack [args...]           -> noble-pack [args...]\n\
           store [args...]          -> noble-iroh-store [args...]\n\
           tcb-footprint [args...]  -> noble-ci-gates tcb-footprint-report [args...]\n\
         \n\
         Global options:\n\
           --bin-dir <DIR>          Explicit directory to resolve sibling binaries (fail-closed if absent).\n\
           -h, --help, help         Show this usage text."
    );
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
        "version" => {
            cmd_version(rest)?;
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
        "verify-manifest" => {
            cmd_verify_manifest(rest)?;
            Ok(0)
        }
        "build" => cmd_dispatch(SiblingBinary::NobleLower, &[], explicit_bin_dir.as_deref(), rest),
        "verify" => cmd_dispatch_verify(explicit_bin_dir.as_deref(), rest),
        "pack" => cmd_dispatch(SiblingBinary::NoblePack, &[], explicit_bin_dir.as_deref(), rest),
        "store" => cmd_dispatch(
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
        OutputFormat::Json => {
            let rendered = serde_json::to_string_pretty(&payload)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            println!("{rendered}");
        }
        OutputFormat::Text => {
            println!("noble {NOBLE_VERSION}");
            println!("  4-layer identity : spec_id -> contract_id -> abi_id -> impl_cert (BLAKE3-256)");
            println!("  default crypto   : BLAKE3-256 + NIST SP 800-208 LMS/HSS-SHAKE256 (zero classical defaults)");
            println!("  keyless pins     : {SCHEMA_PINNED_SPEC_MANIFEST_V2} (v1 spec-only pins rejected)");
            println!("  permitted axioms : {}", NOSTD_PERMITTED_AXIOMS.join(", "));
            println!("  frozen schemas   : {}", frozen_schemas.join(", "));
        }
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
            let rendered = serde_json::to_string_pretty(&out)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            println!("{rendered}");
        }
        OutputFormat::Text => {
            println!("Noble Frozen Wire & Container Schemas ({} validated fail-closed):", entries.len());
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
    if meta.file_type().is_symlink() {
        return Err(CliError::fail(
            "E_NOBLE_SYMLINK_REJECTED",
            format!("refusing to read symlink for {label}: `{}`", path.display()),
        ));
    }
    if !meta.file_type().is_file() {
        return Err(CliError::fail(
            "E_NOBLE_NOT_REGULAR_FILE",
            format!("{label} is not a regular file: `{}`", path.display()),
        ));
    }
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
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        open_opts.custom_flags(0x20000); // O_NOFOLLOW (zero symlink TOCTOU)
    }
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
    if !opened_meta.file_type().is_file() {
        return Err(CliError::fail(
            "E_NOBLE_NOT_REGULAR_FILE",
            format!("{label} is not a regular file after open: `{}`", path.display()),
        ));
    }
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
            format!("{label} `{}` grew past limit {} B during read", path.display(), max_bytes),
        ));
    }
    Ok(buf)
}

fn cmd_inspect_npkg(args: &[String]) -> Result<(), CliError> {
    let mut npkg_path: Option<PathBuf> = None;
    let mut format = OutputFormat::Text;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--npkg" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--npkg requires a file path"))?;
                npkg_path = Some(PathBuf::from(val));
                i += 2;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            other => {
                if let Some(val) = other.strip_prefix("--npkg=") {
                    if val.is_empty() {
                        return Err(CliError::usage("--npkg= requires a non-empty file path"));
                    }
                    npkg_path = Some(PathBuf::from(val));
                    i += 1;
                } else {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble inspect-npkg`"
                    )));
                }
            }
        }
    }
    let path = npkg_path.ok_or_else(|| {
        CliError::usage("usage: noble inspect-npkg --npkg <PATH> [--json]")
    })?;

    let bytes = read_regular_file_bounded(&path, NPKG_MAX_FILE_BYTES, "npkg container")?;
    let view = verify_npkg_structural_bytes(&bytes)
        .map_err(|e| CliError::fail(e.code, format!("npkg structural verification failed: {e}")))?;

    let format_str = match view.format() {
        NpkgContainerFormat::SingleIsaV1 => "single_isa_v1",
        NpkgContainerFormat::FatMultiIsaV1 => "fat_multi_isa_v1",
        NpkgContainerFormat::FatMultiIsaV2 => "fat_multi_isa_v2",
    };
    let elf_kind_str = match view.elf_kind() {
        NpkgElfKind::Exec => "ET_EXEC",
        NpkgElfKind::Dyn => "ET_DYN",
    };
    const HONEST_NOTICE: &str = "Structural inspection ONLY — inspection is NOT authentication or execution admission. Run `noble verify verify-npkg --npkg <PATH> --pinned-spec-manifest <PINS>` or `--pubkey-json <PUBKEY>` before execution.";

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

    match format {
        OutputFormat::Json => {
            let out = json!({
                "admission_status": "inspected_unauthenticated",
                "authenticated": false,
                "admitted": false,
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
            let rendered = serde_json::to_string_pretty(&out)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            println!("{rendered}");
        }
        OutputFormat::Text => {
            println!("NPKG Structural Inspection ({})", path.display());
            println!("  NOTICE         : {HONEST_NOTICE}");
            println!("  format         : {format_str} (version={}, elf_kind={elf_kind_str}, flags=0x{:08x})", view.version(), view.flags());
            println!("  total_file_len : {} B", view.total_file_len());
            println!("  spec_id        : {}", encode_hex(view.spec_id()));
            println!("  contract_id    : {}", encode_hex(view.contract_id()));
            println!("  abi_id         : {}", encode_hex(view.abi_id()));
            println!("  artifact_b3    : {}", encode_hex(view.artifact_blake3()));
            println!("  header_b3      : {}", encode_hex(view.header_blake3()));
            println!("  exec_text      : off={} len={} B blake3={}", view.exec_text_off(), view.exec_text_len(), encode_hex(view.exec_text_blake3()));
            println!("  payload        : off={} len={} B blake3={}", view.payload_off(), view.payload_len(), encode_hex(view.payload_blake3()));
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

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPinnedSpecManifestV2 {
    schema: String,
    witness: Option<String>,
    symbol_receipts_blake3: Option<String>,
    abi_id: Option<String>,
    contract_id: Option<String>,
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
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!("{label} must be 64 lowercase hex characters"),
        ));
    }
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
        symbols,
    } = decoded;

    if schema != SCHEMA_PINNED_SPEC_MANIFEST_V2 {
        return Err(CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            format!(
                "unexpected pinned spec manifest schema `{schema}` (expected `{SCHEMA_PINNED_SPEC_MANIFEST_V2}`)"
            ),
        ));
    }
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
    let parsed_abi_id = match abi_id {
        None => None,
        Some(hex) => Some(decode_canonical_lower_hex32(
            &hex,
            "pinned_spec_manifest.abi_id",
        )?),
    };
    let parsed_contract_id = match contract_id {
        None => None,
        Some(hex) => Some(decode_canonical_lower_hex32(
            &hex,
            "pinned_spec_manifest.contract_id",
        )?),
    };
    let witness_mode = match (witness.as_deref(), symbol_receipts_blake3.as_deref()) {
        (None, None) => ManifestWitnessMode::SymbolReceiptsUnpinnedBundle,
        (Some("none"), None) => ManifestWitnessMode::BytesOnly,
        (Some("symbol_receipts"), Some(hex)) => {
            let bundle_b3 = decode_canonical_lower_hex32(
                hex,
                "pinned_spec_manifest.symbol_receipts_blake3",
            )?;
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
    let mut manifest_path: Option<PathBuf> = None;
    let mut format = OutputFormat::Text;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--manifest requires a file path"))?;
                manifest_path = Some(PathBuf::from(val));
                i += 2;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            other => {
                if let Some(val) = other.strip_prefix("--manifest=") {
                    if val.is_empty() {
                        return Err(CliError::usage("--manifest= requires a non-empty file path"));
                    }
                    manifest_path = Some(PathBuf::from(val));
                    i += 1;
                } else {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble verify-manifest`"
                    )));
                }
            }
        }
    }
    let path = manifest_path.ok_or_else(|| {
        CliError::usage("usage: noble verify-manifest --manifest <PATH> [--json]")
    })?;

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
            let rendered = serde_json::to_string_pretty(&out)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            println!("{rendered}");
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

fn cmd_dispatch_verify(explicit_bin_dir: Option<&Path>, args: &[String]) -> Result<u8, CliError> {
    let (bin_dir_override, rest) = extract_leading_bin_dir(explicit_bin_dir, args)?;
    match rest.first().map(String::as_str) {
        Some("pcc") | Some("--pcc") => {
            cmd_dispatch(SiblingBinary::NoblePcc, &[], bin_dir_override.as_deref(), &rest[1..])
        }
        _ => cmd_dispatch(
            SiblingBinary::NobleWitnessCheck,
            &[],
            bin_dir_override.as_deref(),
            rest,
        ),
    }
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
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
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

    if let Ok(exe) = env::current_exe() {
        if let Some(parent) = exe.parent() {
            let candidate = parent.join(name);
            if is_executable_regular_file(&candidate) {
                return Ok(candidate);
            }
        }
    }

    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join(name);
            if is_executable_regular_file(&candidate) {
                return Ok(candidate);
            }
        }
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
    struct Scanner<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> Scanner<'a> {
        fn skip_ws(&mut self) {
            while let Some(&b) = self.bytes.get(self.pos) {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }

        fn parse_string(&mut self) -> Result<String, CliError> {
            if self.bytes.get(self.pos) != Some(&b'"') {
                return Err(CliError::fail(
                    "E_NPKG_PINNED_SPEC_INVALID",
                    "expected JSON string",
                ));
            }
            self.pos += 1;
            let mut out = String::new();
            while let Some(&b) = self.bytes.get(self.pos) {
                self.pos += 1;
                match b {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let esc = *self.bytes.get(self.pos).ok_or_else(|| {
                            CliError::fail("E_NPKG_PINNED_SPEC_INVALID", "unterminated escape")
                        })?;
                        self.pos += 1;
                        match esc {
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            b'/' => out.push('/'),
                            b'b' => out.push('\u{0008}'),
                            b'f' => out.push('\u{000C}'),
                            b'n' => out.push('\n'),
                            b'r' => out.push('\r'),
                            b't' => out.push('\t'),
                            b'u' => {
                                let hex_slice =
                                    self.bytes.get(self.pos..self.pos + 4).ok_or_else(|| {
                                        CliError::fail(
                                            "E_NPKG_PINNED_SPEC_INVALID",
                                            "truncated \\u escape",
                                        )
                                    })?;
                                self.pos += 4;
                                let hex_str = std::str::from_utf8(hex_slice).map_err(|_| {
                                    CliError::fail(
                                        "E_NPKG_PINNED_SPEC_INVALID",
                                        "non-ASCII \\u escape",
                                    )
                                })?;
                                let code = u32::from_str_radix(hex_str, 16).map_err(|_| {
                                    CliError::fail(
                                        "E_NPKG_PINNED_SPEC_INVALID",
                                        "invalid \\u hex escape",
                                    )
                                })?;
                                let ch = char::from_u32(code).ok_or_else(|| {
                                    CliError::fail(
                                        "E_NPKG_PINNED_SPEC_INVALID",
                                        "invalid unicode scalar in \\u escape",
                                    )
                                })?;
                                out.push(ch);
                            }
                            _ => {
                                return Err(CliError::fail(
                                    "E_NPKG_PINNED_SPEC_INVALID",
                                    "unsupported JSON escape",
                                ));
                            }
                        }
                    }
                    c if c < 0x20 => {
                        return Err(CliError::fail(
                            "E_NPKG_PINNED_SPEC_INVALID",
                            "unescaped control character in JSON string",
                        ));
                    }
                    first => {
                        if first.is_ascii() {
                            out.push(first as char);
                        } else {
                            let start = self.pos - 1;
                            let mut end = self.pos;
                            while end < self.bytes.len() && (self.bytes[end] & 0xC0) == 0x80 {
                                end += 1;
                            }
                            let s = std::str::from_utf8(&self.bytes[start..end]).map_err(|_| {
                                CliError::fail("E_NPKG_PINNED_SPEC_INVALID", "invalid UTF-8")
                            })?;
                            out.push_str(s);
                            self.pos = end;
                        }
                    }
                }
            }
            Err(CliError::fail(
                "E_NPKG_PINNED_SPEC_INVALID",
                "unterminated JSON string",
            ))
        }

        fn scan_value(&mut self, depth: usize) -> Result<(), CliError> {
            if depth > MAX_JSON_SCAN_DEPTH {
                return Err(CliError::fail(
                    "E_NPKG_PINNED_SPEC_INVALID",
                    "JSON nesting depth exceeded",
                ));
            }
            self.skip_ws();
            let &b = self.bytes.get(self.pos).ok_or_else(|| {
                CliError::fail("E_NPKG_PINNED_SPEC_INVALID", "unexpected EOF in JSON")
            })?;
            match b {
                b'{' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.bytes.get(self.pos) == Some(&b'}') {
                        self.pos += 1;
                        return Ok(());
                    }
                    let mut seen = BTreeSet::new();
                    loop {
                        self.skip_ws();
                        let key = self.parse_string()?;
                        if !seen.insert(key.clone()) {
                            return Err(CliError::fail(
                                "E_WITNESS_DUPLICATE_JSON_KEY",
                                format!("duplicate JSON key `{key}`"),
                            ));
                        }
                        self.skip_ws();
                        if self.bytes.get(self.pos) != Some(&b':') {
                            return Err(CliError::fail(
                                "E_NPKG_PINNED_SPEC_INVALID",
                                "expected `:` after JSON key",
                            ));
                        }
                        self.pos += 1;
                        self.scan_value(depth + 1)?;
                        self.skip_ws();
                        match self.bytes.get(self.pos) {
                            Some(&b',') => {
                                self.pos += 1;
                            }
                            Some(&b'}') => {
                                self.pos += 1;
                                return Ok(());
                            }
                            _ => {
                                return Err(CliError::fail(
                                    "E_NPKG_PINNED_SPEC_INVALID",
                                    "expected `,` or `}` in JSON object",
                                ));
                            }
                        }
                    }
                }
                b'[' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.bytes.get(self.pos) == Some(&b']') {
                        self.pos += 1;
                        return Ok(());
                    }
                    loop {
                        self.scan_value(depth + 1)?;
                        self.skip_ws();
                        match self.bytes.get(self.pos) {
                            Some(&b',') => {
                                self.pos += 1;
                            }
                            Some(&b']') => {
                                self.pos += 1;
                                return Ok(());
                            }
                            _ => {
                                return Err(CliError::fail(
                                    "E_NPKG_PINNED_SPEC_INVALID",
                                    "expected `,` or `]` in JSON array",
                                ));
                            }
                        }
                    }
                }
                b'"' => {
                    let _ = self.parse_string()?;
                    Ok(())
                }
                b't' => self.expect_lit(b"true"),
                b'f' => self.expect_lit(b"false"),
                b'n' => self.expect_lit(b"null"),
                b'-' | b'0'..=b'9' => {
                    while let Some(&nb) = self.bytes.get(self.pos) {
                        if matches!(nb, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                    Ok(())
                }
                _ => Err(CliError::fail(
                    "E_NPKG_PINNED_SPEC_INVALID",
                    format!("unexpected JSON token byte 0x{b:02x}"),
                )),
            }
        }

        fn expect_lit(&mut self, lit: &[u8]) -> Result<(), CliError> {
            let end = self.pos.saturating_add(lit.len());
            if self.bytes.get(self.pos..end) == Some(lit) {
                self.pos = end;
                Ok(())
            } else {
                Err(CliError::fail(
                    "E_NPKG_PINNED_SPEC_INVALID",
                    "unexpected JSON literal",
                ))
            }
        }
    }

    let mut scanner = Scanner {
        bytes: input.as_bytes(),
        pos: 0,
    };
    scanner.scan_value(0)?;
    scanner.skip_ws();
    if scanner.pos != scanner.bytes.len() {
        return Err(CliError::fail(
            "E_NPKG_PINNED_SPEC_INVALID",
            "trailing bytes after JSON document",
        ));
    }
    Ok(())
}
