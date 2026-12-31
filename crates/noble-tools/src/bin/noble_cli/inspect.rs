use std::collections::BTreeMap;

use noble_tools::workflow_cli::{
    is_unpkg_magic, verify_unpkg_structural_bytes, E_NPKG_PROOF_REQUIRED, E_UNPKG_NOT_NPKG,
    UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_verify_core::npkg_core::{
    NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_MAX_FILE_BYTES, NPKG_MAX_SYMBOLS, NPKG_SYM_NAME_MAX,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::pqc_lms::encode_hex;
use serde::Deserialize;
use serde_json::{json, Value};

use super::common::*;

pub(crate) fn cmd_inspect_npkg(args: &[String]) -> Result<(), CliError> {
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

pub(crate) fn cmd_inspect_unpkg(args: &[String]) -> Result<(), CliError> {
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
pub(crate) struct ValidatedManifestV2 {
    pub(crate) manifest_blake3_hex: String,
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

pub(crate) fn parse_pinned_spec_manifest_v2_strict(
    raw_json: &str,
) -> Result<ValidatedManifestV2, CliError> {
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

pub(crate) fn cmd_verify_manifest(args: &[String]) -> Result<(), CliError> {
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
