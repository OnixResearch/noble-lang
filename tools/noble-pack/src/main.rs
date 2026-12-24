#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::{Deserialize, Serialize};

use noble_pack::format::{
    hex_encode, pack_fat_npkg, pack_npkg, parse_and_verify_npkg_integrity,
    validate_compact_witness_json_for_pack, validate_recipe_provenance_json_for_pack,
    FatPackInputs, FatSliceInput, NpkgMetadata, NpkgMetadataSymbol, PackInputs, VerifiedIsaSlice,
    VerifiedNpkgSpanCoverage, CONTAINER_INTEGRITY_ONLY_EVIDENCE, NPKG_HEADER_SIZE,
    NPKG_MAX_COMPACT_WITNESS_BYTES, NPKG_MAX_RECIPE_PROVENANCE_BYTES, NPKG_PAGE_SIZE,
};
use noble_pack::isa::{HostIsaCaps, IsaProfile};
use noble_pack::sql::{generate_sqlite_projection, maybe_query_with_sqlite3};
use noble_pack::unpkg::{
    is_unpkg_magic, pack_fat_unpkg, pack_unpkg, parse_and_verify_unpkg_integrity,
    E_NPKG_PROOF_REQUIRED, E_UNPKG_CORRUPT, E_UNPKG_NOT_NPKG,
    UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_pack::v3::{pack_npkg_v3_checked, PackV3Inputs, PackV3SymbolInput};
use noble_pack::verify::{verify_npkg_bytes, VerifyOptions};
use noble_pack::verify_bundle::{
    parse_verify_bundle_args, run_verify_bundle, verify_bundle_usage, VerifyBundleAction,
};
use noble_pcc_core::nld1_nfat_core::MAX_NLD1_WIRE_BYTES;

#[derive(Serialize)]
struct SectionInfo {
    name: &'static str,
    offset: u64,
    length: u64,
    page_aligned: bool,
    blake3: String,
}

#[derive(Serialize)]
struct InspectSymbol {
    name: String,
    exec_offset: u32,
    size_bytes: u32,
    stack_bound_bytes: u32,
    isa_required: String,
    /// BLAKE3 recomputed from the actual executable bytes.
    text_blake3: String,
    /// Producer declarations. Untrusted metadata, never proof evidence.
    declared_artifact_blake3: Option<String>,
    declared_nssa_source: Option<String>,
    declared_lean_proof: Option<String>,
    declared_lean_def: Option<String>,
}

#[derive(Serialize)]
struct InspectOutput {
    magic: String,
    version: u32,
    flags: u32,
    elf_kind: String,
    package_name: String,
    /// Always `CONTAINER_INTEGRITY_ONLY`: `inspect` does not authenticate a key or pin.
    evidence_depth: &'static str,
    /// Self-declared metadata string. Never evidence.
    declared_verification_tier: String,
    isa_required: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    header_blake3: String,
    total_file_len: u64,
    container_integrity_verified: bool,
    proof_live_replayed: bool,
    has_recipe_provenance: bool,
    sections: Vec<SectionInfo>,
    symbols: Vec<InspectSymbol>,
}

#[derive(Serialize)]
struct SqlExportOutput {
    out_sql: String,
    sql_bytes: usize,
    symbol_count: usize,
    sqlite3_executed: bool,
    sqlite3_bin: Option<String>,
    query: String,
    query_output: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FatPackSliceConfig {
    isa_profile: IsaProfile,
    #[serde(default)]
    spec_id: Option<String>,
    #[serde(default)]
    contract_id: Option<String>,
    abi_id: String,
    artifact_path: PathBuf,
    stack_bound_bytes: u32,
    #[serde(default)]
    verification_tier: Option<String>,
    symbols: Vec<NpkgMetadataSymbol>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FatPackConfig {
    package_name: String,
    #[serde(default)]
    git_commit: Option<String>,
    #[serde(default)]
    evidence_scope: Option<String>,
    #[serde(default)]
    semantic_admission: Option<bool>,
    spec_id: String,
    contract_id: String,
    slices: Vec<FatPackSliceConfig>,
}

#[derive(Serialize)]
struct InspectIsaSliceSummary {
    isa_profile: String,
    target_arch: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_blake3: String,
    exec_offset: u64,
    size_bytes: u64,
    payload_offset: u64,
    payload_size_bytes: u64,
    stack_bound_bytes: u32,
    declared_verification_tier: String,
    span_coverage: Option<VerifiedNpkgSpanCoverage>,
    symbol_count: usize,
    symbols: Vec<InspectSymbol>,
}

#[derive(Serialize)]
struct InspectIsaOutput {
    package_name: String,
    is_fat_multi_isa: bool,
    evidence_depth: &'static str,
    spec_id: String,
    contract_id: String,
    header_blake3: String,
    available_isa_profiles: Vec<String>,
    selected_isa_profile: Option<String>,
    selected_slice: Option<InspectIsaSliceSummary>,
    slices: Vec<InspectIsaSliceSummary>,
}

fn summarize_verified_slice(
    slice: &VerifiedIsaSlice,
    metadata: &NpkgMetadata,
) -> InspectIsaSliceSummary {
    InspectIsaSliceSummary {
        isa_profile: slice.isa_profile().as_str().to_string(),
        target_arch: slice.target_arch().as_str().to_string(),
        spec_id: hex_encode(slice.spec_id()),
        contract_id: hex_encode(slice.contract_id()),
        abi_id: hex_encode(slice.abi_id()),
        artifact_blake3: hex_encode(slice.artifact_blake3()),
        exec_blake3: hex_encode(slice.exec_blake3()),
        exec_offset: slice.exec_offset(),
        size_bytes: slice.size_bytes(),
        payload_offset: slice.payload_offset(),
        payload_size_bytes: slice.payload_size_bytes(),
        stack_bound_bytes: slice.stack_bound_bytes(),
        declared_verification_tier: slice.declared_verification_tier().to_string(),
        span_coverage: slice.span_coverage().cloned(),
        symbol_count: slice.symbols().len(),
        symbols: slice
            .symbols()
            .iter()
            .map(|s| {
                let declared = metadata
                    .symbols
                    .iter()
                    .find(|ms| ms.name == s.name && ms.isa_required == s.isa);
                InspectSymbol {
                    name: s.name.clone(),
                    exec_offset: s.offset,
                    size_bytes: s.size,
                    stack_bound_bytes: s.stack_bound,
                    isa_required: s.isa.clone(),
                    text_blake3: s.text_blake3.clone(),
                    declared_artifact_blake3: declared.and_then(|ms| ms.artifact_blake3.clone()),
                    declared_nssa_source: declared.and_then(|ms| ms.nssa_source.clone()),
                    declared_lean_proof: declared.and_then(|ms| ms.lean_proof.clone()),
                    declared_lean_def: declared.and_then(|ms| ms.lean_def.clone()),
                }
            })
            .collect(),
    }
}

#[derive(Serialize)]
struct PackV3Output {
    out_path: String,
    format: &'static str,
    magic: &'static str,
    version: u32,
    proof_present: bool,
    npkg_blake3: String,
    package_name: String,
    elf_kind: String,
    is_fat_multi_isa: bool,
    total_file_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    proof_table_off: u64,
    proof_table_len: u64,
    proof_table_blake3: String,
    symbol_count: u32,
    header_blake3: String,
}

#[derive(Serialize)]
struct UnpkgPackOutput {
    kind: &'static str,
    magic: &'static str,
    version: u32,
    admitted: bool,
    proof_present: bool,
    evidence_depth: &'static str,
    out_path: String,
    unpkg_blake3: String,
    package_name: String,
    elf_kind: String,
    is_fat_multi_isa: bool,
    total_file_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    payload_off: u64,
    payload_len: u64,
    witness_len: u64,
    approval_len: u64,
    has_recipe_provenance: bool,
    slice_count: usize,
    isa_profiles: Vec<String>,
    symbol_count: usize,
    declared_verification_tier: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    header_blake3: String,
}

#[derive(Serialize)]
struct InspectUnpkgOutput {
    kind: &'static str,
    magic: &'static str,
    version: u32,
    flags: u32,
    elf_kind: String,
    is_fat_multi_isa: bool,
    package_name: String,
    admitted: bool,
    proof_present: bool,
    evidence_depth: &'static str,
    declared_verification_tier: String,
    isa_required: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    header_blake3: String,
    total_file_len: u64,
    container_integrity_verified: bool,
    has_recipe_provenance: bool,
    sections: Vec<SectionInfo>,
    symbols: Vec<InspectSymbol>,
    slices: Vec<InspectIsaSliceSummary>,
}

fn print_usage() {
    eprintln!(
        "noble-pack 0.1.0 — Single-file page-aligned .npkg (v3 proof-carrying) & .unpkg (unverified) container tool (out-of-TCB)\n\
         Subcommands:\n\
         \x20 pack --input|--elf <SO_OR_BIN> --metadata <META.json> --nld1-dir <DIR> [--embed-recipe <PROVENANCE.json>] [--witness <FILE> | --compact-witness <FILE>] [--approval <FILE>] --output|--out <OUT.npkg>\n\
         \x20 fat-pack --config <FAT_CONFIG.json> --nld1-dir <DIR> [--embed-recipe <PROVENANCE.json>] [--witness <FILE> | --compact-witness <FILE>] [--approval <FILE>] --output|--out <OUT.npkg>\n\
         \x20 pack-unpkg --input|--elf <SO_OR_BIN> --metadata <META.json> [--embed-recipe <PROVENANCE.json>] [--witness <FILE> | --compact-witness <FILE>] [--approval <FILE>] --output|--out <OUT.unpkg>\n\
         \x20 fat-pack-unpkg --config <FAT_CONFIG.json> [--embed-recipe <PROVENANCE.json>] [--witness <FILE> | --compact-witness <FILE>] [--approval <FILE>] --output|--out <OUT.unpkg>\n\
         \x20 inspect <PKG.npkg>\n\
         \x20 inspect-unpkg [--unpkg] <FILE.unpkg> [--json]\n\
         \x20 inspect-isa <PKG.npkg> [--host-isa <ISA_PROFILE> | --detect-host]\n\
         \x20 sql-export <PKG.npkg> --out-sql <OUT.sql> [--query <SQL>] [--db <OUT.sqlite>]\n\
         \x20 verify <PKG.npkg> [--witness-bin <BIN>] [--manifest <JSON>] [--lms-pubkey-hex <HEX>] [--symbol-receipts <JSON>] [--require-replayed] [--auth-only]\n\
         \x20 verify-bundle [--bundle-dir <DIR>] [--run-unadmitted-demo] [--allow-unreplayed-auth-only] [--pubkey <JSON>] [--base-ndjson <PATH>]"
    );
}

fn read_bounded_regular_file(path: &Path, max_bytes: usize, label: &str) -> Result<Vec<u8>, String> {
    #[cfg(not(target_os = "linux"))]
    {
        let sym_meta = fs::symlink_metadata(path)
            .map_err(|e| format!("failed stat {label} {}: {e}", path.display()))?;
        if sym_meta.file_type().is_symlink() || !sym_meta.is_file() {
            return Err(format!(
                "E_NPKG_PACK_INVALID: {label} `{}` must be a regular non-symlink file",
                path.display()
            ));
        }
    }
    let mut open_opts = fs::OpenOptions::new();
    open_opts.read(true);
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        open_opts.custom_flags(0x20000); // O_NOFOLLOW (zero symlink TOCTOU)
    }
    let mut file = open_opts.open(path).map_err(|e| {
        format!(
            "E_NPKG_PACK_INVALID: failed opening {label} `{}` (must be a regular non-symlink file): {e}",
            path.display()
        )
    })?;
    let meta = file
        .metadata()
        .map_err(|e| format!("failed fstat {label} {}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "E_NPKG_PACK_INVALID: {label} `{}` must be a regular non-symlink file",
            path.display()
        ));
    }
    let max_u64 = u64::try_from(max_bytes).unwrap_or(u64::MAX);
    if meta.len() > max_u64 {
        return Err(format!(
            "E_NPKG_PACK_INVALID: {label} `{}` size {} exceeds max {max_bytes} bytes",
            path.display(),
            meta.len()
        ));
    }
    let mut buf = Vec::new();
    let limit = max_u64.saturating_add(1);
    file.by_ref()
        .take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| format!("failed reading {label} {}: {e}", path.display()))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "E_NPKG_PACK_INVALID: {label} `{}` exceeded max {max_bytes} bytes while reading",
            path.display()
        ));
    }
    Ok(buf)
}

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn path_has_ext(path: &Path, expected: &str) -> bool {
    path.extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case(expected))
}

fn load_symbol_nld1(nld1_dir: &Path, isa: &str, sym_name: &str) -> Result<Vec<u8>, String> {
    let isa_candidate = nld1_dir.join(isa).join(format!("{sym_name}.nld1"));
    let flat_candidate = nld1_dir.join(format!("{sym_name}.nld1"));
    let path = if isa_candidate.is_file() {
        isa_candidate
    } else if flat_candidate.is_file() {
        flat_candidate
    } else {
        return Err(format!(
            "{E_NPKG_PROOF_REQUIRED}: missing embedded NLD1 proof for symbol `{sym_name}@{isa}` in `{}` (expected `{}/{sym_name}.nld1` or `{sym_name}.nld1`; pass embedded NLD1 proofs for .npkg OR use `noble-pack pack-unpkg --out <file>.unpkg` for unverified containers)",
            nld1_dir.display(),
            isa
        ));
    };
    read_bounded_regular_file(&path, MAX_NLD1_WIRE_BYTES, "symbol .nld1 proof")
}

fn cmd_pack(args: &[String]) -> Result<(), String> {
    let mut elf_path: Option<PathBuf> = None;
    let mut meta_path: Option<PathBuf> = None;
    let mut nld1_dir: Option<PathBuf> = None;
    let mut embed_recipe_path: Option<PathBuf> = None;
    let mut witness_path: Option<PathBuf> = None;
    let mut compact_witness_path: Option<PathBuf> = None;
    let mut approval_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--elf" | "--input" => {
                let flag = args[i].as_str();
                elf_path = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            "--metadata" => meta_path = Some(PathBuf::from(next_arg(args, &mut i, "--metadata")?)),
            "--nld1-dir" => nld1_dir = Some(PathBuf::from(next_arg(args, &mut i, "--nld1-dir")?)),
            "--embed-recipe" => {
                embed_recipe_path = Some(PathBuf::from(next_arg(args, &mut i, "--embed-recipe")?))
            }
            "--witness" => witness_path = Some(PathBuf::from(next_arg(args, &mut i, "--witness")?)),
            "--compact-witness" => {
                compact_witness_path =
                    Some(PathBuf::from(next_arg(args, &mut i, "--compact-witness")?))
            }
            "--approval" => {
                approval_path = Some(PathBuf::from(next_arg(args, &mut i, "--approval")?))
            }
            "--out" | "--output" => {
                let flag = args[i].as_str();
                out_path = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            other => return Err(format!("unknown argument to pack: {other}")),
        }
        i += 1;
    }

    if witness_path.is_some() && compact_witness_path.is_some() {
        return Err(
            "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                .to_string(),
        );
    }

    let elf_p = elf_path.ok_or("pack requires --input/--elf <SO_OR_BIN>")?;
    let meta_p = meta_path.ok_or("pack requires --metadata <META.json>")?;
    let out_p = out_path.ok_or("pack requires --output/--out <OUT.npkg>")?;

    if path_has_ext(&out_p, "unpkg") {
        return Err(format!(
            "{E_UNPKG_NOT_NPKG}: `noble-pack pack` emits proof-carrying .npkg v3 containers; use `noble-pack pack-unpkg --out {}` for unverified .unpkg containers",
            out_p.display()
        ));
    }

    let Some(proof_dir) = nld1_dir else {
        return Err(format!(
            "{E_NPKG_PROOF_REQUIRED}: packing an .npkg container (`{}`) ALWAYS requires embedded per-symbol NLD1 proofs (.npkg v3); pass `--nld1-dir <DIR>` for .npkg OR use `noble-pack pack-unpkg --out <file>.unpkg` for unverified containers",
            out_p.display()
        ));
    };

    let elf_bytes =
        fs::read(&elf_p).map_err(|e| format!("failed reading {}: {e}", elf_p.display()))?;
    let meta_bytes =
        fs::read(&meta_p).map_err(|e| format!("failed reading {}: {e}", meta_p.display()))?;
    let mut metadata: NpkgMetadata = serde_json::from_slice(&meta_bytes)
        .map_err(|e| format!("failed parsing metadata JSON {}: {e}", meta_p.display()))?;

    if let Some(recipe_p) = embed_recipe_path {
        if metadata.recipe_provenance.is_some() {
            return Err(
                "E_NPKG_PACK_INVALID: metadata already contains recipe_provenance; do not also pass --embed-recipe"
                    .to_string(),
            );
        }
        let recipe_bytes = read_bounded_regular_file(
            &recipe_p,
            NPKG_MAX_RECIPE_PROVENANCE_BYTES,
            "--embed-recipe",
        )?;
        let validated_prov =
            validate_recipe_provenance_json_for_pack(&recipe_bytes).map_err(|e| e.to_string())?;
        metadata.recipe_provenance = Some(validated_prov);
    }

    let witness_vec = match (witness_path, compact_witness_path) {
        (Some(p), None) => {
            Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?)
        }
        (None, Some(p)) => {
            let bytes = read_bounded_regular_file(
                &p,
                NPKG_MAX_COMPACT_WITNESS_BYTES,
                "--compact-witness",
            )?;
            validate_compact_witness_json_for_pack(&bytes).map_err(|e| e.to_string())?;
            Some(bytes)
        }
        (None, None) => None,
        (Some(_), Some(_)) => {
            return Err(
                "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                    .to_string(),
            );
        }
    };
    let approval_vec = match approval_path {
        Some(p) => Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?),
        None => None,
    };

    // Validate ELF W^X, symbol span coverage, metadata IDs, and section layout first.
    let (_staging_bytes, verified) = pack_npkg(PackInputs {
        elf_bytes: &elf_bytes,
        metadata,
        witness_bytes: witness_vec.as_deref(),
        approval_bytes: approval_vec.as_deref(),
    })
    .map_err(|e| e.to_string())?;

    let mut loaded_nld1s: Vec<(IsaProfile, String, Vec<u8>)> =
        Vec::with_capacity(verified.symbols().len());
    for sym in verified.symbols() {
        let profile = IsaProfile::parse_v1_compatible(&sym.isa).ok_or_else(|| {
            format!(
                "E_NPKG_UNKNOWN_ISA_PROFILE: unsupported symbol ISA `{}` for `{}`",
                sym.isa, sym.name
            )
        })?;
        let nld1_bytes = load_symbol_nld1(&proof_dir, profile.as_str(), &sym.name)?;
        let target_root = verified
            .metadata()
            .symbols
            .iter()
            .find(|ms| ms.name == sym.name)
            .and_then(|ms| ms.lean_def.clone())
            .filter(|s| !s.trim().is_empty() && s.len() < 64)
            .unwrap_or_else(|| format!("Noble.Spec.{}", sym.name));
        loaded_nld1s.push((profile, target_root, nld1_bytes));
    }

    let h = verified.header();
    let v3_syms: Vec<PackV3SymbolInput<'_>> = verified
        .symbols()
        .iter()
        .zip(loaded_nld1s.iter())
        .map(|(sym, (profile, target_root, nld1))| PackV3SymbolInput {
            name: sym.name.as_str(),
            exec_offset: sym.offset,
            size_bytes: sym.size,
            stack_bound_bytes: sym.stack_bound,
            isa_profile: *profile,
            spec_id: h.spec_id,
            target_root: target_root.as_str(),
            nld1_bytes: nld1.as_slice(),
        })
        .collect();

    let (v3_bytes, summary) = pack_npkg_v3_checked(&PackV3Inputs {
        is_fat_multi_isa: false,
        elf_kind: verified.elf_kind(),
        spec_id: h.spec_id,
        contract_id: h.contract_id,
        abi_id: h.abi_id,
        metadata_bytes: verified.metadata_bytes(),
        exec_text_bytes: verified.exec_text(),
        payload_bytes: verified.payload(),
        witness_bytes: verified.witness(),
        approval_bytes: verified.approval(),
        symbols: &v3_syms,
    })
    .map_err(|e| format!("{}: {}", e.code, e.message))?;

    fs::write(&out_p, &v3_bytes)
        .map_err(|e| format!("failed writing {}: {e}", out_p.display()))?;

    let out = PackV3Output {
        out_path: out_p.to_string_lossy().into_owned(),
        format: "npkg/v3",
        magic: "NPKG\\x03\\x00\\x00\\x00",
        version: 3,
        proof_present: true,
        npkg_blake3: hex_encode(&summary.npkg_blake3),
        package_name: verified.metadata().package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        is_fat_multi_isa: false,
        total_file_len: u64::try_from(v3_bytes.len()).unwrap_or(0),
        exec_text_off: summary.exec_text_off,
        exec_text_len: summary.exec_text_len,
        proof_table_off: summary.proof_table_off,
        proof_table_len: summary.proof_table_len,
        proof_table_blake3: hex_encode(&summary.proof_table_blake3),
        symbol_count: summary.symbol_count,
        header_blake3: hex_encode(&summary.header_blake3),
    };
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_pack_unpkg(args: &[String]) -> Result<(), String> {
    let mut elf_path: Option<PathBuf> = None;
    let mut meta_path: Option<PathBuf> = None;
    let mut embed_recipe_path: Option<PathBuf> = None;
    let mut witness_path: Option<PathBuf> = None;
    let mut compact_witness_path: Option<PathBuf> = None;
    let mut approval_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--elf" | "--input" => {
                let flag = args[i].as_str();
                elf_path = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            "--metadata" => meta_path = Some(PathBuf::from(next_arg(args, &mut i, "--metadata")?)),
            "--embed-recipe" => {
                embed_recipe_path = Some(PathBuf::from(next_arg(args, &mut i, "--embed-recipe")?))
            }
            "--witness" => witness_path = Some(PathBuf::from(next_arg(args, &mut i, "--witness")?)),
            "--compact-witness" => {
                compact_witness_path =
                    Some(PathBuf::from(next_arg(args, &mut i, "--compact-witness")?))
            }
            "--approval" => {
                approval_path = Some(PathBuf::from(next_arg(args, &mut i, "--approval")?))
            }
            "--out" | "--output" => {
                let flag = args[i].as_str();
                out_path = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            other => return Err(format!("unknown argument to pack-unpkg: {other}")),
        }
        i += 1;
    }

    if witness_path.is_some() && compact_witness_path.is_some() {
        return Err(
            "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                .to_string(),
        );
    }

    let elf_p = elf_path.ok_or("pack-unpkg requires --input/--elf <SO_OR_BIN>")?;
    let meta_p = meta_path.ok_or("pack-unpkg requires --metadata <META.json>")?;
    let out_p = out_path.ok_or("pack-unpkg requires --output/--out <OUT.unpkg>")?;

    if path_has_ext(&out_p, "npkg") {
        return Err(format!(
            "{E_NPKG_PROOF_REQUIRED}: refusing to emit unverified .unpkg container to `.npkg` path `{}`; pass `--out <file>.unpkg` for unverified containers or use `noble-pack pack --nld1-dir <DIR>` for proved .npkg v3",
            out_p.display()
        ));
    }
    if !path_has_ext(&out_p, "unpkg") {
        return Err(format!(
            "{E_UNPKG_CORRUPT}: pack-unpkg requires an `.unpkg` output extension, got `{}`",
            out_p.display()
        ));
    }

    let elf_bytes =
        fs::read(&elf_p).map_err(|e| format!("failed reading {}: {e}", elf_p.display()))?;
    let meta_bytes =
        fs::read(&meta_p).map_err(|e| format!("failed reading {}: {e}", meta_p.display()))?;
    let mut metadata: NpkgMetadata = serde_json::from_slice(&meta_bytes)
        .map_err(|e| format!("failed parsing metadata JSON {}: {e}", meta_p.display()))?;

    if let Some(recipe_p) = embed_recipe_path {
        if metadata.recipe_provenance.is_some() {
            return Err(
                "E_NPKG_PACK_INVALID: metadata already contains recipe_provenance; do not also pass --embed-recipe"
                    .to_string(),
            );
        }
        let recipe_bytes = read_bounded_regular_file(
            &recipe_p,
            NPKG_MAX_RECIPE_PROVENANCE_BYTES,
            "--embed-recipe",
        )?;
        let validated_prov =
            validate_recipe_provenance_json_for_pack(&recipe_bytes).map_err(|e| e.to_string())?;
        metadata.recipe_provenance = Some(validated_prov);
    }

    let witness_vec = match (witness_path, compact_witness_path) {
        (Some(p), None) => {
            Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?)
        }
        (None, Some(p)) => {
            let bytes = read_bounded_regular_file(
                &p,
                NPKG_MAX_COMPACT_WITNESS_BYTES,
                "--compact-witness",
            )?;
            validate_compact_witness_json_for_pack(&bytes).map_err(|e| e.to_string())?;
            Some(bytes)
        }
        (None, None) => None,
        (Some(_), Some(_)) => {
            return Err(
                "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                    .to_string(),
            );
        }
    };
    let approval_vec = match approval_path {
        Some(p) => Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?),
        None => None,
    };

    let container = pack_unpkg(PackInputs {
        elf_bytes: &elf_bytes,
        metadata,
        witness_bytes: witness_vec.as_deref(),
        approval_bytes: approval_vec.as_deref(),
    })
    .map_err(|e| e.to_string())?;

    fs::write(&out_p, container.as_bytes())
        .map_err(|e| format!("failed writing {}: {e}", out_p.display()))?;

    let verified = container.integrity();
    let h = verified.header();
    let out = UnpkgPackOutput {
        kind: "unpkg_unverified",
        magic: "UNPK\\x01\\x00\\x00\\x00",
        version: h.version,
        admitted: container.admitted(),
        proof_present: container.proof_present(),
        evidence_depth: container.evidence_depth(),
        out_path: out_p.to_string_lossy().into_owned(),
        unpkg_blake3: container.blake3_hex(),
        package_name: verified.metadata().package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        is_fat_multi_isa: verified.is_fat_multi_isa(),
        total_file_len: h.total_file_len,
        exec_text_off: h.exec_text_off,
        exec_text_len: h.exec_text_len,
        payload_off: h.payload_off,
        payload_len: h.payload_len,
        witness_len: h.witness_len,
        approval_len: h.approval_len,
        has_recipe_provenance: verified.metadata().recipe_provenance.is_some(),
        slice_count: verified.isa_slices().len(),
        isa_profiles: verified
            .isa_slices()
            .iter()
            .map(|s| s.isa_profile().as_str().to_string())
            .collect(),
        symbol_count: verified.symbols().len(),
        declared_verification_tier: verified.declared_verification_tier().to_string(),
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        abi_id: hex_encode(&h.abi_id),
        artifact_blake3: hex_encode(&h.artifact_blake3),
        exec_text_blake3: hex_encode(&h.exec_text_blake3),
        header_blake3: hex_encode(&h.header_blake3),
    };
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_inspect_unpkg(args: &[String]) -> Result<(), String> {
    let mut unpkg_path: Option<PathBuf> = None;
    let mut json_output = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--unpkg" => unpkg_path = Some(PathBuf::from(next_arg(args, &mut i, "--unpkg")?)),
            "--json" => json_output = true,
            other => {
                if let Some(v) = other.strip_prefix("--unpkg=") {
                    if v.is_empty() {
                        return Err("inspect-unpkg: --unpkg= requires a non-empty path".to_string());
                    }
                    unpkg_path = Some(PathBuf::from(v));
                } else if !other.starts_with("--") && unpkg_path.is_none() {
                    unpkg_path = Some(PathBuf::from(other));
                } else {
                    return Err(format!("unknown argument to inspect-unpkg: {other}"));
                }
            }
        }
        i += 1;
    }

    let path = unpkg_path.ok_or("inspect-unpkg requires --unpkg <FILE.unpkg>")?;
    let bytes = fs::read(&path).map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    let verified = parse_and_verify_unpkg_integrity(&bytes).map_err(|e| e.to_string())?;
    let h = verified.header();
    let m = verified.metadata();
    let symtab_len = u64::from(h.symtab_count) * u64::from(h.symtab_entry_size);

    let sections = vec![
        SectionInfo {
            name: "header",
            offset: 0,
            length: u64::try_from(NPKG_HEADER_SIZE).unwrap_or(512),
            page_aligned: true,
            blake3: hex_encode(&h.header_blake3),
        },
        SectionInfo {
            name: "symtab",
            offset: h.symtab_off,
            length: symtab_len,
            page_aligned: symtab_len > 0 && h.symtab_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.symtab_blake3),
        },
        SectionInfo {
            name: "metadata",
            offset: h.metadata_off,
            length: h.metadata_len,
            page_aligned: h.metadata_len > 0 && h.metadata_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.metadata_blake3),
        },
        SectionInfo {
            name: "exec_text",
            offset: h.exec_text_off,
            length: h.exec_text_len,
            page_aligned: h.exec_text_len > 0 && h.exec_text_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.exec_text_blake3),
        },
        SectionInfo {
            name: "payload",
            offset: h.payload_off,
            length: h.payload_len,
            page_aligned: h.payload_len > 0 && h.payload_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.payload_blake3),
        },
        SectionInfo {
            name: "witness",
            offset: h.witness_off,
            length: h.witness_len,
            page_aligned: h.witness_len > 0 && h.witness_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.witness_blake3),
        },
        SectionInfo {
            name: "approval",
            offset: h.approval_off,
            length: h.approval_len,
            page_aligned: h.approval_len > 0 && h.approval_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.approval_blake3),
        },
    ];

    let symbols = verified
        .symbols()
        .iter()
        .map(|s| {
            let meta = m
                .symbols
                .iter()
                .find(|ms| ms.name == s.name && ms.isa_required == s.isa);
            InspectSymbol {
                name: s.name.clone(),
                exec_offset: s.offset,
                size_bytes: s.size,
                stack_bound_bytes: s.stack_bound,
                isa_required: s.isa.clone(),
                text_blake3: s.text_blake3.clone(),
                declared_artifact_blake3: meta.and_then(|ms| ms.artifact_blake3.clone()),
                declared_nssa_source: meta.and_then(|ms| ms.nssa_source.clone()),
                declared_lean_proof: meta.and_then(|ms| ms.lean_proof.clone()),
                declared_lean_def: meta.and_then(|ms| ms.lean_def.clone()),
            }
        })
        .collect();

    let slices = verified
        .isa_slices()
        .iter()
        .map(|s| summarize_verified_slice(s, m))
        .collect();

    let out = InspectUnpkgOutput {
        kind: "unpkg_unverified",
        magic: "UNPK\\x01\\x00\\x00\\x00",
        version: h.version,
        flags: h.flags,
        elf_kind: verified.elf_kind().as_str().to_string(),
        is_fat_multi_isa: verified.is_fat_multi_isa(),
        package_name: m.package_name.clone(),
        admitted: verified.admitted(),
        proof_present: verified.proof_present(),
        evidence_depth: UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
        declared_verification_tier: m.verification_tier.clone(),
        isa_required: m.isa_required.clone(),
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        abi_id: hex_encode(&h.abi_id),
        artifact_blake3: hex_encode(&h.artifact_blake3),
        exec_text_blake3: hex_encode(&h.exec_text_blake3),
        header_blake3: hex_encode(&h.header_blake3),
        total_file_len: h.total_file_len,
        container_integrity_verified: true,
        has_recipe_provenance: m.recipe_provenance.is_some(),
        sections,
        symbols,
        slices,
    };

    if json_output {
        let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
        println!("{json}");
    } else {
        println!("UNPKG Structural Integrity Inspection ({})", path.display());
        println!("  kind           : unpkg_unverified (UNVERIFIED — NEVER EXECUTED BY noble run)");
        println!("  admitted       : false");
        println!("  proof_present  : false");
        println!("  evidence_depth : {}", out.evidence_depth);
        println!("  package_name   : {}", out.package_name);
        println!("  elf_kind       : {} (fat={})", out.elf_kind, out.is_fat_multi_isa);
        println!("  total_file_len : {} B", out.total_file_len);
        println!("  header_blake3  : {}", out.header_blake3);
        println!("  symbols        : {}", out.symbols.len());
    }
    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    if args.len() != 1 {
        return Err("inspect requires exactly 1 positional argument <PKG.npkg>".to_string());
    }
    let bytes = fs::read(&args[0]).map_err(|e| format!("failed reading {}: {e}", args[0]))?;
    if is_unpkg_magic(&bytes) {
        return Err(format!(
            "{E_UNPKG_NOT_NPKG}: `{}` has unverified .unpkg magic UNPK\\x01\\x00\\x00\\x00; use `noble-pack inspect-unpkg --unpkg {}`",
            args[0], args[0]
        ));
    }
    let verified = parse_and_verify_npkg_integrity(&bytes).map_err(|e| e.to_string())?;
    let h = verified.header();
    let m = verified.metadata();
    let symtab_len = u64::from(h.symtab_count) * u64::from(h.symtab_entry_size);

    let sections = vec![
        SectionInfo {
            name: "header",
            offset: 0,
            length: u64::try_from(NPKG_HEADER_SIZE).unwrap_or(512),
            page_aligned: true,
            blake3: hex_encode(&h.header_blake3),
        },
        SectionInfo {
            name: "symtab",
            offset: h.symtab_off,
            length: symtab_len,
            page_aligned: symtab_len > 0 && h.symtab_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.symtab_blake3),
        },
        SectionInfo {
            name: "metadata",
            offset: h.metadata_off,
            length: h.metadata_len,
            page_aligned: h.metadata_len > 0 && h.metadata_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.metadata_blake3),
        },
        SectionInfo {
            name: "exec_text",
            offset: h.exec_text_off,
            length: h.exec_text_len,
            page_aligned: h.exec_text_len > 0 && h.exec_text_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.exec_text_blake3),
        },
        SectionInfo {
            name: "payload",
            offset: h.payload_off,
            length: h.payload_len,
            page_aligned: h.payload_len > 0 && h.payload_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.payload_blake3),
        },
        SectionInfo {
            name: "witness",
            offset: h.witness_off,
            length: h.witness_len,
            page_aligned: h.witness_len > 0 && h.witness_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.witness_blake3),
        },
        SectionInfo {
            name: "approval",
            offset: h.approval_off,
            length: h.approval_len,
            page_aligned: h.approval_len > 0 && h.approval_off % NPKG_PAGE_SIZE == 0,
            blake3: hex_encode(&h.approval_blake3),
        },
    ];

    let symbols = verified
        .symbols()
        .iter()
        .map(|s| {
            let meta = m
                .symbols
                .iter()
                .find(|ms| ms.name == s.name && ms.isa_required == s.isa);
            InspectSymbol {
                name: s.name.clone(),
                exec_offset: s.offset,
                size_bytes: s.size,
                stack_bound_bytes: s.stack_bound,
                isa_required: s.isa.clone(),
                text_blake3: s.text_blake3.clone(),
                declared_artifact_blake3: meta.and_then(|ms| ms.artifact_blake3.clone()),
                declared_nssa_source: meta.and_then(|ms| ms.nssa_source.clone()),
                declared_lean_proof: meta.and_then(|ms| ms.lean_proof.clone()),
                declared_lean_def: meta.and_then(|ms| ms.lean_def.clone()),
            }
        })
        .collect();

    let out = InspectOutput {
        magic: "NPKG\\x01\\x00\\x00\\x00".to_string(),
        version: h.version,
        flags: h.flags,
        elf_kind: verified.elf_kind().as_str().to_string(),
        package_name: m.package_name.clone(),
        evidence_depth: verified.evidence_depth(),
        declared_verification_tier: m.verification_tier.clone(),
        isa_required: m.isa_required.clone(),
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        abi_id: hex_encode(&h.abi_id),
        artifact_blake3: hex_encode(&h.artifact_blake3),
        exec_text_blake3: hex_encode(&h.exec_text_blake3),
        header_blake3: hex_encode(&h.header_blake3),
        total_file_len: h.total_file_len,
        container_integrity_verified: true,
        proof_live_replayed: false,
        has_recipe_provenance: m.recipe_provenance.is_some(),
        sections,
        symbols,
    };

    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_sql_export(args: &[String]) -> Result<(), String> {
    let mut pkg_path: Option<PathBuf> = None;
    let mut out_sql: Option<PathBuf> = None;
    let mut db_path: Option<PathBuf> = None;
    let mut query =
        "SELECT symbol, size_bytes, stack_bound, isa FROM symbols ORDER BY exec_offset;"
            .to_string();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-sql" => out_sql = Some(PathBuf::from(next_arg(args, &mut i, "--out-sql")?)),
            "--query" => query = next_arg(args, &mut i, "--query")?,
            "--db" => db_path = Some(PathBuf::from(next_arg(args, &mut i, "--db")?)),
            other if !other.starts_with("--") && pkg_path.is_none() => {
                pkg_path = Some(PathBuf::from(other));
            }
            other => return Err(format!("unknown argument to sql-export: {other}")),
        }
        i += 1;
    }

    let pkg_p = pkg_path.ok_or("sql-export requires <PKG.npkg>")?;
    let out_p = out_sql.ok_or("sql-export requires --out-sql <OUT.sql>")?;

    let bytes = fs::read(&pkg_p).map_err(|e| format!("failed reading {}: {e}", pkg_p.display()))?;
    let verified = parse_and_verify_npkg_integrity(&bytes).map_err(|e| e.to_string())?;
    let sql_text = generate_sqlite_projection(&verified).map_err(|e| e.to_string())?;
    fs::write(&out_p, sql_text.as_bytes())
        .map_err(|e| format!("failed writing {}: {e}", out_p.display()))?;

    let run = maybe_query_with_sqlite3(&sql_text, &query, db_path.as_deref())?;
    let out = SqlExportOutput {
        out_sql: out_p.to_string_lossy().into_owned(),
        sql_bytes: sql_text.len(),
        symbol_count: verified.symbols().len(),
        sqlite3_executed: run.sqlite3_executed,
        sqlite3_bin: run.sqlite3_bin,
        query: run.query,
        query_output: run.output,
    };
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<(), String> {
    let mut pkg_path: Option<PathBuf> = None;
    let mut opts = VerifyOptions {
        witness_bin: None,
        manifest_path: None,
        lms_pubkey_hex: None,
        symbol_receipts_path: None,
        require_replayed: false,
        auth_only: false,
    };

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--witness-bin" => {
                opts.witness_bin = Some(PathBuf::from(next_arg(args, &mut i, "--witness-bin")?))
            }
            "--manifest" => {
                opts.manifest_path = Some(PathBuf::from(next_arg(args, &mut i, "--manifest")?))
            }
            "--lms-pubkey-hex" => {
                opts.lms_pubkey_hex = Some(next_arg(args, &mut i, "--lms-pubkey-hex")?)
            }
            "--symbol-receipts" => {
                opts.symbol_receipts_path =
                    Some(PathBuf::from(next_arg(args, &mut i, "--symbol-receipts")?))
            }
            "--require-replayed" => opts.require_replayed = true,
            "--auth-only" => opts.auth_only = true,
            other if !other.starts_with("--") && pkg_path.is_none() => {
                pkg_path = Some(PathBuf::from(other));
            }
            other => return Err(format!("unknown argument to verify: {other}")),
        }
        i += 1;
    }

    let pkg_p = pkg_path.ok_or("verify requires <PKG.npkg>")?;
    let bytes = fs::read(&pkg_p).map_err(|e| format!("failed reading {}: {e}", pkg_p.display()))?;
    let report = verify_npkg_bytes(&bytes, &opts)?;
    let json = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_fat_pack(args: &[String]) -> Result<(), String> {
    let mut config_path: Option<PathBuf> = None;
    let mut nld1_dir: Option<PathBuf> = None;
    let mut embed_recipe_path: Option<PathBuf> = None;
    let mut witness_path: Option<PathBuf> = None;
    let mut compact_witness_path: Option<PathBuf> = None;
    let mut approval_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--config" => config_path = Some(PathBuf::from(next_arg(args, &mut i, "--config")?)),
            "--nld1-dir" => nld1_dir = Some(PathBuf::from(next_arg(args, &mut i, "--nld1-dir")?)),
            "--embed-recipe" => {
                embed_recipe_path = Some(PathBuf::from(next_arg(args, &mut i, "--embed-recipe")?))
            }
            "--witness" => witness_path = Some(PathBuf::from(next_arg(args, &mut i, "--witness")?)),
            "--compact-witness" => {
                compact_witness_path =
                    Some(PathBuf::from(next_arg(args, &mut i, "--compact-witness")?))
            }
            "--approval" => {
                approval_path = Some(PathBuf::from(next_arg(args, &mut i, "--approval")?))
            }
            "--out" | "--output" => {
                let flag = args[i].as_str();
                out_path = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            other => return Err(format!("unknown argument to fat-pack: {other}")),
        }
        i += 1;
    }

    if witness_path.is_some() && compact_witness_path.is_some() {
        return Err(
            "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                .to_string(),
        );
    }

    let cfg_p = config_path.ok_or("fat-pack requires --config <FAT_CONFIG.json>")?;
    let out_p = out_path.ok_or("fat-pack requires --output/--out <OUT.npkg>")?;

    if path_has_ext(&out_p, "unpkg") {
        return Err(format!(
            "{E_UNPKG_NOT_NPKG}: `noble-pack fat-pack` emits proof-carrying .npkg v3 containers; use `noble-pack fat-pack-unpkg --out {}` for unverified .unpkg containers",
            out_p.display()
        ));
    }

    let Some(proof_dir) = nld1_dir else {
        return Err(format!(
            "{E_NPKG_PROOF_REQUIRED}: packing a fat .npkg container (`{}`) ALWAYS requires embedded per-symbol NLD1 proofs (.npkg v3); pass `--nld1-dir <DIR>` for .npkg OR use `noble-pack fat-pack-unpkg --out <file>.unpkg` for unverified containers",
            out_p.display()
        ));
    };

    let cfg_bytes =
        fs::read(&cfg_p).map_err(|e| format!("failed reading {}: {e}", cfg_p.display()))?;
    let cfg: FatPackConfig = serde_json::from_slice(&cfg_bytes)
        .map_err(|e| format!("failed parsing fat-pack config {}: {e}", cfg_p.display()))?;
    let cfg_dir = cfg_p.parent().unwrap_or_else(|| std::path::Path::new("."));

    let mut loaded_artifacts: Vec<Vec<u8>> = Vec::with_capacity(cfg.slices.len());
    for slice in &cfg.slices {
        let art_path = if slice.artifact_path.is_absolute() {
            slice.artifact_path.clone()
        } else {
            cfg_dir.join(&slice.artifact_path)
        };
        let bytes = fs::read(&art_path)
            .map_err(|e| format!("failed reading slice artifact {}: {e}", art_path.display()))?;
        loaded_artifacts.push(bytes);
    }

    let recipe_provenance = match embed_recipe_path {
        Some(recipe_p) => {
            let recipe_bytes = read_bounded_regular_file(
                &recipe_p,
                NPKG_MAX_RECIPE_PROVENANCE_BYTES,
                "--embed-recipe",
            )?;
            Some(
                validate_recipe_provenance_json_for_pack(&recipe_bytes)
                    .map_err(|e| e.to_string())?,
            )
        }
        None => None,
    };

    let witness_vec = match (witness_path, compact_witness_path) {
        (Some(p), None) => {
            Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?)
        }
        (None, Some(p)) => {
            let bytes = read_bounded_regular_file(
                &p,
                NPKG_MAX_COMPACT_WITNESS_BYTES,
                "--compact-witness",
            )?;
            validate_compact_witness_json_for_pack(&bytes).map_err(|e| e.to_string())?;
            Some(bytes)
        }
        (None, None) => None,
        (Some(_), Some(_)) => {
            return Err(
                "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                    .to_string(),
            );
        }
    };
    let approval_vec = match approval_path {
        Some(p) => Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?),
        None => None,
    };

    let slice_inputs: Vec<FatSliceInput<'_>> = cfg
        .slices
        .into_iter()
        .zip(loaded_artifacts.iter())
        .map(|(s, art)| FatSliceInput {
            isa_profile: s.isa_profile,
            spec_id: s.spec_id.unwrap_or_else(|| cfg.spec_id.clone()),
            contract_id: s.contract_id.unwrap_or_else(|| cfg.contract_id.clone()),
            abi_id: s.abi_id,
            artifact_bytes: art.as_slice(),
            stack_bound_bytes: s.stack_bound_bytes,
            verification_tier: s.verification_tier,
            symbols: s.symbols,
        })
        .collect();

    let (_staging_bytes, verified) = pack_fat_npkg(FatPackInputs {
        package_name: cfg.package_name,
        git_commit: cfg.git_commit,
        evidence_scope: cfg.evidence_scope,
        semantic_admission: cfg.semantic_admission,
        spec_id: cfg.spec_id,
        contract_id: cfg.contract_id,
        slices: slice_inputs,
        recipe_provenance,
        witness_bytes: witness_vec.as_deref(),
        approval_bytes: approval_vec.as_deref(),
    })
    .map_err(|e| e.to_string())?;

    let mut loaded_nld1s: Vec<(IsaProfile, String, Vec<u8>)> =
        Vec::with_capacity(verified.symbols().len());
    for sym in verified.symbols() {
        let profile = IsaProfile::parse_strict(&sym.isa).ok_or_else(|| {
            format!(
                "E_NPKG_UNKNOWN_ISA_PROFILE: unsupported symbol ISA `{}` for `{}`",
                sym.isa, sym.name
            )
        })?;
        let nld1_bytes = load_symbol_nld1(&proof_dir, profile.as_str(), &sym.name)?;
        let target_root = verified
            .metadata()
            .symbols
            .iter()
            .find(|ms| ms.name == sym.name && ms.isa_required == sym.isa)
            .and_then(|ms| ms.lean_def.clone())
            .filter(|s| !s.trim().is_empty() && s.len() < 64)
            .unwrap_or_else(|| format!("Noble.Spec.{}", sym.name));
        loaded_nld1s.push((profile, target_root, nld1_bytes));
    }

    let h = verified.header();
    let v3_syms: Vec<PackV3SymbolInput<'_>> = verified
        .symbols()
        .iter()
        .zip(loaded_nld1s.iter())
        .map(|(sym, (profile, target_root, nld1))| PackV3SymbolInput {
            name: sym.name.as_str(),
            exec_offset: sym.offset,
            size_bytes: sym.size,
            stack_bound_bytes: sym.stack_bound,
            isa_profile: *profile,
            spec_id: h.spec_id,
            target_root: target_root.as_str(),
            nld1_bytes: nld1.as_slice(),
        })
        .collect();

    let (v3_bytes, summary) = pack_npkg_v3_checked(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: verified.elf_kind(),
        spec_id: h.spec_id,
        contract_id: h.contract_id,
        abi_id: h.abi_id,
        metadata_bytes: verified.metadata_bytes(),
        exec_text_bytes: verified.exec_text(),
        payload_bytes: verified.payload(),
        witness_bytes: verified.witness(),
        approval_bytes: verified.approval(),
        symbols: &v3_syms,
    })
    .map_err(|e| format!("{}: {}", e.code, e.message))?;

    fs::write(&out_p, &v3_bytes)
        .map_err(|e| format!("failed writing {}: {e}", out_p.display()))?;

    let out = PackV3Output {
        out_path: out_p.to_string_lossy().into_owned(),
        format: "npkg/v3",
        magic: "NPKG\\x03\\x00\\x00\\x00",
        version: 3,
        proof_present: true,
        npkg_blake3: hex_encode(&summary.npkg_blake3),
        package_name: verified.metadata().package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        is_fat_multi_isa: true,
        total_file_len: u64::try_from(v3_bytes.len()).unwrap_or(0),
        exec_text_off: summary.exec_text_off,
        exec_text_len: summary.exec_text_len,
        proof_table_off: summary.proof_table_off,
        proof_table_len: summary.proof_table_len,
        proof_table_blake3: hex_encode(&summary.proof_table_blake3),
        symbol_count: summary.symbol_count,
        header_blake3: hex_encode(&summary.header_blake3),
    };
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_fat_pack_unpkg(args: &[String]) -> Result<(), String> {
    let mut config_path: Option<PathBuf> = None;
    let mut embed_recipe_path: Option<PathBuf> = None;
    let mut witness_path: Option<PathBuf> = None;
    let mut compact_witness_path: Option<PathBuf> = None;
    let mut approval_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--config" => config_path = Some(PathBuf::from(next_arg(args, &mut i, "--config")?)),
            "--embed-recipe" => {
                embed_recipe_path = Some(PathBuf::from(next_arg(args, &mut i, "--embed-recipe")?))
            }
            "--witness" => witness_path = Some(PathBuf::from(next_arg(args, &mut i, "--witness")?)),
            "--compact-witness" => {
                compact_witness_path =
                    Some(PathBuf::from(next_arg(args, &mut i, "--compact-witness")?))
            }
            "--approval" => {
                approval_path = Some(PathBuf::from(next_arg(args, &mut i, "--approval")?))
            }
            "--out" | "--output" => {
                let flag = args[i].as_str();
                out_path = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            other => return Err(format!("unknown argument to fat-pack-unpkg: {other}")),
        }
        i += 1;
    }

    if witness_path.is_some() && compact_witness_path.is_some() {
        return Err(
            "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                .to_string(),
        );
    }

    let cfg_p = config_path.ok_or("fat-pack-unpkg requires --config <FAT_CONFIG.json>")?;
    let out_p = out_path.ok_or("fat-pack-unpkg requires --output/--out <OUT.unpkg>")?;

    if path_has_ext(&out_p, "npkg") {
        return Err(format!(
            "{E_NPKG_PROOF_REQUIRED}: refusing to emit unverified fat .unpkg container to `.npkg` path `{}`; pass `--out <file>.unpkg` for unverified containers or use `noble-pack fat-pack --nld1-dir <DIR>` for proved .npkg v3",
            out_p.display()
        ));
    }
    if !path_has_ext(&out_p, "unpkg") {
        return Err(format!(
            "{E_UNPKG_CORRUPT}: fat-pack-unpkg requires an `.unpkg` output extension, got `{}`",
            out_p.display()
        ));
    }

    let cfg_bytes =
        fs::read(&cfg_p).map_err(|e| format!("failed reading {}: {e}", cfg_p.display()))?;
    let cfg: FatPackConfig = serde_json::from_slice(&cfg_bytes)
        .map_err(|e| format!("failed parsing fat-pack config {}: {e}", cfg_p.display()))?;
    let cfg_dir = cfg_p.parent().unwrap_or_else(|| std::path::Path::new("."));

    let mut loaded_artifacts: Vec<Vec<u8>> = Vec::with_capacity(cfg.slices.len());
    for slice in &cfg.slices {
        let art_path = if slice.artifact_path.is_absolute() {
            slice.artifact_path.clone()
        } else {
            cfg_dir.join(&slice.artifact_path)
        };
        let bytes = fs::read(&art_path)
            .map_err(|e| format!("failed reading slice artifact {}: {e}", art_path.display()))?;
        loaded_artifacts.push(bytes);
    }

    let recipe_provenance = match embed_recipe_path {
        Some(recipe_p) => {
            let recipe_bytes = read_bounded_regular_file(
                &recipe_p,
                NPKG_MAX_RECIPE_PROVENANCE_BYTES,
                "--embed-recipe",
            )?;
            Some(
                validate_recipe_provenance_json_for_pack(&recipe_bytes)
                    .map_err(|e| e.to_string())?,
            )
        }
        None => None,
    };

    let witness_vec = match (witness_path, compact_witness_path) {
        (Some(p), None) => {
            Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?)
        }
        (None, Some(p)) => {
            let bytes = read_bounded_regular_file(
                &p,
                NPKG_MAX_COMPACT_WITNESS_BYTES,
                "--compact-witness",
            )?;
            validate_compact_witness_json_for_pack(&bytes).map_err(|e| e.to_string())?;
            Some(bytes)
        }
        (None, None) => None,
        (Some(_), Some(_)) => {
            return Err(
                "E_NPKG_CONFLICTING_WITNESS_FLAGS: pass either --witness or --compact-witness, not both"
                    .to_string(),
            );
        }
    };
    let approval_vec = match approval_path {
        Some(p) => Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?),
        None => None,
    };

    let slice_inputs: Vec<FatSliceInput<'_>> = cfg
        .slices
        .into_iter()
        .zip(loaded_artifacts.iter())
        .map(|(s, art)| FatSliceInput {
            isa_profile: s.isa_profile,
            spec_id: s.spec_id.unwrap_or_else(|| cfg.spec_id.clone()),
            contract_id: s.contract_id.unwrap_or_else(|| cfg.contract_id.clone()),
            abi_id: s.abi_id,
            artifact_bytes: art.as_slice(),
            stack_bound_bytes: s.stack_bound_bytes,
            verification_tier: s.verification_tier,
            symbols: s.symbols,
        })
        .collect();

    let container = pack_fat_unpkg(FatPackInputs {
        package_name: cfg.package_name,
        git_commit: cfg.git_commit,
        evidence_scope: cfg.evidence_scope,
        semantic_admission: cfg.semantic_admission,
        spec_id: cfg.spec_id,
        contract_id: cfg.contract_id,
        slices: slice_inputs,
        recipe_provenance,
        witness_bytes: witness_vec.as_deref(),
        approval_bytes: approval_vec.as_deref(),
    })
    .map_err(|e| e.to_string())?;

    fs::write(&out_p, container.as_bytes())
        .map_err(|e| format!("failed writing {}: {e}", out_p.display()))?;

    let verified = container.integrity();
    let h = verified.header();
    let out = UnpkgPackOutput {
        kind: "unpkg_unverified",
        magic: "UNPK\\x01\\x00\\x00\\x00",
        version: h.version,
        admitted: container.admitted(),
        proof_present: container.proof_present(),
        evidence_depth: container.evidence_depth(),
        out_path: out_p.to_string_lossy().into_owned(),
        unpkg_blake3: container.blake3_hex(),
        package_name: verified.metadata().package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        is_fat_multi_isa: verified.is_fat_multi_isa(),
        total_file_len: h.total_file_len,
        exec_text_off: h.exec_text_off,
        exec_text_len: h.exec_text_len,
        payload_off: h.payload_off,
        payload_len: h.payload_len,
        witness_len: h.witness_len,
        approval_len: h.approval_len,
        has_recipe_provenance: verified.metadata().recipe_provenance.is_some(),
        slice_count: verified.isa_slices().len(),
        isa_profiles: verified
            .isa_slices()
            .iter()
            .map(|s| s.isa_profile().as_str().to_string())
            .collect(),
        symbol_count: verified.symbols().len(),
        declared_verification_tier: verified.declared_verification_tier().to_string(),
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        abi_id: hex_encode(&h.abi_id),
        artifact_blake3: hex_encode(&h.artifact_blake3),
        exec_text_blake3: hex_encode(&h.exec_text_blake3),
        header_blake3: hex_encode(&h.header_blake3),
    };
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_inspect_isa(args: &[String]) -> Result<(), String> {
    let mut pkg_path: Option<PathBuf> = None;
    let mut host_isa: Option<String> = None;
    let mut detect_host = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--host-isa" => host_isa = Some(next_arg(args, &mut i, "--host-isa")?),
            "--detect-host" => detect_host = true,
            other if !other.starts_with("--") && pkg_path.is_none() => {
                pkg_path = Some(PathBuf::from(other));
            }
            other => return Err(format!("unknown argument to inspect-isa: {other}")),
        }
        i += 1;
    }

    if host_isa.is_some() && detect_host {
        return Err("inspect-isa: pass either --host-isa or --detect-host, not both".to_string());
    }
    let pkg_p = pkg_path.ok_or("inspect-isa requires <PKG.npkg>")?;
    let bytes = fs::read(&pkg_p).map_err(|e| format!("failed reading {}: {e}", pkg_p.display()))?;

    let requested_caps = if let Some(raw_profile) = host_isa {
        let profile = IsaProfile::parse_strict(&raw_profile).ok_or_else(|| {
            format!("E_NPKG_UNKNOWN_ISA_PROFILE: unsupported --host-isa `{raw_profile}`")
        })?;
        Some(HostIsaCaps::from_profile(profile))
    } else if detect_host {
        Some(HostIsaCaps::detect_current_host())
    } else {
        None
    };

    if bytes.len() >= 8 && bytes[..8] == noble_pcc_core::npkg_header_core::NPKG_MAGIC_V3 {
        let v3 = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&bytes)
            .map_err(|e| format!("{}: {}", e.code, e.message))?;
        let meta: NpkgMetadata = serde_json::from_slice(v3.metadata_slice())
            .map_err(|e| format!("invalid v3 metadata JSON: {e}"))?;
        let mut slice_summaries: Vec<(IsaProfile, InspectIsaSliceSummary)> = Vec::new();
        for rec in v3.fat_slices() {
            let prof_str = rec.isa_profile().as_str();
            let prof = IsaProfile::parse_strict(prof_str).ok_or_else(|| {
                format!("E_NPKG_UNKNOWN_ISA_PROFILE: unsupported v3 slice ISA `{prof_str}`")
            })?;
            let syms: Vec<InspectSymbol> = v3
                .symbols()
                .iter()
                .zip(v3.proof_entries().iter())
                .filter(|(s, _)| s.isa() == prof_str)
                .map(|(s, pe)| {
                    let declared = meta
                        .symbols
                        .iter()
                        .find(|ms| ms.name == s.name() && ms.isa_required == s.isa());
                    InspectSymbol {
                        name: s.name().to_string(),
                        exec_offset: s.exec_offset(),
                        size_bytes: s.size_bytes(),
                        stack_bound_bytes: s.stack_bound_bytes(),
                        isa_required: s.isa().to_string(),
                        text_blake3: hex_encode(pe.artifact_blake3()),
                        declared_artifact_blake3: declared.and_then(|ms| ms.artifact_blake3.clone()),
                        declared_nssa_source: declared.and_then(|ms| ms.nssa_source.clone()),
                        declared_lean_proof: declared.and_then(|ms| ms.lean_proof.clone()),
                        declared_lean_def: declared.and_then(|ms| ms.lean_def.clone()),
                    }
                })
                .collect();
            let max_stack = syms.iter().map(|s| s.stack_bound_bytes).max().unwrap_or(0);
            let slice_exec_len: u64 = syms.iter().map(|s| u64::from(s.size_bytes)).sum();
            let slice_exec_off: u64 =
                u64::from(syms.iter().map(|s| s.exec_offset).min().unwrap_or(0));
            let slice_exec_end = slice_exec_off.saturating_add(slice_exec_len) as usize;
            let slice_exec_b3 = if (slice_exec_off as usize) <= slice_exec_end
                && slice_exec_end <= v3.exec_text_slice().len()
            {
                blake3::hash(&v3.exec_text_slice()[slice_exec_off as usize..slice_exec_end])
            } else {
                blake3::hash(rec.payload_slice())
            };
            let slice_b3 = blake3::hash(rec.payload_slice());
            slice_summaries.push((
                prof,
                InspectIsaSliceSummary {
                    isa_profile: prof_str.to_string(),
                    target_arch: prof.target_arch().as_str().to_string(),
                    spec_id: hex_encode(v3.spec_id()),
                    contract_id: hex_encode(v3.contract_id()),
                    abi_id: hex_encode(v3.abi_id()),
                    artifact_blake3: hex_encode(slice_b3.as_bytes()),
                    exec_blake3: hex_encode(slice_exec_b3.as_bytes()),
                    exec_offset: slice_exec_off,
                    size_bytes: slice_exec_len,
                    payload_offset: rec.payload_offset(),
                    payload_size_bytes: rec.payload_slice().len() as u64,
                    stack_bound_bytes: max_stack,
                    declared_verification_tier: meta.verification_tier.clone(),
                    span_coverage: None,
                    symbol_count: syms.len(),
                    symbols: syms,
                },
            ));
        }
        let selected_idx = match requested_caps {
            Some(caps) => {
                let mut best: Option<(usize, IsaProfile)> = None;
                for (idx, (prof, _)) in slice_summaries.iter().enumerate() {
                    if caps.supports(*prof) {
                        if best.map_or(true, |(_, bp)| prof.priority_rank() > bp.priority_rank()) {
                            best = Some((idx, *prof));
                        }
                    }
                }
                let (idx, _) = best.ok_or_else(|| {
                    format!(
                        "E_NPKG_NO_COMPATIBLE_ISA: no compatible ISA slice for host {:?}",
                        caps.arch
                    )
                })?;
                Some(idx)
            }
            None => None,
        };
        let available_isa_profiles: Vec<String> =
            slice_summaries.iter().map(|(p, _)| p.as_str().to_string()).collect();
        let selected_isa_profile =
            selected_idx.map(|idx| slice_summaries[idx].0.as_str().to_string());
        let slices: Vec<InspectIsaSliceSummary> =
            slice_summaries.into_iter().map(|(_, s)| s).collect();
        let selected_slice = selected_idx.map(|idx| {
            let s = &slices[idx];
            InspectIsaSliceSummary {
                isa_profile: s.isa_profile.clone(),
                target_arch: s.target_arch.clone(),
                spec_id: s.spec_id.clone(),
                contract_id: s.contract_id.clone(),
                abi_id: s.abi_id.clone(),
                artifact_blake3: s.artifact_blake3.clone(),
                exec_blake3: s.exec_blake3.clone(),
                exec_offset: s.exec_offset,
                size_bytes: s.size_bytes,
                payload_offset: s.payload_offset,
                payload_size_bytes: s.payload_size_bytes,
                stack_bound_bytes: s.stack_bound_bytes,
                declared_verification_tier: s.declared_verification_tier.clone(),
                span_coverage: s.span_coverage.clone(),
                symbol_count: s.symbol_count,
                symbols: s.symbols.iter().map(|sym| InspectSymbol {
                    name: sym.name.clone(),
                    exec_offset: sym.exec_offset,
                    size_bytes: sym.size_bytes,
                    stack_bound_bytes: sym.stack_bound_bytes,
                    isa_required: sym.isa_required.clone(),
                    text_blake3: sym.text_blake3.clone(),
                    declared_artifact_blake3: sym.declared_artifact_blake3.clone(),
                    declared_nssa_source: sym.declared_nssa_source.clone(),
                    declared_lean_proof: sym.declared_lean_proof.clone(),
                    declared_lean_def: sym.declared_lean_def.clone(),
                }).collect(),
            }
        });
        let out = InspectIsaOutput {
            package_name: meta.package_name,
            is_fat_multi_isa: v3.is_fat_multi_isa(),
            evidence_depth: CONTAINER_INTEGRITY_ONLY_EVIDENCE,
            spec_id: hex_encode(v3.spec_id()),
            contract_id: hex_encode(v3.contract_id()),
            header_blake3: hex_encode(v3.header_blake3()),
            available_isa_profiles,
            selected_isa_profile,
            selected_slice,
            slices,
        };
        let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
        println!("{json}");
        return Ok(());
    }

    let verified = parse_and_verify_npkg_integrity(&bytes).map_err(|e| e.to_string())?;

    let selected = match requested_caps {
        Some(caps) => Some(
            verified
                .select_best_isa_slice(caps)
                .map_err(|e| e.to_string())?,
        ),
        None => None,
    };

    let h = verified.header();
    let out = InspectIsaOutput {
        package_name: verified.metadata().package_name.clone(),
        is_fat_multi_isa: verified.is_fat_multi_isa(),
        evidence_depth: CONTAINER_INTEGRITY_ONLY_EVIDENCE,
        spec_id: hex_encode(&h.spec_id),
        contract_id: hex_encode(&h.contract_id),
        header_blake3: hex_encode(&h.header_blake3),
        available_isa_profiles: verified
            .isa_slices()
            .iter()
            .map(|s| s.isa_profile().as_str().to_string())
            .collect(),
        selected_isa_profile: selected.map(|s| s.isa_profile().as_str().to_string()),
        selected_slice: selected.map(|s| summarize_verified_slice(s, verified.metadata())),
        slices: verified
            .isa_slices()
            .iter()
            .map(|s| summarize_verified_slice(s, verified.metadata()))
            .collect(),
    };
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn cmd_verify_bundle(args: &[String]) -> Result<(), String> {
    match parse_verify_bundle_args(args)? {
        VerifyBundleAction::Help => {
            print!("{}", verify_bundle_usage());
            Ok(())
        }
        VerifyBundleAction::Run(opts) => {
            let _summary = run_verify_bundle(&opts)?;
            Ok(())
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((cmd, rest)) = args.split_first() else {
        print_usage();
        return ExitCode::from(2);
    };

    let res = match cmd.as_str() {
        "pack" => cmd_pack(rest),
        "fat-pack" => cmd_fat_pack(rest),
        "pack-unpkg" => cmd_pack_unpkg(rest),
        "fat-pack-unpkg" => cmd_fat_pack_unpkg(rest),
        "inspect" => cmd_inspect(rest),
        "inspect-unpkg" => cmd_inspect_unpkg(rest),
        "inspect-isa" => cmd_inspect_isa(rest),
        "sql-export" => cmd_sql_export(rest),
        "verify" => cmd_verify(rest),
        "verify-bundle" => cmd_verify_bundle(rest),
        "--help" | "-h" | "help" => {
            print_usage();
            Ok(())
        }
        other => Err(format!("unknown subcommand: {other}")),
    };

    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{err}");
            ExitCode::FAILURE
        }
    }
}
