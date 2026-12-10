#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use serde::Serialize;

use noble_pack::format::{
    hex_encode, pack_npkg, parse_and_verify_npkg_integrity, NpkgMetadata, PackInputs,
    NPKG_HEADER_SIZE, NPKG_PAGE_SIZE,
};
use noble_pack::sql::{generate_sqlite_projection, maybe_query_with_sqlite3};
use noble_pack::verify::{verify_npkg_bytes, VerifyOptions};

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
    artifact_blake3: Option<String>,
    nssa_source: Option<String>,
    lean_proof: Option<String>,
}

#[derive(Serialize)]
struct InspectOutput {
    magic: String,
    version: u32,
    flags: u32,
    elf_kind: String,
    package_name: String,
    verification_tier: String,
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
    sections: Vec<SectionInfo>,
    symbols: Vec<InspectSymbol>,
}

#[derive(Serialize)]
struct PackOutput {
    out_path: String,
    npkg_blake3: String,
    package_name: String,
    elf_kind: String,
    total_file_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    payload_off: u64,
    payload_len: u64,
    witness_len: u64,
    approval_len: u64,
    symbol_count: usize,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    header_blake3: String,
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

fn print_usage() {
    eprintln!(
        "noble-pack 0.1.0 — Single-file page-aligned .npkg container tool (out-of-TCB)\n\
         Subcommands:\n\
         \x20 pack --input|--elf <SO_OR_BIN> --metadata <META.json> [--witness <FILE>] [--approval <FILE>] --output|--out <OUT.npkg>\n\
         \x20 inspect <PKG.npkg>\n\
         \x20 sql-export <PKG.npkg> --out-sql <OUT.sql> [--query <SQL>] [--db <OUT.sqlite>]\n\
         \x20 verify <PKG.npkg> [--witness-bin <BIN>] [--manifest <JSON>] [--lms-pubkey-hex <HEX>] [--symbol-receipts <JSON>] [--require-replayed]"
    );
}

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn cmd_pack(args: &[String]) -> Result<(), String> {
    let mut elf_path: Option<PathBuf> = None;
    let mut meta_path: Option<PathBuf> = None;
    let mut witness_path: Option<PathBuf> = None;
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
            "--witness" => witness_path = Some(PathBuf::from(next_arg(args, &mut i, "--witness")?)),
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

    let elf_p = elf_path.ok_or("pack requires --input/--elf <SO_OR_BIN>")?;
    let meta_p = meta_path.ok_or("pack requires --metadata <META.json>")?;
    let out_p = out_path.ok_or("pack requires --output/--out <OUT.npkg>")?;

    let elf_bytes = fs::read(&elf_p).map_err(|e| format!("failed reading {}: {e}", elf_p.display()))?;
    let meta_bytes =
        fs::read(&meta_p).map_err(|e| format!("failed reading {}: {e}", meta_p.display()))?;
    let metadata: NpkgMetadata = serde_json::from_slice(&meta_bytes)
        .map_err(|e| format!("failed parsing metadata JSON {}: {e}", meta_p.display()))?;

    let witness_vec = match witness_path {
        Some(p) => Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?),
        None => None,
    };
    let approval_vec = match approval_path {
        Some(p) => Some(fs::read(&p).map_err(|e| format!("failed reading {}: {e}", p.display()))?),
        None => None,
    };

    let (pkg_bytes, verified) = pack_npkg(PackInputs {
        elf_bytes: &elf_bytes,
        metadata,
        witness_bytes: witness_vec.as_deref(),
        approval_bytes: approval_vec.as_deref(),
    })
    .map_err(|e| e.to_string())?;

    fs::write(&out_p, &pkg_bytes)
        .map_err(|e| format!("failed writing {}: {e}", out_p.display()))?;

    let npkg_blake3 = hex_encode(blake3::hash(&pkg_bytes).as_bytes());
    let h = verified.header();
    let out = PackOutput {
        out_path: out_p.to_string_lossy().into_owned(),
        npkg_blake3,
        package_name: verified.metadata().package_name.clone(),
        elf_kind: verified.elf_kind().as_str().to_string(),
        total_file_len: h.total_file_len,
        exec_text_off: h.exec_text_off,
        exec_text_len: h.exec_text_len,
        payload_off: h.payload_off,
        payload_len: h.payload_len,
        witness_len: h.witness_len,
        approval_len: h.approval_len,
        symbol_count: verified.symbols().len(),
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

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    if args.len() != 1 {
        return Err("inspect requires exactly 1 positional argument <PKG.npkg>".to_string());
    }
    let bytes =
        fs::read(&args[0]).map_err(|e| format!("failed reading {}: {e}", args[0]))?;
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
            let meta = m.symbols.iter().find(|ms| ms.name == s.name);
            InspectSymbol {
                name: s.name.clone(),
                exec_offset: s.offset,
                size_bytes: s.size,
                stack_bound_bytes: s.stack_bound,
                isa_required: s.isa.clone(),
                artifact_blake3: meta.and_then(|ms| ms.artifact_blake3.clone()),
                nssa_source: meta.and_then(|ms| ms.nssa_source.clone()),
                lean_proof: meta.and_then(|ms| ms.lean_proof.clone()),
            }
        })
        .collect();

    let out = InspectOutput {
        magic: "NPKG\\x01\\x00\\x00\\x00".to_string(),
        version: h.version,
        flags: h.flags,
        elf_kind: verified.elf_kind().as_str().to_string(),
        package_name: m.package_name.clone(),
        verification_tier: m.verification_tier.clone(),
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
    let mut query = "SELECT symbol, size_bytes, stack_bound, isa FROM symbols ORDER BY exec_offset;"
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

    let bytes =
        fs::read(&pkg_p).map_err(|e| format!("failed reading {}: {e}", pkg_p.display()))?;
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
            other if !other.starts_with("--") && pkg_path.is_none() => {
                pkg_path = Some(PathBuf::from(other));
            }
            other => return Err(format!("unknown argument to verify: {other}")),
        }
        i += 1;
    }

    let pkg_p = pkg_path.ok_or("verify requires <PKG.npkg>")?;
    let bytes =
        fs::read(&pkg_p).map_err(|e| format!("failed reading {}: {e}", pkg_p.display()))?;
    let report = verify_npkg_bytes(&bytes, &opts)?;
    let json = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((cmd, rest)) = args.split_first() else {
        print_usage();
        return ExitCode::from(2);
    };

    let res = match cmd.as_str() {
        "pack" => cmd_pack(rest),
        "inspect" => cmd_inspect(rest),
        "sql-export" => cmd_sql_export(rest),
        "verify" => cmd_verify(rest),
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
