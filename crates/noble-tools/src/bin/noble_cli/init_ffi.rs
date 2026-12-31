use std::fs;
use std::path::{Path, PathBuf};

use noble_tools::stdlib_ffi_pack::{
    export_ffi_pack, parse_kernel_selection, verify_ffi_pack, FfiPackConfig, FfiPackError,
    FfiPackExportResult, FfiPackKernelRecord, FfiPackManifest, FfiPackVerifyReport,
    FFI_PACK_SCHEMA_V1,
};
use noble_verify_ext::recipe::compute_alpha_canonical_ssa_blake3;
use serde_json::{json, Value};

use super::common::*;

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

pub(crate) fn cmd_init(args: &[String]) -> Result<(), CliError> {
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

pub(crate) fn cmd_export_ffi(args: &[String]) -> Result<(), CliError> {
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
