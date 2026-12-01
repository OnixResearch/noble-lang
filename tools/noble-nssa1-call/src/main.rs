#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-nssa1-call` (`NSSA-1B`).

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;

use serde_json::json;

use noble_nssa1_call::callees::{BuiltinCalleeKind, CalleeRegistry};
use noble_nssa1_call::error::{hex_to_bytes, CallError};
use noble_nssa1_call::nssa_call_emit::{compile_and_link_scalar_call, verify_linked_image};
use noble_nssa1_call::nssa_call_ir::{eval_scalar_call_fn, parse_nssa_call_fn};

fn main() {
    if let Err(err) = run() {
        eprintln!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "status": "ERROR",
                "code": err.code,
                "message": err.message,
            }))
            .unwrap_or_else(|_| format!("{err}"))
        );
        process::exit(1);
    }
}

fn run() -> Result<(), CallError> {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        return Err(CallError::new(
            "E_CALL_CLI",
            "usage: noble-nssa1-call <registry|compile|eval|verify-tamper> [flags]",
        ));
    }

    match args[1].as_str() {
        "registry" => cmd_registry(),
        "compile" => cmd_compile(&args[2..]),
        "eval" => cmd_eval(&args[2..]),
        "verify-tamper" => cmd_verify_tamper(&args[2..]),
        other => Err(CallError::new(
            "E_CALL_CLI",
            format!("unknown subcommand `{other}`"),
        )),
    }
}

fn cmd_registry() -> Result<(), CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let entries: Vec<_> = reg
        .all()
        .iter()
        .map(|r| {
            json!({
                "canonical_name": r.canonical_name,
                "lean_contract_ident": r.lean_contract_ident,
                "lean_theorem": r.lean_theorem,
                "ssa_blake3": r.ssa_blake3,
                "raw_text_blake3": r.raw_text_blake3,
                "text_blake3": r.text_blake3,
                "byte_len": r.text_bytes.len(),
                "arity": r.arity,
                "static_stack_bytes": r.static_stack_bytes,
                "memory_effect": r.memory_effect,
                "precond_summary": r.precond_summary,
            })
        })
        .collect();
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "schema": "noble-nssa1-callee-registry/v1",
            "count": entries.len(),
            "callees": entries,
        }))
        .map_err(|e| CallError::new("E_CALL_JSON", e.to_string()))?
    );
    Ok(())
}

fn cmd_compile(args: &[String]) -> Result<(), CallError> {
    let mut nssa_path: Option<PathBuf> = None;
    let mut out_elf: Option<PathBuf> = None;
    let mut out_lean: Option<PathBuf> = None;
    let mut out_bin: Option<PathBuf> = None;
    let mut out_json: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--nssa" => {
                i += 1;
                nssa_path = args.get(i).map(PathBuf::from);
            }
            "--out-elf" => {
                i += 1;
                out_elf = args.get(i).map(PathBuf::from);
            }
            "--out-lean" => {
                i += 1;
                out_lean = args.get(i).map(PathBuf::from);
            }
            "--out-bin" => {
                i += 1;
                out_bin = args.get(i).map(PathBuf::from);
            }
            "--out-json" => {
                i += 1;
                out_json = args.get(i).map(PathBuf::from);
            }
            other => {
                return Err(CallError::new(
                    "E_CALL_CLI",
                    format!("unknown flag `{other}` for `compile`"),
                ));
            }
        }
        i += 1;
    }

    let nssa_path = nssa_path.ok_or_else(|| {
        CallError::new("E_CALL_CLI", "`compile` requires `--nssa <PATH>`")
    })?;
    let source = fs::read_to_string(&nssa_path).map_err(|e| {
        CallError::new(
            "E_CALL_IO",
            format!("failed reading {}: {e}", nssa_path.display()),
        )
    })?;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_nssa_call_fn(&source, &reg)?;
    let artifact = compile_and_link_scalar_call(&parsed)?;

    if let Some(ref p) = out_elf {
        fs::write(p, &artifact.elf_bytes).map_err(|e| {
            CallError::new("E_CALL_IO", format!("failed writing {}: {e}", p.display()))
        })?;
    }
    if let Some(ref p) = out_lean {
        fs::write(p, &artifact.lean_stub).map_err(|e| {
            CallError::new("E_CALL_IO", format!("failed writing {}: {e}", p.display()))
        })?;
    }
    if let Some(ref p) = out_bin {
        fs::write(p, &artifact.linked_text_bytes).map_err(|e| {
            CallError::new("E_CALL_IO", format!("failed writing {}: {e}", p.display()))
        })?;
    }

    let receipt = json!({
        "schema": "noble-nssa1-compile-receipt/v1",
        "status": "OK",
        "source_path": nssa_path.display().to_string(),
        "artifact": artifact,
        "outputs": {
            "elf_path": out_elf.as_ref().map(|p| p.display().to_string()),
            "lean_stub_path": out_lean.as_ref().map(|p| p.display().to_string()),
            "linked_bin_path": out_bin.as_ref().map(|p| p.display().to_string()),
        }
    });
    let receipt_str = serde_json::to_string_pretty(&receipt)
        .map_err(|e| CallError::new("E_CALL_JSON", e.to_string()))?;

    if let Some(ref p) = out_json {
        fs::write(p, &receipt_str).map_err(|e| {
            CallError::new("E_CALL_IO", format!("failed writing {}: {e}", p.display()))
        })?;
    }
    println!("{receipt_str}");
    Ok(())
}

fn cmd_eval(args: &[String]) -> Result<(), CallError> {
    let mut nssa_path: Option<PathBuf> = None;
    let mut mem_hex = String::new();
    let mut call_args = [0u64; 4];

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--nssa" => {
                i += 1;
                nssa_path = args.get(i).map(PathBuf::from);
            }
            "--mem-hex" => {
                i += 1;
                mem_hex = args.get(i).cloned().unwrap_or_default();
            }
            "--args" => {
                i += 1;
                let raw = args.get(i).cloned().unwrap_or_default();
                for (idx, tok) in raw.split(',').enumerate() {
                    if idx >= 4 {
                        return Err(CallError::new("E_CALL_CLI", "at most 4 args supported"));
                    }
                    let t = tok.trim();
                    if !t.is_empty() {
                        call_args[idx] = if let Some(h) = t.strip_prefix("0x") {
                            u64::from_str_radix(h, 16)
                                .map_err(|_| CallError::new("E_CALL_CLI", format!("bad arg `{t}`")))?
                        } else {
                            t.parse::<u64>()
                                .map_err(|_| CallError::new("E_CALL_CLI", format!("bad arg `{t}`")))?
                        };
                    }
                }
            }
            other => {
                return Err(CallError::new(
                    "E_CALL_CLI",
                    format!("unknown flag `{other}` for `eval`"),
                ));
            }
        }
        i += 1;
    }

    let nssa_path = nssa_path.ok_or_else(|| {
        CallError::new("E_CALL_CLI", "`eval` requires `--nssa <PATH>`")
    })?;
    let source = fs::read_to_string(&nssa_path).map_err(|e| {
        CallError::new(
            "E_CALL_IO",
            format!("failed reading {}: {e}", nssa_path.display()),
        )
    })?;
    let mut mem = hex_to_bytes(&mem_hex)?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_nssa_call_fn(&source, &reg)?;
    let ret = eval_scalar_call_fn(&parsed, call_args, &mut mem)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "status": "OK",
            "fn_name": parsed.fn_name,
            "ret_u64": ret,
            "ret_u64_str": ret.to_string(),
            "ret_hex": format!("0x{ret:016x}"),
        }))
        .map_err(|e| CallError::new("E_CALL_JSON", e.to_string()))?
    );
    Ok(())
}

fn cmd_verify_tamper(args: &[String]) -> Result<(), CallError> {
    let mut nssa_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--nssa" {
            i += 1;
            nssa_path = args.get(i).map(PathBuf::from);
        } else {
            return Err(CallError::new(
                "E_CALL_CLI",
                format!("unknown flag `{}` for `verify-tamper`", args[i]),
            ));
        }
        i += 1;
    }
    let nssa_path = nssa_path.ok_or_else(|| {
        CallError::new("E_CALL_CLI", "`verify-tamper` requires `--nssa <PATH>`")
    })?;
    let source = fs::read_to_string(&nssa_path).map_err(|e| {
        CallError::new(
            "E_CALL_IO",
            format!("failed reading {}: {e}", nssa_path.display()),
        )
    })?;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_nssa_call_fn(&source, &reg)?;
    let art = compile_and_link_scalar_call(&parsed)?;
    if art.call_sites.is_empty() || art.link_table.is_empty() {
        return Err(CallError::new(
            "E_CALL_CLI",
            "verify-tamper requires a caller with >= 1 call site",
        ));
    }

    // 1. Tampered `call rel32` target
    let mut bad_caller = art.caller_bytes.clone();
    let mut bad_linked_rel = art.linked_text_bytes.clone();
    let pc = art.call_sites[0].call_site_pc;
    bad_caller[pc + 1] ^= 0x10;
    bad_linked_rel[pc + 1] ^= 0x10;
    let rel_err = verify_linked_image(
        &bad_caller,
        &bad_linked_rel,
        &art.link_table,
        &art.call_sites,
    )
    .expect_err("tampered call rel32 must fail closed");

    // 2. Mismatched callee BLAKE3 hash at call site
    let mut bad_sites = art.call_sites.clone();
    bad_sites[0].callee_hash =
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".to_string();
    let hash_err = verify_linked_image(
        &art.caller_bytes,
        &art.linked_text_bytes,
        &art.link_table,
        &bad_sites,
    )
    .expect_err("mismatched callee BLAKE3 hash must fail closed");

    // 3. Tampered callee `.text` byte in linked image
    let mut bad_linked_callee = art.linked_text_bytes.clone();
    let callee_off = art.link_table[0].target_offset;
    bad_linked_callee[callee_off] ^= 0x01;
    let callee_byte_err = verify_linked_image(
        &art.caller_bytes,
        &bad_linked_callee,
        &art.link_table,
        &art.call_sites,
    )
    .expect_err("tampered callee text byte must fail closed");

    // 4. Unknown callee hash in `.nssa` source
    let unknown_err = parse_nssa_call_fn(
        "fn neg(buf.u8 %a, %n: i64) -> i64 {\n  %r = call @missing#deadbeefdeadbeef(%a, %n)\n  ret %r\n}",
        &reg,
    )
    .expect_err("unknown hash must fail closed");

    // 5. Tampered registry callee record before parsing
    let mut tampered_reg = CalleeRegistry::with_builtin_proved_kernels();
    let target_kind = art.link_table[0].kind;
    let target_hash = tampered_reg
        .get_builtin(target_kind)
        .raw_text_blake3
        .clone();
    tampered_reg.record_mut(target_kind).unwrap().text_bytes[0] ^= 0x80;
    let arity = tampered_reg.get_builtin(target_kind).arity;
    let reg_tamper_err = tampered_reg
        .resolve_by_hash(&target_hash, arity)
        .expect_err("tampered registry callee must fail closed");

    // 6. Arity mismatch
    let fnv_hash = reg
        .get_builtin(BuiltinCalleeKind::Fnv1aHashU8)
        .raw_text_blake3
        .clone();
    let arity_err = reg
        .resolve_by_hash(&fnv_hash, 3)
        .expect_err("arity mismatch must fail closed");

    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "schema": "noble-nssa1-tamper-controls/v1",
            "status": "ALL_REJECTED_FAIL_CLOSED",
            "source_path": nssa_path.display().to_string(),
            "controls": [
                {
                    "name": "tampered_call_rel32_target",
                    "expected_code": "E_CALL_REL32_MISMATCH",
                    "actual_code": rel_err.code,
                    "passed": rel_err.code == "E_CALL_REL32_MISMATCH",
                },
                {
                    "name": "mismatched_callee_blake3_hash",
                    "expected_code": "E_CALL_CALLEE_HASH_MISMATCH",
                    "actual_code": hash_err.code,
                    "passed": hash_err.code == "E_CALL_CALLEE_HASH_MISMATCH",
                },
                {
                    "name": "tampered_callee_text_byte",
                    "expected_code": "E_CALL_CALLEE_TEXT_TAMPERED",
                    "actual_code": callee_byte_err.code,
                    "passed": callee_byte_err.code == "E_CALL_CALLEE_TEXT_TAMPERED",
                },
                {
                    "name": "unknown_callee_hash",
                    "expected_code": "E_CALL_UNKNOWN_HASH",
                    "actual_code": unknown_err.code,
                    "passed": unknown_err.code == "E_CALL_UNKNOWN_HASH",
                },
                {
                    "name": "tampered_registry_callee_bytes",
                    "expected_code": "E_CALL_CALLEE_HASH_MISMATCH",
                    "actual_code": reg_tamper_err.code,
                    "passed": reg_tamper_err.code == "E_CALL_CALLEE_HASH_MISMATCH",
                },
                {
                    "name": "callee_arity_mismatch",
                    "expected_code": "E_CALL_ARITY_MISMATCH",
                    "actual_code": arity_err.code,
                    "passed": arity_err.code == "E_CALL_ARITY_MISMATCH",
                }
            ]
        }))
        .map_err(|e| CallError::new("E_CALL_JSON", e.to_string()))?
    );
    Ok(())
}
