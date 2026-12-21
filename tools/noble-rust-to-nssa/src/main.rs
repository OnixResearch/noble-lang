#![forbid(unsafe_code)]
//! CLI for `noble-rust-to-nssa`: transpiles Rust-subset sources to canonical `.nssa`,
//! verifies them with `noble-ssa-ast`, synthesizes frozen 4-layer Dual-Spec Dossiers,
//! and dumps exact gate machine-byte tables for Lean proofs & AMD Zen 5 silicon harness.

use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process;

use noble_rust_to_nssa::dossier::render_dossier_markdown;
use noble_rust_to_nssa::eval_json::{
    evaluate_batch_line, evaluate_batch_lines_parallel, evaluate_json_request, EvalJsonRequest,
    MAX_EVAL_BATCH_WORKERS,
};
use noble_rust_to_nssa::parsers::{
    build_asn1_der_dossier, build_cbor_canon_dossier, ASN1_DER_RUST_SOURCE, CBOR_CANON_RUST_SOURCE,
};
use noble_rust_to_nssa::x86_gate::{
    asn1_der_gate_instrs, cbor_canon_gate_instrs, encode_gate_bytes, GateInstr,
};
use noble_rust_to_nssa::{
    lift_source_to_nssa_with_dialect, run_dev_only_filter, run_stdio_lsp, transpile_rust_to_nssa,
    transpile_rust_to_nssa_with_dialect, LoweringDialect, TranspileOutput,
};

fn format_bytes_hex(bytes: &[u8]) -> String {
    let parts: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    parts.join(", ")
}

fn format_lean_steps(instrs: &[GateInstr]) -> String {
    let mut parts = Vec::with_capacity(instrs.len());
    for ins in instrs {
        let len = ins.encode().len();
        let s = match *ins {
            GateInstr::LoadU64Disp0(d, b) => format!("(.loadU64Disp0 {} {}, {len})", d.lean_name(), b.lean_name()),
            GateInstr::LoadU64Disp8(d, b, disp) => format!("(.loadU64Disp8 {} {} {disp}, {len})", d.lean_name(), b.lean_name()),
            GateInstr::MovRR64(d, s) => format!("(.movRR64 {} {}, {len})", d.lean_name(), s.lean_name()),
            GateInstr::AddRR64(d, s) => format!("(.addRR64 {} {}, {len})", d.lean_name(), s.lean_name()),
            GateInstr::SubRR64(d, s) => format!("(.subRR64 {} {}, {len})", d.lean_name(), s.lean_name()),
            GateInstr::XorRR64(d, s) => format!("(.xorRR64 {} {}, {len})", d.lean_name(), s.lean_name()),
            GateInstr::AndRR64(d, s) => format!("(.andRR64 {} {}, {len})", d.lean_name(), s.lean_name()),
            GateInstr::OrRR64(d, s) => format!("(.orRR64 {} {}, {len})", d.lean_name(), s.lean_name()),
            GateInstr::ShrImm64(d, imm) => format!("(.shrImm64 {} {imm}, {len})", d.lean_name()),
            GateInstr::Ret => format!("(.ret, {len})"),
        };
        parts.push(s);
    }
    parts.join(", ")
}

fn format_lean_events(instrs: &[GateInstr], concrete: bool) -> String {
    let mut pc = 0usize;
    let mut evs = Vec::new();
    for ins in instrs {
        evs.push(format!(".fetchPc {pc}"));
        match *ins {
            GateInstr::LoadU64Disp0(_, b) => {
                if concrete {
                    evs.push(".memLoad base 8".to_string());
                } else {
                    evs.push(format!(".memLoad {} 0 8", b.lean_name()));
                }
            }
            GateInstr::LoadU64Disp8(_, b, disp) => {
                if concrete {
                    evs.push(format!(".memLoad (base + BitVec.ofNat 64 {disp}) 8"));
                } else {
                    evs.push(format!(".memLoad {} {disp} 8", b.lean_name()));
                }
            }
            _ => {}
        }
        pc = pc.saturating_add(ins.encode().len());
    }
    evs.join(", ")
}

fn write_file_checked(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    fs::write(path, content).map_err(|e| format!("write {}: {e}", path.display()))
}

fn cmd_gen_all(repo_root: &Path) -> Result<(), String> {
    // 1. Parser A: ASN.1 DER
    let der_out = transpile_rust_to_nssa(ASN1_DER_RUST_SOURCE)
        .map_err(|e| format!("transpile asn1_der_parse: {e}"))?;
    let der_nssa_path = repo_root.join("kernels/parse/asn1_der_parse.nssa");
    write_file_checked(&der_nssa_path, &der_out.nssa_source)?;
    let der_dossier = build_asn1_der_dossier(der_out.ssa_blake3.as_str())
        .map_err(|e| format!("dossier asn1_der_parse: {e}"))?;
    let der_dir = repo_root.join("tools/noble-spec-dossier/dossiers/asn1_der_parse");
    let der_json = serde_json::to_string_pretty(&der_dossier)
        .map_err(|e| format!("serialize der dossier: {e}"))?;
    write_file_checked(&der_dir.join("dossier.json"), &format!("{der_json}\n"))?;
    write_file_checked(&der_dir.join("README.md"), &render_dossier_markdown(&der_dossier))?;

    // 2. Parser B: Canonical CBOR
    let cbor_out = transpile_rust_to_nssa(CBOR_CANON_RUST_SOURCE)
        .map_err(|e| format!("transpile cbor_canon_parse: {e}"))?;
    let cbor_nssa_path = repo_root.join("kernels/parse/cbor_canon_parse.nssa");
    write_file_checked(&cbor_nssa_path, &cbor_out.nssa_source)?;
    let cbor_dossier = build_cbor_canon_dossier(cbor_out.ssa_blake3.as_str())
        .map_err(|e| format!("dossier cbor_canon_parse: {e}"))?;
    let cbor_dir = repo_root.join("tools/noble-spec-dossier/dossiers/cbor_canon_parse");
    let cbor_json = serde_json::to_string_pretty(&cbor_dossier)
        .map_err(|e| format!("serialize cbor dossier: {e}"))?;
    write_file_checked(&cbor_dir.join("dossier.json"), &format!("{cbor_json}\n"))?;
    write_file_checked(&cbor_dir.join("README.md"), &render_dossier_markdown(&cbor_dossier))?;

    println!(
        "[ASN1_DER] fn={} ssa_blake3={} spec_id={} contract_id={} abi_id={} dossier_blake3={} mutants={}/{}",
        der_out.fn_name,
        der_out.ssa_blake3,
        der_dossier.identity.spec_id,
        der_dossier.identity.contract_id,
        der_dossier.identity.abi_id,
        der_dossier.dossier_blake3,
        der_dossier.mutation_kill_summary.killed_count,
        der_dossier.mutation_kill_summary.total_mutants,
    );
    println!(
        "[CBOR_CANON] fn={} ssa_blake3={} spec_id={} contract_id={} abi_id={} dossier_blake3={} mutants={}/{}",
        cbor_out.fn_name,
        cbor_out.ssa_blake3,
        cbor_dossier.identity.spec_id,
        cbor_dossier.identity.contract_id,
        cbor_dossier.identity.abi_id,
        cbor_dossier.dossier_blake3,
        cbor_dossier.mutation_kill_summary.killed_count,
        cbor_dossier.mutation_kill_summary.total_mutants,
    );
    Ok(())
}

fn cmd_dump_gates() {
    let der_ins = asn1_der_gate_instrs();
    let der_bytes = encode_gate_bytes(&der_ins);
    println!("ASN1_DER_LEN={} INSTRS={}", der_bytes.len(), der_ins.len());
    println!("ASN1_DER_BYTES=[ {} ]", format_bytes_hex(&der_bytes));
    println!("ASN1_DER_STEPS=[ {} ]", format_lean_steps(&der_ins));
    println!("ASN1_DER_SYM_EVS=[ {} ]", format_lean_events(&der_ins, false));
    println!("ASN1_DER_CT_TRACE=[ {} ]", format_lean_events(&der_ins, true));

    let cbor_ins = cbor_canon_gate_instrs();
    let cbor_bytes = encode_gate_bytes(&cbor_ins);
    println!("CBOR_CANON_LEN={} INSTRS={}", cbor_bytes.len(), cbor_ins.len());
    println!("CBOR_CANON_BYTES=[ {} ]", format_bytes_hex(&cbor_bytes));
    println!("CBOR_CANON_STEPS=[ {} ]", format_lean_steps(&cbor_ins));
    println!("CBOR_CANON_SYM_EVS=[ {} ]", format_lean_events(&cbor_ins, false));
    println!("CBOR_CANON_CT_TRACE=[ {} ]", format_lean_events(&cbor_ins, true));
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CommonFlags {
    dialect: LoweringDialect,
    only: Option<String>,
    emit_hints: Option<PathBuf>,
    positional: Vec<String>,
}

fn parse_common_flags(raw_args: &[String]) -> Result<CommonFlags, String> {
    let mut dialect = LoweringDialect::Strict;
    let mut only: Option<String> = None;
    let mut emit_hints: Option<PathBuf> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0usize;
    while i < raw_args.len() {
        let arg = raw_args[i].as_str();
        if let Some(val) = arg.strip_prefix("--dialect=") {
            dialect = LoweringDialect::parse_cli_flag(val).map_err(|e| format!("{e}"))?;
        } else if arg == "--dialect" {
            let Some(val) = raw_args.get(i.saturating_add(1)) else {
                return Err("missing value after `--dialect` (expected `strict` or `checked`)".to_string());
            };
            dialect = LoweringDialect::parse_cli_flag(val).map_err(|e| format!("{e}"))?;
            i = i.saturating_add(1);
        } else if let Some(val) = arg.strip_prefix("--only=") {
            only = Some(val.to_string());
        } else if arg == "--only" {
            let Some(val) = raw_args.get(i.saturating_add(1)) else {
                return Err("missing value after `--only` (expected `<prefix_or_fn>`)".to_string());
            };
            only = Some(val.clone());
            i = i.saturating_add(1);
        } else if let Some(val) = arg.strip_prefix("--emit-hints=") {
            emit_hints = Some(PathBuf::from(val));
        } else if arg == "--emit-hints" {
            let Some(val) = raw_args.get(i.saturating_add(1)) else {
                return Err("missing path after `--emit-hints`".to_string());
            };
            emit_hints = Some(PathBuf::from(val));
            i = i.saturating_add(1);
        } else if arg.starts_with("--") {
            return Err(format!("unrecognized flag `{arg}`"));
        } else {
            positional.push(raw_args[i].clone());
        }
        i = i.saturating_add(1);
    }

    Ok(CommonFlags {
        dialect,
        only,
        emit_hints,
        positional,
    })
}

fn write_hints_bundle_if_requested(
    out: &TranspileOutput,
    hints_path: Option<&Path>,
) -> Result<(), String> {
    let Some(path) = hints_path else {
        return Ok(());
    };
    let bundle = out.proof_hint_bundle();
    let json = serde_json::to_string_pretty(&bundle)
        .map_err(|e| format!("serialize untrusted proof hints: {e}"))?;
    write_file_checked(path, &format!("{json}\n"))
}

fn cmd_dev_only(src_path: &Path, filter: &str, dialect: LoweringDialect) -> Result<(), String> {
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let diag = run_dev_only_filter(&src, filter, dialect)
        .map_err(|e| format!("--only filter failed: {e}"))?;
    let json = diag.to_json_pretty().map_err(|e| format!("{e}"))?;
    println!("{json}");
    eprintln!(
        "[noble-rust-to-nssa DEV-ONLY] filter={} dialect={} matched={} skipped={} all_matched_ok={} admitted={} scaffolding_only={} authority_target={}",
        diag.filter(),
        diag.dialect().as_str(),
        diag.matched_functions().len(),
        diag.skipped_functions().len(),
        diag.all_matched_ok(),
        diag.admitted(),
        diag.scaffolding_only(),
        diag.authority_target(),
    );
    if !diag.all_matched_ok() {
        return Err(format!(
            "--only `{}` had failing function(s); see DevDiagnostic JSON (admitted=false)",
            diag.filter()
        ));
    }
    Ok(())
}

fn cmd_transpile(flags: &CommonFlags) -> Result<(), String> {
    let Some(src_arg) = flags.positional.first() else {
        return Err("usage: noble-rust-to-nssa transpile [--dialect=strict|checked] [--only <prefix_or_fn>] [--emit-hints <hints.json>] <in.rs> [out.nssa]".to_string());
    };
    let src_path = Path::new(src_arg);
    if let Some(filter) = &flags.only {
        if flags.positional.len() > 1 {
            return Err("`--only` returns non-admittable DevDiagnostic only and cannot write an output `.nssa` file".to_string());
        }
        return cmd_dev_only(src_path, filter, flags.dialect);
    }
    let out_path = flags.positional.get(1).map(Path::new);
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let out = transpile_rust_to_nssa_with_dialect(&src, flags.dialect)
        .map_err(|e| format!("transpile failed: {e}"))?;
    write_hints_bundle_if_requested(&out, flags.emit_hints.as_deref())?;
    if let Some(p) = out_path {
        write_file_checked(p, &out.nssa_source)?;
    } else {
        print!("{}", out.nssa_source);
    }
    eprintln!(
        "[noble-rust-to-nssa OK] fn={} dialect={} arity={} slots={} frame={}B precheck_vectors={} hints={} ssa_blake3={} (scaffolding_only={}, authority_target={}, source_verified={}, execution_admitted={})",
        out.fn_name,
        out.dialect.as_str(),
        out.arity,
        out.num_slots,
        out.frame_bytes,
        out.precheck_vectors_run,
        out.proof_hints.len(),
        out.ssa_blake3,
        out.metadata.scaffolding_only(),
        out.metadata.authority_target(),
        out.metadata.source_verified(),
        out.metadata.execution_admitted(),
    );
    Ok(())
}

fn cmd_lift(flags: &CommonFlags) -> Result<(), String> {
    let Some(src_arg) = flags.positional.first() else {
        return Err("usage: noble-rust-to-nssa lift [--dialect=strict|checked] [--only <prefix_or_fn>] [--emit-hints <hints.json>] <in.rs|in.c> [out.nssa]".to_string());
    };
    let src_path = Path::new(src_arg);
    if let Some(filter) = &flags.only {
        if flags.positional.len() > 1 {
            return Err("`--only` returns non-admittable DevDiagnostic only and cannot write an output `.nssa` file".to_string());
        }
        return cmd_dev_only(src_path, filter, flags.dialect);
    }
    let out_path = flags.positional.get(1).map(Path::new);
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let (out, lang) = lift_source_to_nssa_with_dialect(&src, flags.dialect)
        .map_err(|e| format!("lift failed: {e}"))?;
    write_hints_bundle_if_requested(&out, flags.emit_hints.as_deref())?;
    if let Some(p) = out_path {
        write_file_checked(p, &out.nssa_source)?;
    } else {
        print!("{}", out.nssa_source);
    }
    eprintln!(
        "[noble-rust-to-nssa LIFT OK] lang={lang} fn={} dialect={} arity={} slots={} frame={}B requires={} ensures={} inv={} hints={} ssa_blake3={} (scaffolding_only={}, authority_target={}, source_verified={}, execution_admitted={})",
        out.fn_name,
        out.dialect.as_str(),
        out.arity,
        out.num_slots,
        out.frame_bytes,
        out.contracts.requires.len(),
        out.contracts.post.len(),
        out.contracts.inv.len(),
        out.proof_hints.len(),
        out.ssa_blake3,
        out.metadata.scaffolding_only(),
        out.metadata.authority_target(),
        out.metadata.source_verified(),
        out.metadata.execution_admitted(),
    );
    Ok(())
}

fn cmd_check(flags: &CommonFlags) -> Result<(), String> {
    let Some(src_arg) = flags.positional.first() else {
        return Err("usage: noble-rust-to-nssa check [--dialect=strict|checked] [--only <prefix_or_fn>] [--emit-hints <hints.json>] <in.rs|in.c>".to_string());
    };
    let src_path = Path::new(src_arg);
    if let Some(filter) = &flags.only {
        return cmd_dev_only(src_path, filter, flags.dialect);
    }
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let (out, lang) = lift_source_to_nssa_with_dialect(&src, flags.dialect)
        .map_err(|e| format!("check failed: {e}"))?;
    write_hints_bundle_if_requested(&out, flags.emit_hints.as_deref())?;
    println!(
        "[noble-rust-to-nssa CHECK OK] lang={lang} fn={} dialect={} pre={} requires={} post={} inv={} ct={} hints={} vectors={} ssa_blake3={} (trust_role=untrusted_authoring_preflight, scaffolding_only={}, authority_target={}, source_verified={}, execution_admitted={})",
        out.fn_name,
        out.dialect.as_str(),
        out.contracts.pre.len(),
        out.contracts.requires.len(),
        out.contracts.post.len(),
        out.contracts.inv.len(),
        out.contracts.ct.is_some(),
        out.proof_hints.len(),
        out.precheck_vectors_run,
        out.ssa_blake3,
        out.metadata.scaffolding_only(),
        out.metadata.authority_target(),
        out.metadata.source_verified(),
        out.metadata.execution_admitted(),
    );
    Ok(())
}

fn cmd_eval_json(input_path: Option<&Path>) -> Result<(), String> {
    let raw = match input_path {
        Some(p) => fs::read_to_string(p).map_err(|e| format!("read {}: {e}", p.display()))?,
        None => {
            let mut buf = String::new();
            io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("read stdin: {e}"))?;
            buf
        }
    };
    let req: EvalJsonRequest =
        serde_json::from_str(&raw).map_err(|e| format!("parse eval-json request: {e}"))?;
    let resp = evaluate_json_request(&req);
    let out = serde_json::to_string(&resp).map_err(|e| format!("serialize response: {e}"))?;
    println!("{out}");
    Ok(())
}

fn cmd_eval_batch(args: &[String]) -> Result<(), String> {
    let default_jobs = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(4)
        .min(MAX_EVAL_BATCH_WORKERS);
    let mut jobs = default_jobs;
    let mut stream = false;
    let mut input_path: Option<PathBuf> = None;
    let mut idx = 0usize;
    while idx < args.len() {
        let arg = args[idx].as_str();
        if arg == "--stream" {
            stream = true;
            idx += 1;
        } else if arg == "--jobs" {
            let val = args
                .get(idx + 1)
                .ok_or_else(|| "usage: noble-rust-to-nssa eval-batch [--jobs N] [--stream] [reqs.ndjson]".to_string())?;
            jobs = val
                .parse::<usize>()
                .map_err(|_| format!("invalid --jobs value: {val}"))?
                .clamp(1, MAX_EVAL_BATCH_WORKERS);
            idx += 2;
        } else if let Some(val) = arg.strip_prefix("--jobs=") {
            jobs = val
                .parse::<usize>()
                .map_err(|_| format!("invalid --jobs value: {val}"))?
                .clamp(1, MAX_EVAL_BATCH_WORKERS);
            idx += 1;
        } else if arg.starts_with("--") {
            return Err(format!("unrecognized eval-batch flag: {arg}"));
        } else if input_path.is_none() {
            input_path = Some(PathBuf::from(arg));
            idx += 1;
        } else {
            return Err(format!("unexpected extra eval-batch argument: {arg}"));
        }
    }

    if stream {
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut out = BufWriter::new(stdout.lock());
        for line_res in stdin.lock().lines() {
            let line = line_res.map_err(|e| format!("read stdin line: {e}"))?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let resp = evaluate_batch_line(trimmed);
            let encoded =
                serde_json::to_string(&resp).map_err(|e| format!("serialize response: {e}"))?;
            writeln!(out, "{encoded}").map_err(|e| format!("write stdout: {e}"))?;
            out.flush().map_err(|e| format!("flush stdout: {e}"))?;
        }
        return Ok(());
    }

    let lines: Vec<String> = match input_path.as_deref() {
        Some(p) => {
            let file = fs::File::open(p).map_err(|e| format!("open {}: {e}", p.display()))?;
            BufReader::new(file)
                .lines()
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("read {}: {e}", p.display()))?
        }
        None => io::stdin()
            .lock()
            .lines()
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("read stdin: {e}"))?,
    }
    .into_iter()
    .map(|l| l.trim().to_string())
    .filter(|l| !l.is_empty())
    .collect();

    let responses = evaluate_batch_lines_parallel(&lines, jobs)?;
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for resp in &responses {
        let encoded =
            serde_json::to_string(resp).map_err(|e| format!("serialize response: {e}"))?;
        writeln!(out, "{encoded}").map_err(|e| format!("write stdout: {e}"))?;
    }
    out.flush().map_err(|e| format!("flush stdout: {e}"))?;
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let res = match args.get(1).map(String::as_str) {
        Some("gen-all") => {
            let root = args
                .get(2)
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from("../.."));
            cmd_gen_all(&root)
        }
        Some("dump-gates") => {
            cmd_dump_gates();
            Ok(())
        }
        Some("transpile") => parse_common_flags(&args[2..]).and_then(|f| cmd_transpile(&f)),
        Some("lift") => parse_common_flags(&args[2..]).and_then(|f| cmd_lift(&f)),
        Some("check") => parse_common_flags(&args[2..]).and_then(|f| cmd_check(&f)),
        Some("eval-json") => cmd_eval_json(args.get(2).map(Path::new)),
        Some("eval-batch") => cmd_eval_batch(&args[2..]),
        Some("lsp") | Some("--lsp") => {
            match parse_common_flags(&args[2..]) {
                Ok(flags) => {
                    if !flags.positional.is_empty() || flags.only.is_some() || flags.emit_hints.is_some() {
                        Err("usage: noble-rust-to-nssa lsp [--dialect=strict|checked]".to_string())
                    } else {
                        match run_stdio_lsp(flags.dialect) {
                            Ok(code) => process::exit(code),
                            Err(e) => Err(e),
                        }
                    }
                }
                Err(e) => Err(e),
            }
        }
        _ => {
            eprintln!("usage: noble-rust-to-nssa <gen-all [repo_root] | dump-gates | transpile [--dialect=strict|checked] [--only <prefix_or_fn>] [--emit-hints <hints.json>] <in.rs> [out.nssa] | lift [--dialect=strict|checked] [--only <prefix_or_fn>] [--emit-hints <hints.json>] <in.rs|in.c> [out.nssa] | check [--dialect=strict|checked] [--only <prefix_or_fn>] [--emit-hints <hints.json>] <in.rs|in.c> | eval-json [req.json] | lsp [--dialect=strict|checked]>");
            process::exit(2);
        }
    };
    if let Err(e) = res {
        eprintln!("ERROR: {e}");
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_parses_dialect_only_and_emit_hints_flags() {
        let args: Vec<String> = vec![
            "--dialect=checked",
            "--only",
            "foo_prefix",
            "--emit-hints=/tmp/hints.json",
            "kernel.rs",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let flags = parse_common_flags(&args).expect("valid flags");
        assert_eq!(flags.dialect, LoweringDialect::CheckedScaffolding);
        assert_eq!(flags.only.as_deref(), Some("foo_prefix"));
        assert_eq!(flags.emit_hints, Some(PathBuf::from("/tmp/hints.json")));
        assert_eq!(flags.positional, vec!["kernel.rs".to_string()]);
    }

    #[test]
    fn cli_rejects_unknown_dialect_and_flag_fail_closed() {
        let bad_dialect: Vec<String> = vec!["--dialect=unchecked".to_string(), "k.rs".to_string()];
        let err = parse_common_flags(&bad_dialect).expect_err("unknown dialect must fail");
        assert!(err.contains("E_R2N_INVALID_DIALECT"));

        let bad_flag: Vec<String> = vec!["--admit-source".to_string(), "k.rs".to_string()];
        let err2 = parse_common_flags(&bad_flag).expect_err("unknown flag must fail");
        assert!(err2.contains("unrecognized flag"));
    }
}
