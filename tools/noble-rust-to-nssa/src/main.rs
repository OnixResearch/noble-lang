#![forbid(unsafe_code)]
//! CLI for `noble-rust-to-nssa`: transpiles Rust-subset sources to canonical `.nssa`,
//! verifies them with `noble-ssa-ast`, synthesizes frozen 4-layer Dual-Spec Dossiers,
//! and dumps exact gate machine-byte tables for Lean proofs & AMD Zen 5 silicon harness.

use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process;

use noble_rust_to_nssa::dossier::render_dossier_markdown;
use noble_rust_to_nssa::eval_json::{evaluate_json_request, EvalJsonRequest};
use noble_rust_to_nssa::parsers::{
    build_asn1_der_dossier, build_cbor_canon_dossier, ASN1_DER_RUST_SOURCE, CBOR_CANON_RUST_SOURCE,
};
use noble_rust_to_nssa::transpile_rust_to_nssa;
use noble_rust_to_nssa::x86_gate::{
    asn1_der_gate_instrs, cbor_canon_gate_instrs, encode_gate_bytes, GateInstr,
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

fn cmd_transpile(src_path: &Path, out_path: Option<&Path>) -> Result<(), String> {
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let out = transpile_rust_to_nssa(&src).map_err(|e| format!("transpile failed: {e}"))?;
    if let Some(p) = out_path {
        write_file_checked(p, &out.nssa_source)?;
    } else {
        print!("{}", out.nssa_source);
    }
    eprintln!(
        "[noble-rust-to-nssa OK] fn={} arity={} slots={} frame={}B precheck_vectors={} ssa_blake3={}",
        out.fn_name, out.arity, out.num_slots, out.frame_bytes, out.precheck_vectors_run, out.ssa_blake3
    );
    Ok(())
}

fn cmd_lift(src_path: &Path, out_path: Option<&Path>) -> Result<(), String> {
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let (out, lang) = noble_rust_to_nssa::lift_source_to_nssa(&src)
        .map_err(|e| format!("lift failed: {e}"))?;
    if let Some(p) = out_path {
        write_file_checked(p, &out.nssa_source)?;
    } else {
        print!("{}", out.nssa_source);
    }
    eprintln!(
        "[noble-rust-to-nssa LIFT OK] lang={lang} fn={} arity={} slots={} frame={}B requires={} ensures={} inv={} ssa_blake3={}",
        out.fn_name,
        out.arity,
        out.num_slots,
        out.frame_bytes,
        out.contracts.requires.len(),
        out.contracts.post.len(),
        out.contracts.inv.len(),
        out.ssa_blake3
    );
    Ok(())
}

fn cmd_check(src_path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let (out, lang) = noble_rust_to_nssa::lift_source_to_nssa(&src)
        .map_err(|e| format!("check failed: {e}"))?;
    println!(
        "[noble-rust-to-nssa CHECK OK] lang={lang} fn={} pre={} requires={} post={} inv={} ct={} vectors={} ssa_blake3={} (trust_role=untrusted_authoring_preflight, execution_admitted=false)",
        out.fn_name,
        out.contracts.pre.len(),
        out.contracts.requires.len(),
        out.contracts.post.len(),
        out.contracts.inv.len(),
        out.contracts.ct.is_some(),
        out.precheck_vectors_run,
        out.ssa_blake3,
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
        Some("transpile") => {
            let Some(src) = args.get(2) else {
                eprintln!("usage: noble-rust-to-nssa transpile <in.rs> [out.nssa]");
                process::exit(2);
            };
            cmd_transpile(Path::new(src), args.get(3).map(Path::new))
        }
        Some("lift") => {
            let Some(src) = args.get(2) else {
                eprintln!("usage: noble-rust-to-nssa lift <in.rs|in.c> [out.nssa]");
                process::exit(2);
            };
            cmd_lift(Path::new(src), args.get(3).map(Path::new))
        }
        Some("check") => {
            let Some(src) = args.get(2) else {
                eprintln!("usage: noble-rust-to-nssa check <in.rs|in.c>");
                process::exit(2);
            };
            cmd_check(Path::new(src))
        }
        Some("eval-json") => cmd_eval_json(args.get(2).map(Path::new)),
        _ => {
            eprintln!("usage: noble-rust-to-nssa <gen-all [repo_root] | dump-gates | transpile <in.rs> [out.nssa] | lift <in.rs|in.c> [out.nssa] | check <in.rs|in.c> | eval-json [req.json]>");
            process::exit(2);
        }
    };
    if let Err(e) = res {
        eprintln!("ERROR: {e}");
        process::exit(1);
    }
}
