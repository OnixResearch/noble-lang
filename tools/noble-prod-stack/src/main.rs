#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-prod-stack` (thin dumb host harness for Pure `.nssa` NobleSQLite v1
//! + PQ-Hybrid TLS 1.3 `.npkg` v3).

use std::process::ExitCode;

use noble_prod_stack::{
    build_and_verify_prod_stack_npkg_v3, compile_prod_stack_kernels, default_repo_root,
    export_prod_stack_proof_bundle_from_repo, validate_wasm_with_bun, ProdStackError,
    ProdStackLmsSigner,
};

fn run() -> Result<(), ProdStackError> {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("inspect");
    let repo_root = default_repo_root()?;

    match cmd {
        "inspect" => {
            let (sql_k, tls_k) = compile_prod_stack_kernels(&repo_root)?;
            validate_wasm_with_bun(&sql_k.wasm32_bytes)?;
            validate_wasm_with_bun(&tls_k.wasm32_bytes)?;
            let out = serde_json::json!({
                "sql_v1": {
                    "sym_name": sql_k.sym_name,
                    "ssa_blake3": sql_k.ssa_blake3,
                    "x86_text_bytes": sql_k.x86_text_bytes.len(),
                    "x86_frame_bytes": sql_k.x86_frame_bytes,
                    "x86_static_stack_bytes": sql_k.x86_static_stack_bytes,
                    "x86_raw_text_blake3": sql_k.x86_raw_text_blake3,
                    "wasm32_bytes": sql_k.wasm32_bytes.len(),
                    "wasm32_blake3": sql_k.wasm32_blake3,
                    "bun_webassembly_validate": true,
                },
                "pq_tls13": {
                    "sym_name": tls_k.sym_name,
                    "ssa_blake3": tls_k.ssa_blake3,
                    "x86_text_bytes": tls_k.x86_text_bytes.len(),
                    "x86_frame_bytes": tls_k.x86_frame_bytes,
                    "x86_static_stack_bytes": tls_k.x86_static_stack_bytes,
                    "x86_raw_text_blake3": tls_k.x86_raw_text_blake3,
                    "wasm32_bytes": tls_k.wasm32_bytes.len(),
                    "wasm32_blake3": tls_k.wasm32_blake3,
                    "bun_webassembly_validate": true,
                }
            });
            let json = serde_json::to_string_pretty(&out)
                .map_err(|e| ProdStackError::Io(format!("json encode: {e}")))?;
            println!("{json}");
            Ok(())
        }
        "verify-npkg" => {
            let bundle = export_prod_stack_proof_bundle_from_repo(&repo_root)?;
            let signer = ProdStackLmsSigner::deterministic_harness_signer();
            let verified = build_and_verify_prod_stack_npkg_v3(&repo_root, &bundle, &signer)?;
            let summary = verified.summary();
            let json = serde_json::to_string_pretty(&summary)
                .map_err(|e| ProdStackError::Io(format!("json encode: {e}")))?;
            println!("{json}");
            Ok(())
        }
        other => Err(ProdStackError::Protocol(format!(
            "unknown command `{other}` (expected `inspect` or `verify-npkg`)"
        ))),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("noble-prod-stack error: {e}");
            ExitCode::FAILURE
        }
    }
}
