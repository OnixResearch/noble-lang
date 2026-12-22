#![forbid(unsafe_code)]
//! Fast (<50 ms) Shift-Left Proof-Sync Drift Gate (`cargo xtask check-proof-sync`,
//! Gate 20/20 of `check-tcb-hygiene`, Step 5/5 of `dev-check`).
//!
//! Makes proof-to-code drift impossible to land silently on `main` by cross-checking
//! cryptographic BLAKE3 digests, lengths, stack bounds, and child offsets across:
//!   1. Shipped `.nssa` parser & composed OS kernel sources (`kernels/parse/*.nssa`,
//!      `kernels/os/*.nssa`).
//!   2. Embedded machine-byte arrays inside Lean 4.35 proofs (`NobleFullParserRefinement.lean`,
//!      `NobleComposedNvmeAuthE2E.lean`) and downstream Lean importers
//!      (`NobleFullParserExecution.lean`, `NobleFullParserShippedReloc.lean`,
//!      `NobleNvmeQueueReflectiveSem.lean`).
//!   3. Committed route/release-claim ledgers (`verification/pcc-route-coverage.json`,
//!      `crates/noble-ci-gates/src/full_parser_refinement.rs`,
//!      `crates/noble-ci-gates/src/verify_release_claims.rs`,
//!      `docs/vault/06-generated-release-claim-ledger.adoc`).

use std::fs;
use std::path::Path;

use serde_json::Value;

use crate::util::repo_root;

pub const HTTP1_NSSA_REL: &str = "kernels/parse/http1_req_parse.nssa";
pub const HTTP1_NSSA_RAW_BLAKE3: &str =
    "9054b92fedcdf26e0e1ca4a5ca45df14e87e9f2cbb03cf3d95bcf4a51074a6d6";
pub const HTTP1_SHIPPED_LEN: usize = 2831;
pub const HTTP1_SHIPPED_STACK: usize = 256;
pub const HTTP1_SHIPPED_BLAKE3: &str =
    "d0129ac81574e511da15d3d80d3707b649aa6a29357f7c8df74548b0a67a0401";

pub const DNS_NSSA_REL: &str = "kernels/parse/dns_wire_parse.nssa";
pub const DNS_NSSA_RAW_BLAKE3: &str =
    "4f54df00a7c5b9b992c3c9aad342667e9c6557be5bf0193977024b97d32dc885";
pub const DNS_SHIPPED_LEN: usize = 1180;
pub const DNS_SHIPPED_STACK: usize = 160;
pub const DNS_SHIPPED_BLAKE3: &str =
    "87b56ab54a6326fa94b6e97c8639d542841677f93ef4aaf79c281d447df37448";

pub const COMPOSED_OS_NSSA_PINS: &[(&str, &str)] = &[
    (
        "kernels/os/os_cap_arena.nssa",
        "42d7610d819fee25de629c3a080872ea8f024d357cc6f14a1578760439b8c749",
    ),
    (
        "kernels/os/os_nvme_queue.nssa",
        "14d2d07aec763a85e7aa0cf1b4a1b694c1dd519ce7282d56ed76892847b50d9a",
    ),
    (
        "kernels/os/os_gpu_compositor.nssa",
        "f644b00bd0a2dd7bd0fd767f6a8ce9be0d9956ea38e5099df0c1ed95b8bec375",
    ),
    (
        "kernels/os/os_blake3_auth.nssa",
        "6c276702de4142d8e0e2be4320b91ef8cfc7429b9a8156de25c8c3c17a90d4bf",
    ),
];

pub const COMPOSED_ROOT_LEN: usize = 14243;
pub const COMPOSED_ROOT_BLAKE3: &str =
    "32f846674d7f7cf69585648007dcac0704216280068030b1e709b6e7c8350a7e";

/// Summary returned on successful proof-sync verification (ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofSyncSummary {
    pub checked_invariants: u32,
    pub http1_len: usize,
    pub dns_len: usize,
    pub composed_root_len: usize,
}

fn read_text(root: &Path, rel: &str) -> Result<String, String> {
    fs::read_to_string(root.join(rel))
        .map_err(|e| format!("E_PROOF_SYNC_DRIFT: failed to read `{rel}`: {e}"))
}

fn hash_file_blake3(root: &Path, rel: &str) -> Result<String, String> {
    let bytes = fs::read(root.join(rel))
        .map_err(|e| format!("E_PROOF_SYNC_DRIFT: failed to read `{rel}`: {e}"))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

fn parse_lean_hex_byte_list(text: &str, marker: &str, label: &str) -> Result<Vec<u8>, String> {
    let start = text.find(marker).ok_or_else(|| {
        format!("E_PROOF_SYNC_DRIFT: `{label}` missing marker `{marker}`")
    })?;
    let rest = &text[start + marker.len()..];
    let open = rest
        .find('[')
        .ok_or_else(|| format!("E_PROOF_SYNC_DRIFT: `{label}` missing `[` after `{marker}`"))?;
    let body = &rest[open + 1..];
    let mut out = Vec::new();
    let mut depth = 1usize;
    let mut i = 0usize;
    let bytes = body.as_bytes();
    while i < bytes.len() && depth > 0 {
        match bytes[i] {
            b'[' => {
                depth += 1;
                i += 1;
            }
            b']' => {
                depth -= 1;
                i += 1;
            }
            b'0' if i + 3 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') => {
                let mut j = i + 2;
                while j < bytes.len() && bytes[j].is_ascii_hexdigit() {
                    j += 1;
                }
                let hex_str = &body[i + 2..j];
                let val = u8::from_str_radix(hex_str, 16).map_err(|e| {
                    format!("E_PROOF_SYNC_DRIFT: `{label}` invalid hex byte `0x{hex_str}`: {e}")
                })?;
                out.push(val);
                i = j;
            }
            _ => {
                i += 1;
            }
        }
    }
    if depth != 0 || out.is_empty() {
        return Err(format!(
            "E_PROOF_SYNC_DRIFT: `{label}` unterminated or empty byte list after `{marker}`"
        ));
    }
    Ok(out)
}

fn require_contains(text: &str, rel: &str, needle: &str, failures: &mut Vec<String>) {
    if !text.contains(needle) {
        failures.push(format!(
            "E_PROOF_SYNC_DRIFT: `{rel}` missing pinned invariant `{needle}`"
        ));
    }
}

/// Verify all cross-file proof-to-code invariants against `root` in `<50 ms`.
pub fn check_proof_sync_gate(root: &Path) -> Result<ProofSyncSummary, String> {
    let mut failures: Vec<String> = Vec::new();
    let mut checked: u32 = 0;

    // 1. Live `.nssa` source hashes (parsers + composed OS kernels)
    for (rel, expected) in [
        (HTTP1_NSSA_REL, HTTP1_NSSA_RAW_BLAKE3),
        (DNS_NSSA_REL, DNS_NSSA_RAW_BLAKE3),
    ]
    .into_iter()
    .chain(COMPOSED_OS_NSSA_PINS.iter().copied())
    {
        checked = checked.saturating_add(1);
        match hash_file_blake3(root, rel) {
            Ok(actual) if actual == expected => {}
            Ok(actual) => failures.push(format!(
                "E_PROOF_SYNC_DRIFT: `{rel}` raw BLAKE3 `{actual}` != pinned `{expected}` (re-prove Lean artifacts & update pins)"
            )),
            Err(e) => failures.push(e),
        }
    }

    // 2. Full-parser shipped bytes embedded in `NobleFullParserRefinement.lean`
    let parser_lean_rel = "verification/gpu-lower/proofs/NobleFullParserRefinement.lean";
    let mut http1_len = 0usize;
    let mut dns_len = 0usize;
    match read_text(root, parser_lean_rel) {
        Ok(parser_lean) => {
            checked = checked.saturating_add(2);
            match parse_lean_hex_byte_list(
                &parser_lean,
                "def http1ShippedBytes : List UInt8 :=",
                "http1ShippedBytes",
            ) {
                Ok(b) => {
                    http1_len = b.len();
                    let h = blake3::hash(&b).to_hex().to_string();
                    if b.len() != HTTP1_SHIPPED_LEN || h != HTTP1_SHIPPED_BLAKE3 {
                        failures.push(format!(
                            "E_PROOF_SYNC_DRIFT: `{parser_lean_rel}` http1ShippedBytes len={} blake3={h} != expected len={HTTP1_SHIPPED_LEN} blake3={HTTP1_SHIPPED_BLAKE3}",
                            b.len()
                        ));
                    }
                }
                Err(e) => failures.push(e),
            }
            match parse_lean_hex_byte_list(
                &parser_lean,
                "def dnsShippedBytes : List UInt8 :=",
                "dnsShippedBytes",
            ) {
                Ok(b) => {
                    dns_len = b.len();
                    let h = blake3::hash(&b).to_hex().to_string();
                    if b.len() != DNS_SHIPPED_LEN || h != DNS_SHIPPED_BLAKE3 {
                        failures.push(format!(
                            "E_PROOF_SYNC_DRIFT: `{parser_lean_rel}` dnsShippedBytes len={} blake3={h} != expected len={DNS_SHIPPED_LEN} blake3={DNS_SHIPPED_BLAKE3}",
                            b.len()
                        ));
                    }
                }
                Err(e) => failures.push(e),
            }
        }
        Err(e) => failures.push(e),
    }

    // 3. Downstream full-parser Lean importers + route ledger + Rust gate pins
    let exec_rel = "verification/gpu-lower/proofs/NobleFullParserExecution.lean";
    checked = checked.saturating_add(1);
    match read_text(root, exec_rel) {
        Ok(t) => {
            require_contains(&t, exec_rel, &format!("| .http => {HTTP1_SHIPPED_STACK}"), &mut failures);
            require_contains(&t, exec_rel, &format!("| .dns => {DNS_SHIPPED_STACK}"), &mut failures);
        }
        Err(e) => failures.push(e),
    }

    let reloc_rel = "verification/gpu-lower/proofs/NobleFullParserShippedReloc.lean";
    checked = checked.saturating_add(1);
    match read_text(root, reloc_rel) {
        Ok(t) => {
            require_contains(
                &t,
                reloc_rel,
                &format!("ShippedParserKind.http1.bytes.length = {HTTP1_SHIPPED_LEN}"),
                &mut failures,
            );
            require_contains(
                &t,
                reloc_rel,
                &format!("ShippedParserKind.dns.bytes.length = {DNS_SHIPPED_LEN}"),
                &mut failures,
            );
            require_contains(&t, reloc_rel, &format!("| .http1 => {HTTP1_SHIPPED_STACK}"), &mut failures);
            require_contains(&t, reloc_rel, &format!("| .dns   => {DNS_SHIPPED_STACK}"), &mut failures);
        }
        Err(e) => failures.push(e),
    }

    let route_rel = "verification/pcc-route-coverage.json";
    checked = checked.saturating_add(1);
    match read_text(root, route_rel)
        .and_then(|s| serde_json::from_str::<Value>(&s).map_err(|e| format!("E_PROOF_SYNC_DRIFT: `{route_rel}` JSON parse failed: {e}")))
    {
        Ok(v) => {
            let http1_text = v
                .pointer("/kernels/kernels~1parse~1http1_req_parse.nssa/regalloc_leaf/text_len")
                .and_then(Value::as_u64);
            let dns_text = v
                .pointer("/kernels/kernels~1parse~1dns_wire_parse.nssa/regalloc_leaf/text_len")
                .and_then(Value::as_u64);
            if http1_text != Some(HTTP1_SHIPPED_LEN as u64) {
                failures.push(format!(
                    "E_PROOF_SYNC_DRIFT: `{route_rel}` http1 regalloc_leaf text_len={http1_text:?} != {HTTP1_SHIPPED_LEN}"
                ));
            }
            if dns_text != Some(DNS_SHIPPED_LEN as u64) {
                failures.push(format!(
                    "E_PROOF_SYNC_DRIFT: `{route_rel}` dns regalloc_leaf text_len={dns_text:?} != {DNS_SHIPPED_LEN}"
                ));
            }
        }
        Err(e) => failures.push(e),
    }

    let fpr_rel = "crates/noble-ci-gates/src/full_parser_refinement.rs";
    checked = checked.saturating_add(1);
    match read_text(root, fpr_rel) {
        Ok(t) => {
            require_contains(&t, fpr_rel, HTTP1_SHIPPED_BLAKE3, &mut failures);
            require_contains(&t, fpr_rel, DNS_SHIPPED_BLAKE3, &mut failures);
            require_contains(&t, fpr_rel, &format!("text_len: {HTTP1_SHIPPED_LEN}"), &mut failures);
            require_contains(&t, fpr_rel, &format!("stack_bound: {HTTP1_SHIPPED_STACK}"), &mut failures);
        }
        Err(e) => failures.push(e),
    }

    // 4. Composed R5-HW PVH root bytes embedded in `NobleComposedNvmeAuthE2E.lean`
    let composed_rel = "verification/gpu-lower/proofs/NobleComposedNvmeAuthE2E.lean";
    let mut composed_root_len = 0usize;
    checked = checked.saturating_add(1);
    match read_text(root, composed_rel) {
        Ok(composed_lean) => {
            let mut full_bytes: Vec<u8> = Vec::with_capacity(COMPOSED_ROOT_LEN);
            let mut chunk_ok = true;
            for part in 0..9usize {
                let marker = format!("private def osStepRootNvmeAuthImageChunks_p{part} : List (List UInt8) :=");
                match parse_lean_hex_byte_list(&composed_lean, &marker, &format!("osStepRootNvmeAuthImageChunks_p{part}")) {
                    Ok(mut chunk) => full_bytes.append(&mut chunk),
                    Err(e) => {
                        failures.push(e);
                        chunk_ok = false;
                    }
                }
            }
            if chunk_ok {
                composed_root_len = full_bytes.len();
                let h = blake3::hash(&full_bytes).to_hex().to_string();
                if full_bytes.len() != COMPOSED_ROOT_LEN || h != COMPOSED_ROOT_BLAKE3 {
                    failures.push(format!(
                        "E_PROOF_SYNC_DRIFT: `{composed_rel}` osStepRootNvmeAuthImageChunks len={} blake3={h} != expected len={COMPOSED_ROOT_LEN} blake3={COMPOSED_ROOT_BLAKE3}",
                        full_bytes.len()
                    ));
                }
            }
        }
        Err(e) => failures.push(e),
    }

    // 5. Downstream composed importers + release-claims gate + vault claim ledger
    let refl_rel = "verification/gpu-lower/proofs/NobleNvmeQueueReflectiveSem.lean";
    checked = checked.saturating_add(1);
    match read_text(root, refl_rel) {
        Ok(t) => {
            require_contains(&t, refl_rel, "p_child1_bytes_len : childBytesChunks_1.flatten.length = 3088", &mut failures);
            require_contains(&t, refl_rel, "realCapArenaCallee.contract.calleeStackBytes = 728", &mut failures);
            require_contains(&t, refl_rel, "hasBytesAt linkedBytes 6640 childBytesChunks_2.flatten", &mut failures);
            require_contains(&t, refl_rel, "hasBytesAt linkedBytes 10720 candNvmeBytes", &mut failures);
        }
        Err(e) => failures.push(e),
    }

    let claims_rel = "crates/noble-ci-gates/src/verify_release_claims.rs";
    checked = checked.saturating_add(1);
    match read_text(root, claims_rel) {
        Ok(t) => {
            require_contains(&t, claims_rel, COMPOSED_ROOT_BLAKE3, &mut failures);
            require_contains(&t, claims_rel, "COMPOSED_ROOT_PROVEN_BODY_UNION: u64 = 14218", &mut failures);
            require_contains(&t, claims_rel, "COMPOSED_ROOT_PADDING_BYTES: u64 = 25", &mut failures);
        }
        Err(e) => failures.push(e),
    }

    let ledger_rel = "docs/vault/06-generated-release-claim-ledger.adoc";
    checked = checked.saturating_add(1);
    match read_text(root, ledger_rel) {
        Ok(t) => {
            require_contains(
                &t,
                ledger_rel,
                "6dcded02f24aa083a1ee3c59bc98e6da4789bcc9a8536dcd988ea4d85af20478",
                &mut failures,
            );
            require_contains(&t, ledger_rel, "69756a2bf71044c9", &mut failures);
        }
        Err(e) => failures.push(e),
    }

    let failed_u32 = u32::try_from(failures.len()).unwrap_or(u32::MAX);
    let passed_u32 = checked.saturating_sub(failed_u32);
    if noble_verified_cores::workflow_xtask_core::check_xtask_hygiene_and_admission_gate(
        passed_u32, checked, failed_u32, 0,
    )
    .is_err()
        || !failures.is_empty()
    {
        return Err(failures.join("\n"));
    }

    Ok(ProofSyncSummary {
        checked_invariants: checked,
        http1_len,
        dns_len,
        composed_root_len,
    })
}

pub fn run(args: &[String]) -> Result<(), String> {
    if let Some(first) = args.first() {
        if first == "-h" || first == "--help" {
            println!(
                "Usage: cargo xtask check-proof-sync\n\nFast (<50 ms) cross-file cryptographic proof-sync gate verifying .nssa sources, embedded Lean shipped bytes, downstream Lean importers, route coverage, and release claim ledgers agree bit-for-bit."
            );
            return Ok(());
        }
        return Err(format!("unknown argument `{first}` for check-proof-sync"));
    }
    let root = repo_root()?;
    let summary = check_proof_sync_gate(&root)?;
    println!(
        "[PROOF-SYNC PASS] {} invariants verified (http1={} B, dns={} B, r5_composed={} B)",
        summary.checked_invariants,
        summary.http1_len,
        summary.dns_len,
        summary.composed_root_len,
    );
    Ok(())
}
