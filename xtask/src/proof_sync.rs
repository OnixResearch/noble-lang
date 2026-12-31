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

use crate::util::{parse_no_args_help, repo_root};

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

/// Cryptographic binding between an x86_64/AVX2/AVX-512/SWAR Rust emitter and
/// its embedded machine-byte array inside the Lean 4.35 byte-level proof.
pub struct EmbeddedByteProofPin {
    pub label: &'static str,
    pub emitter_rel: &'static str,
    pub emitter_blake3: &'static str,
    pub lean_rel: &'static str,
    pub lean_marker: &'static str,
    pub expected_len: usize,
    pub expected_blake3: &'static str,
}

pub const EMBEDDED_BYTE_PROOF_PINS: &[EmbeddedByteProofPin] = &[
    EmbeddedByteProofPin {
        label: "literal_find_avx2",
        emitter_rel: "crates/noble-lower/src/literal_find_avx2.rs",
        emitter_blake3: "732681daf02d58a2ff162dd82aa4e141e7416e8f46e4b0500aeb86ef27e4e168",
        lean_rel: "verification/gpu-lower/proofs/NobleLiteralFindAvx2ByteProof.lean",
        lean_marker: "def literalFindAvx2Bytes : List UInt8 :=",
        expected_len: 412,
        expected_blake3: "9b4f325f81efc1088b9c385e41b51e9e9bdf28584bf36d511d89e9fed41f8886",
    },
    EmbeddedByteProofPin {
        label: "literal_find_avx512",
        emitter_rel: "crates/noble-lower/src/literal_find_avx512.rs",
        emitter_blake3: "5c437b17484dda015d53043b3e136f68b024c5b28fc3d35d499e2fecf09ecd03",
        lean_rel: "verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean",
        lean_marker: "def literalFindAvx512Bytes : List UInt8 :=",
        expected_len: 947,
        expected_blake3: "58086d158917d9cf49b6f601f35a04a58a8ab431004d3ad7a2ccc90b922f7746",
    },
    EmbeddedByteProofPin {
        label: "literal_find_swar_fast",
        emitter_rel: "crates/noble-lower/src/literal_find_avx512.rs",
        emitter_blake3: "5c437b17484dda015d53043b3e136f68b024c5b28fc3d35d499e2fecf09ecd03",
        lean_rel: "verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean",
        lean_marker: "def literalFindSwarFastBytes : List UInt8 :=",
        expected_len: 658,
        expected_blake3: "d173dd3d28dfb2047cd03e5095f749a963aec9670235c479c2dbbe9283b67e1b",
    },
    EmbeddedByteProofPin {
        label: "adler32_avx512",
        emitter_rel: "crates/noble-lower/src/adler32_avx512.rs",
        emitter_blake3: "6b9ddecfb42536cf06bc043c1f4ee79823b88ae1ac7a885d44de3e12fd85bc2e",
        lean_rel: "verification/gpu-lower/proofs/NobleAdler32Avx512ByteProof.lean",
        lean_marker: "def adler32Avx512Bytes : List UInt8 :=",
        expected_len: 987,
        expected_blake3: "8cbb8504e9380a7d28aacd88880b67f00e0e41f94f6ade73890927994129dced",
    },
    EmbeddedByteProofPin {
        label: "fleet_onix_mesh_drop_x86",
        emitter_rel: "kernels/fleet/onix_mesh_drop_fsm.nssa",
        emitter_blake3: "21cb9a2ad65b24fe7c3ca2df1fadb273a0424c9ec041dbe8045bed2d08f42ef3",
        lean_rel: "verification/gpu-lower/proofs/FleetX86_64ByteProof.lean",
        lean_marker: "def meshX86Bytes : List UInt8 :=",
        expected_len: 488,
        expected_blake3: "a8497d3daab0db684a4308bf5f7d742af94dd6e2702f6e48cfc61e77e5860ae9",
    },
    EmbeddedByteProofPin {
        label: "fleet_rising_tide_gate_x86",
        emitter_rel: "kernels/fleet/rising_tide_promotion_gate.nssa",
        emitter_blake3: "ddc17e3576d96d71fcebb2fd769c712604b669df937b37d4d5ff2e76e36f06b9",
        lean_rel: "verification/gpu-lower/proofs/FleetX86_64ByteProof.lean",
        lean_marker: "def risingTideX86Bytes : List UInt8 :=",
        expected_len: 246,
        expected_blake3: "8db54e7524746e02e7081efb9c4d04a2e9abffd24c46c5591a397c39b734c819",
    },
    EmbeddedByteProofPin {
        label: "fleet_onixos_rescue_guard_x86",
        emitter_rel: "kernels/fleet/onixos_rescue_guard.nssa",
        emitter_blake3: "8f2ce1f8efc4edd52ff9a60d952c26c3fc378948c5da412cae1d548eb20e0b82",
        lean_rel: "verification/gpu-lower/proofs/FleetX86_64ByteProof.lean",
        lean_marker: "def rescueGuardX86Bytes : List UInt8 :=",
        expected_len: 363,
        expected_blake3: "99fd914fed99937237672147f2face226db5953c668bf03ceb4221a264dd64f9",
    },
    EmbeddedByteProofPin {
        label: "fleet_aspen_quorum_auth_x86",
        emitter_rel: "kernels/fleet/aspen_quorum_auth.nssa",
        emitter_blake3: "8e7cc28bd4079b7d371e6e61659c8bf813e8f512d18bf8ff450ef3e525828720",
        lean_rel: "verification/gpu-lower/proofs/FleetX86_64ByteProof.lean",
        lean_marker: "def quorumAuthX86Bytes : List UInt8 :=",
        expected_len: 807,
        expected_blake3: "75ecf959943d0a86abf06de96b795020a278a8b3dab77132147e9d3c67eb70a5",
    },
    EmbeddedByteProofPin {
        label: "fleet_mantle_seal_verify_x86",
        emitter_rel: "kernels/fleet/mantle_seal_verify.nssa",
        emitter_blake3: "b14738fbc159d096ed1bf973cdc337662b59948b765a9a3cebc18ee2fed88564",
        lean_rel: "verification/gpu-lower/proofs/FleetX86_64ByteProof.lean",
        lean_marker: "def mantleSealX86Bytes : List UInt8 :=",
        expected_len: 1523,
        expected_blake3: "283e6c706a4ad4423ac4596c9fd0eafd775f39df5afec4e521a8f709e650c426",
    },
    EmbeddedByteProofPin {
        label: "adler32_scalar_swar_x86",
        emitter_rel: "kernels/crypto/adler32_swar.nssa",
        emitter_blake3: "43c1e8032fd957e62562f0845d12e0b2fb269974fc5c0119113b6015a28b24e7",
        lean_rel: "verification/gpu-lower/proofs/NobleAdler32ScalarSwarByteProof.lean",
        lean_marker: "def adler32ScalarSwarBytes : List UInt8 :=",
        expected_len: 1183,
        expected_blake3: "027dc04f23ef1119fd3556a3971fc067ed889550f20bb4b384a8e4ee28d7ebb8",
    },
];

pub const STORE_WORLD_SUPEROPT_EMITTER_PIN: (&str, &str) = (
    "crates/noble-lower/src/store_world_superopt.rs",
    "5a3b091a7898598642fd6f9db7e3166585048df616ec0fd9c3252f317307cd57",
);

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

fn scan_while(bytes: &[u8], start: usize, pred: impl Fn(u8) -> bool) -> usize {
    bytes[start..]
        .iter()
        .position(|&b| !pred(b))
        .map_or(bytes.len(), |off| start + off)
}

fn parse_lean_byte_list(text: &str, marker: &str, label: &str) -> Result<Vec<u8>, String> {
    let start = text
        .find(marker)
        .ok_or_else(|| format!("E_PROOF_SYNC_DRIFT: `{label}` missing marker `{marker}`"))?;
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
            b'-' if i + 1 < bytes.len() && bytes[i + 1] == b'-' => {
                i = scan_while(bytes, i + 2, |b| b != b'\n');
            }
            b'[' => {
                depth += 1;
                i += 1;
            }
            b']' => {
                depth -= 1;
                i += 1;
            }
            b'0' if i + 2 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') => {
                let j = scan_while(bytes, i + 2, |b| b.is_ascii_hexdigit());
                let hex_str = &body[i + 2..j];
                let val = u8::from_str_radix(hex_str, 16).map_err(|e| {
                    format!("E_PROOF_SYNC_DRIFT: `{label}` invalid hex byte `0x{hex_str}`: {e}")
                })?;
                out.push(val);
                i = j;
            }
            b'0'..=b'9' => {
                let j = scan_while(bytes, i, |b| b.is_ascii_digit());
                let dec_str = &body[i..j];
                let val = dec_str.parse::<u8>().map_err(|e| {
                    format!("E_PROOF_SYNC_DRIFT: `{label}` invalid decimal byte `{dec_str}`: {e}")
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

fn parse_lean_byte_list_or_concat(
    text: &str,
    marker: &str,
    label: &str,
) -> Result<Vec<u8>, String> {
    let start = text
        .find(marker)
        .ok_or_else(|| format!("E_PROOF_SYNC_DRIFT: `{label}` missing marker `{marker}`"))?;
    let rest = text[start + marker.len()..].trim_start();
    if rest.starts_with('[') {
        return parse_lean_byte_list(text, marker, label);
    }
    // Parse chunked `ident_c0 ++ ident_c1 ++ ...` concatenation until blank line or next top-level decl.
    let mut expr = String::new();
    for line in rest.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty()
            || trimmed.starts_with("--")
            || trimmed.starts_with("/-")
            || trimmed.starts_with("def ")
            || trimmed.starts_with("private ")
            || trimmed.starts_with("theorem ")
            || trimmed.starts_with("end ")
        {
            break;
        }
        expr.push(' ');
        expr.push_str(trimmed);
    }
    let mut out = Vec::new();
    let mut chunk_count = 0usize;
    for raw_ident in expr.split("++") {
        let ident = raw_ident.trim();
        if ident.is_empty() {
            continue;
        }
        let chunk_marker = format!("def {ident} : List UInt8 :=");
        let mut chunk = parse_lean_byte_list(text, &chunk_marker, label)?;
        out.append(&mut chunk);
        chunk_count += 1;
    }
    if chunk_count == 0 || out.is_empty() {
        return Err(format!(
            "E_PROOF_SYNC_DRIFT: `{label}` empty chunked byte list after `{marker}`"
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

fn check_file_contains_all(
    root: &Path,
    rel: &str,
    needles: &[&str],
    checked: &mut u32,
    failures: &mut Vec<String>,
) {
    *checked = checked.saturating_add(1);
    match read_text(root, rel) {
        Ok(t) => {
            for &needle in needles {
                require_contains(&t, rel, needle, failures);
            }
        }
        Err(e) => failures.push(e),
    }
}

fn check_lean_byte_list_pin(
    lean_src: &str,
    rel: &str,
    marker: &str,
    label: &str,
    expected_len: usize,
    expected_blake3: &str,
    failures: &mut Vec<String>,
) -> usize {
    match parse_lean_byte_list(lean_src, marker, label) {
        Ok(b) => {
            let h = blake3::hash(&b).to_hex().to_string();
            if b.len() != expected_len || h != expected_blake3 {
                failures.push(format!(
                    "E_PROOF_SYNC_DRIFT: `{rel}` {label} len={} blake3={h} != expected len={expected_len} blake3={expected_blake3}",
                    b.len()
                ));
            }
            b.len()
        }
        Err(e) => {
            failures.push(e);
            0
        }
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
            http1_len = check_lean_byte_list_pin(
                &parser_lean,
                parser_lean_rel,
                "def http1ShippedBytes : List UInt8 :=",
                "http1ShippedBytes",
                HTTP1_SHIPPED_LEN,
                HTTP1_SHIPPED_BLAKE3,
                &mut failures,
            );
            dns_len = check_lean_byte_list_pin(
                &parser_lean,
                parser_lean_rel,
                "def dnsShippedBytes : List UInt8 :=",
                "dnsShippedBytes",
                DNS_SHIPPED_LEN,
                DNS_SHIPPED_BLAKE3,
                &mut failures,
            );
        }
        Err(e) => failures.push(e),
    }

    // 3. Downstream full-parser Lean importers + route ledger + Rust gate pins
    let exec_http = format!("| .http => {HTTP1_SHIPPED_STACK}");
    let exec_dns = format!("| .dns => {DNS_SHIPPED_STACK}");
    check_file_contains_all(
        root,
        "verification/gpu-lower/proofs/NobleFullParserExecution.lean",
        &[&exec_http, &exec_dns],
        &mut checked,
        &mut failures,
    );

    let reloc_http_len = format!("ShippedParserKind.http1.bytes.length = {HTTP1_SHIPPED_LEN}");
    let reloc_dns_len = format!("ShippedParserKind.dns.bytes.length = {DNS_SHIPPED_LEN}");
    let reloc_http_stack = format!("| .http1 => {HTTP1_SHIPPED_STACK}");
    let reloc_dns_stack = format!("| .dns   => {DNS_SHIPPED_STACK}");
    check_file_contains_all(
        root,
        "verification/gpu-lower/proofs/NobleFullParserShippedReloc.lean",
        &[
            &reloc_http_len,
            &reloc_dns_len,
            &reloc_http_stack,
            &reloc_dns_stack,
        ],
        &mut checked,
        &mut failures,
    );

    let route_rel = "verification/pcc-route-coverage.json";
    checked = checked.saturating_add(1);
    match read_text(root, route_rel).and_then(|s| {
        serde_json::from_str::<Value>(&s)
            .map_err(|e| format!("E_PROOF_SYNC_DRIFT: `{route_rel}` JSON parse failed: {e}"))
    }) {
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

    let fpr_text_len = format!("text_len: {HTTP1_SHIPPED_LEN}");
    let fpr_stack_bound = format!("stack_bound: {HTTP1_SHIPPED_STACK}");
    check_file_contains_all(
        root,
        "crates/noble-ci-gates/src/full_parser_refinement.rs",
        &[
            HTTP1_SHIPPED_BLAKE3,
            DNS_SHIPPED_BLAKE3,
            &fpr_text_len,
            &fpr_stack_bound,
        ],
        &mut checked,
        &mut failures,
    );

    // 4. Composed R5-HW PVH root bytes embedded in `NobleComposedNvmeAuthE2E.lean`
    let composed_rel = "verification/gpu-lower/proofs/NobleComposedNvmeAuthE2E.lean";
    let mut composed_root_len = 0usize;
    checked = checked.saturating_add(1);
    match read_text(root, composed_rel) {
        Ok(composed_lean) => {
            let mut full_bytes: Vec<u8> = Vec::with_capacity(COMPOSED_ROOT_LEN);
            let mut chunk_ok = true;
            for part in 0..9usize {
                let marker = format!(
                    "private def osStepRootNvmeAuthImageChunks_p{part} : List (List UInt8) :="
                );
                match parse_lean_byte_list(
                    &composed_lean,
                    &marker,
                    &format!("osStepRootNvmeAuthImageChunks_p{part}"),
                ) {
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
    for (rel, needles) in [
        (
            "verification/gpu-lower/proofs/NobleNvmeQueueReflectiveSem.lean",
            &[
                "p_child1_bytes_len : childBytesChunks_1.flatten.length = 3088",
                "realCapArenaCallee.contract.calleeStackBytes = 728",
                "hasBytesAt linkedBytes 6640 childBytesChunks_2.flatten",
                "hasBytesAt linkedBytes 10720 candNvmeBytes",
            ][..],
        ),
        (
            "crates/noble-ci-gates/src/verify_release_claims.rs",
            &[
                COMPOSED_ROOT_BLAKE3,
                "COMPOSED_ROOT_PROVEN_BODY_UNION: u64 = 14218",
                "COMPOSED_ROOT_PADDING_BYTES: u64 = 25",
            ][..],
        ),
        (
            "docs/vault/06-generated-release-claim-ledger.adoc",
            &[
                "6dcded02f24aa083a1ee3c59bc98e6da4789bcc9a8536dcd988ea4d85af20478",
                "69756a2bf71044c9",
            ][..],
        ),
    ] {
        check_file_contains_all(root, rel, needles, &mut checked, &mut failures);
    }

    // 6. Flagship embedded-byte SIMD/SWAR/Fleet Lean proofs bound to sources & emitters
    checked = checked.saturating_add(1);
    let (sw_rel, sw_expected) = STORE_WORLD_SUPEROPT_EMITTER_PIN;
    match hash_file_blake3(root, sw_rel) {
        Ok(actual) if actual == sw_expected => {}
        Ok(actual) => failures.push(format!(
            "E_PROOF_SYNC_DRIFT: `{sw_rel}` BLAKE3 `{actual}` != pinned `{sw_expected}` (re-prove StoreWorld byte proofs & update pins)"
        )),
        Err(e) => failures.push(e),
    }
    for pin in EMBEDDED_BYTE_PROOF_PINS {
        checked = checked.saturating_add(2);
        match hash_file_blake3(root, pin.emitter_rel) {
            Ok(actual) if actual == pin.emitter_blake3 => {}
            Ok(actual) => failures.push(format!(
                "E_PROOF_SYNC_DRIFT: `{}` emitter `{}` BLAKE3 `{actual}` != pinned `{}` (re-prove `{}` & update pins)",
                pin.label, pin.emitter_rel, pin.emitter_blake3, pin.lean_rel
            )),
            Err(e) => failures.push(e),
        }
        match read_text(root, pin.lean_rel) {
            Ok(lean_src) => {
                match parse_lean_byte_list_or_concat(&lean_src, pin.lean_marker, pin.label) {
                    Ok(b) => {
                        let h = blake3::hash(&b).to_hex().to_string();
                        if b.len() != pin.expected_len || h != pin.expected_blake3 {
                            failures.push(format!(
                                "E_PROOF_SYNC_DRIFT: `{}` in `{}` len={} blake3={h} != expected len={} blake3={}",
                                pin.label, pin.lean_rel, b.len(), pin.expected_len, pin.expected_blake3
                            ));
                        }
                    }
                    Err(e) => failures.push(e),
                }
            }
            Err(e) => failures.push(e),
        }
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
    if parse_no_args_help(
        args,
        "check-proof-sync",
        "Usage: cargo xtask check-proof-sync\n\nFast (<50 ms) cross-file cryptographic proof-sync gate verifying .nssa sources, embedded Lean shipped bytes, downstream Lean importers, route coverage, and release claim ledgers agree bit-for-bit.",
    )? {
        return Ok(());
    }
    let root = repo_root()?;
    let summary = check_proof_sync_gate(&root)?;
    println!(
        "[PROOF-SYNC PASS] {} invariants verified (http1={} B, dns={} B, r5_composed={} B)",
        summary.checked_invariants, summary.http1_len, summary.dns_len, summary.composed_root_len,
    );
    Ok(())
}
