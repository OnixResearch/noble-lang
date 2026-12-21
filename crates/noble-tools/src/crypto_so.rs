//! Deterministic `libnoble_crypto.npkg` / `libnoble_crypto.so` Builder, Lean Byte & Stack
//! Extractor, ELF64 Auditor, Smoke Verifier, and Iroh Hot-Swap Runner (`crypto-so`).
//!
//! Direct Rust port of `tools/noble-crypto-so/{build-so,verify-and-smoke,iroh-bundle-hotswap}.mjs`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{json, Value};

use crate::evidence_transport::{
    assert_authenticated_unreplayed_verdict, assert_statement_checked_unadmitted_verdict,
    build_boundary_package_envelope_v2, build_spec_pins_manifest, load_transport_evidence,
    ExpectedVerdict, OptionalBoundaryEvidence, AUTHENTICATED_BYTES_TIER,
};
use crate::lms_signer::{decode_hex, TestLmsSigner};

const SHA3_SPONGE_ABSORB_PAD_NSSA: &str = "@pre writable_const 0 200
@pre writable_const 1 136
fn sha3_sponge_absorb_pad_exec(buf.u8 %state, buf.u8 %blk, %mode: i64, %pad_pos: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %c17 = const 17
  %c135 = const 135
  %c136 = const 136
  %dom_sha3 = const 0x06
  %dom_shake = const 0x1f
  %pad_end = const 0x80

  %is_sha3 = i64.eq %mode, %c0
  %is_shake = i64.eq %mode, %c1
  %mode_ok = i64.or %is_sha3, %is_shake
  %pos_ok = i64.ule %pad_pos, %c136
  %ok = i64.and %mode_ok, %pos_ok

  let mut %rc = -22
  let mut %dom = 0x06
  if %is_shake {
    %dom = copy %dom_shake
  } else {
  }

  if %ok {
    for %i in 0..%c17 {
      %off = i64.mul %i, %c8
      %s_lane = buf.load.u64 %state, %off
      %b_lane = buf.load.u64 %blk, %off
      %x_lane = i64.xor %s_lane, %b_lane
      buf.store.u64 %state, %off, %x_lane
    }
    %do_pad = i64.ult %pad_pos, %c136
    if %do_pad {
      %sb0 = buf.load.u8 %state, %pad_pos
      %sb1 = i64.xor %sb0, %dom
      buf.store.u8 %state, %pad_pos, %sb1

      %eb0 = buf.load.u8 %state, %c135
      %eb1 = i64.xor %eb0, %pad_end
      buf.store.u8 %state, %c135, %eb1
    } else {
    }
    %rc = copy %c136
  } else {
  }

  ret %rc
}
";

const AEAD_SEAL_COMPOSED_NSSA: &str = "-- Whole-protocol RFC 8439 §2.8 AEAD ChaCha20-Poly1305 Seal (arbitrary-length streaming, aad_len < 2^61, pt_len < 2^61)
-- Composes call rel32 -> noble_chacha20_block (block-0 OTK + multi-block XOR stream) + radix-2^26 Poly1305 MAC.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean + NobleStreamingLoopSem.lean.
fn noble_aead_chacha20_poly1305_seal(buf.u8 %ctx, buf.u8 %io, %aad_len: i64, %pt_len: i64) -> i64
";

const AEAD_OPEN_COMPOSED_NSSA: &str = "-- Whole-protocol RFC 8439 §2.8 AEAD ChaCha20-Poly1305 Open (verify-then-decrypt + full-length zero-wipe on tamper)
-- Composes call rel32 -> noble_chacha20_block + noble_rfc8439_ct_verify + radix-2^26 Poly1305 MAC.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean + NobleStreamingLoopSem.lean.
fn noble_aead_chacha20_poly1305_open(buf.u8 %ctx, buf.u8 %io, %aad_len: i64, %ct_len: i64) -> i64
";

const MLKEM1024_CORE_PIPELINE_NSSA: &str = "-- Whole-protocol NIST FIPS 203 ML-KEM-1024 core pipeline (NTT + MultiplyNTTs + INTT + branchless +e mod 3329 + CT compare + FO select)
-- Composes 4x call rel32 -> noble_mlkem1024_ntt + 1x call rel32 -> noble_mlkem1024_fo_select_verify.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean.
fn noble_mlkem1024_core_pipeline(buf.u8 %ctx, buf.u8 %io, %op: i64, %ct_eq: i64) -> i64
";

const MLDSA87_VERIFY_PIPELINE_NSSA: &str = "-- Whole-protocol NIST FIPS 204 ML-DSA-87 Alg. 8 verification pipeline (NTT + MultiplyNTT + INTT + branchless -t1_2d mod q + verify gate)
-- Composes 4x call rel32 -> noble_mldsa87_ntt + 1x call rel32 -> noble_mldsa87_verify_gate.
-- Proved in verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean.
fn noble_mldsa87_verify_pipeline(buf.u8 %ctx, buf.u8 %io, %z_norm: i64, %h_count: i64) -> i64
";

pub const LINKED_PREFIX_OFFSETS: [(&str, u64); 10] = [
    ("noble_rfc8439_ct_verify", 0),
    ("noble_chacha20_block", 167),
    ("noble_mlkem1024_ntt", 701),
    ("noble_mldsa87_ntt", 2547),
    ("noble_mlkem1024_fo_select_verify", 4568),
    ("noble_mldsa87_verify_gate", 4967),
    ("noble_aead_chacha20_poly1305_seal", 5570),
    ("noble_aead_chacha20_poly1305_open", 7243),
    ("noble_mlkem1024_core_pipeline", 9072),
    ("noble_mldsa87_verify_pipeline", 9364),
];

#[derive(Clone, Copy, Debug)]
pub struct KernelSpec {
    pub symbol: &'static str,
    pub nssa_path: &'static str,
    pub nssa_inline: Option<&'static str>,
    pub lean_path: &'static str,
    pub def_name: &'static str,
    pub prog_name: &'static str,
    pub plan_name: Option<&'static str>,
    pub isa_required: &'static str,
}

pub const KERNEL_SPECS: [KernelSpec; 14] = [
    KernelSpec {
        symbol: "noble_rfc8439_ct_verify",
        nssa_path: "kernels/crypto/rfc8439_ct_verify.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
        def_name: "aeadCtVerifyRegAllocChunks",
        prog_name: "aeadCtVerifyProg",
        plan_name: Some("aeadCtVerifyRegAllocPlan"),
        isa_required: "x86_64",
    },
    KernelSpec {
        symbol: "noble_chacha20_block",
        nssa_path: "kernels/crypto/chacha20_block.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean",
        def_name: "chacha20SimdChunks",
        prog_name: "chacha20SimdProg",
        plan_name: None,
        isa_required: "x86_64+avx2+avx512f+avx512vl",
    },
    KernelSpec {
        symbol: "noble_mlkem1024_ntt",
        nssa_path: "kernels/crypto/mlkem1024_ntt_fast.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean",
        def_name: "mlkem1024NttAvx2Chunks",
        prog_name: "mlkem1024NttAvx2StaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2",
    },
    KernelSpec {
        symbol: "noble_mldsa87_ntt",
        nssa_path: "kernels/crypto/ml_dsa87_ntt_fast.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean",
        def_name: "mlDsa87NttAvx2Chunks",
        prog_name: "mlDsa87NttAvx2StaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2",
    },
    KernelSpec {
        symbol: "noble_mlkem1024_fo_select_verify",
        nssa_path: "kernels/crypto/mlkem1024_ct_select.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
        def_name: "mlkemCtSelectRegAllocChunks",
        prog_name: "mlkemCtSelectProg",
        plan_name: Some("mlkemCtSelectRegAllocPlan"),
        isa_required: "x86_64",
    },
    KernelSpec {
        symbol: "noble_mldsa87_verify_gate",
        nssa_path: "kernels/crypto/ml_dsa87_verify_gate.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
        def_name: "mlDsa87VerifyGateRegAllocChunks",
        prog_name: "mlDsa87VerifyGateProg",
        plan_name: Some("mlDsa87VerifyGateRegAllocPlan"),
        isa_required: "x86_64",
    },
    KernelSpec {
        symbol: "noble_aead_chacha20_poly1305_seal",
        nssa_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#aeadSealComposedInsts",
        nssa_inline: Some(AEAD_SEAL_COMPOSED_NSSA),
        lean_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
        def_name: "aeadSealComposedChunks",
        prog_name: "aeadSealComposedStaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2+avx512f+avx512vl",
    },
    KernelSpec {
        symbol: "noble_aead_chacha20_poly1305_open",
        nssa_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#aeadOpenComposedInsts",
        nssa_inline: Some(AEAD_OPEN_COMPOSED_NSSA),
        lean_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
        def_name: "aeadOpenComposedChunks",
        prog_name: "aeadOpenComposedStaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2+avx512f+avx512vl",
    },
    KernelSpec {
        symbol: "noble_mlkem1024_core_pipeline",
        nssa_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#mlkemCorePipelineInsts",
        nssa_inline: Some(MLKEM1024_CORE_PIPELINE_NSSA),
        lean_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
        def_name: "mlkemCorePipelineChunks",
        prog_name: "mlkemCorePipelineStaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2",
    },
    KernelSpec {
        symbol: "noble_mldsa87_verify_pipeline",
        nssa_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean#mldsaVerifyPipelineInsts",
        nssa_inline: Some(MLDSA87_VERIFY_PIPELINE_NSSA),
        lean_path: "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
        def_name: "mldsaVerifyPipelineChunks",
        prog_name: "mldsaVerifyPipelineStaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2",
    },
    KernelSpec {
        symbol: "noble_poly1305_mac",
        nssa_path: "kernels/crypto/poly1305_mac.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
        def_name: "poly1305FastChunks",
        prog_name: "poly1305FastProg",
        plan_name: None,
        isa_required: "x86_64",
    },
    KernelSpec {
        symbol: "noble_keccak_f1600",
        nssa_path: "kernels/crypto/keccak_f1600.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
        def_name: "keccakF1600FastChunks",
        prog_name: "keccakF1600FastStaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2+bmi1",
    },
    KernelSpec {
        symbol: "noble_sha3_sponge_absorb_pad",
        nssa_path: "verification/gpu-lower/proofs/NobleSha3ShakeE2E.lean#sha3AbsorbPadProg",
        nssa_inline: Some(SHA3_SPONGE_ABSORB_PAD_NSSA),
        lean_path: "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
        def_name: "sha3AbsorbPadFastChunks",
        prog_name: "sha3AbsorbPadFastStaticStackBound",
        plan_name: None,
        isa_required: "x86_64+avx2",
    },
    KernelSpec {
        symbol: "noble_blake3_compress",
        nssa_path: "kernels/crypto/blake3_compress.nssa",
        nssa_inline: None,
        lean_path: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
        def_name: "blake3CompressFastChunks",
        prog_name: "blake3CompressFastProg",
        plan_name: None,
        isa_required: "x86_64+avx2+avx512f+avx512vl",
    },
];

pub fn blake3_hex(data: &[u8]) -> String {
    blake3::hash(data).to_hex().to_string()
}

pub fn blake3_domain_parts(domain: &str, parts: &[&str]) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(domain.as_bytes());
    buf.push(0u8);
    for p in parts {
        let b = p.as_bytes();
        buf.extend_from_slice(&(b.len() as u64).to_le_bytes());
        buf.extend_from_slice(b);
        buf.push(0u8);
    }
    blake3_hex(&buf)
}

pub fn strip_lean_comments(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < n {
        if block_depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let ch = src[i..].chars().next().expect("valid utf8 boundary");
        out.push(ch);
        i += ch.len_utf8();
    }
    if block_depth != 0 {
        return Err("Unterminated Lean block comment inside chunk list".to_string());
    }
    Ok(out)
}

fn is_lean_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn extract_lean_chunks_clean(
    clean_src: &str,
    def_name: &str,
    source_label: &str,
    visited: &mut BTreeSet<String>,
) -> Result<Vec<u8>, String> {
    if !visited.insert(def_name.to_string()) {
        return Err(format!(
            "Cyclic List (List UInt8) definition '{def_name}' in {source_label}"
        ));
    }
    let marker = format!("def {def_name} : List (List UInt8) :=");
    let Some(start) = clean_src.find(&marker) else {
        return Err(format!("Could not find '{marker}' in {source_label}"));
    };
    if clean_src[start + marker.len()..].contains(&marker) {
        return Err(format!("Duplicate definition '{marker}' in {source_label}"));
    }
    let rest = clean_src[start + marker.len()..].trim_start();
    let first_ch = rest.chars().next();

    if let Some(ch) = first_ch {
        if ch.is_ascii_alphabetic() || ch == '_' {
            let first_line = rest.lines().next().unwrap_or("").trim();
            let parts: Vec<&str> = first_line
                .split("++")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect();
            if parts.is_empty() {
                return Err(format!(
                    "Empty chunk expression for '{def_name}' in {source_label}"
                ));
            }
            let mut combined = Vec::new();
            for part in parts {
                if !is_lean_ident(part) {
                    return Err(format!(
                        "Unexpected chunk reference '{part}' in '{def_name}' ({source_label})"
                    ));
                }
                let sub = extract_lean_chunks_clean(clean_src, part, source_label, visited)?;
                combined.extend_from_slice(&sub);
            }
            if combined.is_empty() {
                return Err(format!(
                    "Zero hex bytes extracted for '{def_name}' in {source_label}"
                ));
            }
            return Ok(combined);
        }
    }

    let (open_ch, close_ch) = match first_ch {
        Some('(') => ('(', ')'),
        Some('[') => ('[', ']'),
        other => {
            return Err(format!(
                "Expected '(' or '[' list start for '{def_name}' in {source_label}, got '{other:?}'"
            ));
        }
    };

    let mut depth = 0usize;
    let mut end_idx = None;
    for (idx, ch) in rest.char_indices() {
        if ch == open_ch {
            depth += 1;
        } else if ch == close_ch {
            depth -= 1;
            if depth == 0 {
                end_idx = Some(idx);
                break;
            }
        }
    }
    let Some(end_idx) = end_idx else {
        return Err(format!("Unclosed list for '{def_name}' in {source_label}"));
    };

    let expr = rest[..=end_idx].trim();
    let segments: Vec<&str> = if open_ch == '(' {
        expr[1..expr.len() - 1].split("++").map(str::trim).collect()
    } else {
        vec![expr]
    };

    let mut out_bytes = Vec::new();
    let mut chunk_count = 0usize;
    for seg in segments {
        if !seg.starts_with('[') || !seg.ends_with(']') {
            return Err(format!(
                "Malformed outer list segment in '{def_name}' ({source_label})"
            ));
        }
        let inner = seg[1..seg.len() - 1].trim();
        let bytes = inner.as_bytes();
        let mut pos = 0usize;
        while pos < bytes.len() {
            while pos < bytes.len() && (bytes[pos].is_ascii_whitespace() || bytes[pos] == b',') {
                pos += 1;
            }
            if pos >= bytes.len() {
                break;
            }
            if bytes[pos] != b'[' {
                return Err(format!(
                    "Expected inner chunk '[' at offset {pos} in '{def_name}' ({source_label})"
                ));
            }
            let Some(close_rel) = inner[pos + 1..].find(']') else {
                return Err(format!(
                    "Unclosed inner chunk '[' at offset {pos} in '{def_name}' ({source_label})"
                ));
            };
            let close = pos + 1 + close_rel;
            let chunk_body = inner[pos + 1..close].trim();
            if chunk_body.contains('[') {
                return Err(format!(
                    "Unexpected nested '[' inside chunk {chunk_count} of '{def_name}'"
                ));
            }
            if !chunk_body.is_empty() {
                for raw_tok in chunk_body.split(',') {
                    let tok = raw_tok.trim();
                    let Some(hex_digits) = tok.strip_prefix("0x") else {
                        return Err(format!(
                            "Malformed UInt8 hex literal '{tok}' in '{def_name}' chunk {chunk_count} ({source_label})"
                        ));
                    };
                    if hex_digits.is_empty()
                        || hex_digits.len() > 2
                        || !hex_digits.bytes().all(|b| b.is_ascii_hexdigit())
                    {
                        return Err(format!(
                            "Malformed UInt8 hex literal '{tok}' in '{def_name}' chunk {chunk_count} ({source_label})"
                        ));
                    }
                    let val = u8::from_str_radix(hex_digits, 16).map_err(|_| {
                        format!(
                            "Malformed UInt8 hex literal '{tok}' in '{def_name}' chunk {chunk_count} ({source_label})"
                        )
                    })?;
                    out_bytes.push(val);
                }
            }
            chunk_count += 1;
            pos = close + 1;
        }
    }

    if chunk_count == 0 || out_bytes.is_empty() {
        return Err(format!(
            "Zero hex bytes extracted for '{def_name}' in {source_label}"
        ));
    }
    Ok(out_bytes)
}

pub fn extract_lean_chunks_from_source(
    src: &str,
    def_name: &str,
    source_label: &str,
) -> Result<Vec<u8>, String> {
    let clean = strip_lean_comments(src)?;
    let mut visited = BTreeSet::new();
    extract_lean_chunks_clean(&clean, def_name, source_label, &mut visited)
}

pub fn extract_lean_chunks(lean_abs_path: &Path, def_name: &str) -> Result<Vec<u8>, String> {
    let src = fs::read_to_string(lean_abs_path)
        .map_err(|e| format!("failed reading {}: {e}", lean_abs_path.display()))?;
    extract_lean_chunks_from_source(&src, def_name, &lean_abs_path.display().to_string())
}

fn find_pattern_nats(clean_src: &str, tokens_before_nat: &[&str], after_nat: Option<&str>) -> Vec<u64> {
    // Tokenize on whitespace boundaries to match exact Lean token sequences without regex crate.
    let words: Vec<&str> = clean_src.split_whitespace().collect();
    let mut results = Vec::new();
    let m = tokens_before_nat.len();
    if words.len() <= m {
        return results;
    }
    for i in 0..=words.len() - m - 1 {
        let mut matched = true;
        for (k, &pat) in tokens_before_nat.iter().enumerate() {
            if words[i + k] != pat {
                matched = false;
                break;
            }
        }
        if !matched {
            continue;
        }
        let num_tok = words[i + m];
        if let Ok(val) = num_tok.parse::<u64>() {
            if let Some(after) = after_nat {
                let after_words: Vec<&str> = after.split_whitespace().collect();
                if i + m + after_words.len() < words.len() {
                    let ok_after = after_words
                        .iter()
                        .enumerate()
                        .all(|(k, &aw)| words[i + m + 1 + k] == aw);
                    if ok_after {
                        results.push(val);
                    }
                }
            } else {
                results.push(val);
            }
        }
    }
    results
}

pub fn extract_lean_static_stack_bound(
    lean_abs_path: &Path,
    prog_name: &str,
    plan_name: Option<&str>,
) -> Result<u64, String> {
    let raw = fs::read_to_string(lean_abs_path)
        .map_err(|e| format!("failed reading {}: {e}", lean_abs_path.display()))?;
    let clean = strip_lean_comments(&raw)?;

    let (matches, label) = if let Some(plan) = plan_name {
        (
            find_pattern_nats(
                &clean,
                &["raStaticStackBound", plan, prog_name, "[]", "="],
                Some(":= rfl"),
            ),
            format!("raStaticStackBound {plan} {prog_name} [] = N := rfl"),
        )
    } else {
        let sw = find_pattern_nats(
            &clean,
            &["swStaticStackBound", prog_name, "[]", "="],
            Some(":= rfl"),
        );
        if !sw.is_empty() {
            (sw, format!("swStaticStackBound {prog_name} [] = N := rfl"))
        } else {
            (
                find_pattern_nats(&clean, &["def", prog_name, ":", "Nat", ":="], None),
                format!("def {prog_name} : Nat := N"),
            )
        }
    };

    if matches.len() != 1 {
        return Err(format!(
            "Expected exactly 1 '{label}' in {}, found {}",
            lean_abs_path.display(),
            matches.len()
        ));
    }
    let bound = matches[0];
    if bound == 0 {
        return Err(format!(
            "Invalid static stack bound '0' for '{prog_name}' in {}",
            lean_abs_path.display()
        ));
    }
    Ok(bound)
}

pub fn elf_hash(name: &str) -> u32 {
    let mut h: u32 = 0;
    for b in name.bytes() {
        h = (h << 4).wrapping_add(u32::from(b));
        let g_bits = h & 0xf000_0000;
        if g_bits != 0 {
            h ^= g_bits >> 24;
        }
        h &= !g_bits;
    }
    h
}

fn align_up(val: usize, align: usize) -> usize {
    (val + (align - 1)) & !(align - 1)
}

#[derive(Clone, Debug)]
pub struct ElfKernelInput {
    pub symbol: String,
    pub bytes: Vec<u8>,
    pub stack_bound_bytes: u64,
}

#[derive(Clone, Debug)]
pub struct ElfSymbolLayout {
    pub symbol: String,
    pub text_offset: usize,
    pub vaddr: u64,
    pub size_bytes: usize,
    pub stack_bound_bytes: u64,
}

pub struct BuiltElf64 {
    pub elf: Vec<u8>,
    pub text_bytes: Vec<u8>,
    pub symbol_layout: Vec<ElfSymbolLayout>,
}

fn write_u16_le(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}
fn write_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}
fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}
fn write_i64_le(buf: &mut [u8], off: usize, v: i64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}
fn read_u8(buf: &[u8], off: usize) -> Result<u8, String> {
    buf.get(off)
        .copied()
        .ok_or_else(|| format!("E_ELF_OOB: u8 read at offset {off} exceeds len {}", buf.len()))
}
fn read_slice(buf: &[u8], off: usize, len: usize) -> Result<&[u8], String> {
    let end = off
        .checked_add(len)
        .ok_or_else(|| format!("E_ELF_OOB: slice overflow ({off} + {len})"))?;
    buf.get(off..end)
        .ok_or_else(|| format!("E_ELF_OOB: slice [{off}..{end}) exceeds len {}", buf.len()))
}
fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, String> {
    let s = read_slice(buf, off, 2)?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}
fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, String> {
    let s = read_slice(buf, off, 4)?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}
fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, String> {
    let s = read_slice(buf, off, 8)?;
    Ok(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}
fn read_i64_le(buf: &[u8], off: usize) -> Result<i64, String> {
    let s = read_slice(buf, off, 8)?;
    Ok(i64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn u64_to_usize_checked(v: u64, label: &str) -> Result<usize, String> {
    usize::try_from(v).map_err(|_| format!("E_ELF_OOB: {label} ({v}) overflows usize"))
}

/// Resolves a manifest-relative path strictly inside `repo_root`, rejecting absolute paths,
/// `..` traversal components, and symlinks resolving outside `repo_root`.
pub fn resolve_confined_manifest_path(repo_root: &Path, rel: &str) -> Result<PathBuf, String> {
    if rel.is_empty() {
        return Err("E_MANIFEST_PATH_TRAVERSAL: empty manifest path".to_string());
    }
    let rel_path = Path::new(rel);
    if rel_path.is_absolute() {
        return Err(format!(
            "E_MANIFEST_PATH_TRAVERSAL: absolute path `{rel}` forbidden in manifest"
        ));
    }
    for comp in rel_path.components() {
        match comp {
            std::path::Component::ParentDir
            | std::path::Component::RootDir
            | std::path::Component::Prefix(_) => {
                return Err(format!(
                    "E_MANIFEST_PATH_TRAVERSAL: path traversal component forbidden in `{rel}`"
                ));
            }
            std::path::Component::Normal(_) | std::path::Component::CurDir => {}
        }
    }
    let canon_root = fs::canonicalize(repo_root).map_err(|e| {
        format!(
            "E_MANIFEST_PATH_TRAVERSAL: failed canonicalizing repo_root `{}`: {e}",
            repo_root.display()
        )
    })?;
    let joined = repo_root.join(rel_path);
    let canon_target = fs::canonicalize(&joined).map_err(|e| {
        format!(
            "E_MANIFEST_PATH_TRAVERSAL: failed canonicalizing `{}`: {e}",
            joined.display()
        )
    })?;
    if !canon_target.starts_with(&canon_root) {
        return Err(format!(
            "E_MANIFEST_PATH_TRAVERSAL: `{rel}` escapes repo_root `{}`",
            canon_root.display()
        ));
    }
    Ok(canon_target)
}

pub fn build_elf64_shared_object(
    kernels: &[ElfKernelInput],
    e_machine: u16,
) -> Result<BuiltElf64, String> {
    if kernels.is_empty() {
        return Err("build_elf64_shared_object requires at least 1 kernel".to_string());
    }
    let mut seen = BTreeSet::new();
    for k in kernels {
        if k.symbol.is_empty() {
            return Err("Kernel missing valid symbol name".to_string());
        }
        if !seen.insert(k.symbol.as_str()) {
            return Err(format!("Duplicate exported symbol '{}'", k.symbol));
        }
        if k.bytes.is_empty() {
            return Err(format!("Kernel '{}' has empty machine bytes", k.symbol));
        }
    }

    const PAGE_SIZE: usize = 0x1000;
    const EHDR_SIZE: usize = 64;
    const PHENT_SIZE: usize = 56;
    const PHNUM: usize = 4;
    const SHENT_SIZE: usize = 64;
    const SHNUM: usize = 3;

    let mut symbol_layout = Vec::with_capacity(kernels.len());
    let mut text_cursor = 0usize;
    for k in kernels {
        symbol_layout.push(ElfSymbolLayout {
            symbol: k.symbol.clone(),
            text_offset: text_cursor,
            vaddr: (PAGE_SIZE + text_cursor) as u64,
            size_bytes: k.bytes.len(),
            stack_bound_bytes: k.stack_bound_bytes,
        });
        text_cursor += k.bytes.len();
    }
    let mut text_bytes = vec![0u8; text_cursor];
    for (k, sym) in kernels.iter().zip(symbol_layout.iter()) {
        text_bytes[sym.text_offset..sym.text_offset + k.bytes.len()].copy_from_slice(&k.bytes);
    }

    let mut dynstr = vec![0u8];
    let mut str_offsets = Vec::with_capacity(symbol_layout.len());
    for sym in &symbol_layout {
        str_offsets.push(dynstr.len() as u32);
        dynstr.extend_from_slice(sym.symbol.as_bytes());
        dynstr.push(0u8);
    }

    let nsyms = 1 + symbol_layout.len();
    let mut dynsym = vec![0u8; nsyms * 24];
    for (i, sym) in symbol_layout.iter().enumerate() {
        let base = (i + 1) * 24;
        write_u32_le(&mut dynsym, base, str_offsets[i]);
        dynsym[base + 4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        dynsym[base + 5] = 0; // STV_DEFAULT
        write_u16_le(&mut dynsym, base + 6, 1); // st_shndx = 1 (.text)
        write_u64_le(&mut dynsym, base + 8, sym.vaddr);
        write_u64_le(&mut dynsym, base + 16, sym.size_bytes as u64);
    }

    let nbucket: usize = 17;
    let nchain: usize = nsyms;
    let mut hash_buf = vec![0u8; (2 + nbucket + nchain) * 4];
    write_u32_le(&mut hash_buf, 0, nbucket as u32);
    write_u32_le(&mut hash_buf, 4, nchain as u32);
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nchain];
    for (i, sym) in symbol_layout.iter().enumerate() {
        let sym_idx = (i + 1) as u32;
        let b = (elf_hash(&sym.symbol) as usize) % nbucket;
        chains[sym_idx as usize] = buckets[b];
        buckets[b] = sym_idx;
    }
    for (i, &val) in buckets.iter().enumerate() {
        write_u32_le(&mut hash_buf, (2 + i) * 4, val);
    }
    for (i, &val) in chains.iter().enumerate() {
        write_u32_le(&mut hash_buf, (2 + nbucket + i) * 4, val);
    }

    let shstrtab = b"\0.text\0.shstrtab\0";

    let phdr_off = EHDR_SIZE;
    let hash_off = align_up(phdr_off + PHNUM * PHENT_SIZE, 8);
    let dynsym_off = align_up(hash_off + hash_buf.len(), 8);
    let dynstr_off = align_up(dynsym_off + dynsym.len(), 8);
    let dynamic_off = align_up(dynstr_off + dynstr.len(), 8);

    let dyn_entries: [(i64, u64); 6] = [
        (4, hash_off as u64),
        (5, dynstr_off as u64),
        (6, dynsym_off as u64),
        (10, dynstr.len() as u64),
        (11, 24),
        (0, 0),
    ];
    let dynamic_size = dyn_entries.len() * 16;
    let shstrtab_off = align_up(dynamic_off + dynamic_size, 8);
    let shdr_off = align_up(shstrtab_off + shstrtab.len(), 8);
    let ro_size = shdr_off + SHNUM * SHENT_SIZE;
    if ro_size > PAGE_SIZE {
        return Err(format!("RO metadata ({ro_size} B) exceeded 4096 B page"));
    }

    let total_size = PAGE_SIZE + text_bytes.len();
    let mut elf = vec![0u8; total_size];

    elf[0..8].copy_from_slice(&[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]);
    write_u16_le(&mut elf, 16, 3); // ET_DYN
    write_u16_le(&mut elf, 18, e_machine);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, 0);
    write_u64_le(&mut elf, 32, phdr_off as u64);
    write_u64_le(&mut elf, 40, shdr_off as u64);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, EHDR_SIZE as u16);
    write_u16_le(&mut elf, 54, PHENT_SIZE as u16);
    write_u16_le(&mut elf, 56, PHNUM as u16);
    write_u16_le(&mut elf, 58, SHENT_SIZE as u16);
    write_u16_le(&mut elf, 60, SHNUM as u16);
    write_u16_le(&mut elf, 62, 2);

    let write_phdr = |buf: &mut [u8],
                      idx: usize,
                      p_type: u32,
                      p_flags: u32,
                      p_off: u64,
                      p_vaddr: u64,
                      p_filesz: u64,
                      p_memsz: u64,
                      p_align: u64| {
        let base = phdr_off + idx * PHENT_SIZE;
        write_u32_le(buf, base, p_type);
        write_u32_le(buf, base + 4, p_flags);
        write_u64_le(buf, base + 8, p_off);
        write_u64_le(buf, base + 16, p_vaddr);
        write_u64_le(buf, base + 24, p_vaddr);
        write_u64_le(buf, base + 32, p_filesz);
        write_u64_le(buf, base + 40, p_memsz);
        write_u64_le(buf, base + 48, p_align);
    };

    let write_shdr = |buf: &mut [u8],
                      idx: usize,
                      sh_name: u32,
                      sh_type: u32,
                      sh_flags: u64,
                      sh_addr: u64,
                      sh_off: u64,
                      sh_size: u64,
                      sh_align: u64| {
        let base = shdr_off + idx * SHENT_SIZE;
        write_u32_le(buf, base, sh_name);
        write_u32_le(buf, base + 4, sh_type);
        write_u64_le(buf, base + 8, sh_flags);
        write_u64_le(buf, base + 16, sh_addr);
        write_u64_le(buf, base + 24, sh_off);
        write_u64_le(buf, base + 32, sh_size);
        write_u32_le(buf, base + 40, 0);
        write_u32_le(buf, base + 44, 0);
        write_u64_le(buf, base + 48, sh_align);
        write_u64_le(buf, base + 56, 0);
    };

    write_phdr(&mut elf, 0, 1, 0x4, 0, 0, ro_size as u64, ro_size as u64, PAGE_SIZE as u64);
    write_phdr(
        &mut elf,
        1,
        1,
        0x5,
        PAGE_SIZE as u64,
        PAGE_SIZE as u64,
        text_bytes.len() as u64,
        text_bytes.len() as u64,
        PAGE_SIZE as u64,
    );
    write_phdr(
        &mut elf,
        2,
        2,
        0x4,
        dynamic_off as u64,
        dynamic_off as u64,
        dynamic_size as u64,
        dynamic_size as u64,
        8,
    );
    write_phdr(&mut elf, 3, 0x6474_e551, 0x6, 0, 0, 0, 0, 16);

    write_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0);
    write_shdr(
        &mut elf,
        1,
        1,
        1,
        0x6,
        PAGE_SIZE as u64,
        PAGE_SIZE as u64,
        text_bytes.len() as u64,
        16,
    );
    write_shdr(
        &mut elf,
        2,
        7,
        3,
        0x0,
        0,
        shstrtab_off as u64,
        shstrtab.len() as u64,
        1,
    );

    elf[hash_off..hash_off + hash_buf.len()].copy_from_slice(&hash_buf);
    elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
    elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    for (i, &(tag, val)) in dyn_entries.iter().enumerate() {
        let base = dynamic_off + i * 16;
        write_i64_le(&mut elf, base, tag);
        write_u64_le(&mut elf, base + 8, val);
    }
    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    elf[PAGE_SIZE..PAGE_SIZE + text_bytes.len()].copy_from_slice(&text_bytes);

    Ok(BuiltElf64 {
        elf,
        text_bytes,
        symbol_layout,
    })
}

#[derive(Clone, Debug)]
struct PhdrInfo {
    p_flags: u32,
    p_off: usize,
    p_vaddr: usize,
    p_filesz: usize,
    p_memsz: usize,
}

pub fn verify_so_matches_lean_proofs(
    repo_root: &Path,
    elf: &[u8],
    manifest: &Value,
) -> Result<Value, String> {
    if elf.len() < 64 || elf.get(0..4) != Some(b"\x7fELF") {
        return Err("Invalid ELF64 magic".to_string());
    }
    let e_type = read_u16_le(elf, 16)?;
    let e_machine = read_u16_le(elf, 18)?;
    let phoff = u64_to_usize_checked(read_u64_le(elf, 32)?, "e_phoff")?;
    let shoff = u64_to_usize_checked(read_u64_le(elf, 40)?, "e_shoff")?;
    let phentsize = read_u16_le(elf, 54)? as usize;
    let phnum = read_u16_le(elf, 56)? as usize;
    let shentsize = read_u16_le(elf, 58)? as usize;
    let shnum = read_u16_le(elf, 60)? as usize;

    if e_type != 3 || e_machine != 62 {
        return Err(format!(
            "Expected ET_DYN/EM_X86_64, got e_type={e_type} e_machine={e_machine}"
        ));
    }
    if phentsize != 56 || phnum == 0 {
        return Err(format!(
            "Expected valid program header table, got phentsize={phentsize} phnum={phnum}"
        ));
    }
    let phtab_bytes = phnum
        .checked_mul(phentsize)
        .ok_or_else(|| "E_ELF_OOB: phnum * phentsize overflow".to_string())?;
    let _ = read_slice(elf, phoff, phtab_bytes)?;

    if shoff == 0 || shentsize != 64 || shnum < 2 {
        return Err(format!(
            "Expected valid minimal section header table, got shoff={shoff} shentsize={shentsize} shnum={shnum}"
        ));
    }
    let shtab_bytes = shnum
        .checked_mul(shentsize)
        .ok_or_else(|| "E_ELF_OOB: shnum * shentsize overflow".to_string())?;
    let _ = read_slice(elf, shoff, shtab_bytes)?;

    let mut ro_seg: Option<PhdrInfo> = None;
    let mut rx_seg: Option<PhdrInfo> = None;
    let mut dyn_seg: Option<PhdrInfo> = None;
    let mut gnu_stack_flags: Option<u32> = None;

    for i in 0..phnum {
        let b = phoff
            .checked_add(
                i.checked_mul(phentsize)
                    .ok_or_else(|| "E_ELF_OOB: phdr offset overflow".to_string())?,
            )
            .ok_or_else(|| "E_ELF_OOB: phdr base overflow".to_string())?;
        let p_type = read_u32_le(elf, b)?;
        let p_flags = read_u32_le(elf, b + 4)?;
        let p_off = u64_to_usize_checked(read_u64_le(elf, b + 8)?, "p_offset")?;
        let p_vaddr = u64_to_usize_checked(read_u64_le(elf, b + 16)?, "p_vaddr")?;
        let p_filesz = u64_to_usize_checked(read_u64_le(elf, b + 32)?, "p_filesz")?;
        let p_memsz = u64_to_usize_checked(read_u64_le(elf, b + 40)?, "p_memsz")?;
        let p_align = read_u64_le(elf, b + 48)?;
        let info = PhdrInfo {
            p_flags,
            p_off,
            p_vaddr,
            p_filesz,
            p_memsz,
        };
        match p_type {
            1 => {
                if p_align == 0 || !p_align.is_power_of_two() {
                    return Err(format!(
                        "E_ELF_BAD_ALIGN: PT_LOAD[{i}] has invalid p_align={p_align}"
                    ));
                }
                let _ = read_slice(elf, p_off, p_filesz)?;
                p_vaddr
                    .checked_add(p_memsz)
                    .ok_or_else(|| format!("E_ELF_OOB: PT_LOAD[{i}] vaddr+memsz overflow"))?;
                if (p_flags & 0x1) != 0 {
                    if (p_flags & 0x2) != 0 {
                        return Err("W^X violation on PF_X PT_LOAD".to_string());
                    }
                    if rx_seg.is_some() {
                        return Err("Multiple PF_X PT_LOAD segments".to_string());
                    }
                    rx_seg = Some(info);
                } else {
                    ro_seg = Some(info);
                }
            }
            2 => {
                let _ = read_slice(elf, p_off, p_filesz)?;
                dyn_seg = Some(info);
            }
            0x6474_e551 => gnu_stack_flags = Some(p_flags),
            other => return Err(format!("Unexpected program header p_type=0x{other:x}")),
        }
    }

    let (Some(ro), Some(rx), Some(dyn_s), Some(gs_flags)) =
        (ro_seg, rx_seg, dyn_seg, gnu_stack_flags)
    else {
        return Err("Missing required ELF64 program headers".to_string());
    };
    if (gs_flags & 0x1) != 0 {
        return Err("PT_GNU_STACK must be non-executable".to_string());
    }
    if rx.p_filesz != rx.p_memsz {
        return Err("PF_X PT_LOAD p_filesz != p_memsz".to_string());
    }
    if dyn_s.p_filesz != dyn_s.p_memsz {
        return Err("PT_DYNAMIC p_filesz != p_memsz".to_string());
    }
    if dyn_s.p_filesz % 16 != 0 {
        return Err("E_ELF_BAD_DYNAMIC: PT_DYNAMIC p_filesz not a multiple of 16".to_string());
    }
    if (ro.p_flags & 0x1) != 0 {
        return Err("RO PT_LOAD must not be executable".to_string());
    }

    let text_sh = shoff
        .checked_add(shentsize)
        .ok_or_else(|| "E_ELF_OOB: text_sh overflow".to_string())?;
    let text_sh_addralign = read_u64_le(elf, text_sh + 48)?;
    let text_sh_entsize = read_u64_le(elf, text_sh + 56)?;
    if text_sh_addralign == 0 {
        return Err("E_ELF_BAD_ALIGN: .text sh_addralign == 0".to_string());
    }
    if text_sh_entsize != 0 && (rx.p_filesz as u64) % text_sh_entsize != 0 {
        return Err("E_ELF_BAD_SHDR: .text sh_size not divisible by sh_entsize".to_string());
    }
    if read_u32_le(elf, text_sh + 4)? != 1
        || read_u64_le(elf, text_sh + 8)? != 0x6
        || u64_to_usize_checked(read_u64_le(elf, text_sh + 16)?, "text sh_addr")? != rx.p_vaddr
        || u64_to_usize_checked(read_u64_le(elf, text_sh + 32)?, "text sh_size")? != rx.p_filesz
    {
        return Err("Section header [1] (.text) disagrees with PF_X PT_LOAD".to_string());
    }

    // Invariant #9: PT_DYNAMIC mapped-byte equality
    let dyn_file_slice = read_slice(elf, dyn_s.p_off, dyn_s.p_filesz)?;
    let dyn_vaddr_delta = dyn_s.p_vaddr.checked_sub(ro.p_vaddr).ok_or_else(|| {
        "E_ELF_OOB: PT_DYNAMIC p_vaddr precedes RO PT_LOAD p_vaddr".to_string()
    })?;
    if dyn_vaddr_delta
        .checked_add(dyn_s.p_filesz)
        .is_none_or(|end| end > ro.p_filesz)
    {
        return Err("E_ELF_OOB: PT_DYNAMIC extends outside RO PT_LOAD".to_string());
    }
    let dyn_mapped_off = ro
        .p_off
        .checked_add(dyn_vaddr_delta)
        .ok_or_else(|| "E_ELF_OOB: dyn_mapped_off overflow".to_string())?;
    let dyn_mapped_slice = read_slice(elf, dyn_mapped_off, dyn_s.p_filesz)?;
    if dyn_file_slice != dyn_mapped_slice {
        return Err("PT_DYNAMIC file slice != PT_LOAD mapped slice".to_string());
    }

    let mut dyn_map: BTreeMap<i64, usize> = BTreeMap::new();
    for off in (0..dyn_s.p_filesz).step_by(16) {
        let entry_off = dyn_s
            .p_off
            .checked_add(off)
            .ok_or_else(|| "E_ELF_OOB: dyn entry offset overflow".to_string())?;
        let tag = read_i64_le(elf, entry_off)?;
        let val = u64_to_usize_checked(read_u64_le(elf, entry_off + 8)?, "d_val")?;
        if tag == 0 {
            break;
        }
        dyn_map.insert(tag, val);
    }
    let (Some(&hash_off), Some(&strtab_off), Some(&symtab_off), Some(&strsz), Some(&syment)) = (
        dyn_map.get(&4),
        dyn_map.get(&5),
        dyn_map.get(&6),
        dyn_map.get(&10),
        dyn_map.get(&11),
    ) else {
        return Err(
            "Missing required DT_HASH/DT_STRTAB/DT_SYMTAB/DT_STRSZ/DT_SYMENT entries".to_string(),
        );
    };
    if syment != 24 {
        return Err(format!("Unexpected DT_SYMENT: {syment}"));
    }
    let strtab_end = strtab_off
        .checked_add(strsz)
        .ok_or_else(|| "E_ELF_OOB: DT_STRTAB + DT_STRSZ overflow".to_string())?;
    let _ = read_slice(elf, strtab_off, strsz)?;

    let manifest_syms = manifest["symbols"]
        .as_array()
        .ok_or("manifest missing symbols")?;
    let nbucket = read_u32_le(elf, hash_off)? as usize;
    let nchain = read_u32_le(elf, hash_off.checked_add(4).ok_or("E_ELF_OOB: hash_off")?)? as usize;
    if nbucket == 0 {
        return Err("E_ELF_BAD_HASH: DT_HASH nbucket must be > 0".to_string());
    }
    let expected_nchain = manifest_syms
        .len()
        .checked_add(1)
        .ok_or_else(|| "E_ELF_OOB: manifest symbols overflow".to_string())?;
    if nchain != expected_nchain {
        return Err(format!(
            "DT_HASH nchain ({nchain}) != symbols.length + 1 ({expected_nchain})"
        ));
    }
    let hash_words = 2usize
        .checked_add(nbucket)
        .and_then(|v| v.checked_add(nchain))
        .ok_or_else(|| "E_ELF_OOB: DT_HASH size overflow".to_string())?;
    let hash_bytes = hash_words
        .checked_mul(4)
        .ok_or_else(|| "E_ELF_OOB: DT_HASH byte length overflow".to_string())?;
    let _ = read_slice(elf, hash_off, hash_bytes)?;

    let symtab_bytes = nchain
        .checked_mul(24)
        .ok_or_else(|| "E_ELF_OOB: DT_SYMTAB size overflow".to_string())?;
    let _ = read_slice(elf, symtab_off, symtab_bytes)?;

    let rx_end = rx
        .p_vaddr
        .checked_add(rx.p_filesz)
        .ok_or_else(|| "E_ELF_OOB: rx_end overflow".to_string())?;

    for idx in 1..nchain {
        let s_base = symtab_off
            .checked_add(
                idx.checked_mul(24)
                    .ok_or_else(|| "E_ELF_OOB: sym idx overflow".to_string())?,
            )
            .ok_or_else(|| "E_ELF_OOB: s_base overflow".to_string())?;
        let st_info = read_u8(elf, s_base + 4)?;
        let st_type = st_info & 0xf;
        let st_bind = st_info >> 4;
        let st_shndx = read_u16_le(elf, s_base + 6)?;
        let st_value = u64_to_usize_checked(read_u64_le(elf, s_base + 8)?, "st_value")?;
        let st_size = u64_to_usize_checked(read_u64_le(elf, s_base + 16)?, "st_size")?;
        if st_type == 10 {
            return Err(format!(
                "E_ELF_FORBIDDEN_IFUNC: .dynsym[{idx}] has forbidden STT_GNU_IFUNC type"
            ));
        }
        if st_bind != 1 || st_type != 2 {
            return Err(format!(
                "E_ELF_BAD_SYMBOL_TYPE: .dynsym[{idx}] expected STB_GLOBAL|STT_FUNC, got 0x{st_info:x}"
            ));
        }
        if st_shndx != 1 {
            return Err(format!(
                "E_ELF_BAD_SHNDX: .dynsym[{idx}] st_shndx={st_shndx} != 1 (.text)"
            ));
        }
        let Some(st_end) = st_value.checked_add(st_size) else {
            return Err(format!(
                "E_ELF_SYMBOL_OOB: .dynsym[{idx}] st_value+st_size overflow"
            ));
        };
        if st_size == 0 || st_value < rx.p_vaddr || st_end > rx_end {
            return Err(format!(
                "E_ELF_SYMBOL_OOB: .dynsym[{idx}] [0x{st_value:x}, +{st_size}) outside PF_X"
            ));
        }
    }

    let read_cstr = |st_name: usize| -> Result<String, String> {
        let off = strtab_off
            .checked_add(st_name)
            .ok_or_else(|| "E_ELF_OOB: st_name offset overflow".to_string())?;
        if off >= strtab_end {
            return Err(format!(
                "E_ELF_OOB: st_name offset {off} outside DT_STRTAB [0x{strtab_off:x}..0x{strtab_end:x})"
            ));
        }
        let mut end = off;
        while end < strtab_end {
            if read_u8(elf, end)? == 0 {
                break;
            }
            end += 1;
        }
        let bytes = read_slice(elf, off, end - off)?;
        Ok(String::from_utf8_lossy(bytes).into_owned())
    };

    let mut sorted_syms: Vec<&Value> = manifest_syms.iter().collect();
    sorted_syms.sort_by_key(|s| s["vaddr"].as_u64().unwrap_or(0));

    let mut covered_end = rx.p_vaddr;
    for sym in &sorted_syms {
        let name = sym["name"].as_str().ok_or("symbol missing name")?;
        let vaddr = u64_to_usize_checked(
            sym["vaddr"].as_u64().ok_or("symbol missing vaddr")?,
            "manifest vaddr",
        )?;
        let size_bytes = u64_to_usize_checked(
            sym["size_bytes"]
                .as_u64()
                .ok_or("symbol missing size_bytes")?,
            "manifest size_bytes",
        )?;
        if vaddr != covered_end {
            return Err(format!(
                "Non-contiguous PF_X layout before '{name}': expected vaddr 0x{covered_end:x}, got 0x{vaddr:x}"
            ));
        }
        let bucket_idx = (elf_hash(name) as usize) % nbucket;
        let bucket_off = hash_off
            .checked_add(8)
            .and_then(|v| v.checked_add(bucket_idx.checked_mul(4)?))
            .ok_or_else(|| "E_ELF_OOB: bucket offset overflow".to_string())?;
        let mut sym_idx = read_u32_le(elf, bucket_off)? as usize;
        let mut found: Option<(usize, usize)> = None;
        let mut hops = 0usize;
        while sym_idx != 0 && hops <= nchain {
            if sym_idx >= nchain {
                return Err(format!(
                    "E_ELF_OOB: DT_HASH symbol index {sym_idx} >= nchain {nchain}"
                ));
            }
            let s_base = symtab_off
                .checked_add(
                    sym_idx
                        .checked_mul(24)
                        .ok_or_else(|| "E_ELF_OOB: sym_idx * 24 overflow".to_string())?,
                )
                .ok_or_else(|| "E_ELF_OOB: s_base overflow".to_string())?;
            let st_name = read_u32_le(elf, s_base)? as usize;
            if read_cstr(st_name)? == name {
                found = Some((
                    u64_to_usize_checked(read_u64_le(elf, s_base + 8)?, "found st_value")?,
                    u64_to_usize_checked(read_u64_le(elf, s_base + 16)?, "found st_size")?,
                ));
                break;
            }
            let chain_entry = nbucket
                .checked_add(sym_idx)
                .and_then(|v| v.checked_mul(4))
                .and_then(|v| v.checked_add(8))
                .and_then(|v| hash_off.checked_add(v))
                .ok_or_else(|| "E_ELF_OOB: DT_HASH chain offset overflow".to_string())?;
            sym_idx = read_u32_le(elf, chain_entry)? as usize;
            hops += 1;
        }
        let Some((f_vaddr, f_size)) = found else {
            return Err(format!("SysV DT_HASH lookup failed for symbol '{name}'"));
        };
        if f_vaddr != vaddr || f_size != size_bytes {
            return Err(format!(
                "Symbol '{name}' .dynsym mismatch: got ({f_vaddr}, {f_size})"
            ));
        }

        let lean_rel = sym["lean_proof"]
            .as_str()
            .ok_or("symbol missing lean_proof")?;
        let lean_def = sym["lean_def"].as_str().ok_or("symbol missing lean_def")?;
        let lean_prog = sym["lean_prog"]
            .as_str()
            .ok_or("symbol missing lean_prog")?;
        let lean_plan = sym["lean_plan"].as_str();
        let lean_abs = resolve_confined_manifest_path(repo_root, lean_rel)?;
        let lean_bytes = extract_lean_chunks(&lean_abs, lean_def)?;
        if lean_bytes.len() != f_size {
            return Err(format!(
                "Symbol '{name}' size ({f_size}) != Lean proof '{lean_def}' ({})",
                lean_bytes.len()
            ));
        }
        let proved_stack = extract_lean_static_stack_bound(&lean_abs, lean_prog, lean_plan)?;
        let declared_stack = sym["stack_bound_bytes"].as_u64().unwrap_or(0);
        if declared_stack < proved_stack {
            return Err(format!(
                "Symbol '{name}' stack_bound_bytes ({declared_stack}) < Lean-proved static stack bound ({proved_stack})"
            ));
        }
        let vaddr_delta = f_vaddr
            .checked_sub(rx.p_vaddr)
            .ok_or_else(|| format!("E_ELF_OOB: symbol '{name}' vaddr precedes rx.p_vaddr"))?;
        let file_off = rx
            .p_off
            .checked_add(vaddr_delta)
            .ok_or_else(|| format!("E_ELF_OOB: symbol '{name}' file_off overflow"))?;
        let sym_slice = read_slice(elf, file_off, f_size)?;
        if sym_slice != lean_bytes.as_slice() {
            return Err(format!(
                "Byte mismatch between ELF '{name}' and Lean '{lean_rel}:{lean_def}'"
            ));
        }
        covered_end = covered_end
            .checked_add(f_size)
            .ok_or_else(|| "E_ELF_OOB: covered_end overflow".to_string())?;
    }

    if covered_end != rx_end {
        return Err(format!(
            "Uncovered RX bytes detected: coveredEnd=0x{covered_end:x} != rxEnd=0x{rx_end:x}"
        ));
    }

    for (req_sym, req_off) in LINKED_PREFIX_OFFSETS {
        let Some(sym) = sorted_syms
            .iter()
            .find(|s| s["name"].as_str() == Some(req_sym))
        else {
            return Err(format!("Missing required linked-prefix symbol '{req_sym}'"));
        };
        let actual_off = sym["vaddr"]
            .as_u64()
            .unwrap_or(0)
            .checked_sub(rx.p_vaddr as u64)
            .ok_or_else(|| format!("E_ELF_OOB: linked-prefix symbol '{req_sym}' underflow"))?;
        if actual_off != req_off {
            return Err(format!(
                "Linked-prefix offset mismatch for '{req_sym}': expected {req_off}, got {actual_off}"
            ));
        }
    }

    Ok(json!({
        "matched_symbols": sorted_syms.len(),
        "matched_rx_bytes": rx.p_filesz,
        "uncovered_rx_bytes": 0,
        "inter_symbol_padding_bytes": 0,
        "trailing_padding_bytes": 0,
    }))
}

pub fn current_git_commit(repo_root: &Path) -> String {
    Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(repo_root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

fn newest_existing(candidates: &[Option<PathBuf>]) -> Option<PathBuf> {
    let mut found: Vec<PathBuf> = candidates
        .iter()
        .filter_map(|c| c.as_ref())
        .filter(|p| p.is_file())
        .cloned()
        .collect();
    found.sort_by(|a, b| {
        let ma = fs::metadata(a).and_then(|m| m.modified()).ok();
        let mb = fs::metadata(b).and_then(|m| m.modified()).ok();
        mb.cmp(&ma)
    });
    found.into_iter().next()
}

pub fn find_noble_pack_bin(repo_root: &Path) -> Result<PathBuf, String> {
    if let Ok(p) = env::var("NOBLE_PACK_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let home = env::var("HOME").ok().map(PathBuf::from);
    let ctd = env::var("CARGO_TARGET_DIR").ok().map(PathBuf::from);
    let candidates = vec![
        ctd.as_ref().map(|d| d.join("release/noble-pack")),
        ctd.as_ref().map(|d| d.join("debug/noble-pack")),
        Some(repo_root.join("target/release/noble-pack")),
        Some(repo_root.join("target/debug/noble-pack")),
        Some(repo_root.join("target/noble-pack/release/noble-pack")),
        Some(repo_root.join("target/noble-pack/debug/noble-pack")),
        Some(repo_root.join("tools/noble-pack/target/release/noble-pack")),
        Some(repo_root.join("tools/noble-pack/target/debug/noble-pack")),
        home.as_ref().map(|h| h.join(".cargo-target/release/noble-pack")),
        home.as_ref().map(|h| h.join(".cargo-target/debug/noble-pack")),
    ];
    if let Some(found) = newest_existing(&candidates) {
        return Ok(found);
    }
    let built_dir = repo_root.join("target/noble-pack");
    let cargo = env::var("NOBLE_CARGO_BIN").unwrap_or_else(|_| "cargo".to_string());
    let out = Command::new(&cargo)
        .args(["build", "--offline", "--manifest-path", "tools/noble-pack/Cargo.toml"])
        .current_dir(repo_root)
        .env("CARGO_TARGET_DIR", &built_dir)
        .output()
        .map_err(|e| format!("failed spawning cargo for noble-pack: {e}"))?;
    let built = built_dir.join("debug/noble-pack");
    if out.status.success() && built.is_file() {
        return Ok(built);
    }
    Err(format!(
        "noble-pack not found and offline build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    ))
}

pub fn find_witness_check_bin(repo_root: &Path) -> Result<PathBuf, String> {
    if let Ok(p) = env::var("NOBLE_WITNESS_CHECK") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let home = env::var("HOME").ok().map(PathBuf::from);
    let ctd = env::var("CARGO_TARGET_DIR").ok().map(PathBuf::from);
    let candidates = vec![
        ctd.as_ref().map(|d| d.join("release/noble-witness-check")),
        ctd.as_ref().map(|d| d.join("debug/noble-witness-check")),
        Some(repo_root.join("target/release/noble-witness-check")),
        Some(repo_root.join("target/debug/noble-witness-check")),
        home.as_ref().map(|h| h.join(".cargo-target/release/noble-witness-check")),
        home.as_ref().map(|h| h.join(".cargo-target/debug/noble-witness-check")),
    ];
    if let Some(found) = newest_existing(&candidates) {
        return Ok(found);
    }
    let built_dir = repo_root.join("target");
    let cargo = env::var("NOBLE_CARGO_BIN").unwrap_or_else(|_| "cargo".to_string());
    let out = Command::new(&cargo)
        .args(["build", "--offline", "--locked", "-p", "noble-witness-check"])
        .current_dir(repo_root)
        .env("CARGO_TARGET_DIR", &built_dir)
        .output()
        .map_err(|e| format!("failed spawning cargo for noble-witness-check: {e}"))?;
    let built = built_dir.join("debug/noble-witness-check");
    if out.status.success() && built.is_file() {
        return Ok(built);
    }
    Err(format!(
        "noble-witness-check not found and offline build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    ))
}

pub fn find_iroh_store_bin(repo_root: &Path) -> Result<PathBuf, String> {
    if let Ok(p) = env::var("NOBLE_IROH_STORE") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let home = env::var("HOME").ok().map(PathBuf::from);
    let ctd = env::var("CARGO_TARGET_DIR").ok().map(PathBuf::from);
    let candidates = vec![
        ctd.as_ref().map(|d| d.join("release/noble-iroh-store")),
        ctd.as_ref().map(|d| d.join("debug/noble-iroh-store")),
        Some(repo_root.join("target/iroh/release/noble-iroh-store")),
        Some(repo_root.join("target/iroh/debug/noble-iroh-store")),
        Some(repo_root.join("target-iroh/release/noble-iroh-store")),
        Some(repo_root.join("target-iroh/debug/noble-iroh-store")),
        Some(repo_root.join("tools/noble-iroh-store/target/release/noble-iroh-store")),
        Some(repo_root.join("tools/noble-iroh-store/target/debug/noble-iroh-store")),
        home.as_ref().map(|h| h.join(".cargo-target/release/noble-iroh-store")),
        home.as_ref().map(|h| h.join(".cargo-target/debug/noble-iroh-store")),
    ];
    if let Some(found) = newest_existing(&candidates) {
        return Ok(found);
    }
    let built_dir = repo_root.join("target/iroh");
    let cargo = env::var("NOBLE_CARGO_BIN").unwrap_or_else(|_| "cargo".to_string());
    let out = Command::new(&cargo)
        .args(["build", "--offline", "--manifest-path", "tools/noble-iroh-store/Cargo.toml"])
        .current_dir(repo_root)
        .env("CARGO_TARGET_DIR", &built_dir)
        .output()
        .map_err(|e| format!("failed spawning cargo for noble-iroh-store: {e}"))?;
    let built = built_dir.join("debug/noble-iroh-store");
    if out.status.success() && built.is_file() {
        return Ok(built);
    }
    Err(format!(
        "noble-iroh-store not found and offline build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    ))
}

pub fn find_clang_bin() -> Result<PathBuf, String> {
    if let Ok(p) = env::var("NOBLE_CLANG_BIN") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    for cand in [
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
        "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang",
    ] {
        let pb = PathBuf::from(cand);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if let Ok(out) = Command::new("which").arg("clang").output() {
        if out.status.success() {
            let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if !s.is_empty() {
                return Ok(PathBuf::from(s));
            }
        }
    }
    Err("clang not found; set NOBLE_CLANG_BIN".to_string())
}

pub struct PackedNpkg {
    pub npkg_path: PathBuf,
    pub npkg_bytes: Vec<u8>,
    pub npkg_blake3: String,
    pub pack_info: Value,
}

/// Resolve a real per-symbol NLD1 proof directory for `noble-pack pack --nld1-dir`.
///
/// Precedence: explicit `--nld1-dir` -> `<evidence-dir>/{nld1,proofs}` -> `NOBLE_NLD1_DIR`.
/// Fails closed if an explicitly supplied directory does not exist, and NEVER fabricates proofs.
pub fn resolve_nld1_proof_dir(
    explicit: Option<&Path>,
    evidence_dir: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    if let Some(dir) = explicit {
        if !dir.is_dir() {
            return Err(format!(
                "E_NPKG_PROOF_REQUIRED: --nld1-dir `{}` does not exist or is not a directory",
                dir.display()
            ));
        }
        return Ok(Some(dir.to_path_buf()));
    }
    if let Some(ed) = evidence_dir {
        for sub in ["nld1", "proofs"] {
            let cand = ed.join(sub);
            if cand.is_dir() {
                return Ok(Some(cand));
            }
        }
    }
    if let Ok(raw) = env::var("NOBLE_NLD1_DIR") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let dir = PathBuf::from(trimmed);
            if !dir.is_dir() {
                return Err(format!(
                    "E_NPKG_PROOF_REQUIRED: NOBLE_NLD1_DIR `{}` does not exist or is not a directory",
                    dir.display()
                ));
            }
            return Ok(Some(dir));
        }
    }
    Ok(None)
}

fn is_compatible_subset_isa(sym_isa: &str, container_isa: &str) -> bool {
    if sym_isa == container_isa {
        return true;
    }
    let sym_is_x86 = sym_isa == "x86_64" || sym_isa.starts_with("x86_64+") || sym_isa.starts_with("x86_64-");
    let pkg_is_x86 = container_isa == "x86_64"
        || container_isa.starts_with("x86_64+")
        || container_isa.starts_with("x86_64-");
    sym_is_x86 && pkg_is_x86
}

fn prepare_homogeneous_v3_pack_metadata(
    manifest_path: &Path,
) -> Result<(PathBuf, Option<PathBuf>), String> {
    let raw = fs::read(manifest_path)
        .map_err(|e| format!("failed reading manifest {}: {e}", manifest_path.display()))?;
    let mut val: Value = serde_json::from_slice(&raw)
        .map_err(|e| format!("failed parsing manifest JSON {}: {e}", manifest_path.display()))?;
    let Some(container_isa) = val["isa_required"].as_str().map(str::to_string) else {
        return Ok((manifest_path.to_path_buf(), None));
    };
    let Some(syms) = val["symbols"].as_array_mut() else {
        return Ok((manifest_path.to_path_buf(), None));
    };
    let mut needs_rewrite = false;
    for sym in syms.iter() {
        if let Some(s_isa) = sym["isa_required"].as_str() {
            if s_isa != container_isa {
                if !is_compatible_subset_isa(s_isa, &container_isa) {
                    return Ok((manifest_path.to_path_buf(), None));
                }
                needs_rewrite = true;
            }
        }
    }
    if !needs_rewrite {
        return Ok((manifest_path.to_path_buf(), None));
    }
    for sym in syms.iter_mut() {
        sym["isa_required"] = json!(container_isa);
    }
    let scratch_dir = make_temp_dir("noble-pack-meta")?;
    let meta_out = scratch_dir.join("homogeneous-manifest.json");
    fs::write(
        &meta_out,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&val).map_err(|e| e.to_string())?
        ),
    )
    .map_err(|e| format!("failed writing normalized manifest {}: {e}", meta_out.display()))?;
    Ok((meta_out, Some(scratch_dir)))
}

pub fn pack_lib_noble_crypto_npkg_with_nld1(
    repo_root: &Path,
    so_path: &Path,
    manifest_path: &Path,
    out_path: &Path,
    witness_path: Option<&Path>,
    approval_path: Option<&Path>,
    noble_pack_bin: Option<&Path>,
    nld1_dir: Option<&Path>,
) -> Result<PackedNpkg, String> {
    let pack_bin = match noble_pack_bin {
        Some(p) => p.to_path_buf(),
        None => find_noble_pack_bin(repo_root)?,
    };
    let resolved_nld1_dir = resolve_nld1_proof_dir(nld1_dir, None)?;
    let (effective_manifest_path, meta_scratch_dir) = if resolved_nld1_dir.is_some() {
        prepare_homogeneous_v3_pack_metadata(manifest_path)?
    } else {
        (manifest_path.to_path_buf(), None)
    };
    let mut args = vec![
        "pack".to_string(),
        "--input".to_string(),
        so_path.to_string_lossy().into_owned(),
        "--metadata".to_string(),
        effective_manifest_path.to_string_lossy().into_owned(),
    ];
    if let Some(proof_dir) = resolved_nld1_dir {
        args.push("--nld1-dir".to_string());
        args.push(proof_dir.to_string_lossy().into_owned());
    }
    if let Some(w) = witness_path {
        args.push("--witness".to_string());
        args.push(w.to_string_lossy().into_owned());
    }
    if let Some(a) = approval_path {
        args.push("--approval".to_string());
        args.push(a.to_string_lossy().into_owned());
    }
    args.push("--output".to_string());
    args.push(out_path.to_string_lossy().into_owned());

    let out = Command::new(&pack_bin)
        .args(&args)
        .output()
        .map_err(|e| format!("failed spawning noble-pack: {e}"));
    if let Some(sdir) = meta_scratch_dir {
        let _ = fs::remove_dir_all(&sdir);
    }
    let out = out?;
    if !out.status.success() {
        return Err(format!(
            "noble-pack pack failed (exit={:?}): {}\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        ));
    }
    let pack_info: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("noble-pack pack emitted non-JSON: {e}"))?;
    let npkg_bytes = fs::read(out_path)
        .map_err(|e| format!("failed reading packed npkg {}: {e}", out_path.display()))?;
    let npkg_blake3 = blake3_hex(&npkg_bytes);
    if let Some(reported) = pack_info["npkg_blake3"].as_str() {
        if reported != npkg_blake3 {
            return Err(format!(
                "noble-pack npkg_blake3 mismatch: reported {reported} != actual {npkg_blake3}"
            ));
        }
    }
    Ok(PackedNpkg {
        npkg_path: out_path.to_path_buf(),
        npkg_bytes,
        npkg_blake3,
        pack_info,
    })
}

pub fn pack_lib_noble_crypto_npkg(
    repo_root: &Path,
    so_path: &Path,
    manifest_path: &Path,
    out_path: &Path,
    witness_path: Option<&Path>,
    approval_path: Option<&Path>,
    noble_pack_bin: Option<&Path>,
) -> Result<PackedNpkg, String> {
    pack_lib_noble_crypto_npkg_with_nld1(
        repo_root,
        so_path,
        manifest_path,
        out_path,
        witness_path,
        approval_path,
        noble_pack_bin,
        None,
    )
}

#[derive(Clone, Debug, Default)]
pub struct BuildCryptoOptions {
    pub symbol_order: Option<Vec<String>>,
    pub emit_npkg: bool,
    pub witness_path: Option<PathBuf>,
    pub approval_path: Option<PathBuf>,
    pub noble_pack_bin: Option<PathBuf>,
    pub nld1_dir: Option<PathBuf>,
    pub so_filename: Option<String>,
    pub manifest_filename: Option<String>,
    pub npkg_filename: Option<String>,
}

pub struct BuiltCryptoLibrary {
    pub so_path: PathBuf,
    pub manifest_path: PathBuf,
    pub manifest: Value,
    pub elf: Vec<u8>,
    pub text_bytes: Vec<u8>,
    pub npkg: Option<PackedNpkg>,
}

pub fn build_lib_noble_crypto(
    repo_root: &Path,
    out_dir: &Path,
    options: &BuildCryptoOptions,
) -> Result<BuiltCryptoLibrary, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed creating {}: {e}", out_dir.display()))?;

    let specs: Vec<KernelSpec> = if let Some(ref order) = options.symbol_order {
        if order.len() != KERNEL_SPECS.len() {
            return Err(format!(
                "symbol_order must include all {} kernels",
                KERNEL_SPECS.len()
            ));
        }
        let mut out = Vec::with_capacity(order.len());
        for name in order {
            let spec = KERNEL_SPECS
                .iter()
                .find(|s| s.symbol == name)
                .ok_or_else(|| format!("Unknown kernel symbol in symbolOrder: '{name}'"))?;
            out.push(*spec);
        }
        out
    } else {
        KERNEL_SPECS.to_vec()
    };

    struct ResolvedKernel {
        spec: KernelSpec,
        stack_bound_bytes: u64,
        bytes: Vec<u8>,
        artifact_blake3: String,
        nssa_blake3: String,
    }

    let mut resolved = Vec::with_capacity(specs.len());
    for spec in specs {
        let lean_abs = repo_root.join(spec.lean_path);
        let bytes = extract_lean_chunks(&lean_abs, spec.def_name)?;
        let stack_bound_bytes =
            extract_lean_static_stack_bound(&lean_abs, spec.prog_name, spec.plan_name)?;
        let nssa_bytes = match spec.nssa_inline {
            Some(inline) => inline.as_bytes().to_vec(),
            None => fs::read(repo_root.join(spec.nssa_path))
                .map_err(|e| format!("failed reading {}: {e}", spec.nssa_path))?,
        };
        resolved.push(ResolvedKernel {
            spec,
            stack_bound_bytes,
            artifact_blake3: blake3_hex(&bytes),
            nssa_blake3: blake3_hex(&nssa_bytes),
            bytes,
        });
    }

    let elf_inputs: Vec<ElfKernelInput> = resolved
        .iter()
        .map(|k| ElfKernelInput {
            symbol: k.spec.symbol.to_string(),
            bytes: k.bytes.clone(),
            stack_bound_bytes: k.stack_bound_bytes,
        })
        .collect();
    let built = build_elf64_shared_object(&elf_inputs, 62)?;
    let so_blake3 = blake3_hex(&built.elf);
    let text_blake3 = blake3_hex(&built.text_bytes);

    let mut canonical_indices: Vec<usize> = (0..resolved.len()).collect();
    canonical_indices.sort_by(|&a, &b| resolved[a].spec.symbol.cmp(resolved[b].spec.symbol));

    let max_stack_bytes = resolved
        .iter()
        .map(|k| k.stack_bound_bytes)
        .max()
        .unwrap_or(0);

    let mut isa_features: BTreeSet<&str> = BTreeSet::new();
    for &idx in &canonical_indices {
        for feat in resolved[idx].spec.isa_required.split('+') {
            if !feat.is_empty() && feat != "x86_64" {
                isa_features.insert(feat);
            }
        }
    }
    let mut ordered_isa: Vec<&str> = ["avx2", "bmi1", "avx512f", "avx512vl"]
        .into_iter()
        .filter(|f| isa_features.contains(f))
        .collect();
    for &f in &isa_features {
        if !ordered_isa.contains(&f) {
            ordered_isa.push(f);
        }
    }
    let aggregate_isa = if ordered_isa.is_empty() {
        "x86_64".to_string()
    } else {
        format!("x86_64+{}", ordered_isa.join("+"))
    };

    let mut spec_parts_owned: Vec<String> = vec!["libnoble_crypto/v2".to_string()];
    for &idx in &canonical_indices {
        spec_parts_owned.push(format!(
            "{}:{}",
            resolved[idx].spec.symbol, resolved[idx].nssa_blake3
        ));
    }
    let spec_part_refs: Vec<&str> = spec_parts_owned.iter().map(String::as_str).collect();
    let spec_id = blake3_domain_parts("noble-spec/v1", &spec_part_refs);

    let contract_id = blake3_domain_parts(
        "noble-contract/v1",
        &[
            &spec_id,
            "x86_64-storeworld-4arg",
            "wx_clean:true",
            "zero_dt_needed:true",
            "zero_unverified_rx_bytes:true",
        ],
    );
    let isa_part = format!("isa_required:{aggregate_isa}");
    let stack_part = format!("max_stack_bytes:{max_stack_bytes}");
    let abi_id = blake3_domain_parts(
        "noble-abi/v1",
        &[
            &contract_id,
            "x86_64-unknown-linux-gnu",
            "sysv_amd64",
            &isa_part,
            &stack_part,
        ],
    );

    let so_filename = options
        .so_filename
        .as_deref()
        .unwrap_or("libnoble_crypto.so");
    let so_path = out_dir.join(so_filename);
    fs::write(&so_path, &built.elf)
        .map_err(|e| format!("failed writing {}: {e}", so_path.display()))?;

    let symbols_json: Vec<Value> = resolved
        .iter()
        .zip(built.symbol_layout.iter())
        .map(|(k, lay)| {
            json!({
                "name": k.spec.symbol,
                "vaddr": lay.vaddr,
                "size_bytes": lay.size_bytes,
                "artifact_blake3": k.artifact_blake3,
                "nssa_source": k.spec.nssa_path,
                "nssa_blake3": k.nssa_blake3,
                "lean_proof": k.spec.lean_path,
                "lean_def": k.spec.def_name,
                "lean_prog": k.spec.prog_name,
                "lean_plan": k.spec.plan_name,
                "isa_required": k.spec.isa_required,
                "stack_bound_bytes": k.stack_bound_bytes,
                "verification_tier": AUTHENTICATED_BYTES_TIER,
                "evidence_scope": "authenticated_bytes_no_consumer_certification",
            })
        })
        .collect();

    let manifest = json!({
        "schema": "noble-crypto-so-manifest/v1",
        "library_name": so_filename,
        "git_commit": current_git_commit(repo_root),
        "verification_tier": AUTHENTICATED_BYTES_TIER,
        "evidence_scope": "authenticated_bytes_no_consumer_certification",
        "semantic_admission": false,
        "isa_required": aggregate_isa,
        "kernel_count": built.symbol_layout.len(),
        "spec_id": spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "so_blake3": so_blake3,
        "so_size_bytes": built.elf.len(),
        "text_vaddr": 0x1000,
        "text_len_bytes": built.text_bytes.len(),
        "text_blake3": text_blake3,
        "uncovered_rx_bytes": 0,
        "inter_symbol_padding_bytes": 0,
        "trailing_padding_bytes": 0,
        "max_stack_bound_bytes": max_stack_bytes,
        "elf_security": {
            "elf_type": "ET_DYN",
            "wx_clean": true,
            "pt_load_count": 2,
            "exec_pt_load_count": 1,
            "dt_needed_count": 0,
            "pt_interp_present": false,
            "pt_tls_present": false,
            "pt_gnu_stack_nx": true,
            "pt_dynamic_mapped_equal": true,
            "section_headers_present": true,
            "ifunc_count": 0,
        },
        "symbols": symbols_json,
    });

    verify_so_matches_lean_proofs(repo_root, &built.elf, &manifest)?;

    let manifest_filename = options
        .manifest_filename
        .as_deref()
        .unwrap_or("noble-crypto-manifest.json");
    let manifest_path = out_dir.join(manifest_filename);
    let manifest_str = format!(
        "{}\n",
        serde_json::to_string_pretty(&manifest).map_err(|e| e.to_string())?
    );
    fs::write(&manifest_path, manifest_str)
        .map_err(|e| format!("failed writing {}: {e}", manifest_path.display()))?;

    let npkg = if options.emit_npkg {
        let npkg_filename = options
            .npkg_filename
            .as_deref()
            .unwrap_or("libnoble_crypto.npkg");
        Some(pack_lib_noble_crypto_npkg_with_nld1(
            repo_root,
            &so_path,
            &manifest_path,
            &out_dir.join(npkg_filename),
            options.witness_path.as_deref(),
            options.approval_path.as_deref(),
            options.noble_pack_bin.as_deref(),
            options.nld1_dir.as_deref(),
        )?)
    } else {
        None
    };

    Ok(BuiltCryptoLibrary {
        so_path,
        manifest_path,
        manifest,
        elf: built.elf,
        text_bytes: built.text_bytes,
        npkg,
    })
}

static CRYPTO_SO_TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub fn make_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = CRYPTO_SO_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let mut h = blake3::Hasher::new();
        h.update(&pid.to_le_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&nanos.to_le_bytes());
        let nonce = &h.finalize().to_hex()[..16];
        let dir = env::temp_dir().join(format!("{prefix}-{pid}-{seq}-{nonce}"));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("failed creating private temp dir: {e}")),
        }
    }
    Err("exhausted retries creating private temp dir".to_string())
}

fn run_parser_negative_controls() -> Result<(), String> {
    let with_comments = "
      def sampleChunks : List (List UInt8) :=
      [
        -- 0xdead comment ignored
        /- 0xbeef block comment -/
        [0x53, 0xc3]
      ]
    ";
    let parsed = extract_lean_chunks_from_source(with_comments, "sampleChunks", "test")?;
    if parsed != [0x53, 0xc3] {
        return Err(format!("expected [0x53, 0xc3], got {parsed:?}"));
    }
    let bad1 = extract_lean_chunks_from_source(
        "def bad : List (List UInt8) := [[0x100]]",
        "bad",
        "test",
    );
    if !bad1.as_ref().is_err_and(|e| e.contains("Malformed UInt8 hex literal")) {
        return Err(format!("expected Malformed UInt8 hex literal error, got {bad1:?}"));
    }
    let bad2 = extract_lean_chunks_from_source(
        "def bad2 : List (List UInt8) := [[0x53, foo]]",
        "bad2",
        "test",
    );
    if !bad2.as_ref().is_err_and(|e| e.contains("Malformed UInt8 hex literal")) {
        return Err(format!("expected Malformed UInt8 hex literal error, got {bad2:?}"));
    }
    Ok(())
}

fn patch_first_symbol_to_ifunc(elf: &[u8]) -> Result<Vec<u8>, String> {
    let mut mutated = elf.to_vec();
    let phoff = u64_to_usize_checked(read_u64_le(&mutated, 32)?, "e_phoff")?;
    let phentsize = read_u16_le(&mutated, 54)? as usize;
    let phnum = read_u16_le(&mutated, 56)? as usize;
    let mut dyn_off = None;
    let mut dyn_size = 0usize;
    for i in 0..phnum {
        let b = phoff
            .checked_add(i.checked_mul(phentsize).ok_or("E_ELF_OOB: phdr overflow")?)
            .ok_or("E_ELF_OOB: phdr base overflow")?;
        if read_u32_le(&mutated, b)? == 2 {
            dyn_off = Some(u64_to_usize_checked(read_u64_le(&mutated, b + 8)?, "p_offset")?);
            dyn_size = u64_to_usize_checked(read_u64_le(&mutated, b + 32)?, "p_filesz")?;
            break;
        }
    }
    let dyn_off = dyn_off.ok_or("PT_DYNAMIC not found")?;
    let mut symtab_off = None;
    for off in (0..dyn_size).step_by(16) {
        let entry = dyn_off.checked_add(off).ok_or("E_ELF_OOB: dyn overflow")?;
        if read_i64_le(&mutated, entry)? == 6 {
            symtab_off = Some(u64_to_usize_checked(
                read_u64_le(&mutated, entry + 8)?,
                "DT_SYMTAB",
            )?);
            break;
        }
    }
    let symtab_off = symtab_off.ok_or("DT_SYMTAB not found")?;
    let target = symtab_off
        .checked_add(28)
        .ok_or("E_ELF_OOB: symtab target overflow")?;
    let slot = mutated
        .get_mut(target)
        .ok_or("E_ELF_OOB: symtab target OOB")?;
    *slot = (1 << 4) | 10;
    Ok(mutated)
}

fn run_verify_package_so_auth_gate(
    repo_root: &Path,
    so_path: &Path,
    manifest: &Value,
    elf: &[u8],
    scratch_dir: &Path,
    witness_bin: &Path,
    signer: &TestLmsSigner,
) -> Result<(Value, PathBuf, String), String> {
    let pubkey_hex = signer.public_key_hex();
    let envelope =
        build_boundary_package_envelope_v2(signer, 0, manifest, &OptionalBoundaryEvidence::default())?;
    let env_path = scratch_dir.join("lms-envelope.json");
    fs::write(
        &env_path,
        format!("{}\n", serde_json::to_string_pretty(&envelope).map_err(|e| e.to_string())?),
    )
    .map_err(|e| e.to_string())?;

    let pos = Command::new(witness_bin)
        .args([
            "verify-package-so",
            "--so",
            &so_path.to_string_lossy(),
            "--manifest",
            &env_path.to_string_lossy(),
            "--lms-pubkey-hex",
            &pubkey_hex,
        ])
        .output()
        .map_err(|e| e.to_string())?;
    if !pos.status.success() {
        return Err(format!(
            "verify-package-so positive failed: {}\n{}",
            String::from_utf8_lossy(&pos.stdout),
            String::from_utf8_lossy(&pos.stderr),
        ));
    }
    let pos_verdict: Value = serde_json::from_slice(&pos.stdout).map_err(|e| e.to_string())?;
    assert_authenticated_unreplayed_verdict(
        &pos_verdict,
        &ExpectedVerdict {
            abi_id: manifest["abi_id"].as_str(),
            npkg_blake3: None,
            exported_symbol_count: manifest["kernel_count"].as_u64(),
        },
    )?;

    let req_replay = Command::new(witness_bin)
        .args([
            "verify-package-so",
            "--so",
            &so_path.to_string_lossy(),
            "--manifest",
            &env_path.to_string_lossy(),
            "--lms-pubkey-hex",
            &pubkey_hex,
            "--require-replayed",
        ])
        .output()
        .map_err(|e| e.to_string())?;
    if req_replay.status.success() {
        return Err("--require-replayed MUST fail closed without evidence".to_string());
    }
    let rr_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&req_replay.stdout),
        String::from_utf8_lossy(&req_replay.stderr)
    );
    if !rr_out.contains("E_WITNESS_LIVE_REPLAY_REQUIRED") {
        return Err(format!("expected E_WITNESS_LIVE_REPLAY_REQUIRED, got: {rr_out}"));
    }

    let tampered_path = scratch_dir.join("libnoble_crypto_tampered.so");
    let mut tampered = elf.to_vec();
    tampered[0x1000] ^= 0x01;
    fs::write(&tampered_path, &tampered).map_err(|e| e.to_string())?;
    let neg = Command::new(witness_bin)
        .args([
            "verify-package-so",
            "--so",
            &tampered_path.to_string_lossy(),
            "--manifest",
            &env_path.to_string_lossy(),
            "--lms-pubkey-hex",
            &pubkey_hex,
        ])
        .output()
        .map_err(|e| e.to_string())?;
    let neg_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&neg.stdout),
        String::from_utf8_lossy(&neg.stderr)
    );
    if neg.status.success() || !neg_out.contains("E_WITNESS_SO_DIGEST_MISMATCH") {
        return Err(format!("1-bit tampered .so must fail with E_WITNESS_SO_DIGEST_MISMATCH: {neg_out}"));
    }

    let ifunc_elf = patch_first_symbol_to_ifunc(elf)?;
    let ifunc_path = scratch_dir.join("libnoble_crypto_ifunc.so");
    fs::write(&ifunc_path, &ifunc_elf).map_err(|e| e.to_string())?;
    let ifunc_aud = verify_so_matches_lean_proofs(repo_root, &ifunc_elf, manifest);
    if !ifunc_aud.as_ref().is_err_and(|e| e.contains("E_ELF_FORBIDDEN_IFUNC")) {
        return Err(format!("expected E_ELF_FORBIDDEN_IFUNC, got {ifunc_aud:?}"));
    }
    let mut ifunc_manifest = manifest.clone();
    ifunc_manifest["so_blake3"] = json!(blake3_hex(&ifunc_elf));
    let ifunc_env = build_boundary_package_envelope_v2(
        signer,
        2,
        &ifunc_manifest,
        &OptionalBoundaryEvidence::default(),
    )?;
    let ifunc_env_path = scratch_dir.join("lms-envelope-ifunc.json");
    fs::write(
        &ifunc_env_path,
        format!("{}\n", serde_json::to_string_pretty(&ifunc_env).map_err(|e| e.to_string())?),
    )
    .map_err(|e| e.to_string())?;
    let ifunc_run = Command::new(witness_bin)
        .args([
            "verify-package-so",
            "--so",
            &ifunc_path.to_string_lossy(),
            "--manifest",
            &ifunc_env_path.to_string_lossy(),
            "--lms-pubkey-hex",
            &pubkey_hex,
        ])
        .output()
        .map_err(|e| e.to_string())?;
    let ifunc_out = format!(
        "{}\n{}",
        String::from_utf8_lossy(&ifunc_run.stdout),
        String::from_utf8_lossy(&ifunc_run.stderr)
    );
    if ifunc_run.status.success() || !ifunc_out.contains("E_WITNESS_ELF_IFUNC_FORBIDDEN") {
        return Err(format!(
            "re-signed IFUNC .so must fail with E_WITNESS_ELF_IFUNC_FORBIDDEN: {ifunc_out}"
        ));
    }

    let receipt = json!({
        "schema": "noble-crypto-so-verify-package-auth-receipt/v2",
        "passed": true,
        "evidence_tier": AUTHENTICATED_BYTES_TIER,
        "semantic_admission": false,
        "positive_verdict": pos_verdict,
        "negative_controls": {
            "require_replayed_rejected": true,
            "require_replayed_error_code": "E_WITNESS_LIVE_REPLAY_REQUIRED",
            "one_bit_pf_x_tamper_rejected": true,
            "one_bit_pf_x_error_code": "E_WITNESS_SO_DIGEST_MISMATCH",
            "dynsym_ifunc_elf_auditor_rejected": true,
            "dynsym_ifunc_resigned_witness_check_rejected": true,
            "dynsym_ifunc_resigned_witness_check_error_code": "E_WITNESS_ELF_IFUNC_FORBIDDEN",
        },
        "skipped": ["symbol_receipt_positive", "live_replay_positive"],
        "skip_reason": "receipt and replay evidence require an independent --evidence-dir",
    });
    Ok((receipt, env_path, pubkey_hex))
}

fn compile_npkg_zero_copy_kats_bin(repo_root: &Path, scratch_dir: &Path) -> Result<PathBuf, String> {
    let clang = find_clang_bin()?;
    let src = repo_root.join("tools/noble-crypto-so/npkg_zero_copy_kats.c");
    let inc_dir = repo_root.join("tools/noble-pack/include");
    let out_bin = scratch_dir.join("npkg_zero_copy_kats");
    let cc = Command::new(&clang)
        .args([
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            &format!("-I{}", inc_dir.display()),
            &src.to_string_lossy(),
            "-o",
            &out_bin.to_string_lossy(),
        ])
        .output()
        .map_err(|e| format!("failed spawning clang: {e}"))?;
    if !cc.status.success() {
        return Err(format!(
            "clang compile npkg_zero_copy_kats.c failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        ));
    }
    Ok(out_bin)
}

fn run_npkg_zero_copy_kats(
    kats_bin: &Path,
    npkg_path: &Path,
    tamper_tmp_dir: Option<&Path>,
) -> Result<Value, String> {
    let mut args = vec![npkg_path.to_string_lossy().into_owned()];
    if let Some(td) = tamper_tmp_dir {
        args.push("--tamper-tmp-dir".to_string());
        args.push(td.to_string_lossy().into_owned());
    }
    let out = Command::new(kats_bin)
        .args(&args)
        .output()
        .map_err(|e| format!("failed running npkg_zero_copy_kats: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "npkg_zero_copy_kats failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let receipt: Value = serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
    if receipt["passed"].as_bool() != Some(true)
        || receipt["kernels_verified"].as_u64() != Some(14)
        || receipt["zero_copy_mmap"].as_bool() != Some(true)
        || receipt["dlopen_used"].as_bool() != Some(false)
        || receipt["tamper_mmap_prot_exec_calls"].as_u64() != Some(0)
    {
        return Err(format!("unexpected npkg_zero_copy_kats receipt: {receipt}"));
    }
    Ok(receipt)
}

fn run_zen5_prot_none_fuzz(
    repo_root: &Path,
    so_path: &Path,
    scratch_dir: &Path,
) -> Result<Value, String> {
    let clang = find_clang_bin()?;
    let src = repo_root.join("tools/noble-crypto-so/zen5_prot_none_fuzz.c");
    let bin = scratch_dir.join("zen5_prot_none_fuzz");
    let cc = Command::new(&clang)
        .args([
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            &src.to_string_lossy(),
            "-ldl",
            "-o",
            &bin.to_string_lossy(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    if !cc.status.success() {
        return Err(format!(
            "clang compile zen5_prot_none_fuzz.c failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        ));
    }
    let run = Command::new(&bin)
        .arg(so_path)
        .output()
        .map_err(|e| e.to_string())?;
    if !run.status.success() {
        return Err(format!(
            "zen5_prot_none_fuzz failed:\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        ));
    }
    let receipt: Value = serde_json::from_slice(&run.stdout).map_err(|e| e.to_string())?;
    if receipt["passed"].as_bool() != Some(true)
        || receipt["total_live_calls"].as_u64().unwrap_or(0) < 9500
        || receipt["mismatches"].as_u64() != Some(0)
        || receipt["sigsegv"].as_u64() != Some(0)
        || receipt["callee_saved_clobbers"].as_u64() != Some(0)
        || receipt["canary_violations"].as_u64() != Some(0)
        || receipt["negative_controls_passed"].as_u64().unwrap_or(0) == 0
        || receipt["stack_poison_pattern"].as_str() != Some("0xA5A5A5A5DEADBEEF")
    {
        return Err(format!("zen5_prot_none_fuzz receipt check failed: {receipt}"));
    }
    Ok(receipt)
}

fn verify_npkg_and_atomic_swap(
    bundle_path: &Path,
    slot_dir: &Path,
    expected_abi_id: &str,
    pubkey_json_path: &Path,
    witness_bin: &Path,
    iroh_bin: &Path,
    staging_dir: &Path,
) -> Result<Value, String> {
    let insp = Command::new(iroh_bin)
        .args(["inspect-slot", "--bundle", &bundle_path.to_string_lossy()])
        .output()
        .map_err(|e| e.to_string())?;
    if !insp.status.success() {
        return Ok(json!({
            "swapped": false,
            "rejected": true,
            "stage": "iroh_inspect",
            "error": String::from_utf8_lossy(&insp.stderr).trim(),
        }));
    }
    let inspect: Value = serde_json::from_slice(&insp.stdout).map_err(|e| e.to_string())?;
    if inspect["status"].as_str() != Some("self_consistent_unverified")
        || inspect["admitted"].as_bool() != Some(false)
    {
        return Err(format!("unexpected iroh inspect-slot status: {inspect}"));
    }
    if inspect["abi_id"].as_str() != Some(expected_abi_id) {
        return Ok(json!({
            "swapped": false,
            "rejected": true,
            "stage": "abi_mismatch",
            "error": format!("abi_id {:?} != {expected_abi_id}", inspect["abi_id"]),
        }));
    }
    let art_b3 = inspect["artifact_blake3"]
        .as_str()
        .ok_or("inspect missing artifact_blake3")?;
    let wire: Value =
        serde_json::from_slice(&fs::read(bundle_path).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let npkg_bytes = decode_hex(wire["artifact_bytes_hex"].as_str().unwrap_or(""))?;
    if blake3_hex(&npkg_bytes) != art_b3 {
        return Err("wire artifact_bytes_hex blake3 mismatch".to_string());
    }

    fs::create_dir_all(staging_dir).map_err(|e| e.to_string())?;
    let staged_npkg = staging_dir.join(format!("staged-{art_b3}.npkg"));
    fs::write(&staged_npkg, &npkg_bytes).map_err(|e| e.to_string())?;

    let check = Command::new(witness_bin)
        .args([
            "verify-npkg",
            "--npkg",
            &staged_npkg.to_string_lossy(),
            "--pubkey-json",
            &pubkey_json_path.to_string_lossy(),
        ])
        .output()
        .map_err(|e| e.to_string())?;
    let _ = fs::remove_file(&staged_npkg);

    if !check.status.success() {
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&check.stdout),
            String::from_utf8_lossy(&check.stderr)
        );
        let err_code = extract_e_code(&combined).unwrap_or_else(|| "E_WITNESS_REJECTED".to_string());
        return Ok(json!({
            "swapped": false,
            "rejected": true,
            "stage": "verify_npkg",
            "error_code": err_code,
            "output": combined.trim(),
        }));
    }
    let verdict: Value = serde_json::from_slice(&check.stdout).map_err(|e| e.to_string())?;
    assert_authenticated_unreplayed_verdict(
        &verdict,
        &ExpectedVerdict {
            abi_id: Some(expected_abi_id),
            npkg_blake3: Some(art_b3),
            exported_symbol_count: None,
        },
    )?;

    fs::create_dir_all(slot_dir).map_err(|e| e.to_string())?;
    let slot_npkg_path = slot_dir.join(format!("{expected_abi_id}.npkg"));
    let slot_receipt_path = slot_dir.join(format!("{expected_abi_id}.slot.json"));

    let new_step = inspect["claimed_step_bound"].as_u64().unwrap_or(u64::MAX);
    let new_stack = inspect["claimed_stack_bytes"].as_u64().unwrap_or(u64::MAX);
    if slot_receipt_path.is_file() {
        let cur: Value =
            serde_json::from_slice(&fs::read(&slot_receipt_path).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        let cur_step = cur["claimed_step_bound"].as_u64().unwrap_or(u64::MAX);
        let cur_stack = cur["claimed_stack_bytes"].as_u64().unwrap_or(u64::MAX);
        if !(new_step < cur_step || (new_step == cur_step && new_stack < cur_stack)) {
            return Ok(json!({
                "swapped": false,
                "rejected": false,
                "retained": true,
                "active_npkg_blake3": cur["npkg_blake3"],
            }));
        }
    }

    let tmp_npkg = slot_dir.join(format!(".{expected_abi_id}.npkg.tmp.{}", std::process::id()));
    let tmp_rcpt = slot_dir.join(format!(".{expected_abi_id}.slot.json.tmp.{}", std::process::id()));
    fs::write(&tmp_npkg, &npkg_bytes).map_err(|e| e.to_string())?;
    fs::rename(&tmp_npkg, &slot_npkg_path).map_err(|e| e.to_string())?;

    let slot_receipt = json!({
        "schema": "noble-crypto-npkg-slot-receipt/v2",
        "status": verdict["status"],
        "authenticated": verdict["authenticated"],
        "admitted": verdict["admitted"],
        "verified": verdict["verified"],
        "live_replayed": verdict["live_replayed"],
        "independent_kernel_verified": verdict["independent_kernel_verified"],
        "semantic_admission": false,
        "verification_depth": null,
        "install_policy": "authenticated_bytes_no_semantic_admission",
        "abi_id": expected_abi_id,
        "doc_key": inspect["doc_key"],
        "bundle_blake3": inspect["bundle_blake3"],
        "npkg_blake3": verdict["npkg_blake3"],
        "header_blake3": verdict["header_blake3"],
        "so_blake3": verdict["so_blake3"],
        "artifact_blake3": verdict["artifact_blake3"],
        "exec_text_blake3": verdict["exec_text_blake3"],
        "unverified_text_bytes": verdict["unverified_text_bytes"],
        "exported_symbol_count": verdict["exported_symbol_count"],
        "authenticated_symbol_count": verdict["authenticated_symbol_count"],
        "verified_symbol_count": verdict["verified_symbol_count"],
        "claimed_step_bound": new_step,
        "claimed_stack_bytes": new_stack,
    });
    fs::write(
        &tmp_rcpt,
        format!("{}\n", serde_json::to_string_pretty(&slot_receipt).map_err(|e| e.to_string())?),
    )
    .map_err(|e| e.to_string())?;
    fs::rename(&tmp_rcpt, &slot_receipt_path).map_err(|e| e.to_string())?;

    Ok(json!({
        "swapped": true,
        "rejected": false,
        "slot_npkg_path": slot_npkg_path.to_string_lossy(),
        "slot_receipt": slot_receipt,
    }))
}

fn extract_e_code(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i + 2 < bytes.len() {
        if bytes[i] == b'E' && bytes[i + 1] == b'_' {
            let mut j = i + 2;
            while j < bytes.len()
                && (bytes[j].is_ascii_uppercase() || bytes[j].is_ascii_digit() || bytes[j] == b'_')
            {
                j += 1;
            }
            if j > i + 2 {
                return Some(text[i..j].to_string());
            }
        }
        i += 1;
    }
    None
}

fn run_iroh_reject_invalid_witness(
    iroh_bin: &Path,
    witness_bin: &Path,
    bundle_path: &Path,
    pubkey_json_path: &Path,
    abi_id: &str,
    work_dir: &Path,
) -> Result<Value, String> {
    let mut serve = Command::new(iroh_bin)
        .args([
            "serve",
            "--bundle",
            &bundle_path.to_string_lossy(),
            "--author",
            "peer-static",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed spawning iroh serve: {e}"))?;

    let banner = {
        use std::io::Read;
        let mut stdout = serve.stdout.take().ok_or("iroh serve missing stdout")?;
        let mut buf = String::new();
        let mut chunk = [0u8; 4096];
        loop {
            let n = stdout.read(&mut chunk).map_err(|e| e.to_string())?;
            if n == 0 {
                let _ = serve.kill();
                let _ = serve.wait();
                return Err("iroh serve closed stdout before banner".to_string());
            }
            buf.push_str(&String::from_utf8_lossy(&chunk[..n]));
            let trimmed = buf.trim();
            if trimmed.starts_with('{') && trimmed.ends_with('}') {
                if let Ok(parsed) = serde_json::from_str::<Value>(trimmed) {
                    break parsed;
                }
            }
        }
    };

    let quic_out_dir = work_dir.join("quic-reject-slots");
    let staging = work_dir.join("quic-reject-staging");
    let endpoint_addr = banner["endpoint_addr"]
        .as_str()
        .ok_or("iroh serve banner missing endpoint_addr")?;

    let pull = Command::new(iroh_bin)
        .args([
            "pull",
            "--abi-id",
            abi_id,
            "--peer",
            endpoint_addr,
            "--out-dir",
            &quic_out_dir.to_string_lossy(),
            "--witness-bin",
            &witness_bin.to_string_lossy(),
            "--pubkey-json",
            &pubkey_json_path.to_string_lossy(),
            "--staging-dir",
            &staging.to_string_lossy(),
        ])
        .output();

    let _ = serve.kill();
    let _ = serve.wait();

    let pull = pull.map_err(|e| format!("failed spawning iroh pull: {e}"))?;
    if !pull.status.success() {
        return Err(format!(
            "iroh pull (reject) failed: {}\n{}",
            String::from_utf8_lossy(&pull.stdout),
            String::from_utf8_lossy(&pull.stderr),
        ));
    }
    let pull_json: Value = serde_json::from_slice(&pull.stdout).map_err(|e| e.to_string())?;
    if pull_json["status"].as_str() != Some("pull_complete")
        || pull_json["candidates_seen"].as_u64() != Some(1)
        || pull_json["installed_or_swapped"].as_u64() != Some(0)
        || pull_json["rejected"].as_u64() != Some(1)
    {
        return Err(format!("unexpected iroh reject pull result: {pull_json}"));
    }

    Ok(json!({
        "endpoint_id": banner["endpoint_id"],
        "doc_key": banner["doc_key"],
        "blob_hash": banner["blob_hash"],
        "candidates_seen": pull_json["candidates_seen"],
        "rejected": pull_json["rejected"],
        "installed_or_swapped": pull_json["installed_or_swapped"],
    }))
}

pub fn run_iroh_hotswap_e2e(
    repo_root: &Path,
    run_iroh: bool,
    work_dir_override: Option<&Path>,
) -> Result<Value, String> {
    let own_temp = work_dir_override.is_none();
    let work_dir = match work_dir_override {
        Some(d) => {
            fs::create_dir_all(d).map_err(|e| e.to_string())?;
            d.to_path_buf()
        }
        None => make_temp_dir("noble-iroh-hotswap")?,
    };

    let result = (|| -> Result<Value, String> {
        let witness_bin = find_witness_check_bin(repo_root)?;
        let iroh_bin = find_iroh_store_bin(repo_root)?;
        let signer = TestLmsSigner::dev_ci_default();
        let pubkey_hex = signer.public_key_hex();
        let pubkey_json_path = work_dir.join("lms-pubkey.json");
        fs::write(
            &pubkey_json_path,
            format!("{}\n", serde_json::to_string_pretty(&json!({ "lms_pubkey_hex": pubkey_hex })).unwrap_or_default()),
        )
        .map_err(|e| e.to_string())?;

        let kats_bin = compile_npkg_zero_copy_kats_bin(repo_root, &work_dir)?;

        let rev1_dir = work_dir.join("rev1");
        let rev2_dir = work_dir.join("rev2");
        let rev1 = build_lib_noble_crypto(
            repo_root,
            &rev1_dir,
            &BuildCryptoOptions {
                emit_npkg: false,
                ..BuildCryptoOptions::default()
            },
        )?;
        let linked_prefix: Vec<String> = LINKED_PREFIX_OFFSETS
            .iter()
            .map(|(s, _)| (*s).to_string())
            .collect();
        let mut trailing: Vec<String> = KERNEL_SPECS
            .iter()
            .map(|k| k.symbol.to_string())
            .filter(|s| !linked_prefix.contains(s))
            .collect();
        trailing.reverse();
        let mut rev2_order = linked_prefix;
        rev2_order.extend(trailing);
        let rev2 = build_lib_noble_crypto(
            repo_root,
            &rev2_dir,
            &BuildCryptoOptions {
                symbol_order: Some(rev2_order),
                emit_npkg: false,
                ..BuildCryptoOptions::default()
            },
        )?;
        if rev1.manifest["abi_id"] != rev2.manifest["abi_id"] {
            return Err("rev1 and rev2 must share exact abi_id".to_string());
        }
        if rev1.manifest["so_blake3"] == rev2.manifest["so_blake3"] {
            return Err("rev1 and rev2 must be distinct .so builds".to_string());
        }
        let abi_id = rev1.manifest["abi_id"].as_str().unwrap_or("").to_string();

        let rev1_env = build_boundary_package_envelope_v2(
            &signer,
            0,
            &rev1.manifest,
            &OptionalBoundaryEvidence::default(),
        )?;
        let rev2_env = build_boundary_package_envelope_v2(
            &signer,
            1,
            &rev2.manifest,
            &OptionalBoundaryEvidence::default(),
        )?;
        let rev1_env_path = rev1_dir.join("rev1-lms-envelope.json");
        let rev2_env_path = rev2_dir.join("rev2-lms-envelope.json");
        fs::write(&rev1_env_path, format!("{}\n", serde_json::to_string_pretty(&rev1_env).unwrap_or_default()))
            .map_err(|e| e.to_string())?;
        fs::write(&rev2_env_path, format!("{}\n", serde_json::to_string_pretty(&rev2_env).unwrap_or_default()))
            .map_err(|e| e.to_string())?;

        let rev1_npkg = pack_lib_noble_crypto_npkg(
            repo_root,
            &rev1.so_path,
            &rev1.manifest_path,
            &rev1_dir.join("libnoble_crypto.npkg"),
            None,
            Some(&rev1_env_path),
            None,
        )?;
        let rev2_npkg = pack_lib_noble_crypto_npkg(
            repo_root,
            &rev2.so_path,
            &rev2.manifest_path,
            &rev2_dir.join("libnoble_crypto.npkg"),
            None,
            Some(&rev2_env_path),
            None,
        )?;

        let empty_witness_path = work_dir.join("empty-witness.json");
        fs::write(&empty_witness_path, "{}\n").map_err(|e| e.to_string())?;

        let publish_bundle = |npkg_path: &Path, manifest: &Value, step: u64, out_path: &Path| -> Result<Value, String> {
            let out = Command::new(&iroh_bin)
                .args([
                    "publish",
                    "--spec-id",
                    manifest["spec_id"].as_str().unwrap_or(""),
                    "--contract-id",
                    manifest["contract_id"].as_str().unwrap_or(""),
                    "--abi-id",
                    manifest["abi_id"].as_str().unwrap_or(""),
                    "--isa",
                    "x86_64_baseline",
                    "--step-bound",
                    &step.to_string(),
                    "--stack-bytes",
                    &manifest["max_stack_bound_bytes"].as_u64().unwrap_or(0).to_string(),
                    "--artifact",
                    &npkg_path.to_string_lossy(),
                    "--witness",
                    &empty_witness_path.to_string_lossy(),
                    "--out",
                    &out_path.to_string_lossy(),
                ])
                .output()
                .map_err(|e| e.to_string())?;
            if !out.status.success() {
                return Err(format!(
                    "noble-iroh-store publish failed: {}\n{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr),
                ));
            }
            serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())
        };

        let rev1_bundle_path = work_dir.join("rev1.bundle.json");
        let rev2_bundle_path = work_dir.join("rev2.bundle.json");
        let rev1_pub = publish_bundle(&rev1_npkg.npkg_path, &rev1.manifest, 1000, &rev1_bundle_path)?;
        let rev2_pub = publish_bundle(&rev2_npkg.npkg_path, &rev2.manifest, 500, &rev2_bundle_path)?;

        let tampered_npkg_path = work_dir.join("libnoble_crypto_tampered.npkg");
        let mut tampered_bytes = rev2_npkg.npkg_bytes.clone();
        let exec_off = rev2_npkg.pack_info["exec_text_off"].as_u64().unwrap_or(4096) as usize;
        tampered_bytes[exec_off] ^= 0x01;
        fs::write(&tampered_npkg_path, &tampered_bytes).map_err(|e| e.to_string())?;
        let tampered_bundle_path = work_dir.join("tampered.bundle.json");
        publish_bundle(&tampered_npkg_path, &rev2.manifest, 100, &tampered_bundle_path)?;

        let wire_corrupt_path = work_dir.join("wire-corrupt.bundle.json");
        let mut wire_obj: Value =
            serde_json::from_slice(&fs::read(&rev2_bundle_path).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        wire_obj["claimed_step_bound"] = json!(1);
        fs::write(&wire_corrupt_path, serde_json::to_string(&wire_obj).unwrap_or_default())
            .map_err(|e| e.to_string())?;
        let corrupt_insp = Command::new(&iroh_bin)
            .args(["inspect-slot", "--bundle", &wire_corrupt_path.to_string_lossy()])
            .output()
            .map_err(|e| e.to_string())?;
        if corrupt_insp.status.success() {
            return Err("wire-corrupted ImplBundle MUST be rejected by inspect-slot".to_string());
        }

        let quic_result = if run_iroh {
            Some(run_iroh_reject_invalid_witness(
                &iroh_bin,
                &witness_bin,
                &rev1_bundle_path,
                &pubkey_json_path,
                &abi_id,
                &work_dir,
            )?)
        } else {
            None
        };

        let slot_dir = work_dir.join("active-slots");
        let staging_dir = work_dir.join("verify-staging");

        let swap1 = verify_npkg_and_atomic_swap(
            &rev1_bundle_path,
            &slot_dir,
            &abi_id,
            &pubkey_json_path,
            &witness_bin,
            &iroh_bin,
            &staging_dir,
        )?;
        if swap1["swapped"].as_bool() != Some(true) {
            return Err(format!("rev1.npkg install failed: {swap1}"));
        }
        run_npkg_zero_copy_kats(&kats_bin, Path::new(swap1["slot_npkg_path"].as_str().unwrap_or("")), None)?;

        let swap_tamper = verify_npkg_and_atomic_swap(
            &tampered_bundle_path,
            &slot_dir,
            &abi_id,
            &pubkey_json_path,
            &witness_bin,
            &iroh_bin,
            &staging_dir,
        )?;
        if swap_tamper["swapped"].as_bool() != Some(false)
            || swap_tamper["rejected"].as_bool() != Some(true)
        {
            return Err(format!("1-bit tampered .npkg MUST NOT swap: {swap_tamper}"));
        }

        let swap2 = verify_npkg_and_atomic_swap(
            &rev2_bundle_path,
            &slot_dir,
            &abi_id,
            &pubkey_json_path,
            &witness_bin,
            &iroh_bin,
            &staging_dir,
        )?;
        if swap2["swapped"].as_bool() != Some(true) {
            return Err(format!("rev2.npkg hot-swap failed: {swap2}"));
        }
        run_npkg_zero_copy_kats(&kats_bin, Path::new(swap2["slot_npkg_path"].as_str().unwrap_or("")), None)?;

        Ok(json!({
            "schema": "noble-iroh-crypto-npkg-hotswap-receipt/v2",
            "passed": true,
            "container_format": "npkg",
            "evidence_tier": "authenticated_bytes",
            "semantic_admission": false,
            "zero_copy_mmap_verified": true,
            "dlopen_used": false,
            "abi_id": abi_id,
            "rev1_npkg_blake3": rev1_npkg.npkg_blake3,
            "rev1_so_blake3": rev1.manifest["so_blake3"],
            "rev1_doc_key": rev1_pub["doc_key"],
            "rev1_bundle_blake3": rev1_pub["bundle_blake3"],
            "rev2_npkg_blake3": rev2_npkg.npkg_blake3,
            "rev2_so_blake3": rev2.manifest["so_blake3"],
            "rev2_doc_key": rev2_pub["doc_key"],
            "rev2_bundle_blake3": rev2_pub["bundle_blake3"],
            "tamper_rejected_before_swap": true,
            "tamper_error_code": swap_tamper["error_code"],
            "wire_corrupt_rejected_by_iroh_inspect": true,
            "iroh_quic_invalid_witness_rejected": quic_result,
            "authenticated_hotswap_verified": true,
            "final_active_npkg_blake3": rev2_npkg.npkg_blake3,
        }))
    })();

    if own_temp {
        let _ = fs::remove_dir_all(&work_dir);
    }
    result
}

pub fn run_verify_and_smoke(
    repo_root: &Path,
    stage: &str,
    so_dir: Option<&Path>,
    out_json: Option<&Path>,
    evidence_dir: Option<&Path>,
    independent_pubkey_json: Option<&Path>,
) -> Result<Value, String> {
    if !matches!(stage, "all" | "verify-package-so") || (stage != "all" && evidence_dir.is_some()) {
        return Err("Expected --stage all or verify-package-so; independent evidence requires all".to_string());
    }
    if evidence_dir.is_some() != independent_pubkey_json.is_some() {
        return Err("--evidence-dir and --independent-pubkey-json must be supplied together".to_string());
    }

    let scratch_dir = make_temp_dir("noble-crypto-so")?;
    let result = (|| -> Result<Value, String> {
        let signer = TestLmsSigner::dev_ci_default();
        let witness_bin = find_witness_check_bin(repo_root)?;

        if stage == "verify-package-so" {
            let so_dir = so_dir.ok_or("--stage verify-package-so requires --so-dir <DIR>")?;
            let so_path = so_dir.join("libnoble_crypto.so");
            let manifest_path = so_dir.join("noble-crypto-manifest.json");
            let elf = fs::read(&so_path).map_err(|e| e.to_string())?;
            let manifest: Value =
                serde_json::from_slice(&fs::read(&manifest_path).map_err(|e| e.to_string())?)
                    .map_err(|e| e.to_string())?;
            run_parser_negative_controls()?;
            verify_so_matches_lean_proofs(repo_root, &elf, &manifest)?;
            let (verdict, _, _) = run_verify_package_so_auth_gate(
                repo_root,
                &so_path,
                &manifest,
                &elf,
                &scratch_dir,
                &witness_bin,
                &signer,
            )?;
            return Ok(verdict);
        }

        run_parser_negative_controls()?;
        let built = build_lib_noble_crypto(
            repo_root,
            &scratch_dir,
            &BuildCryptoOptions {
                emit_npkg: true,
                ..BuildCryptoOptions::default()
            },
        )?;
        let manifest = &built.manifest;
        if manifest["kernel_count"].as_u64() != Some(14)
            || manifest["text_len_bytes"].as_u64() != Some(12967)
            || manifest["max_stack_bound_bytes"].as_u64() != Some(264)
            || manifest["uncovered_rx_bytes"].as_u64() != Some(0)
            || manifest["semantic_admission"].as_bool() != Some(false)
        {
            return Err("unexpected manifest invariants in verify-and-smoke".to_string());
        }

        let (verify_gate, env_path, pubkey_hex) = run_verify_package_so_auth_gate(
            repo_root,
            &built.so_path,
            manifest,
            &built.elf,
            &scratch_dir,
            &witness_bin,
            &signer,
        )?;

        let pubkey_json_path = scratch_dir.join("lms-pubkey.json");
        fs::write(
            &pubkey_json_path,
            format!("{}\n", serde_json::to_string_pretty(&json!({ "lms_pubkey_hex": pubkey_hex })).unwrap_or_default()),
        )
        .map_err(|e| e.to_string())?;

        let npkg = pack_lib_noble_crypto_npkg(
            repo_root,
            &built.so_path,
            &built.manifest_path,
            &scratch_dir.join("libnoble_crypto_signed.npkg"),
            None,
            Some(&env_path),
            None,
        )?;

        let static_run = Command::new(&witness_bin)
            .args([
                "verify-npkg",
                "--npkg",
                &npkg.npkg_path.to_string_lossy(),
                "--pubkey-json",
                &pubkey_json_path.to_string_lossy(),
            ])
            .output()
            .map_err(|e| e.to_string())?;
        if !static_run.status.success() {
            return Err(format!(
                "verify-npkg static failed: {}\n{}",
                String::from_utf8_lossy(&static_run.stdout),
                String::from_utf8_lossy(&static_run.stderr)
            ));
        }
        let static_verdict: Value =
            serde_json::from_slice(&static_run.stdout).map_err(|e| e.to_string())?;
        assert_authenticated_unreplayed_verdict(
            &static_verdict,
            &ExpectedVerdict {
                abi_id: manifest["abi_id"].as_str(),
                npkg_blake3: Some(&npkg.npkg_blake3),
                exported_symbol_count: manifest["kernel_count"].as_u64(),
            },
        )?;

        let pins_path = scratch_dir.join("spec-pins.json");
        let pins = build_spec_pins_manifest(manifest, None, "none")?;
        fs::write(&pins_path, format!("{}\n", serde_json::to_string_pretty(&pins).unwrap_or_default()))
            .map_err(|e| e.to_string())?;
        let keyless_run = Command::new(&witness_bin)
            .args([
                "verify-npkg",
                "--npkg",
                &npkg.npkg_path.to_string_lossy(),
                "--pinned-spec-manifest",
                &pins_path.to_string_lossy(),
            ])
            .output()
            .map_err(|e| e.to_string())?;
        if !keyless_run.status.success() {
            return Err(format!(
                "verify-npkg keyless failed: {}\n{}",
                String::from_utf8_lossy(&keyless_run.stdout),
                String::from_utf8_lossy(&keyless_run.stderr)
            ));
        }
        let keyless_verdict: Value =
            serde_json::from_slice(&keyless_run.stdout).map_err(|e| e.to_string())?;
        assert_authenticated_unreplayed_verdict(
            &keyless_verdict,
            &ExpectedVerdict {
                abi_id: manifest["abi_id"].as_str(),
                npkg_blake3: Some(&npkg.npkg_blake3),
                exported_symbol_count: manifest["kernel_count"].as_u64(),
            },
        )?;

        let evidence_gate = if let (Some(ed), Some(pk)) = (evidence_dir, independent_pubkey_json) {
            let ev = load_transport_evidence(ed, manifest, &witness_bin, pk)?;
            let packed = pack_lib_noble_crypto_npkg(
                repo_root,
                &built.so_path,
                &built.manifest_path,
                &scratch_dir.join("libnoble_crypto_evidence.npkg"),
                Some(&ed.join("symbol-receipts.json")),
                Some(&ed.join("approval.json")),
                None,
            )?;
            let live = Command::new(&witness_bin)
                .args([
                    "verify-npkg",
                    "--npkg",
                    &packed.npkg_path.to_string_lossy(),
                    "--pubkey-json",
                    &pk.to_string_lossy(),
                    "--symbol-exports-dir",
                    &ev.exports_dir.to_string_lossy(),
                    "--require-replayed",
                ])
                .output()
                .map_err(|e| e.to_string())?;
            if !live.status.success() {
                return Err(format!(
                    "verify-npkg evidence replay failed: {}\n{}",
                    String::from_utf8_lossy(&live.stdout),
                    String::from_utf8_lossy(&live.stderr)
                ));
            }
            let live_v: Value = serde_json::from_slice(&live.stdout).map_err(|e| e.to_string())?;
            assert_statement_checked_unadmitted_verdict(
                &live_v,
                &ExpectedVerdict {
                    abi_id: manifest["abi_id"].as_str(),
                    npkg_blake3: Some(&packed.npkg_blake3),
                    exported_symbol_count: manifest["kernel_count"].as_u64(),
                },
            )?;
            Some(json!({
                "schema": "noble-crypto-npkg-verify-evidence-receipt/v1",
                "passed": true,
                "evidence_tier": "STATEMENT_CHECKED",
                "replay_is_diagnostic_only": true,
                "semantic_admission": false,
                "live_replay_verdict": live_v,
            }))
        } else {
            None
        };

        let kats_bin = compile_npkg_zero_copy_kats_bin(repo_root, &scratch_dir)?;
        let kat_receipt = run_npkg_zero_copy_kats(&kats_bin, &npkg.npkg_path, Some(&scratch_dir))?;
        let fuzz_receipt = run_zen5_prot_none_fuzz(repo_root, &built.so_path, &scratch_dir)?;
        let iroh_receipt =
            run_iroh_hotswap_e2e(repo_root, true, Some(&scratch_dir.join("iroh-e2e")))?;

        Ok(json!({
            "schema": "noble-crypto-so-verify-and-smoke/v2",
            "manifest": manifest,
            "evidence_tier": if evidence_gate.is_some() { "STATEMENT_CHECKED" } else { AUTHENTICATED_BYTES_TIER },
            "semantic_admission": false,
            "verify_package_so_gate": verify_gate,
            "evidence_gate": evidence_gate,
            "npkg_zero_copy_kats": kat_receipt,
            "zen5_fuzz": fuzz_receipt,
            "iroh_hotswap": iroh_receipt,
        }))
    })();

    let _ = fs::remove_dir_all(&scratch_dir);
    let report = result?;
    let payload = format!(
        "{}\n",
        serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
    );
    if let Some(out_p) = out_json {
        if let Some(parent) = out_p.parent() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        fs::write(out_p, &payload).map_err(|e| e.to_string())?;
    }
    print!("{payload}");
    Ok(report)
}

pub fn run_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let sub = args.first().map(String::as_str).unwrap_or("build");
    match sub {
        "build" | "build-so" => {
            let mut out_dir: Option<PathBuf> = None;
            let mut witness_path: Option<PathBuf> = None;
            let mut approval_path: Option<PathBuf> = None;
            let mut nld1_dir: Option<PathBuf> = None;
            let mut emit_npkg = true;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-dir" => {
                        i += 1;
                        out_dir = Some(PathBuf::from(args.get(i).ok_or("--out-dir needs value")?));
                    }
                    "--witness" => {
                        i += 1;
                        witness_path = Some(PathBuf::from(args.get(i).ok_or("--witness needs value")?));
                    }
                    "--approval" => {
                        i += 1;
                        approval_path = Some(PathBuf::from(args.get(i).ok_or("--approval needs value")?));
                    }
                    "--nld1-dir" => {
                        i += 1;
                        nld1_dir = Some(PathBuf::from(args.get(i).ok_or("--nld1-dir needs value")?));
                    }
                    "--no-npkg" => emit_npkg = false,
                    other => return Err(format!("unknown crypto-so build argument: {other}")),
                }
                i += 1;
            }
            let out_dir = out_dir.ok_or("usage: noble-tools crypto-so build --out-dir <DIR> [--nld1-dir <DIR>] [--witness <FILE>] [--approval <FILE>] [--no-npkg]")?;
            let built = build_lib_noble_crypto(
                repo_root,
                &out_dir,
                &BuildCryptoOptions {
                    emit_npkg,
                    witness_path,
                    approval_path,
                    nld1_dir,
                    ..BuildCryptoOptions::default()
                },
            )?;
            let summary = json!({
                "npkg_path": built.npkg.as_ref().map(|n| n.npkg_path.to_string_lossy().into_owned()),
                "npkg_blake3": built.npkg.as_ref().map(|n| n.npkg_blake3.clone()),
                "npkg_size_bytes": built.npkg.as_ref().map(|n| n.npkg_bytes.len()),
                "so_path": built.so_path.to_string_lossy(),
                "manifest_path": built.manifest_path.to_string_lossy(),
                "git_commit": built.manifest["git_commit"],
                "kernel_count": built.manifest["kernel_count"],
                "isa_required": built.manifest["isa_required"],
                "abi_id": built.manifest["abi_id"],
                "so_blake3": built.manifest["so_blake3"],
                "so_size_bytes": built.manifest["so_size_bytes"],
                "text_len_bytes": built.manifest["text_len_bytes"],
                "uncovered_rx_bytes": built.manifest["uncovered_rx_bytes"],
                "semantic_admission": built.manifest["semantic_admission"],
                "inter_symbol_padding_bytes": built.manifest["inter_symbol_padding_bytes"],
                "trailing_padding_bytes": built.manifest["trailing_padding_bytes"],
                "max_stack_bound_bytes": built.manifest["max_stack_bound_bytes"],
                "symbols": built.manifest["symbols"].as_array().unwrap_or(&Vec::new()).iter().map(|s| {
                    json!({
                        "name": s["name"],
                        "size_bytes": s["size_bytes"],
                        "vaddr": format!("0x{:x}", s["vaddr"].as_u64().unwrap_or(0)),
                        "stack_bound_bytes": s["stack_bound_bytes"],
                        "isa_required": s["isa_required"],
                    })
                }).collect::<Vec<_>>(),
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?
            );
            Ok(())
        }
        "verify-and-smoke" => {
            let mut stage = "all".to_string();
            let mut so_dir: Option<PathBuf> = None;
            let mut out_json: Option<PathBuf> = None;
            let mut evidence_dir: Option<PathBuf> = None;
            let mut independent_pubkey: Option<PathBuf> = None;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--stage" => {
                        i += 1;
                        stage = args.get(i).ok_or("--stage needs value")?.clone();
                    }
                    "--so-dir" => {
                        i += 1;
                        so_dir = Some(PathBuf::from(args.get(i).ok_or("--so-dir needs value")?));
                    }
                    "--out-json" => {
                        i += 1;
                        out_json = Some(PathBuf::from(args.get(i).ok_or("--out-json needs value")?));
                    }
                    "--evidence-dir" => {
                        i += 1;
                        evidence_dir = Some(PathBuf::from(args.get(i).ok_or("--evidence-dir needs value")?));
                    }
                    "--independent-pubkey-json" => {
                        i += 1;
                        independent_pubkey = Some(PathBuf::from(
                            args.get(i).ok_or("--independent-pubkey-json needs value")?,
                        ));
                    }
                    other => return Err(format!("unknown crypto-so verify-and-smoke argument: {other}")),
                }
                i += 1;
            }
            let _ = run_verify_and_smoke(
                repo_root,
                &stage,
                so_dir.as_deref(),
                out_json.as_deref(),
                evidence_dir.as_deref(),
                independent_pubkey.as_deref(),
            )?;
            Ok(())
        }
        "iroh-hotswap" => {
            let mut out_json: Option<PathBuf> = None;
            let mut run_iroh = true;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-json" => {
                        i += 1;
                        out_json = Some(PathBuf::from(args.get(i).ok_or("--out-json needs value")?));
                    }
                    "--no-iroh" => run_iroh = false,
                    other => return Err(format!("unknown crypto-so iroh-hotswap argument: {other}")),
                }
                i += 1;
            }
            let report = run_iroh_hotswap_e2e(repo_root, run_iroh, None)?;
            let payload = format!(
                "{}\n",
                serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
            );
            if let Some(p) = out_json {
                if let Some(parent) = p.parent() {
                    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                fs::write(p, &payload).map_err(|e| e.to_string())?;
            }
            print!("{payload}");
            Ok(())
        }
        "inspect-chunks" => {
            let mut out = Vec::with_capacity(KERNEL_SPECS.len());
            let mut total_bytes = 0usize;
            for spec in KERNEL_SPECS {
                let bytes = extract_lean_chunks(&repo_root.join(spec.lean_path), spec.def_name)?;
                total_bytes += bytes.len();
                out.push(json!({
                    "symbol": spec.symbol,
                    "bytes": bytes.len(),
                    "blake3": blake3_hex(&bytes),
                }));
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "kernel_count": out.len(),
                    "total_text_bytes": total_bytes,
                    "kernels": out,
                }))
                .map_err(|e| e.to_string())?
            );
            Ok(())
        }
        other => Err(format!(
            "unknown crypto-so subcommand '{other}' (expected: build, verify-and-smoke, iroh-hotswap, inspect-chunks)"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r2_p2_18_manifest_path_traversal_and_symlinks_rejected() {
        let root = make_temp_dir("noble-cryptoso-root").expect("root dir");
        let outside = make_temp_dir("noble-cryptoso-outside").expect("outside dir");
        let secret = outside.join("secret.lean");
        fs::write(&secret, "def x := 1\n").unwrap();
        let inside = root.join("ok.lean");
        fs::write(&inside, "def x := 1\n").unwrap();

        #[cfg(unix)]
        {
            use std::os::unix::fs::{symlink, PermissionsExt};
            let mode = fs::metadata(&root).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700, "make_temp_dir must create mode 0o700 dir");
            symlink(&secret, root.join("escape.lean")).unwrap();
        }

        assert!(resolve_confined_manifest_path(&root, "ok.lean").is_ok());

        for bad in ["", "/etc/passwd", "../secret.lean", "sub/../../secret.lean"] {
            let err = resolve_confined_manifest_path(&root, bad).unwrap_err();
            assert!(
                err.contains("E_MANIFEST_PATH_TRAVERSAL"),
                "expected E_MANIFEST_PATH_TRAVERSAL for `{bad}`, got: {err}"
            );
        }

        #[cfg(unix)]
        {
            let err = resolve_confined_manifest_path(&root, "escape.lean").unwrap_err();
            assert!(
                err.contains("E_MANIFEST_PATH_TRAVERSAL"),
                "expected E_MANIFEST_PATH_TRAVERSAL for symlink escape, got: {err}"
            );
        }

        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&outside);
    }

    #[test]
    fn r2_p2_18_malformed_elf_rejected_without_panics() {
        let root = make_temp_dir("noble-cryptoso-elf").expect("root dir");
        let empty_manifest = json!({ "symbols": [] });

        // 1. Truncated / OOB phoff & shoff
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        write_u16_le(&mut elf, 16, 3); // ET_DYN
        write_u16_le(&mut elf, 18, 62); // EM_X86_64
        write_u64_le(&mut elf, 32, 0xFFFF_0000); // OOB phoff
        write_u64_le(&mut elf, 40, 0xFFFF_0000); // OOB shoff
        write_u16_le(&mut elf, 54, 56);
        write_u16_le(&mut elf, 56, 4);
        write_u16_le(&mut elf, 58, 64);
        write_u16_le(&mut elf, 60, 3);
        let err = verify_so_matches_lean_proofs(&root, &elf, &empty_manifest).unwrap_err();
        assert!(err.contains("E_ELF_OOB"), "got: {err}");

        // 2. Build a valid minimal ELF, then test p_align == 0, shentsize == 0, nbucket == 0
        let built = build_elf64_shared_object(
            &[ElfKernelInput {
                symbol: "noble_test_fn".to_string(),
                bytes: vec![0xc3; 16],
                stack_bound_bytes: 0,
            }],
            62,
        )
        .expect("build valid elf");
        let valid_elf = built.elf;

        // 2a. Zero p_align on first PT_LOAD
        let mut zero_align = valid_elf.clone();
        let phoff = read_u64_le(&zero_align, 32).unwrap() as usize;
        write_u64_le(&mut zero_align, phoff + 48, 0);
        let err_align = verify_so_matches_lean_proofs(&root, &zero_align, &empty_manifest).unwrap_err();
        assert!(err_align.contains("E_ELF_BAD_ALIGN"), "got: {err_align}");

        // 2b. Zero shentsize
        let mut zero_shent = valid_elf.clone();
        write_u16_le(&mut zero_shent, 58, 0);
        assert!(verify_so_matches_lean_proofs(&root, &zero_shent, &empty_manifest).is_err());

        // 2c. Zero DT_HASH nbucket (must not divide by zero!)
        let mut zero_nbucket = valid_elf.clone();
        // Find DT_HASH offset from PT_DYNAMIC
        let phentsize = read_u16_le(&zero_nbucket, 54).unwrap() as usize;
        let phnum = read_u16_le(&zero_nbucket, 56).unwrap() as usize;
        let mut dyn_off = 0usize;
        let mut dyn_sz = 0usize;
        for i in 0..phnum {
            let b = phoff + i * phentsize;
            if read_u32_le(&zero_nbucket, b).unwrap() == 2 {
                dyn_off = read_u64_le(&zero_nbucket, b + 8).unwrap() as usize;
                dyn_sz = read_u64_le(&zero_nbucket, b + 32).unwrap() as usize;
            }
        }
        let mut hash_off = 0usize;
        for off in (0..dyn_sz).step_by(16) {
            if read_i64_le(&zero_nbucket, dyn_off + off).unwrap() == 4 {
                hash_off = read_u64_le(&zero_nbucket, dyn_off + off + 8).unwrap() as usize;
            }
        }
        write_u32_le(&mut zero_nbucket, hash_off, 0);
        let sym_manifest = json!({
            "symbols": [{
                "name": "noble_test_fn",
                "vaddr": 0x1000u64,
                "size_bytes": 16,
                "lean_proof": "ok.lean",
                "lean_def": "chunks",
                "lean_prog": "prog",
                "stack_bound_bytes": 0
            }]
        });
        let err_nb = verify_so_matches_lean_proofs(&root, &zero_nbucket, &sym_manifest).unwrap_err();
        assert!(err_nb.contains("E_ELF_BAD_HASH"), "got: {err_nb}");

        let _ = fs::remove_dir_all(&root);
    }
}
