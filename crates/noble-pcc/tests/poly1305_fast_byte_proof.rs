#![forbid(unsafe_code)]
//! Wave 16 Benchmark Finding #2 — Pinned Byte-Proof, Option B Syntactic Pre-Flight,
//! Triple-Kernel Toolchain Pinning, Live AMD Zen 5 `PROT_NONE` Fuzzing & RFC 8439 KAT
//! Integration Tests for `verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean`
//! (`noble_poly1305_mac`, 454 B baseline `x86_64` radix-2^64 `mul`/`add`/`adc`, 72 B static stack).

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES};

const POLY1305_FAST_CODE_LEN: usize = 454;
const POLY1305_FAST_STATIC_STACK_BYTES: u64 = 72;
const POLY1305_FAST_BLAKE3_HEX: &str =
    "5b6bd963acf8d62625898b476470d399ccfa0fc48e4d9dd7081526e9917203e9";

/// Verbatim 454-byte position-independent baseline `x86_64` radix-2^64 machine code proved in
/// `verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean` (`poly1305FastChunks`).
const POLY1305_FAST_MACHINE_BYTES: [u8; POLY1305_FAST_CODE_LEN] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0e, 0x48, 0x83, 0xfa, 0x02, 0x74, 0x08, 0x48, 0xc7, 0xc0, 0xd4,
    0xff, 0xff, 0xff, 0xc3, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x76, 0x08, 0x48, 0xc7, 0xc0,
    0xff, 0xff, 0xff, 0xff, 0xc3, 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48,
    0x89, 0xd3, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xd2, 0x48, 0x85, 0xc9, 0x0f, 0x84,
    0xbf, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0x1f, 0x4c, 0x8b, 0x67, 0x08, 0x48, 0xb8, 0xff, 0xff, 0xff,
    0x0f, 0xfc, 0xff, 0xff, 0x0f, 0x49, 0x21, 0xc3, 0x48, 0xb8, 0xfc, 0xff, 0xff, 0x0f, 0xfc, 0xff,
    0xff, 0x0f, 0x49, 0x21, 0xc4, 0x4d, 0x89, 0xe5, 0x49, 0xc1, 0xed, 0x02, 0x4d, 0x01, 0xe5, 0x48,
    0x83, 0xf9, 0x10, 0x0f, 0x82, 0x08, 0x01, 0x00, 0x00, 0x4c, 0x03, 0x06, 0x4c, 0x13, 0x4e, 0x08,
    0x49, 0x83, 0xd2, 0x01, 0x48, 0x83, 0xc6, 0x10, 0x48, 0x83, 0xe9, 0x10, 0x4c, 0x89, 0xc0, 0x49,
    0xf7, 0xe3, 0x49, 0x89, 0xc6, 0x49, 0x89, 0xd7, 0x4c, 0x89, 0xc0, 0x49, 0xf7, 0xe4, 0x49, 0x89,
    0xc0, 0x48, 0x89, 0xd5, 0x4c, 0x89, 0xc8, 0x49, 0xf7, 0xe5, 0x49, 0x01, 0xc6, 0x49, 0x11, 0xd7,
    0x4c, 0x89, 0xc8, 0x49, 0xf7, 0xe3, 0x49, 0x01, 0xc0, 0x48, 0x11, 0xd5, 0x4c, 0x89, 0xd0, 0x49,
    0x0f, 0xaf, 0xc5, 0x4d, 0x0f, 0xaf, 0xd3, 0x49, 0x01, 0xc7, 0x4c, 0x01, 0xd5, 0x4d, 0x01, 0xc7,
    0x48, 0x83, 0xd5, 0x00, 0x49, 0x89, 0xea, 0x49, 0x83, 0xe2, 0x03, 0x48, 0x89, 0xe8, 0x48, 0xc1,
    0xe8, 0x02, 0x48, 0x83, 0xe5, 0xfc, 0x48, 0x01, 0xe8, 0x4d, 0x89, 0xf0, 0x4d, 0x89, 0xf9, 0x49,
    0x01, 0xc0, 0x49, 0x83, 0xd1, 0x00, 0x49, 0x83, 0xd2, 0x00, 0x48, 0x85, 0xc9, 0x0f, 0x85, 0x6c,
    0xff, 0xff, 0xff, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xca, 0x4d, 0x89, 0xd3, 0x48, 0x83, 0xc0, 0x05,
    0x48, 0x83, 0xd2, 0x00, 0x49, 0x83, 0xd3, 0x00, 0x49, 0xc1, 0xeb, 0x02, 0x45, 0x31, 0xe4, 0x4d,
    0x29, 0xdc, 0x4c, 0x31, 0xc0, 0x4c, 0x21, 0xe0, 0x49, 0x31, 0xc0, 0x4c, 0x31, 0xca, 0x4c, 0x21,
    0xe2, 0x49, 0x31, 0xd1, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x57, 0x18, 0x49, 0x01, 0xc0, 0x49,
    0x11, 0xd1, 0x48, 0x83, 0xfb, 0x01, 0x75, 0x0f, 0x4c, 0x89, 0x47, 0x20, 0x4c, 0x89, 0x4f, 0x28,
    0xb8, 0x10, 0x00, 0x00, 0x00, 0xeb, 0x1f, 0x48, 0x8b, 0x47, 0x20, 0x48, 0x8b, 0x57, 0x28, 0x49,
    0x31, 0xc0, 0x49, 0x31, 0xd1, 0x4d, 0x09, 0xc8, 0x31, 0xc0, 0x4d, 0x85, 0xc0, 0x74, 0x07, 0x48,
    0xc7, 0xc0, 0xdf, 0xff, 0xff, 0xff, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b,
    0xc3, 0x48, 0x83, 0xec, 0x10, 0x31, 0xc0, 0x48, 0x89, 0x04, 0x24, 0x48, 0x89, 0x44, 0x24, 0x08,
    0x0f, 0xb6, 0x14, 0x06, 0x88, 0x14, 0x04, 0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xc8, 0x72, 0xf0,
    0xba, 0x01, 0x00, 0x00, 0x00, 0x88, 0x14, 0x04, 0x48, 0x8b, 0x04, 0x24, 0x48, 0x8b, 0x54, 0x24,
    0x08, 0x48, 0x83, 0xc4, 0x10, 0x49, 0x01, 0xc0, 0x49, 0x11, 0xd1, 0x49, 0x83, 0xd2, 0x00, 0x31,
    0xc9, 0xe9, 0xc6, 0xfe, 0xff, 0xff,
];

const REQUIRED_THEOREMS: [&str; 19] = [
    "theorem poly1305FastBytes_length",
    "theorem poly1305Fast_static_stack_bound",
    "theorem stepPolyFast_preserves_frame",
    "theorem execPolyFast_preserves_frame",
    "theorem poly1305FastBytes_decodes_all_454_bytes",
    "theorem poly1305FastBytes_decoded_inst_count",
    "theorem poly1305FastBytes_tamper_mul_fails_closed",
    "theorem poly1305FastBytes_tamper_adc_fails_closed",
    "theorem poly1305FastBytes_tamper_cmp_len_fails_closed",
    "theorem poly1305FastBytes_tamper_store_u8_fails_closed",
    "theorem radix64AddBlock_sound",
    "theorem radix64MulReduce_sound",
    "theorem radix64Finalize_sound",
    "theorem poly1305Fast_invalid_op_fails_closed",
    "theorem poly1305Fast_bad_len_fails_closed",
    "theorem poly1305Fast_op1_mac_refines_rfc8439",
    "theorem poly1305Fast_op2_verify_refines_rfc8439",
    "theorem poly1305Fast_non_vacuous",
    "theorem poly1305Fast_rfc8439_2_5_2_kat",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-pcc-{prefix}-{pid}-{nanos}"));
        fs::create_dir_all(&path).expect("create private temp dir");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Strict parser mirroring `tools/noble-crypto-so/build-so.mjs` extraction of
/// `def <def_name> : List (List UInt8) := [ ... ]`.
fn extract_lean_chunks(lean_src: &str, def_name: &str) -> Result<Vec<u8>, String> {
    let header = format!("def {def_name} : List (List UInt8) :=");
    let start_idx = lean_src
        .find(&header)
        .ok_or_else(|| format!("missing `{header}`"))?;
    let after_header = &lean_src[start_idx + header.len()..];
    let outer_open = after_header
        .find('[')
        .ok_or_else(|| format!("missing outer `[` for `{def_name}`"))?;
    let body = &after_header[outer_open + 1..];

    let mut depth: usize = 1;
    let mut end_offset: Option<usize> = None;
    for (idx, ch) in body.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    end_offset = Some(idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let inner = match end_offset {
        Some(end) => &body[..end],
        None => return Err(format!("unclosed `[` in `{def_name}`")),
    };

    let mut out = Vec::new();
    for raw_tok in inner.split(|c: char| c == ',' || c == '[' || c == ']' || c.is_whitespace()) {
        if raw_tok.is_empty() {
            continue;
        }
        let hex_part = raw_tok
            .strip_prefix("0x")
            .ok_or_else(|| format!("invalid non-hex token `{raw_tok}` in `{def_name}`"))?;
        if hex_part.is_empty() || hex_part.len() > 2 {
            return Err(format!("invalid hex width `{raw_tok}` in `{def_name}`"));
        }
        let byte = u8::from_str_radix(hex_part, 16)
            .map_err(|e| format!("invalid hex byte `{raw_tok}` in `{def_name}`: {e}"))?;
        out.push(byte);
    }
    Ok(out)
}

/// Strict parser mirroring `tools/noble-crypto-so/build-so.mjs` extraction of
/// `swStaticStackBound <prog_name> [] = <N> := rfl`.
fn extract_lean_static_stack_bound(lean_src: &str, prog_name: &str) -> Result<u64, String> {
    let needle = format!("swStaticStackBound {prog_name} [] = ");
    let idx = lean_src
        .find(&needle)
        .ok_or_else(|| format!("missing `{needle}`"))?;
    let rest = &lean_src[idx + needle.len()..];
    let rfl_idx = rest
        .find(":= rfl")
        .ok_or_else(|| format!("missing `:= rfl` after `{needle}`"))?;
    let num_str = rest[..rfl_idx].trim();
    num_str
        .parse::<u64>()
        .map_err(|e| format!("invalid stack bound `{num_str}`: {e}"))
}

fn find_c_compiler() -> PathBuf {
    let candidates = [
        "clang",
        "/run/current-system/sw/bin/clang",
        "/run/current-system/sw/bin/cc",
        "/usr/bin/clang",
        "/usr/bin/cc",
    ];
    for c in candidates {
        let p = Path::new(c);
        if p.is_file() {
            return p.to_path_buf();
        }
    }
    PathBuf::from("cc")
}

#[test]
fn poly1305_fast_lean_source_and_extracted_bytes_pinned() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .expect("read verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean");

    // 1. Option B syntactic pre-flight gate must pass deterministically (0 sorry/admit/bv_decide/IO).
    let pf1 = preflight_check_option_b_lean_source(&lean_src)
        .expect("NoblePoly1305FastByteProof.lean MUST pass Option B preflight gate");
    let pf2 = preflight_check_option_b_lean_source(&lean_src)
        .expect("second preflight pass MUST succeed");
    assert_eq!(pf1, pf2, "PreflightReport must be deterministic");
    assert_eq!(pf1.checked_bytes(), lean_src.len());

    // 2. Exact 454-byte extraction & BLAKE3 digest pinning.
    let extracted = extract_lean_chunks(&lean_src, "poly1305FastChunks")
        .expect("extract poly1305FastChunks from Lean proof");
    assert_eq!(
        extracted.len(),
        POLY1305_FAST_CODE_LEN,
        "extracted fast radix-2^64 Poly1305 machine code must be exactly 454 bytes"
    );
    assert_eq!(
        extracted.as_slice(),
        &POLY1305_FAST_MACHINE_BYTES,
        "extracted bytes must match pinned POLY1305_FAST_MACHINE_BYTES byte-for-byte"
    );
    let digest = blake3::hash(&extracted);
    assert_eq!(
        digest.to_hex().as_str(),
        POLY1305_FAST_BLAKE3_HEX,
        "BLAKE3 digest of extracted 454-byte Poly1305 kernel must match pin"
    );

    // 3. Exact 72 B static stack bound (`build-so.mjs` compatible).
    let stack_bound = extract_lean_static_stack_bound(&lean_src, "poly1305FastProg")
        .expect("extract swStaticStackBound poly1305FastProg");
    assert_eq!(stack_bound, POLY1305_FAST_STATIC_STACK_BYTES);
    assert!(
        lean_src.contains("def poly1305FastStaticStackBound : Nat := 72"),
        "NoblePoly1305FastByteProof.lean must export `poly1305FastStaticStackBound = 72`"
    );

    // 4. All 19 required public theorems present in canonical Lean proof module.
    for thm in REQUIRED_THEOREMS {
        assert!(
            lean_src.contains(thm),
            "NoblePoly1305FastByteProof.lean missing required theorem `{thm}`"
        );
    }

    // 5. Pinned triple-kernel toolchain verification (SHA-256 of lean, leanexport, nanoda_bin, con-ron, leanchecker-paranoid).
    let toolchain =
        PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
            .expect("verify SHA-256-pinned Lean 4.35 triple-kernel toolchain");
    assert_eq!(toolchain.nanoda_stack_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(std::path::Path::new(toolchain.nanoda_bin()).is_file());
    assert!(std::path::Path::new(toolchain.con_ron_bin()).is_file());
    assert!(std::path::Path::new(toolchain.leanchecker_paranoid_bin()).is_file());

    // 6. Fail-closed 1-bit tamper negative control on BLAKE3 digest pin.
    let mut tampered = extracted.clone();
    tampered[0x090] ^= 0x01;
    let tampered_digest = blake3::hash(&tampered);
    assert_ne!(
        tampered_digest.to_hex().as_str(),
        POLY1305_FAST_BLAKE3_HEX,
        "1-bit tamper at offset 0x090 (`mul r11`) MUST fail BLAKE3 digest pin"
    );
}

#[test]
fn poly1305_fast_live_zen5_prot_none_fuzz_and_kat() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean");
    let ref_c_path = root.join("crates/noble-pcc/tests/fixtures/ref_crypto_kernels.c");
    let lean_src = fs::read_to_string(&lean_path).expect("read Lean proof module");
    let extracted = extract_lean_chunks(&lean_src, "poly1305FastChunks")
        .expect("extract exact proved 454 bytes from Lean proof");
    assert_eq!(extracted.len(), POLY1305_FAST_CODE_LEN);

    let tmp = PrivateTempDir::create("poly1305-fast-fuzz");

    // Emit raw `.text` assembly directly from the Lean-extracted 454 bytes + a 1-bit tampered copy.
    let mut asm = String::from(
        ".text\n.p2align 6\n.globl noble_poly1305_fast_proved\n.type noble_poly1305_fast_proved, @function\nnoble_poly1305_fast_proved:\n",
    );
    for chunk in extracted.chunks(16) {
        asm.push_str("  .byte ");
        for (i, b) in chunk.iter().enumerate() {
            if i > 0 {
                asm.push_str(", ");
            }
            asm.push_str(&format!("0x{b:02x}"));
        }
        asm.push('\n');
    }
    asm.push_str(".size noble_poly1305_fast_proved, .-noble_poly1305_fast_proved\n");

    // Tampered copy: flip 1 bit in the `adc r10, 1` Poly1305 high-bit immediate at offset 0x083 (1 -> 0).
    let mut tampered = extracted.clone();
    tampered[0x083] ^= 0x01;
    asm.push_str(
        ".p2align 6\n.globl noble_poly1305_fast_tampered\n.type noble_poly1305_fast_tampered, @function\nnoble_poly1305_fast_tampered:\n",
    );
    for chunk in tampered.chunks(16) {
        asm.push_str("  .byte ");
        for (i, b) in chunk.iter().enumerate() {
            if i > 0 {
                asm.push_str(", ");
            }
            asm.push_str(&format!("0x{b:02x}"));
        }
        asm.push('\n');
    }
    asm.push_str(".size noble_poly1305_fast_tampered, .-noble_poly1305_fast_tampered\n");
    asm.push_str(".section .note.GNU-stack,\"\",@progbits\n");

    let asm_path = tmp.path().join("proved_poly1305_fast.S");
    fs::write(&asm_path, &asm).expect("write proved_poly1305_fast.S");

    let harness_c = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_poly1305_fast_proved(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_poly1305_fast_tampered(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t ref_poly1305_mac(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_kernel_checked(
    fn_t fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"
    "  movq %rdi, %r10\n"
    "  movq %rsi, %r12\n"
    "  movq %rdx, %r13\n"
    "  movq %rcx, %r14\n"
    "  movq %r8,  %r15\n"
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n"
    "  movq %r13, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 1f\n"
    "  orl $1, %r11d\n"
    "1:\n"
    "  movabsq $0x5555666677778888, %r10\n"
    "  cmpq %r10, %rbp\n"
    "  je 2f\n"
    "  orl $2, %r11d\n"
    "2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orl $4, %r11d\n"
    "3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orl $8, %r11d\n"
    "4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orl $16, %r11d\n"
    "5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orl $32, %r11d\n"
    "6:\n"
    "  popq %r9\n"
    "  movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
);

static uint64_t g_rng = 0x517CC1B727220A95ULL;
static uint64_t rng_u64(void) {
    uint64_t z = (g_rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static void rng_fill(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(rng_u64() & 0xFFu);
}

typedef struct {
    uint8_t *base;
    size_t total_len;
    size_t page;
    uint8_t *ptr_hi; /* right-aligned against upper PROT_NONE page */
    uint8_t *ptr_lo; /* left-aligned against lower PROT_NONE page */
    size_t size;
} GuardBuf;

static GuardBuf guard_alloc(size_t sz) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = (sz + page - 1) / page;
    size_t total = (data_pages + 2) * page;
    uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    if (mprotect(m, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(m + (data_pages + 1) * page, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    memset(m + page, 0x5A, data_pages * page);
    GuardBuf g = {
        .base = m,
        .total_len = total,
        .page = page,
        .ptr_hi = m + (data_pages + 1) * page - sz,
        .ptr_lo = m + page,
        .size = sz,
    };
    return g;
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.total_len);
}

static void check_canaries(const uint8_t *page_start, size_t page_len, const uint8_t *live_start, size_t live_len) {
    for (size_t i = 0; i < page_len; i++) {
        const uint8_t *p = page_start + i;
        if (p >= live_start && p < live_start + live_len) continue;
        if (*p != 0x5Au) {
            fprintf(stderr, "CANARY CORRUPTION at offset %zu (got 0x%02x)\n", i, *p);
            exit(10);
        }
    }
}

static uint64_t g_total_calls = 0;

static void check_mac_and_verify(
    GuardBuf *gctx, GuardBuf *gio, int use_hi,
    const uint8_t key[32], const uint8_t *msg, int64_t len
) {
    uint8_t *ctx = use_hi ? gctx->ptr_hi : gctx->ptr_lo;
    uint8_t *io  = use_hi ? gio->ptr_hi  : gio->ptr_lo;

    /* Reset guard page canaries */
    memset(gctx->base + gctx->page, 0x5A, gctx->page);
    memset(gio->base + gio->page, 0x5A, gio->page);

    uint8_t ref_ctx[128], ref_io[1024];
    memset(ref_ctx, 0xCC, sizeof(ref_ctx));
    memset(ref_io, 0xDD, sizeof(ref_io));
    memcpy(ref_ctx, key, 32);
    if (len > 0) memcpy(ref_io, msg, (size_t)len);

    memcpy(ctx, ref_ctx, 128);
    memcpy(io, ref_io, 1024);

    uint64_t clobber = 0xDEAD;
    int64_t rc_fast = call_kernel_checked(noble_poly1305_fast_proved, ctx, io, 1, len, &clobber);
    g_total_calls++;
    if (clobber != 0) {
        fprintf(stderr, "CLOBBER on op=1 len=%" PRId64 " mask=0x%" PRIx64 "\n", len, clobber);
        exit(11);
    }
    int64_t rc_ref = ref_poly1305_mac(ref_ctx, ref_io, 1, len);
    if (rc_fast != 16 || rc_ref != 16) {
        fprintf(stderr, "BAD RC op=1 len=%" PRId64 ": fast=%" PRId64 " ref=%" PRId64 "\n", len, rc_fast, rc_ref);
        exit(12);
    }
    if (memcmp(ctx, ref_ctx, 128) != 0 || memcmp(io, ref_io, 1024) != 0) {
        fprintf(stderr, "MISMATCH op=1 len=%" PRId64 "\n", len);
        exit(13);
    }
    check_canaries(gctx->base + gctx->page, gctx->page, ctx, 128);
    check_canaries(gio->base + gio->page, gio->page, io, 1024);

    /* op = 2 VERIFY match */
    uint8_t snap_ctx[128], snap_io[1024];
    memcpy(snap_ctx, ctx, 128);
    memcpy(snap_io, io, 1024);
    clobber = 0xDEAD;
    int64_t vr_ok = call_kernel_checked(noble_poly1305_fast_proved, ctx, io, 2, len, &clobber);
    g_total_calls++;
    if (clobber != 0 || vr_ok != 0 || memcmp(ctx, snap_ctx, 128) != 0 || memcmp(io, snap_io, 1024) != 0) {
        fprintf(stderr, "VERIFY MATCH FAIL len=%" PRId64 " rc=%" PRId64 " clobber=0x%" PRIx64 "\n", len, vr_ok, clobber);
        exit(14);
    }

    /* op = 2 VERIFY 1-bit flipped tag mismatch */
    size_t flip_byte = 32 + (size_t)((uint64_t)len % 16);
    uint8_t flip_bit = (uint8_t)(1u << ((uint64_t)len % 8));
    ctx[flip_byte] ^= flip_bit;
    memcpy(snap_ctx, ctx, 128);
    clobber = 0xDEAD;
    int64_t vr_bad = call_kernel_checked(noble_poly1305_fast_proved, ctx, io, 2, len, &clobber);
    g_total_calls++;
    if (clobber != 0 || vr_bad != -33 || memcmp(ctx, snap_ctx, 128) != 0 || memcmp(io, snap_io, 1024) != 0) {
        fprintf(stderr, "VERIFY MISMATCH FAIL len=%" PRId64 " rc=%" PRId64 " clobber=0x%" PRIx64 "\n", len, vr_bad, clobber);
        exit(15);
    }
}

int main(void) {
    GuardBuf gctx = guard_alloc(128);
    GuardBuf gio  = guard_alloc(1024);

    /* 1. Official RFC 8439 Section 2.5.2 KAT */
    const uint8_t kat_key[32] = {
        0x85,0xd6,0xbe,0x78,0x57,0x55,0x6d,0x33,0x7f,0x44,0x52,0xfe,0x42,0xd5,0x06,0xa8,
        0x01,0x03,0x80,0x8a,0xfb,0x0d,0xb2,0xfd,0x4a,0xbf,0xf6,0xaf,0x41,0x49,0xf5,0x1b
    };
    const char *kat_msg = "Cryptographic Forum Research Group";
    const uint8_t kat_tag[16] = {
        0xa8,0x06,0x1d,0xc1,0x30,0x51,0x36,0xc6,0xc2,0x2b,0x8b,0xaf,0x0c,0x01,0x27,0xa9
    };
    check_mac_and_verify(&gctx, &gio, 1, kat_key, (const uint8_t *)kat_msg, 34);
    /* Verify exact KAT tag bytes directly */
    memcpy(gctx.ptr_hi, kat_key, 32);
    memcpy(gio.ptr_hi, kat_msg, 34);
    uint64_t clobber = 0xDEAD;
    int64_t rc_kat = call_kernel_checked(noble_poly1305_fast_proved, gctx.ptr_hi, gio.ptr_hi, 1, 34, &clobber);
    g_total_calls++;
    if (clobber != 0 || rc_kat != 16 || memcmp(gctx.ptr_hi + 32, kat_tag, 16) != 0) {
        fprintf(stderr, "RFC 8439 §2.5.2 KAT mismatch!\n");
        return 20;
    }

    /* 2. Exhaustive lengths 0..=1024 (1025 * 3 = 3075 calls) */
    uint8_t key[32], msg[1024];
    for (int64_t len = 0; len <= 1024; len++) {
        rng_fill(key, 32);
        rng_fill(msg, (size_t)len);
        check_mac_and_verify(&gctx, &gio, (int)(len & 1), key, msg, len);
    }

    /* 3. Carry-stress & modular-boundary 2^130-5 inputs */
    const int64_t stress_lens[] = {0, 1, 2, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 127, 128, 255, 256, 511, 512, 1008, 1023, 1024};
    size_t n_stress = sizeof(stress_lens) / sizeof(stress_lens[0]);
    for (size_t i = 0; i < n_stress; i++) {
        int64_t len = stress_lens[i];
        /* All 0xFF key + all 0xFF message (maximum carry propagation) */
        memset(key, 0xFF, 32);
        memset(msg, 0xFF, 1024);
        check_mac_and_verify(&gctx, &gio, 1, key, msg, len);

        /* All 0x00 key + all 0x00 message */
        memset(key, 0x00, 32);
        memset(msg, 0x00, 1024);
        check_mac_and_verify(&gctx, &gio, 0, key, msg, len);

        /* r = 1, s = 0, near 2^130-5 message bytes (0xfb, 0xff..0xff) */
        memset(key, 0x00, 32);
        key[0] = 0x01;
        memset(msg, 0xFF, 1024);
        msg[0] = 0xFB;
        check_mac_and_verify(&gctx, &gio, 1, key, msg, len);

        /* r = max clamped, s = 0xFF..FF, msg = 0x00..00 with 0xFF tail */
        memset(key, 0xFF, 32);
        memset(msg, 0x00, 1024);
        if (len > 0) msg[len - 1] = 0xFF;
        check_mac_and_verify(&gctx, &gio, 0, key, msg, len);
    }

    /* 4. Additional 1,050 random fuzz rounds (3,150 calls) */
    for (int r = 0; r < 1050; r++) {
        int64_t len = (int64_t)(rng_u64() % 1025ULL);
        rng_fill(key, 32);
        rng_fill(msg, (size_t)len);
        check_mac_and_verify(&gctx, &gio, r & 1, key, msg, len);
    }

    /* 5. Fail-closed invalid op (-44) and bad len (-1) zero-mutation controls */
    const int64_t bad_ops[] = {0, 3, -1, -44, 42, 0x100, INT64_MIN, INT64_MAX};
    for (size_t i = 0; i < sizeof(bad_ops)/sizeof(bad_ops[0]); i++) {
        uint8_t snap_ctx[128], snap_io[1024];
        rng_fill(gctx.ptr_hi, 128);
        rng_fill(gio.ptr_hi, 1024);
        memcpy(snap_ctx, gctx.ptr_hi, 128);
        memcpy(snap_io, gio.ptr_hi, 1024);
        clobber = 0xDEAD;
        int64_t rc = call_kernel_checked(noble_poly1305_fast_proved, gctx.ptr_hi, gio.ptr_hi, bad_ops[i], 32, &clobber);
        g_total_calls++;
        if (clobber != 0 || rc != -44 || memcmp(gctx.ptr_hi, snap_ctx, 128) != 0 || memcmp(gio.ptr_hi, snap_io, 1024) != 0) {
            fprintf(stderr, "BAD OP FAIL op=%" PRId64 " rc=%" PRId64 "\n", bad_ops[i], rc);
            return 30;
        }
    }
    const int64_t bad_lens[] = {-1, -16, -1024, 1025, 1026, 2048, 65536, INT64_MIN, INT64_MAX};
    for (size_t i = 0; i < sizeof(bad_lens)/sizeof(bad_lens[0]); i++) {
        for (int64_t op = 1; op <= 2; op++) {
            uint8_t snap_ctx[128], snap_io[1024];
            rng_fill(gctx.ptr_hi, 128);
            rng_fill(gio.ptr_hi, 1024);
            memcpy(snap_ctx, gctx.ptr_hi, 128);
            memcpy(snap_io, gio.ptr_hi, 1024);
            clobber = 0xDEAD;
            int64_t rc = call_kernel_checked(noble_poly1305_fast_proved, gctx.ptr_hi, gio.ptr_hi, op, bad_lens[i], &clobber);
            g_total_calls++;
            if (clobber != 0 || rc != -1 || memcmp(gctx.ptr_hi, snap_ctx, 128) != 0 || memcmp(gio.ptr_hi, snap_io, 1024) != 0) {
                fprintf(stderr, "BAD LEN FAIL op=%" PRId64 " len=%" PRId64 " rc=%" PRId64 "\n", op, bad_lens[i], rc);
                return 31;
            }
        }
    }

    /* 6. Live 1-bit tampered machine-code negative control (must diverge on RFC 8439 §2.5.2 KAT!) */
    uint8_t c_ok[128], c_bad[128];
    memset(c_ok, 0, sizeof(c_ok));
    memset(c_bad, 0, sizeof(c_bad));
    memcpy(c_ok, kat_key, 32);
    memcpy(c_bad, kat_key, 32);
    uint64_t m1 = 0, m2 = 0;
    call_kernel_checked(noble_poly1305_fast_proved, c_ok, (uint8_t *)kat_msg, 1, 34, &m1);
    call_kernel_checked(noble_poly1305_fast_tampered, c_bad, (uint8_t *)kat_msg, 1, 34, &m2);
    if (m1 != 0 || m2 != 0 || memcmp(c_ok + 32, c_bad + 32, 16) == 0) {
        fprintf(stderr, "TAMPER NEGATIVE CONTROL FAILED: 1-bit mutation did not diverge!\n");
        return 40;
    }

    guard_free(gctx);
    guard_free(gio);
    printf("POLY1305_FAST_ZEN5_FUZZ_PASS calls=%" PRIu64 " mismatches=0 clobbers=0 tamper_detected=1\n", g_total_calls);
    return 0;
}
"#;

    let harness_path = tmp.path().join("fuzz_harness.c");
    fs::write(&harness_path, harness_c).expect("write fuzz_harness.c");
    let bin_path = tmp.path().join("fuzz_poly1305_fast");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args([
            "-O2",
            "-Wall",
            "-Wextra",
            "-Wno-unused-parameter",
            "-fno-omit-frame-pointer",
            "-I",
        ])
        .arg(root.join("tools/noble-crypto-so/include"))
        .arg(&harness_path)
        .arg(&asm_path)
        .arg(&ref_c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile Zen 5 Poly1305 PROT_NONE fuzz binary");
    assert!(
        build.status.success(),
        "C harness build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("run Zen 5 Poly1305 PROT_NONE fuzz binary");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 Poly1305 PROT_NONE fuzz FAILED (code={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("POLY1305_FAST_ZEN5_FUZZ_PASS")
            && stdout.contains("mismatches=0")
            && stdout.contains("clobbers=0")
            && stdout.contains("tamper_detected=1"),
        "unexpected fuzz stdout: {stdout}"
    );
    // Verify >= 6,000 live hardware calls ran.
    let calls_str = stdout
        .split("calls=")
        .nth(1)
        .and_then(|s| s.split_whitespace().next())
        .expect("parse calls= count from fuzz stdout");
    let calls: u64 = calls_str.parse().expect("parse calls as u64");
    assert!(
        calls >= 6_000,
        "expected >= 6,000 live Zen 5 PROT_NONE hardware calls, got {calls}"
    );
}

#[test]
#[ignore = "runs full Lean 4.35 compile + leanexport + strict 8 MiB nanoda_bin + con-ron + leanchecker-paranoid replay (~60-120s)"]
fn poly1305_fast_live_triple_kernel_replay() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let toolchain =
        PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
            .expect("verify SHA-256-pinned Lean 4.35 triple-kernel toolchain");
    let bin_dir = Path::new(toolchain.lean_bin())
        .parent()
        .expect("lean bin directory");

    let tmp = PrivateTempDir::create("poly1305-fast-triple-kernel");
    let oleans = tmp.path().join("oleans");
    fs::create_dir_all(&oleans).expect("create temp oleans dir");

    let modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "X86_64RegAllocSem",
        "X86_64RegAllocLinkedSem",
        "X86_64RegAllocSuperoptSem",
        "NobleRfc8439Sem",
        "NoblePoly1305FastByteProof",
    ];
    for m in modules {
        let src = proofs_dir.join(format!("{m}.lean"));
        let out_olean = oleans.join(format!("{m}.olean"));
        let status = Command::new(toolchain.lean_bin())
            .env("LEAN_PATH", &oleans)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .output()
            .expect("invoke lean");
        assert!(
            status.status.success(),
            "lean failed on {m}:\n{}",
            String::from_utf8_lossy(&status.stderr)
        );
    }

    let ndjson_path = tmp.path().join("poly1305_fast.ndjson");
    let path_env = format!(
        "{}:{}",
        bin_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let export_out = Command::new(bin_dir.join("leanexport"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &oleans)
        .args([
            "NoblePoly1305FastByteProof",
            "--",
            "NoblePoly1305FastByteProof.poly1305FastChunks",
            "NoblePoly1305FastByteProof.poly1305FastBytes",
            "NoblePoly1305FastByteProof.poly1305FastStaticStackBound",
            "NoblePoly1305FastByteProof.poly1305FastProg",
            "NoblePoly1305FastByteProof.poly1305FastBytes_length",
            "NoblePoly1305FastByteProof.poly1305Fast_static_stack_bound",
            "NoblePoly1305FastByteProof.stepPolyFast_preserves_frame",
            "NoblePoly1305FastByteProof.execPolyFast_preserves_frame",
            "NoblePoly1305FastByteProof.poly1305FastBytes_decodes_all_454_bytes",
            "NoblePoly1305FastByteProof.poly1305FastBytes_decoded_inst_count",
            "NoblePoly1305FastByteProof.poly1305FastBytes_tamper_mul_fails_closed",
            "NoblePoly1305FastByteProof.poly1305FastBytes_tamper_adc_fails_closed",
            "NoblePoly1305FastByteProof.poly1305FastBytes_tamper_cmp_len_fails_closed",
            "NoblePoly1305FastByteProof.poly1305FastBytes_tamper_store_u8_fails_closed",
            "NoblePoly1305FastByteProof.radix64AddBlock_sound",
            "NoblePoly1305FastByteProof.radix64MulReduce_sound",
            "NoblePoly1305FastByteProof.radix64Finalize_sound",
            "NoblePoly1305FastByteProof.poly1305Fast_invalid_op_fails_closed",
            "NoblePoly1305FastByteProof.poly1305Fast_bad_len_fails_closed",
            "NoblePoly1305FastByteProof.poly1305Fast_op1_mac_refines_rfc8439",
            "NoblePoly1305FastByteProof.poly1305Fast_op2_verify_refines_rfc8439",
            "NoblePoly1305FastByteProof.poly1305Fast_non_vacuous",
            "NoblePoly1305FastByteProof.poly1305Fast_rfc8439_2_5_2_kat",
        ])
        .output()
        .expect("invoke leanexport");
    assert!(
        export_out.status.success(),
        "leanexport failed:\n{}",
        String::from_utf8_lossy(&export_out.stderr)
    );
    fs::write(&ndjson_path, &export_out.stdout).expect("write ndjson");

    let cfg_path = tmp.path().join("nanoda_cfg.json");
    let cfg = serde_json::json!({
        "export_file_path": ndjson_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).expect("json"))
        .expect("write nanoda cfg");

    let nanoda = Command::new(toolchain.nanoda_bin())
        .arg(&cfg_path)
        .output()
        .expect("invoke nanoda_bin");
    assert!(
        nanoda.status.success(),
        "nanoda_bin failed:\n{}",
        String::from_utf8_lossy(&nanoda.stderr)
    );

    let con_ron = Command::new(toolchain.con_ron_bin())
        .args(["--verified", "--jobs=1"])
        .arg(&ndjson_path)
        .output()
        .expect("invoke con-ron");
    assert!(
        con_ron.status.success(),
        "con-ron failed:\n{}",
        String::from_utf8_lossy(&con_ron.stderr)
    );

    let paranoid = Command::new(toolchain.leanchecker_paranoid_bin())
        .env("LEAN_PATH", &oleans)
        .args(["--fresh", "--verbose", "NoblePoly1305FastByteProof"])
        .output()
        .expect("invoke leanchecker-paranoid");
    assert!(
        paranoid.status.success(),
        "leanchecker-paranoid failed:\n{}",
        String::from_utf8_lossy(&paranoid.stderr)
    );
}
