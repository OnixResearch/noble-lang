#![forbid(unsafe_code)]
//! Wave 15 Benchmark Finding #1 — Pinned Byte-Proof, Option B Syntactic Pre-Flight,
//! Triple-Kernel Toolchain Pinning, Live AMD Zen 5 `PROT_NONE` Fuzzing & RFC 8439 KAT
//! Integration Tests for `verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean`
//! (`noble_chacha20_block`, 534 B x86-64+AVX2+AVX-512VL, 72 B static stack).

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES};

const CHACHA20_SIMD_CODE_LEN: usize = 534;
const CHACHA20_SIMD_STATIC_STACK_BYTES: u64 = 72;
const CHACHA20_SIMD_BLAKE3_HEX: &str =
    "b378073d966dbe484d0b292e81d669231ee8b6f95cf871698596eae5c51655be";

/// Verbatim 534-byte position-independent x86-64+AVX2+AVX-512VL machine code proved in
/// `verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean` (`chacha20SimdChunks`).
const CHACHA20_SIMD_MACHINE_BYTES: [u8; CHACHA20_SIMD_CODE_LEN] = [
    0x48, 0x83, 0xfa, 0x01, 0x0f, 0x85, 0x31, 0x01, 0x00, 0x00, 0xc5, 0xfa, 0x6f, 0x2f, 0xc5, 0xfa,
    0x6f, 0x77, 0x10, 0x8b, 0x47, 0x2c, 0x44, 0x8b, 0x57, 0x20, 0x49, 0xc1, 0xe2, 0x20, 0x4c, 0x09,
    0xd0, 0xc4, 0xe1, 0xf9, 0x6e, 0xf8, 0x4c, 0x8b, 0x57, 0x24, 0xc4, 0xc1, 0xf9, 0x6e, 0xc2, 0xc5,
    0xc1, 0x6c, 0xf8, 0x48, 0xb8, 0x65, 0x78, 0x70, 0x61, 0x6e, 0x64, 0x20, 0x33, 0xc4, 0xe1, 0xf9,
    0x6e, 0xe0, 0x49, 0xba, 0x32, 0x2d, 0x62, 0x79, 0x74, 0x65, 0x20, 0x6b, 0xc4, 0xc1, 0xf9, 0x6e,
    0xc2, 0xc5, 0xd9, 0x6c, 0xe0, 0xc5, 0xf9, 0x6f, 0xc4, 0xc5, 0xf9, 0x6f, 0xcd, 0xc5, 0xf9, 0x6f,
    0xd6, 0xc5, 0xf9, 0x6f, 0xdf, 0xb8, 0x0a, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1,
    0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xcb, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef,
    0xca, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc9, 0x0c, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8,
    0xc5, 0xf9, 0x70, 0xc0, 0x93, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xcb, 0x08, 0xc5, 0xe9, 0xfe, 0xd3,
    0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x39, 0x62, 0xf1,
    0x75, 0x08, 0x72, 0xc9, 0x07, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65,
    0x08, 0x72, 0xcb, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0x62, 0xf1, 0x75, 0x08,
    0x72, 0xc9, 0x0c, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xf9, 0x70, 0xc0, 0x39,
    0x62, 0xf1, 0x65, 0x08, 0x72, 0xcb, 0x08, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e,
    0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc9, 0x07,
    0x83, 0xe8, 0x01, 0x0f, 0x85, 0x61, 0xff, 0xff, 0xff, 0xc5, 0xf9, 0xfe, 0xc4, 0xc5, 0xf1, 0xfe,
    0xcd, 0xc5, 0xe9, 0xfe, 0xd6, 0xc5, 0xe1, 0xfe, 0xdf, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x52, 0xc5,
    0xfa, 0x7f, 0x06, 0xc5, 0xfa, 0x7f, 0x4e, 0x10, 0xc5, 0xfa, 0x7f, 0x56, 0x20, 0xc5, 0xfa, 0x7f,
    0x5e, 0x30, 0xc5, 0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0x48, 0x83, 0xfa, 0x02, 0x75,
    0x1d, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00, 0x77, 0x1c, 0x48, 0x85, 0xc9, 0x74, 0x1f, 0x49,
    0x89, 0xc8, 0x4c, 0x8d, 0x8e, 0x00, 0x04, 0x00, 0x00, 0xe9, 0xac, 0xfe, 0xff, 0xff, 0x48, 0xc7,
    0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3, 0x31, 0xc0,
    0xc3, 0x49, 0x83, 0xf8, 0x40, 0x72, 0x5b, 0xc5, 0x7a, 0x6f, 0x06, 0xc5, 0xb9, 0xef, 0xc0, 0xc4,
    0xc1, 0x7a, 0x7f, 0x01, 0xc5, 0x7a, 0x6f, 0x46, 0x10, 0xc5, 0xb9, 0xef, 0xc9, 0xc4, 0xc1, 0x7a,
    0x7f, 0x49, 0x10, 0xc5, 0x7a, 0x6f, 0x46, 0x20, 0xc5, 0xb9, 0xef, 0xd2, 0xc4, 0xc1, 0x7a, 0x7f,
    0x51, 0x20, 0xc5, 0x7a, 0x6f, 0x46, 0x30, 0xc5, 0xb9, 0xef, 0xdb, 0xc4, 0xc1, 0x7a, 0x7f, 0x59,
    0x30, 0x48, 0x83, 0xc6, 0x40, 0x49, 0x83, 0xc1, 0x40, 0x49, 0x83, 0xe8, 0x40, 0x74, 0x50, 0xb8,
    0x01, 0x00, 0x00, 0x00, 0xc4, 0xe1, 0xf9, 0x6e, 0xc0, 0xc5, 0xc1, 0xfe, 0xf8, 0xe9, 0x83, 0xfe,
    0xff, 0xff, 0x48, 0x83, 0xec, 0x40, 0x48, 0x89, 0xe7, 0xc5, 0xfa, 0x7f, 0x07, 0xc5, 0xfa, 0x7f,
    0x4f, 0x10, 0xc5, 0xfa, 0x7f, 0x57, 0x20, 0xc5, 0xfa, 0x7f, 0x5f, 0x30, 0x0f, 0xb6, 0x07, 0x44,
    0x0f, 0xb6, 0x1e, 0x44, 0x31, 0xd8, 0x41, 0x88, 0x01, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xc6,
    0x01, 0x49, 0x83, 0xc1, 0x01, 0x49, 0x83, 0xe8, 0x01, 0x75, 0xe1, 0x48, 0x83, 0xc4, 0x40, 0xc5,
    0xf8, 0x77, 0x48, 0x89, 0xc8, 0xc3,
];

const REQUIRED_THEOREMS: [&str; 12] = [
    "theorem chacha20SimdBytes_length",
    "theorem chacha20Simd_static_stack_bound",
    "theorem chacha20SimdBytes_decodes_all_534_bytes",
    "theorem chacha20SimdBytes_decoded_inst_count",
    "theorem chacha20SimdBytes_tamper_vex_fails_closed",
    "theorem chacha20SimdBytes_tamper_evex_fails_closed",
    "theorem chacha20SimdBytes_tamper_vex_lbit_fails_closed",
    "theorem chacha20Simd_op1_refines_rfc8439",
    "theorem chacha20Simd_invalid_op_fails_closed",
    "theorem chacha20Simd_bad_len_fails_closed",
    "theorem chacha20Simd_op2_refines_rfc8439",
    "theorem chacha20Simd_rfc8439_2_4_2_kat",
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
fn chacha20_simd_lean_source_and_extracted_bytes_pinned() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .expect("read verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean");

    // 1. Option B syntactic pre-flight gate must pass deterministically (0 sorry/admit/bv_decide/IO).
    let pf1 = preflight_check_option_b_lean_source(&lean_src)
        .expect("NobleChaCha20SimdByteProof.lean MUST pass Option B preflight gate");
    let pf2 = preflight_check_option_b_lean_source(&lean_src)
        .expect("second preflight pass MUST succeed");
    assert_eq!(pf1, pf2, "PreflightReport must be deterministic");
    assert_eq!(pf1.checked_bytes(), lean_src.len());

    // 2. Exact 534-byte extraction & BLAKE3 digest pinning.
    let extracted = extract_lean_chunks(&lean_src, "chacha20SimdChunks")
        .expect("extract chacha20SimdChunks from Lean proof");
    assert_eq!(
        extracted.len(),
        CHACHA20_SIMD_CODE_LEN,
        "extracted SIMD ChaCha20 machine code must be exactly 534 bytes"
    );
    assert_eq!(
        extracted.as_slice(),
        &CHACHA20_SIMD_MACHINE_BYTES,
        "extracted bytes must match pinned CHACHA20_SIMD_MACHINE_BYTES byte-for-byte"
    );
    let digest = blake3::hash(&extracted);
    assert_eq!(
        digest.to_hex().as_str(),
        CHACHA20_SIMD_BLAKE3_HEX,
        "BLAKE3 digest of extracted 534-byte SIMD kernel must match pin"
    );

    // 3. Exact 72 B static stack bound (`build-so.mjs` compatible).
    let stack_bound = extract_lean_static_stack_bound(&lean_src, "chacha20SimdProg")
        .expect("extract swStaticStackBound chacha20SimdProg");
    assert_eq!(stack_bound, CHACHA20_SIMD_STATIC_STACK_BYTES);

    // 4. Required public theorems present in canonical Lean proof module.
    for thm in REQUIRED_THEOREMS {
        assert!(
            lean_src.contains(thm),
            "NobleChaCha20SimdByteProof.lean missing required theorem `{thm}`"
        );
    }

    // 5. Pinned triple-kernel toolchain verification (SHA-256 of lean, leanexport, nanoda_bin, con-ron, leanchecker-paranoid).
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
        .expect("verify SHA-256-pinned Lean 4.35 triple-kernel toolchain");
    assert_eq!(toolchain.nanoda_stack_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(std::path::Path::new(toolchain.nanoda_bin()).is_file());
    assert!(std::path::Path::new(toolchain.con_ron_bin()).is_file());
    assert!(std::path::Path::new(toolchain.leanchecker_paranoid_bin()).is_file());

    // 6. Fail-closed 1-bit tamper negative control on BLAKE3 digest pin.
    let mut tampered = extracted.clone();
    tampered[0x00a] ^= 0x01;
    let tampered_digest = blake3::hash(&tampered);
    assert_ne!(
        tampered_digest.to_hex().as_str(),
        CHACHA20_SIMD_BLAKE3_HEX,
        "1-bit tamper at offset 0x00a MUST fail BLAKE3 digest pin"
    );
}

#[test]
fn chacha20_simd_live_zen5_prot_none_fuzz_and_kat() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean");
    let ref_c_path = root.join("crates/noble-pcc/tests/fixtures/ref_crypto_kernels.c");
    let lean_src = fs::read_to_string(&lean_path).expect("read Lean proof module");
    let extracted = extract_lean_chunks(&lean_src, "chacha20SimdChunks")
        .expect("extract exact proved 534 bytes from Lean proof");
    assert_eq!(extracted.len(), CHACHA20_SIMD_CODE_LEN);

    let tmp = PrivateTempDir::create("chacha20-simd-fuzz");

    // Emit raw `.text` assembly directly from the Lean-extracted bytes + a 1-bit tampered copy.
    let mut asm = String::from(
        ".text\n.p2align 6\n.globl noble_chacha20_simd_proved\n.type noble_chacha20_simd_proved, @function\nnoble_chacha20_simd_proved:\n",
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
    asm.push_str(".size noble_chacha20_simd_proved, .-noble_chacha20_simd_proved\n");

    // Tampered copy: flip 1 bit in the EVEX vprold immediate at offset 0x078 (rot16 -> rot17).
    let mut tampered = extracted.clone();
    tampered[0x078] ^= 0x01;
    asm.push_str(
        ".p2align 6\n.globl noble_chacha20_simd_tampered\n.type noble_chacha20_simd_tampered, @function\nnoble_chacha20_simd_tampered:\n",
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
    asm.push_str(".size noble_chacha20_simd_tampered, .-noble_chacha20_simd_tampered\n");
    asm.push_str(".section .note.GNU-stack,\"\",@progbits\n");

    let asm_path = tmp.path().join("proved_chacha20_simd.S");
    fs::write(&asm_path, &asm).expect("write proved_chacha20_simd.S");

    let harness_c = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_chacha20_simd_proved(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_chacha20_simd_tampered(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t ref_chacha20_block(uint8_t *, uint8_t *, int64_t, int64_t);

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

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_u64(void) {
    uint64_t z = (g_rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static void rng_fill(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(rng_u64() & 0xFFu);
}

typedef struct { uint8_t *base; size_t page; size_t usable; } Guarded;
static Guarded g_alloc(size_t usable) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (usable + page - 1) / page;
    size_t total = (pages + 2) * page;
    uint8_t *b = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (b == MAP_FAILED) abort();
    if (mprotect(b, page, PROT_NONE) != 0) abort();
    if (mprotect(b + (pages + 1) * page, page, PROT_NONE) != 0) abort();
    Guarded g = { b + page, page, pages * page };
    return g;
}
static uint8_t *g_place(Guarded *g, size_t sz, int upper) {
    memset(g->base, 0xCC, g->usable);
    return upper ? (g->base + g->usable - sz) : g->base;
}
static int g_check(Guarded *g, uint8_t *ptr, size_t sz) {
    size_t off = (size_t)(ptr - g->base);
    for (size_t i = 0; i < off; i++) if (g->base[i] != 0xCC) return 0;
    for (size_t i = off + sz; i < g->usable; i++) if (g->base[i] != 0xCC) return 0;
    return 1;
}

int main(void) {
    static const uint8_t rfc232_exp[64] = {
        0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15,
        0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
        0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03,
        0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
        0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09,
        0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
        0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9,
        0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e,
    };
    static const uint8_t rfc242_exp[114] = {
        0x6e, 0x2e, 0x35, 0x9a, 0x25, 0x68, 0xf9, 0x80, 0x41, 0xba, 0x07, 0x28, 0xdd, 0x0d, 0x69, 0x81,
        0xe9, 0x7e, 0x7a, 0xec, 0x1d, 0x43, 0x60, 0xc2, 0x0a, 0x27, 0xaf, 0xcc, 0xfd, 0x9f, 0xae, 0x0b,
        0xf9, 0x1b, 0x65, 0xc5, 0x52, 0x47, 0x33, 0xab, 0x8f, 0x59, 0x3d, 0xab, 0xcd, 0x62, 0xb3, 0x57,
        0x16, 0x39, 0xd6, 0x24, 0xe6, 0x51, 0x52, 0xab, 0x8f, 0x53, 0x0c, 0x35, 0x9f, 0x08, 0x61, 0xd8,
        0x07, 0xca, 0x0d, 0xbf, 0x50, 0x0d, 0x6a, 0x61, 0x56, 0xa3, 0x8e, 0x08, 0x8a, 0x22, 0xb6, 0x5e,
        0x52, 0xbc, 0x51, 0x4d, 0x16, 0xcc, 0xf8, 0x06, 0x81, 0x8c, 0xe9, 0x1a, 0xb7, 0x79, 0x37, 0x36,
        0x5a, 0xf9, 0x0b, 0xbf, 0x74, 0xa3, 0x5b, 0xe6, 0xb4, 0x0b, 0x8e, 0xed, 0xf2, 0x78, 0x5e, 0x42,
        0x87, 0x4d,
    };

    Guarded ga = g_alloc(4096), gb = g_alloc(4096);
    uint64_t cmask = 0;

    /* 1. RFC 8439 §2.3.2 64-byte block KAT */
    uint8_t *ctx = g_place(&ga, 256, 0);
    uint8_t *io  = g_place(&gb, 2048, 1);
    memset(ctx, 0, 256);
    memset(io, 0x55, 2048);
    for (int i = 0; i < 32; i++) ctx[i] = (uint8_t)i;
    ctx[35] = 0x09; ctx[39] = 0x4a; ctx[44] = 1;
    int64_t rc = call_kernel_checked(noble_chacha20_simd_proved, ctx, io, 1, 0, &cmask);
    if (rc != 64 || cmask != 0 || memcmp(io, rfc232_exp, 64) != 0 ||
        !g_check(&ga, ctx, 256) || !g_check(&gb, io, 2048)) {
        fprintf(stderr, "RFC 8439 §2.3.2 KAT failed (rc=%ld cmask=%lu)\n", (long)rc, (unsigned long)cmask);
        return 2;
    }

    /* 2. Negative control: 1-bit tampered machine code MUST fail RFC 8439 §2.3.2 KAT */
    uint8_t io_tamp[2048];
    memset(io_tamp, 0x55, sizeof(io_tamp));
    (void)call_kernel_checked(noble_chacha20_simd_tampered, ctx, io_tamp, 1, 0, &cmask);
    if (memcmp(io_tamp, rfc232_exp, 64) == 0) {
        fprintf(stderr, "Negative control failed: tampered binary matched RFC 8439 §2.3.2 KAT!\n");
        return 3;
    }

    /* 3. RFC 8439 §2.4.2 114-byte encryption KAT (1 full 64B SIMD block + 50B stack-scratch tail) */
    ctx = g_place(&ga, 256, 1);
    io  = g_place(&gb, 2048, 0);
    memset(ctx, 0, 256);
    memset(io, 0, 2048);
    for (int i = 0; i < 32; i++) ctx[i] = (uint8_t)i;
    ctx[39] = 0x4a; ctx[44] = 1;
    const char *pt = "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    memcpy(io, pt, 114);
    rc = call_kernel_checked(noble_chacha20_simd_proved, ctx, io, 2, 114, &cmask);
    if (rc != 114 || cmask != 0 || memcmp(io + 1024, rfc242_exp, 114) != 0 ||
        memcmp(io, pt, 114) != 0 || !g_check(&ga, ctx, 256) || !g_check(&gb, io, 2048)) {
        fprintf(stderr, "RFC 8439 §2.4.2 KAT failed (rc=%ld cmask=%lu)\n", (long)rc, (unsigned long)cmask);
        return 4;
    }

    /* 4. 6,000 randomized live Zen 5 PROT_NONE + poisoned-stack + 6-reg ABI fuzzing calls */
    uint64_t mismatches = 0, clobbers = 0, canaries = 0;
    for (uint64_t r = 0; r < 6000; r++) {
        int edge = (int)(r & 1);
        ctx = g_place(&ga, 256, edge);
        io  = g_place(&gb, 2048, 1 - edge);
        rng_fill(ctx, 256);
        rng_fill(io, 2048);
        if (r % 50 == 0) {
            uint32_t ctr = 0xFFFFFFFCu + (uint32_t)(r % 4);
            memcpy(ctx + 44, &ctr, 4);
        }
        uint8_t ctx_saved[256], io_ref[2048];
        memcpy(ctx_saved, ctx, 256);
        memcpy(io_ref, io, 2048);

        int64_t op, len;
        if (r % 5 == 0) { op = 1; len = (int64_t)rng_u64(); }
        else if (r % 5 == 4) {
            if (r % 10 == 4) { op = (r % 20 == 4) ? 0 : 3; len = 64; }
            else { op = 2; len = (r % 20 == 9) ? -1 : 1025; }
        } else {
            op = 2;
            len = (r % 17 == 0) ? 0 : ((r % 17 == 1) ? 1024 : (int64_t)(rng_u64() % 1025));
        }

        int64_t rc_cand = call_kernel_checked(noble_chacha20_simd_proved, ctx, io, op, len, &cmask);
        int64_t rc_ref  = ref_chacha20_block(ctx_saved, io_ref, op, len);
        if (cmask != 0) clobbers++;
        if (!g_check(&ga, ctx, 256) || !g_check(&gb, io, 2048)) canaries++;
        if (rc_cand != rc_ref || memcmp(ctx, ctx_saved, 256) != 0 || memcmp(io, io_ref, 2048) != 0) {
            mismatches++;
        }
    }
    printf("ZEN5_FUZZ_OK kat232=PASS kat242=PASS tamper_neg=PASS calls=6000 mismatches=%lu clobbers=%lu canaries=%lu\n",
           (unsigned long)mismatches, (unsigned long)clobbers, (unsigned long)canaries);
    return (mismatches || clobbers || canaries) ? 5 : 0;
}
"#;
    let harness_path = tmp.path().join("harness.c");
    fs::write(&harness_path, harness_c).expect("write harness.c");

    let bin_path = tmp.path().join("zen5_fuzz_bin");
    let cc = find_c_compiler();
    let compile = Command::new(&cc)
        .arg("-O2")
        .arg("-o")
        .arg(&bin_path)
        .arg(&harness_path)
        .arg(&ref_c_path)
        .arg(&asm_path)
        .output()
        .expect("invoke C compiler for Zen 5 fuzz harness");
    assert!(
        compile.status.success(),
        "failed to compile Zen 5 fuzz harness with {}: {}",
        cc.display(),
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("execute live Zen 5 PROT_NONE fuzz harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE fuzz harness failed (exit={:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("ZEN5_FUZZ_OK kat232=PASS kat242=PASS tamper_neg=PASS calls=6000 mismatches=0 clobbers=0 canaries=0"),
        "unexpected Zen 5 fuzz output: {stdout}"
    );
}

#[test]
fn chacha20_simd_tampered_lean_chunk_rejected_and_zero_stray_oleans() {
    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");
    let lean_path = proof_dir.join("NobleChaCha20SimdByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path).expect("read Lean proof module");

    // 1. Fail-closed tamper control: flipping 1 byte inside `chacha20SimdChunks` breaks BLAKE3 & byte pins.
    let tampered_src = lean_src.replacen("0x48, 0x83, 0xfa, 0x01", "0x49, 0x83, 0xfa, 0x01", 1);
    assert_ne!(tampered_src, lean_src, "expected tamper replacement to apply");
    let tampered_bytes = extract_lean_chunks(&tampered_src, "chacha20SimdChunks")
        .expect("tampered source still syntactically parses");
    assert_eq!(tampered_bytes.len(), CHACHA20_SIMD_CODE_LEN);
    assert_ne!(tampered_bytes.as_slice(), &CHACHA20_SIMD_MACHINE_BYTES);
    assert_ne!(
        blake3::hash(&tampered_bytes).to_hex().as_str(),
        CHACHA20_SIMD_BLAKE3_HEX
    );

    // 2. Reject malformed non-hex token in chunk extractor fail-closed.
    let bad_hex_src = lean_src.replacen("0x48, 0x83", "0xZZ, 0x83", 1);
    assert!(
        extract_lean_chunks(&bad_hex_src, "chacha20SimdChunks").is_err(),
        "non-hex chunk token MUST be rejected fail-closed"
    );

    // 3. Enforce zero stray `.olean` files in `verification/gpu-lower/proofs/`.
    for entry in fs::read_dir(&proof_dir).expect("read verification/gpu-lower/proofs") {
        let path = entry.expect("dir entry").path();
        if let Some(ext) = path.extension() {
            assert_ne!(
                ext, "olean",
                "stray .olean file found in proofs/: {}",
                path.display()
            );
        }
    }
}
