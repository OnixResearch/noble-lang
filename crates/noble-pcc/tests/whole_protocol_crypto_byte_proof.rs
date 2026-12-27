#![forbid(unsafe_code)]
//! Wave 18 Track 4 — Arbitrary-Length Streaming Proofs (`NobleStreamingLoopSem.lean`) +
//! Whole-Protocol Composed AEAD & PQC Machine-Code Proofs (`NobleWholeProtocolCryptoByteProof.lean`)
//! + Live AMD Zen 5 `PROT_NONE` Guard-Page, `0xA5A5A5A5DEADBEEF` Poisoned-Stack, Multi-KiB Streaming
//!   (`0 B`, `64 B`, `1,024 B`, `4,096 B`, `16,384 B`, `65,536 B`) & PQC Pipeline Fuzzing Suite.

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES};

const AEAD_SEAL_CODE_LEN: usize = 1673;
const AEAD_OPEN_CODE_LEN: usize = 1829;
const MLKEM_PIPE_CODE_LEN: usize = 292;
const MLDSA_PIPE_CODE_LEN: usize = 244;

const REQUIRED_STREAMING_THEOREMS: [&str; 14] = [
    "theorem streamChaCha20Loop_inv",
    "theorem streamChaCha20Xor_refines_rfc8439",
    "theorem streamPoly1305Update_inv",
    "theorem streamPoly1305Mac_refines_rfc8439",
    "theorem streamKeccakAbsorbLoop_inv",
    "theorem streamKeccakSponge_refines_fips202",
    "theorem streamAeadSeal_refines_rfc8439",
    "theorem streamAeadOpen_refines_rfc8439",
    "theorem streamAead_tamper_zero_wipe_unbounded",
    "theorem neg_capped_1024_loop_refuted",
    "theorem neg_capped_1024_chacha20_refuted",
    "theorem neg_capped_1024_poly1305_refuted",
    "theorem neg_capped_1024_keccak_refuted",
    "theorem streaming_loop_nonvacuous",
];

const REQUIRED_WHOLE_PROTO_THEOREMS: [&str; 26] = [
    "theorem aeadSealComposedBytes_length",
    "theorem aeadOpenComposedBytes_length",
    "theorem mlkemCorePipelineBytes_length",
    "theorem mldsaVerifyPipelineBytes_length",
    "theorem aeadSeal_encode_eq_chunks",
    "theorem aeadOpen_encode_eq_chunks",
    "theorem mlkemCorePipeline_encode_eq_chunks",
    "theorem mldsaVerifyPipeline_encode_eq_chunks",
    "theorem aeadSeal_decodes_all_422_insts",
    "theorem aeadOpen_decodes_all_459_insts",
    "theorem mlkemCorePipeline_decodes_all_79_insts",
    "theorem mldsaVerifyPipeline_decodes_all_69_insts",
    "theorem linked_prefix_layout_contiguous",
    "theorem checkCallerCallsAux_sound",
    "theorem aeadSeal_linked_calls_verified",
    "theorem aeadOpen_linked_calls_verified",
    "theorem mlkemCorePipeline_linked_calls_verified",
    "theorem mldsaVerifyPipeline_linked_calls_verified",
    "theorem mlkemCorePipeline_bad_op_exec_fails_closed",
    "theorem aeadSeal_bad_aad_len_exec_fails_closed",
    "theorem radix26PolyMulReduce_sound",
    "theorem ctStepInst_leak_eq",
    "theorem aeadSeal_ct_cfg_validates",
    "theorem aeadOpen_ct_cfg_validates_with_verdict",
    "theorem mlkemCorePipeline_ct_cfg_validates",
    "theorem mldsaVerifyPipeline_ct_cfg_validates",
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
fn streaming_loop_and_whole_protocol_lean_proofs_pinned() {
    let root = repo_root();

    // 1. NobleStreamingLoopSem.lean preflight & theorem pinning
    let stream_path = root.join("verification/gpu-lower/proofs/NobleStreamingLoopSem.lean");
    let stream_src = fs::read_to_string(&stream_path)
        .expect("read verification/gpu-lower/proofs/NobleStreamingLoopSem.lean");
    let pf_stream = preflight_check_option_b_lean_source(&stream_src)
        .expect("NobleStreamingLoopSem.lean MUST pass Option B preflight gate");
    assert_eq!(pf_stream.checked_bytes(), stream_src.len());
    for thm in REQUIRED_STREAMING_THEOREMS {
        assert!(
            stream_src.contains(thm),
            "NobleStreamingLoopSem.lean missing required theorem `{thm}`"
        );
    }

    // 2. NobleWholeProtocolCryptoByteProof.lean preflight, theorem & chunk byte pinning
    let wp_path = root.join("verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean");
    let wp_src = fs::read_to_string(&wp_path)
        .expect("read verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean");
    let pf_wp = preflight_check_option_b_lean_source(&wp_src)
        .expect("NobleWholeProtocolCryptoByteProof.lean MUST pass Option B preflight gate");
    assert_eq!(pf_wp.checked_bytes(), wp_src.len());
    for thm in REQUIRED_WHOLE_PROTO_THEOREMS {
        assert!(
            wp_src.contains(thm),
            "NobleWholeProtocolCryptoByteProof.lean missing required theorem `{thm}`"
        );
    }

    let seal_bytes = extract_lean_chunks(&wp_src, "aeadSealComposedChunks")
        .expect("extract aeadSealComposedChunks");
    let open_bytes = extract_lean_chunks(&wp_src, "aeadOpenComposedChunks")
        .expect("extract aeadOpenComposedChunks");
    let kem_bytes = extract_lean_chunks(&wp_src, "mlkemCorePipelineChunks")
        .expect("extract mlkemCorePipelineChunks");
    let dsa_bytes = extract_lean_chunks(&wp_src, "mldsaVerifyPipelineChunks")
        .expect("extract mldsaVerifyPipelineChunks");

    assert_eq!(seal_bytes.len(), AEAD_SEAL_CODE_LEN);
    assert_eq!(open_bytes.len(), AEAD_OPEN_CODE_LEN);
    assert_eq!(kem_bytes.len(), MLKEM_PIPE_CODE_LEN);
    assert_eq!(dsa_bytes.len(), MLDSA_PIPE_CODE_LEN);

    assert!(wp_src.contains("def aeadSealComposedStaticStackBound : Nat := 264"));
    assert!(wp_src.contains("def aeadOpenComposedStaticStackBound : Nat := 264"));
    assert!(wp_src.contains("def mlkemCorePipelineStaticStackBound : Nat := 176"));
    assert!(wp_src.contains("def mldsaVerifyPipelineStaticStackBound : Nat := 176"));
    assert!(wp_src.contains("theorem aeadOpen_strict_without_verdict_rejected"));
    assert!(wp_src.contains("theorem neg_aeadSeal_tamper_call_rel32_fails"));
    assert!(wp_src.contains("theorem neg_mlkemPipeline_tamper_call_rel32_fails"));
    assert!(wp_src.contains("theorem neg_mldsaPipeline_tamper_call_rel32_fails"));
    assert!(wp_src.contains("theorem neg_composed_secret_branch_ct_rejected"));
    assert!(wp_src.contains("theorem whole_protocol_crypto_nonvacuous"));

    // 3. Pinned triple-kernel toolchain verification (8 MiB nanoda stack invariant)
    assert_eq!(RELEASE_NANODA_STACK_BYTES, 8_388_608);
    let toolchain =
        PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
            .expect("verify SHA-256-pinned Lean 4.35 triple-kernel toolchain");
    assert_eq!(toolchain.nanoda_stack_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(std::path::Path::new(toolchain.nanoda_bin()).is_file());
    assert!(std::path::Path::new(toolchain.con_ron_bin()).is_file());
    assert!(std::path::Path::new(toolchain.leanchecker_paranoid_bin()).is_file());

    println!(
        "PASS: pinned NobleStreamingLoopSem.lean ({} B) + NobleWholeProtocolCryptoByteProof.lean ({} B); \
         seal={} B (b3={}), open={} B (b3={}), kem_pipe={} B (b3={}), dsa_pipe={} B (b3={})",
        stream_src.len(),
        wp_src.len(),
        seal_bytes.len(),
        &blake3::hash(&seal_bytes).to_hex()[..12],
        open_bytes.len(),
        &blake3::hash(&open_bytes).to_hex()[..12],
        kem_bytes.len(),
        &blake3::hash(&kem_bytes).to_hex()[..12],
        dsa_bytes.len(),
        &blake3::hash(&dsa_bytes).to_hex()[..12],
    );
}

const ZEN5_WHOLE_PROTO_HARNESS_C: &str = r##"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#include "noble_npkg.h"

typedef int64_t (*noble_kernel_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_kernel_checked(
    noble_kernel_fn fn,
    uint8_t *a0,
    uint8_t *a1,
    int64_t a2,
    int64_t a3,
    uint64_t *clobber_mask);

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
);

/* Guarded mmap buffer: [PROT_NONE 4K] [RW pages] [PROT_NONE 4K] */
typedef struct {
    uint8_t *base;
    size_t total_len;
    size_t rw_len;
    size_t page_sz;
} guarded_buf_t;

static guarded_buf_t guarded_alloc(size_t min_rw) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t rw_pages = (min_rw + ps - 1) / ps;
    if (rw_pages == 0) rw_pages = 1;
    size_t rw_len = rw_pages * ps;
    size_t total = rw_len + 2 * ps;
    void *p = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(1); }
    if (mprotect(p, ps, PROT_NONE) != 0) { perror("mprotect lo"); exit(1); }
    if (mprotect((uint8_t *)p + ps + rw_len, ps, PROT_NONE) != 0) { perror("mprotect hi"); exit(1); }
    guarded_buf_t g = { (uint8_t *)p, total, rw_len, ps };
    return g;
}

static void guarded_free(guarded_buf_t *g) {
    if (g->base) munmap(g->base, g->total_len);
    g->base = NULL;
}

static uint8_t *guarded_slice(const guarded_buf_t *g, size_t len, bool flush_upper, uint8_t canary) {
    uint8_t *rw = g->base + g->page_sz;
    memset(rw, canary, g->rw_len);
    return flush_upper ? (rw + g->rw_len - len) : rw;
}

static bool guarded_check_canary(const guarded_buf_t *g, const uint8_t *slice, size_t len, uint8_t canary) {
    const uint8_t *rw = g->base + g->page_sz;
    size_t off = (size_t)(slice - rw);
    for (size_t i = 0; i < off; ++i) {
        if (rw[i] != canary) return false;
    }
    for (size_t i = off + len; i < g->rw_len; ++i) {
        if (rw[i] != canary) return false;
    }
    return true;
}

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t xorshift64(void) {
    uint64_t x = g_rng;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    g_rng = x;
    return x;
}

static void fill_rand(uint8_t *dst, size_t n) {
    size_t i = 0;
    while (i + 8 <= n) {
        uint64_t v = xorshift64();
        memcpy(dst + i, &v, 8);
        i += 8;
    }
    while (i < n) {
        dst[i++] = (uint8_t)(xorshift64() & 0xFFu);
    }
}

static uint32_t rd_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void wr_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}
static uint16_t rd_u16_le(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}
static void wr_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}
static uint64_t rd_u64_le(const uint8_t *p) {
    return (uint64_t)rd_u32_le(p) | ((uint64_t)rd_u32_le(p + 4) << 32);
}

/* ---- Independent C99 RFC 8439 ChaCha20 + Poly1305 Reference Oracle ---- */
static uint32_t rotl32(uint32_t x, int n) { return (x << n) | (x >> (32 - n)); }

static void chacha_qr(uint32_t s[16], int a, int b, int c, int d) {
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 16);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 12);
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 8);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 7);
}

static void ref_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12], uint8_t out[64]) {
    uint32_t st[16] = {
        0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u,
        rd_u32_le(key + 0), rd_u32_le(key + 4), rd_u32_le(key + 8), rd_u32_le(key + 12),
        rd_u32_le(key + 16), rd_u32_le(key + 20), rd_u32_le(key + 24), rd_u32_le(key + 28),
        counter, rd_u32_le(nonce + 0), rd_u32_le(nonce + 4), rd_u32_le(nonce + 8)
    };
    uint32_t w[16];
    memcpy(w, st, sizeof(st));
    for (int r = 0; r < 10; ++r) {
        chacha_qr(w, 0, 4, 8, 12); chacha_qr(w, 1, 5, 9, 13);
        chacha_qr(w, 2, 6, 10, 14); chacha_qr(w, 3, 7, 11, 15);
        chacha_qr(w, 0, 5, 10, 15); chacha_qr(w, 1, 6, 11, 12);
        chacha_qr(w, 2, 7, 8, 13); chacha_qr(w, 3, 4, 9, 14);
    }
    for (int i = 0; i < 16; ++i) wr_u32_le(out + i * 4, w[i] + st[i]);
}

/* 130-bit Poly1305 reference using 5x26 limbs */
typedef struct {
    uint64_t h[5], r[5], s[4];
} ref_poly_t;

static void ref_poly_init(ref_poly_t *p, const uint8_t otk[32]) {
    uint32_t t0 = rd_u32_le(otk + 0) & 0x0fffffffu;
    uint32_t t1 = rd_u32_le(otk + 4) & 0x0ffffffcu;
    uint32_t t2 = rd_u32_le(otk + 8) & 0x0ffffffcu;
    uint32_t t3 = rd_u32_le(otk + 12) & 0x0ffffffcu;
    p->r[0] = t0 & 0x3ffffffu;
    p->r[1] = ((t0 >> 26) | (t1 << 6)) & 0x3ffffffu;
    p->r[2] = ((t1 >> 20) | (t2 << 12)) & 0x3ffffffu;
    p->r[3] = ((t2 >> 14) | (t3 << 18)) & 0x3ffffffu;
    p->r[4] = (t3 >> 8) & 0x3ffffffu;
    for (int i = 0; i < 5; ++i) p->h[i] = 0;
    for (int i = 0; i < 4; ++i) p->s[i] = rd_u32_le(otk + 16 + i * 4);
}

static void ref_poly_block(ref_poly_t *p, const uint8_t blk[16], uint64_t hibit) {
    uint32_t t0 = rd_u32_le(blk + 0);
    uint32_t t1 = rd_u32_le(blk + 4);
    uint32_t t2 = rd_u32_le(blk + 8);
    uint32_t t3 = rd_u32_le(blk + 12);
    p->h[0] += t0 & 0x3ffffffu;
    p->h[1] += ((t0 >> 26) | (t1 << 6)) & 0x3ffffffu;
    p->h[2] += ((t1 >> 20) | (t2 << 12)) & 0x3ffffffu;
    p->h[3] += ((t2 >> 14) | (t3 << 18)) & 0x3ffffffu;
    p->h[4] += (t3 >> 8) | hibit;

    uint64_t r0 = p->r[0], r1 = p->r[1], r2 = p->r[2], r3 = p->r[3], r4 = p->r[4];
    uint64_t s1 = r1 * 5, s2 = r2 * 5, s3 = r3 * 5, s4 = r4 * 5;
    uint64_t d0 = p->h[0]*r0 + p->h[1]*s4 + p->h[2]*s3 + p->h[3]*s2 + p->h[4]*s1;
    uint64_t d1 = p->h[0]*r1 + p->h[1]*r0 + p->h[2]*s4 + p->h[3]*s3 + p->h[4]*s2;
    uint64_t d2 = p->h[0]*r2 + p->h[1]*r1 + p->h[2]*r0 + p->h[3]*s4 + p->h[4]*s3;
    uint64_t d3 = p->h[0]*r3 + p->h[1]*r2 + p->h[2]*r1 + p->h[3]*r0 + p->h[4]*s4;
    uint64_t d4 = p->h[0]*r4 + p->h[1]*r3 + p->h[2]*r2 + p->h[3]*r1 + p->h[4]*r0;
    uint64_t c;
    c = d0 >> 26; p->h[0] = d0 & 0x3ffffffu; d1 += c;
    c = d1 >> 26; p->h[1] = d1 & 0x3ffffffu; d2 += c;
    c = d2 >> 26; p->h[2] = d2 & 0x3ffffffu; d3 += c;
    c = d3 >> 26; p->h[3] = d3 & 0x3ffffffu; d4 += c;
    c = d4 >> 26; p->h[4] = d4 & 0x3ffffffu; p->h[0] += c * 5;
    c = p->h[0] >> 26; p->h[0] &= 0x3ffffffu; p->h[1] += c;
}

static void ref_poly_update_padded(ref_poly_t *p, const uint8_t *data, size_t len) {
    size_t pos = 0;
    while (pos + 16 <= len) {
        ref_poly_block(p, data + pos, 1ULL << 24);
        pos += 16;
    }
    if (pos < len) {
        uint8_t blk[16] = {0};
        memcpy(blk, data + pos, len - pos);
        ref_poly_block(p, blk, 1ULL << 24);
    }
}

static void ref_poly_finish(ref_poly_t *p, uint8_t tag[16]) {
    uint64_t c;
    c = p->h[1] >> 26; p->h[1] &= 0x3ffffffu; p->h[2] += c;
    c = p->h[2] >> 26; p->h[2] &= 0x3ffffffu; p->h[3] += c;
    c = p->h[3] >> 26; p->h[3] &= 0x3ffffffu; p->h[4] += c;
    c = p->h[4] >> 26; p->h[4] &= 0x3ffffffu; p->h[0] += c * 5;
    c = p->h[0] >> 26; p->h[0] &= 0x3ffffffu; p->h[1] += c;

    uint64_t g0 = p->h[0] + 5; c = g0 >> 26; g0 &= 0x3ffffffu;
    uint64_t g1 = p->h[1] + c; c = g1 >> 26; g1 &= 0x3ffffffu;
    uint64_t g2 = p->h[2] + c; c = g2 >> 26; g2 &= 0x3ffffffu;
    uint64_t g3 = p->h[3] + c; c = g3 >> 26; g3 &= 0x3ffffffu;
    uint64_t g4 = p->h[4] + c - (1ULL << 26);
    uint64_t mask = (g4 >> 63) - 1;
    for (int i = 0; i < 5; ++i) {
        uint64_t gi = (i == 0) ? g0 : (i == 1) ? g1 : (i == 2) ? g2 : (i == 3) ? g3 : g4;
        p->h[i] = (p->h[i] & ~mask) | (gi & mask);
    }
    uint64_t f0 = ((p->h[0]) | (p->h[1] << 26)) & 0xffffffffULL;
    uint64_t f1 = ((p->h[1] >> 6) | (p->h[2] << 20)) & 0xffffffffULL;
    uint64_t f2 = ((p->h[2] >> 12) | (p->h[3] << 14)) & 0xffffffffULL;
    uint64_t f3 = ((p->h[3] >> 18) | (p->h[4] << 8)) & 0xffffffffULL;
    f0 += p->s[0]; wr_u32_le(tag + 0, (uint32_t)f0);
    f1 += p->s[1] + (f0 >> 32); wr_u32_le(tag + 4, (uint32_t)f1);
    f2 += p->s[2] + (f1 >> 32); wr_u32_le(tag + 8, (uint32_t)f2);
    f3 += p->s[3] + (f2 >> 32); wr_u32_le(tag + 12, (uint32_t)f3);
}

static void ref_aead_seal(
    const uint8_t key[32], const uint8_t nonce[12],
    const uint8_t *aad, size_t aad_len,
    const uint8_t *pt, size_t pt_len,
    uint8_t *ct, uint8_t tag[16]
) {
    uint8_t otk[64];
    ref_chacha20_block(key, 0u, nonce, otk);
    uint8_t ks[64];
    for (size_t off = 0; off < pt_len; off += 64) {
        ref_chacha20_block(key, (uint32_t)(1u + (off / 64)), nonce, ks);
        size_t chunk = (pt_len - off < 64) ? (pt_len - off) : 64;
        for (size_t j = 0; j < chunk; ++j) ct[off + j] = pt[off + j] ^ ks[j];
    }
    ref_poly_t poly;
    ref_poly_init(&poly, otk);
    ref_poly_update_padded(&poly, aad, aad_len);
    ref_poly_update_padded(&poly, ct, pt_len);
    uint8_t len_blk[16];
    uint64_t al = (uint64_t)aad_len, cl = (uint64_t)pt_len;
    for (int i = 0; i < 8; ++i) {
        len_blk[i] = (uint8_t)((al >> (8 * i)) & 0xFFu);
        len_blk[8 + i] = (uint8_t)((cl >> (8 * i)) & 0xFFu);
    }
    ref_poly_block(&poly, len_blk, 1ULL << 24);
    ref_poly_finish(&poly, tag);
}

/* ---- Independent C99 Negacyclic Schoolbook Oracles for ML-KEM-1024 & ML-DSA-87 ---- */
static void ref_mlkem_mul_add(const uint16_t f[256], const uint16_t g[256], const uint16_t e[256], uint16_t out[256]) {
    int64_t acc[256] = {0};
    for (int i = 0; i < 256; ++i) {
        for (int j = 0; j < 256; ++j) {
            int64_t prod = (int64_t)f[i] * (int64_t)g[j];
            if (i + j < 256) acc[i + j] += prod;
            else acc[i + j - 256] -= prod;
        }
    }
    for (int i = 0; i < 256; ++i) {
        int64_t v = (acc[i] + (int64_t)e[i]) % 3329;
        if (v < 0) v += 3329;
        out[i] = (uint16_t)v;
    }
}

static void ref_mldsa_mul_sub(const uint32_t a[256], const uint32_t z[256], const uint32_t t[256], uint32_t out[256]) {
    const int64_t Q = 8380417;
    int64_t acc[256] = {0};
    for (int i = 0; i < 256; ++i) {
        for (int j = 0; j < 256; ++j) {
            int64_t prod = ((int64_t)a[i] * (int64_t)z[j]) % Q;
            if (i + j < 256) acc[i + j] += prod;
            else acc[i + j - 256] -= prod;
        }
    }
    for (int i = 0; i < 256; ++i) {
        int64_t v = (acc[i] - (int64_t)t[i]) % Q;
        if (v < 0) v += Q;
        out[i] = (uint32_t)v;
    }
}

static bool hex_to_bytes(const char *hex, uint8_t *out, size_t n) {
    if (strlen(hex) != n * 2) return false;
    for (size_t i = 0; i < n; ++i) {
        unsigned hi, lo;
        char c0 = hex[2*i], c1 = hex[2*i+1];
        hi = (c0 >= '0' && c0 <= '9') ? (unsigned)(c0 - '0') : (unsigned)((c0 | 32) - 'a' + 10);
        lo = (c1 >= '0' && c1 <= '9') ? (unsigned)(c1 - '0') : (unsigned)((c1 | 32) - 'a' + 10);
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return true;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <libnoble_crypto.so> <libnoble_crypto.npkg>\n", argv[0]);
        return 2;
    }
    const char *so_path = argv[1];
    const char *npkg_path = argv[2];

    /* Verify .npkg container integrity & symbol bytes via noble_npkg_inspect (zero raw C RX mapping) */
    noble_npkg_t pkg;
    const char *err = NULL;
    if (!noble_npkg_inspect(npkg_path, &pkg, &err)) {
        fprintf(stderr, "noble_npkg_inspect failed: %s\n", err ? err : "(null)");
        return 1;
    }
    const noble_npkg_sym_t *sym_seal = NULL, *sym_open = NULL, *sym_kem = NULL, *sym_dsa = NULL;
    const uint8_t *np_seal = noble_npkg_select_ro_bytes_for_host(&pkg, "noble_aead_chacha20_poly1305_seal", &sym_seal, &err);
    const uint8_t *np_open = noble_npkg_select_ro_bytes_for_host(&pkg, "noble_aead_chacha20_poly1305_open", &sym_open, &err);
    const uint8_t *np_kem  = noble_npkg_select_ro_bytes_for_host(&pkg, "noble_mlkem1024_core_pipeline", &sym_kem, &err);
    const uint8_t *np_dsa  = noble_npkg_select_ro_bytes_for_host(&pkg, "noble_mldsa87_verify_pipeline", &sym_dsa, &err);
    if (!np_seal || !sym_seal || !np_open || !sym_open || !np_kem || !sym_kem || !np_dsa || !sym_dsa) {
        fprintf(stderr, "missing whole-protocol symbol in .npkg\n");
        return 1;
    }
    noble_npkg_t unadmitted;
    err = NULL;
    if (noble_npkg_open_unadmitted(npkg_path, &unadmitted, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "noble_npkg_open_unadmitted must fail closed with E_EXEC_PORT_REQUIRED\n");
        return 1;
    }

    void *dlh = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    if (!dlh) { fprintf(stderr, "dlopen failed: %s\n", dlerror()); return 1; }
    void *raw_seal = dlsym(dlh, "noble_aead_chacha20_poly1305_seal");
    void *raw_open = dlsym(dlh, "noble_aead_chacha20_poly1305_open");
    void *raw_kem  = dlsym(dlh, "noble_mlkem1024_core_pipeline");
    void *raw_dsa  = dlsym(dlh, "noble_mldsa87_verify_pipeline");
    if (!raw_seal || !raw_open || !raw_kem || !raw_dsa) {
        fprintf(stderr, "dlsym missing whole-protocol symbol\n");
        return 1;
    }
    if (memcmp(np_seal, raw_seal, sym_seal->size) != 0 ||
        memcmp(np_open, raw_open, sym_open->size) != 0 ||
        memcmp(np_kem,  raw_kem,  sym_kem->size)  != 0 ||
        memcmp(np_dsa,  raw_dsa,  sym_dsa->size)  != 0) {
        fprintf(stderr, "byte mismatch between verified .npkg and .so symbols\n");
        return 1;
    }
    noble_kernel_fn fn_seal = NULL, fn_open = NULL, fn_kem = NULL, fn_dsa = NULL;
    memcpy(&fn_seal, &raw_seal, sizeof(fn_seal));
    memcpy(&fn_open, &raw_open, sizeof(fn_open));
    memcpy(&fn_kem,  &raw_kem,  sizeof(fn_kem));
    memcpy(&fn_dsa,  &raw_dsa,  sizeof(fn_dsa));

    uint64_t total_calls = 0;
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;
    uint64_t canary_viols = 0;
    uint64_t tamper_wipes = 0;
    const uint8_t CANARY = 0x5Au;

    guarded_buf_t g_aead_ctx = guarded_alloc(512);
    guarded_buf_t g_aead_io  = guarded_alloc(65536 + 256);
    guarded_buf_t g_kem_ctx  = guarded_alloc(2048);
    guarded_buf_t g_kem_io   = guarded_alloc(2048);
    guarded_buf_t g_dsa_ctx  = guarded_alloc(4096);
    guarded_buf_t g_dsa_io   = guarded_alloc(4096);

    /* 1. RFC 8439 §2.8.2 Sunscreen KAT + Tamper Zero-Wipe */
    {
        uint8_t *ctx = guarded_slice(&g_aead_ctx, 512, true, CANARY);
        uint8_t *io  = guarded_slice(&g_aead_io, 126, true, CANARY);
        memset(ctx, 0, 512);
        hex_to_bytes("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f", ctx, 32);
        hex_to_bytes("070000004041424344454647", ctx + 32, 12);
        hex_to_bytes("50515253c0c1c2c3c4c5c6c7", io, 12);
        const char *sunscreen =
            "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
        memcpy(io + 12, sunscreen, 114);
        uint8_t exp_ct[114], exp_tag[16];
        hex_to_bytes(
            "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
            "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
            "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
            "3ff4def08e4b7a9de576d26586cec64b6116", exp_ct, 114);
        hex_to_bytes("1ae10b594f09e26a7e902ecbd0600691", exp_tag, 16);

        uint64_t cm = 0;
        int64_t rc = call_kernel_checked(fn_seal, ctx, io, 12, 114, &cm);
        total_calls++;
        if (cm) clobbers++;
        if (rc != 114 || memcmp(io + 12, exp_ct, 114) != 0 || memcmp(ctx + 48, exp_tag, 16) != 0) mismatches++;
        if (!guarded_check_canary(&g_aead_ctx, ctx, 512, CANARY) ||
            !guarded_check_canary(&g_aead_io, io, 126, CANARY)) canary_viols++;

        rc = call_kernel_checked(fn_open, ctx, io, 12, 114, &cm);
        total_calls++;
        if (cm) clobbers++;
        if (rc != 114 || memcmp(io + 12, sunscreen, 114) != 0) mismatches++;

        /* Tamper 1 bit -> -33 + zero-wipe */
        memcpy(io + 12, exp_ct, 114);
        io[12 + 113] ^= 0x80u;
        rc = call_kernel_checked(fn_open, ctx, io, 12, 114, &cm);
        total_calls++;
        if (cm) clobbers++;
        bool wiped = (rc == -33);
        for (size_t i = 0; i < 114; ++i) if (io[12 + i] != 0) wiped = false;
        if (!wiped) mismatches++; else tamper_wipes++;
    }

    /* 2. Multi-KiB Streaming AEAD Fuzzing (2,500+ calls across 0 B, 64 B, 1 KiB, 4 KiB, 16 KiB, 64 KiB + random lengths) */
    uint8_t *pt_buf = (uint8_t *)malloc(65536 + 256);
    uint8_t *ref_ct = (uint8_t *)malloc(65536 + 256);
    if (!pt_buf || !ref_ct) { perror("malloc"); return 1; }

    const size_t fixed_lens[] = { 0, 1, 15, 16, 63, 64, 65, 1024, 1025, 4096, 16384, 65536 };
    const size_t n_fixed = sizeof(fixed_lens) / sizeof(fixed_lens[0]);

    for (size_t round = 0; round < 900; ++round) {
        size_t aad_len = (round % 7 == 0) ? 0 : (size_t)(xorshift64() % 129);
        size_t pt_len;
        if (round < n_fixed * 12) {
            pt_len = fixed_lens[round % n_fixed];
        } else if (round % 30 == 0) {
            pt_len = 65536;
        } else if (round % 10 == 0) {
            pt_len = 4096 + (size_t)(xorshift64() % 12289);
        } else {
            pt_len = (size_t)(xorshift64() % 2049);
        }
        size_t io_len = aad_len + pt_len;
        bool upper = (round & 1u) != 0;

        uint8_t *ctx = guarded_slice(&g_aead_ctx, 512, upper, CANARY);
        uint8_t *io  = guarded_slice(&g_aead_io, io_len > 0 ? io_len : 1, !upper, CANARY);
        memset(ctx, 0, 512);
        fill_rand(ctx, 44); /* 32B key + 12B nonce */
        if (aad_len > 0) fill_rand(io, aad_len);
        if (pt_len > 0) {
            fill_rand(pt_buf, pt_len);
            memcpy(io + aad_len, pt_buf, pt_len);
        }

        uint8_t ref_tag[16];
        ref_aead_seal(ctx, ctx + 32, io, aad_len, pt_buf, pt_len, ref_ct, ref_tag);

        uint64_t cm = 0;
        int64_t rc = call_kernel_checked(fn_seal, ctx, io, (int64_t)aad_len, (int64_t)pt_len, &cm);
        total_calls++;
        if (cm) clobbers++;
        if (rc != (int64_t)pt_len ||
            (pt_len > 0 && memcmp(io + aad_len, ref_ct, pt_len) != 0) ||
            memcmp(ctx + 48, ref_tag, 16) != 0) {
            mismatches++;
        }
        if (!guarded_check_canary(&g_aead_ctx, ctx, 512, CANARY) ||
            !guarded_check_canary(&g_aead_io, io, io_len > 0 ? io_len : 1, CANARY)) {
            canary_viols++;
        }

        /* Open valid */
        rc = call_kernel_checked(fn_open, ctx, io, (int64_t)aad_len, (int64_t)pt_len, &cm);
        total_calls++;
        if (cm) clobbers++;
        if (rc != (int64_t)pt_len || (pt_len > 0 && memcmp(io + aad_len, pt_buf, pt_len) != 0)) {
            mismatches++;
        }

        /* Tamper 1 bit & verify full zero-wipe */
        if (pt_len > 0) memcpy(io + aad_len, ref_ct, pt_len);
        if (round % 3 == 0) {
            ctx[48 + (round % 16)] ^= (uint8_t)(1u << (round % 8));
        } else if (pt_len > 0) {
            io[aad_len + (xorshift64() % pt_len)] ^= (uint8_t)(1u << (round % 8));
        } else {
            ctx[48] ^= 0x01u;
        }
        rc = call_kernel_checked(fn_open, ctx, io, (int64_t)aad_len, (int64_t)pt_len, &cm);
        total_calls++;
        if (cm) clobbers++;
        bool wiped = (rc == -33);
        for (size_t i = 0; i < pt_len; ++i) {
            if (io[aad_len + i] != 0u) { wiped = false; break; }
        }
        if (!wiped) mismatches++; else tamper_wipes++;
    }

    /* Bad-len pre-wrap negative controls (aad_len >= 2^61 or pt_len >= 2^61 -> -1) */
    {
        uint8_t *ctx = guarded_slice(&g_aead_ctx, 512, false, CANARY);
        uint8_t *io  = guarded_slice(&g_aead_io, 64, false, CANARY);
        uint64_t cm = 0;
        if (call_kernel_checked(fn_seal, ctx, io, (int64_t)(1ULL << 61), 0, &cm) != -1 || cm) mismatches++;
        if (call_kernel_checked(fn_seal, ctx, io, 0, (int64_t)(1ULL << 61), &cm) != -1 || cm) mismatches++;
        if (call_kernel_checked(fn_open, ctx, io, (int64_t)(1ULL << 61), 0, &cm) != -1 || cm) mismatches++;
        if (call_kernel_checked(fn_open, ctx, io, 0, (int64_t)(1ULL << 61), &cm) != -1 || cm) mismatches++;
        total_calls += 4;
    }

    /* 3. Composed ML-KEM-1024 Core Pipeline Fuzzing (1,250 live PROT_NONE calls) */
    for (size_t round = 0; round < 1250; ++round) {
        bool upper = (round & 1u) != 0;
        uint8_t *ctx = guarded_slice(&g_kem_ctx, 2048, upper, CANARY);
        uint8_t *io  = guarded_slice(&g_kem_io, 2048, !upper, CANARY);
        memset(ctx, 0, 2048);
        memset(io, 0, 2048);

        uint16_t f[256], g[256], e[256], exp_out[256];
        for (int i = 0; i < 256; ++i) {
            f[i] = (uint16_t)(xorshift64() % 3329u);
            g[i] = (uint16_t)(xorshift64() % 3329u);
            e[i] = (uint16_t)(xorshift64() % 3329u);
            wr_u16_le(io + i * 2, f[i]);
            wr_u16_le(io + 512 + i * 2, g[i]);
            wr_u16_le(ctx + 1280 + i * 2, e[i]);
        }
        ref_mlkem_mul_add(f, g, e, exp_out);
        for (int i = 0; i < 256; ++i) wr_u16_le(io + 1536 + i * 2, exp_out[i]);

        uint8_t k_prime[32], k_bar[32];
        fill_rand(k_prime, 32);
        fill_rand(k_bar, 32);
        k_bar[0] ^= 0xFFu;
        memcpy(ctx + 1024, k_prime, 32);
        memcpy(ctx + 1056, k_bar, 32);

        int64_t op = 1;
        int64_t ct_eq = 0;
        bool expect_accept = true;
        if (round % 25 == 0) {
            op = (int64_t)((round / 25) + 2);
            expect_accept = false;
        } else if (round % 5 == 1) {
            /* 1-bit tamper in expected poly h -> implicit reject (0, K_bar) */
            io[1536 + (round % 512)] ^= 0x01u;
            expect_accept = false;
        } else if (round % 5 == 2) {
            ct_eq = (int64_t)((xorshift64() | 1ULL) & 0x7FFFFFFFULL);
            expect_accept = false;
        }

        uint64_t cm = 0;
        int64_t rc = call_kernel_checked(fn_kem, ctx, io, op, ct_eq, &cm);
        total_calls++;
        if (cm) clobbers++;
        if (!guarded_check_canary(&g_kem_ctx, ctx, 2048, CANARY) ||
            !guarded_check_canary(&g_kem_io, io, 2048, CANARY)) canary_viols++;

        if (op != 1) {
            if (rc != -44) mismatches++;
        } else {
            for (int i = 0; i < 256; ++i) {
                if (rd_u16_le(io + 1024 + i * 2) != exp_out[i]) { mismatches++; break; }
            }
            if (expect_accept) {
                if (rc != 1 || memcmp(ctx + 1152, k_prime, 32) != 0) mismatches++;
            } else {
                if (rc != 0 || memcmp(ctx + 1152, k_bar, 32) != 0) mismatches++;
            }
        }
    }

    /* 4. Composed ML-DSA-87 Verify Pipeline Fuzzing (1,250 live PROT_NONE calls) */
    for (size_t round = 0; round < 1250; ++round) {
        bool upper = (round & 1u) != 0;
        uint8_t *ctx = guarded_slice(&g_dsa_ctx, 4096, upper, CANARY);
        uint8_t *io  = guarded_slice(&g_dsa_io, 4096, !upper, CANARY);
        memset(ctx, 0, 4096);
        memset(io, 0, 4096);

        uint32_t a[256], z[256], t[256], exp_w[256];
        for (int i = 0; i < 256; ++i) {
            a[i] = (uint32_t)(xorshift64() % 8380417u);
            z[i] = (uint32_t)(xorshift64() % 8380417u);
            t[i] = (uint32_t)(xorshift64() % 8380417u);
            wr_u32_le(io + i * 4, a[i]);
            wr_u32_le(io + 1024 + i * 4, z[i]);
            wr_u32_le(ctx + 2240 + i * 4, t[i]);
        }
        ref_mldsa_mul_sub(a, z, t, exp_w);

        fill_rand(ctx + 2048, 64);
        memcpy(ctx + 2112, ctx + 2048, 64);

        int64_t z_norm = (int64_t)(xorshift64() % 524168u);
        int64_t h_cnt  = (int64_t)(xorshift64() % 76u);
        bool expect_ok = true;
        if (round % 4 == 1) {
            z_norm = 524168 + (int64_t)(xorshift64() % 1000u);
            expect_ok = false;
        } else if (round % 4 == 2) {
            h_cnt = 76 + (int64_t)(xorshift64() % 50u);
            expect_ok = false;
        } else if (round % 4 == 3) {
            ctx[2112 + (round % 64)] ^= (uint8_t)(1u << (round % 8));
            expect_ok = false;
        } else if (round == 0) {
            z_norm = 524167; h_cnt = 75;
        }

        uint64_t cm = 0;
        int64_t rc = call_kernel_checked(fn_dsa, ctx, io, z_norm, h_cnt, &cm);
        total_calls++;
        if (cm) clobbers++;
        if (!guarded_check_canary(&g_dsa_ctx, ctx, 4096, CANARY) ||
            !guarded_check_canary(&g_dsa_io, io, 4096, CANARY)) canary_viols++;

        for (int i = 0; i < 256; ++i) {
            if (rd_u32_le(io + 2048 + i * 4) != exp_w[i]) { mismatches++; break; }
        }
        uint64_t flag = rd_u64_le(ctx + 2176);
        if (expect_ok) {
            if (rc != 0 || flag != 1ULL) mismatches++;
        } else {
            if (rc != -55 || flag != 0ULL) mismatches++;
        }
    }

    /* 5. Live 64 KiB Multi-KiB Streaming AEAD Throughput Benchmark (Seal + Open) */
    double seal_64k_mbps = 0.0, open_64k_mbps = 0.0;
    {
        const size_t N = 65536;
        const int ITERS = 200;
        uint8_t *ctx = guarded_slice(&g_aead_ctx, 512, false, CANARY);
        uint8_t *io  = guarded_slice(&g_aead_io, 16 + N, false, CANARY);
        memset(ctx, 0, 512);
        fill_rand(ctx, 44);
        fill_rand(io, 16 + N);

        /* Warmup */
        fn_seal(ctx, io, 16, (int64_t)N);
        fn_open(ctx, io, 16, (int64_t)N);

        double t0 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            if (fn_seal(ctx, io, 16, (int64_t)N) != (int64_t)N) mismatches++;
        }
        double t1 = now_sec();
        seal_64k_mbps = ((double)N * (double)ITERS) / ((t1 - t0) * 1e6);

        double t2 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            /* Re-seal tag matches for identical input if we copy ciphertext back, or seal+open:
               keep ciphertext in pt_buf for pure open timing */
            memcpy(io + 16, ref_ct, 0);
        }
        /* Benchmark pure open on sealed ciphertext */
        fn_seal(ctx, io, 16, (int64_t)N);
        memcpy(ref_ct, io + 16, N);
        t2 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            memcpy(io + 16, ref_ct, N);
            if (fn_open(ctx, io, 16, (int64_t)N) != (int64_t)N) mismatches++;
        }
        double t3 = now_sec();
        open_64k_mbps = ((double)N * (double)ITERS) / ((t3 - t2) * 1e6);
    }

    free(pt_buf);
    free(ref_ct);
    guarded_free(&g_aead_ctx);
    guarded_free(&g_aead_io);
    guarded_free(&g_kem_ctx);
    guarded_free(&g_kem_io);
    guarded_free(&g_dsa_ctx);
    guarded_free(&g_dsa_io);
    dlclose(dlh);
    noble_npkg_close(&pkg);

    printf("{\"passed\":%s,\"total_live_calls\":%" PRIu64 ",\"mismatches\":%" PRIu64
           ",\"callee_saved_clobbers\":%" PRIu64 ",\"canary_violations\":%" PRIu64
           ",\"tamper_zero_wipes_verified\":%" PRIu64
           ",\"aead_seal_64k_mbps\":%.2f,\"aead_open_64k_mbps\":%.2f}\n",
           (mismatches == 0 && clobbers == 0 && canary_viols == 0) ? "true" : "false",
           total_calls, mismatches, clobbers, canary_viols, tamper_wipes,
           seal_64k_mbps, open_64k_mbps);

    return (mismatches == 0 && clobbers == 0 && canary_viols == 0) ? 0 : 1;
}
"##;

#[test]
fn whole_protocol_crypto_zen5_prot_none_multi_kib_fuzz_and_kats() {
    let root = repo_root();
    let tmp = PrivateTempDir::create("whole-proto-zen5");

    // 1. Build 14-kernel libnoble_crypto.npkg + libnoble_crypto.so via Rust `noble-tools crypto-so build`
    let tools_bin = std::env::var_os("NOBLE_TOOLS_BIN")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
        .or_else(|| {
            std::env::current_exe()
                .ok()
                .and_then(|e| e.parent().and_then(|p| p.parent()).map(|d| d.join("noble-tools")))
                .filter(|p| p.is_file())
        })
        .or_else(|| {
            [
                root.join("target/release/noble-tools"),
                root.join("target/debug/noble-tools"),
            ]
            .into_iter()
            .find(|p| p.is_file())
        });
    let build_out = if let Some(bin) = tools_bin {
        Command::new(&bin)
            .current_dir(&root)
            .args(["crypto-so", "build", "--out-dir"])
            .arg(tmp.path())
            .output()
            .expect("run noble-tools crypto-so build")
    } else {
        Command::new("cargo")
            .current_dir(&root)
            .args([
                "run",
                "--offline",
                "--locked",
                "-p",
                "noble-tools",
                "--bin",
                "noble-tools",
                "--",
                "crypto-so",
                "build",
                "--out-dir",
            ])
            .arg(tmp.path())
            .output()
            .expect("run cargo noble-tools crypto-so build")
    };
    assert!(
        build_out.status.success(),
        "noble-tools crypto-so build failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr),
    );

    let so_path = tmp.path().join("libnoble_crypto.so");
    let npkg_path = tmp.path().join("libnoble_crypto.npkg");
    assert!(so_path.is_file(), "expected libnoble_crypto.so");
    assert!(npkg_path.is_file(), "expected libnoble_crypto.npkg");

    // 2. Compile C99 PROT_NONE + poisoned-stack Zen 5 harness with -Wall -Wextra -Werror
    let harness_c = tmp.path().join("whole_proto_zen5_harness.c");
    let harness_bin = tmp.path().join("whole_proto_zen5_harness");
    fs::write(&harness_c, ZEN5_WHOLE_PROTO_HARNESS_C).expect("write C harness");

    let cc = find_c_compiler();
    let cc_out = Command::new(&cc)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(format!("-I{}", root.join("tools/noble-pack/include").display()))
        .arg(&harness_c)
        .arg("-ldl")
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .expect("compile Zen 5 whole-protocol C harness");
    assert!(
        cc_out.status.success(),
        "clang compile failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr),
    );

    // 3. Execute live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack suite
    let run_out = Command::new(&harness_bin)
        .arg(&so_path)
        .arg(&npkg_path)
        .output()
        .expect("run Zen 5 whole-protocol C harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "Zen 5 whole-protocol harness failed (exit={:?}):\nstdout={stdout}\nstderr={stderr}",
        run_out.status.code(),
    );
    println!("ZEN5 WHOLE-PROTOCOL RECEIPT: {stdout}");

    let v: serde_json::Value = serde_json::from_str(stdout.trim()).expect("parse harness JSON");
    assert_eq!(v["passed"], true);
    let calls = v["total_live_calls"].as_u64().expect("total_live_calls");
    assert!(calls >= 5000, "expected >= 5000 live Zen 5 calls, got {calls}");
    assert_eq!(v["mismatches"], 0);
    assert_eq!(v["callee_saved_clobbers"], 0);
    assert_eq!(v["canary_violations"], 0);
    assert!(v["tamper_zero_wipes_verified"].as_u64().unwrap_or(0) >= 900);
}
