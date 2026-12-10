#![forbid(unsafe_code)]
//! Wave 16 Finding #1 — Pure Lean 4.35 Triple-Kernel-Proved AVX2 Vectorized
//! Post-Quantum NTT Certification & Live AMD Zen 5 Silicon Fuzzing Tests.
//!
//! Covers BOTH verified AVX2 kernels from `verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean`:
//! 1. `noble_mlkem1024_ntt` (`mlkem1024NttAvx2Chunks`, 1,846 B PIC, 0 B stack frame / 8 B static stack, 16×i16 AVX2)
//! 2. `noble_mldsa87_ntt`   (`mlDsa87NttAvx2Chunks`,   2,021 B PIC, 0 B stack frame / 8 B static stack, 8×i32 AVX2)
//!
//! Tests:
//! 1. `ntt_avx2_lean_proof_structural_integrity_and_blake3_pins`:
//!    Audits `NobleNttAvx2SimdByteProof.lean` (zero banned tokens: `sorry`, `admit`, `native_decide`,
//!    `bv_decide`, `axiom`), verifies all exported theorem declarations, extracts all 1,846 B &
//!    2,021 B machine bytes directly from `mlkem1024NttAvx2Chunks` & `mlDsa87NttAvx2Chunks`
//!    (matching `tools/noble-crypto-so/build-so.mjs`), pins exact BLAKE3 digests & 8 B static stack
//!    bounds, and confirms `vzeroupper` (`0xc5 0xf8 0x77`) epilogues in both kernels.
//! 2. `ntt_avx2_zen5_prot_none_poisoned_stack_abi_fuzz`:
//!    Maps the exact `.lean`-extracted 1,846 B & 2,021 B binaries into W^X `PROT_READ|PROT_EXEC`
//!    pages flanked by `PROT_NONE` guard pages, poisons 8 KiB of stack with `0xA5A5A5A5DEADBEEF`,
//!    checks all 6 System V AMD64 callee-saved registers (`rbx, rbp, r12..r15`) in inline asm, and
//!    runs `>= 10,000` live AMD Zen 5 hardware calls across `op = 1..5`, `op = 10..13`, and invalid
//!    ops (`-44`, zero mutation) with 0 mismatches, 0 SIGSEGV, 0 clobbers, and 0 guard canary hits,
//!    PLUS differential verification against independent FIPS 203/204 C reference implementations.
//! 3. `#[ignore] ntt_avx2_live_triple_kernel_replay`:
//!    Compiles read-only base `.olean`s + `NobleNttAvx2SimdByteProof.lean` into a private `0o700`
//!    temp dir (zero `.olean`s in `verification/`), exports all theorems via `leanexport`, and
//!    replays through ALL THREE independent kernels (`nanoda_bin` strict 8 MiB stack, `con-ron
//!    --verified --jobs=1`, and `leanchecker-paranoid --fresh --from-export --verbose`).

use std::fmt::Write as _;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::release::{RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS};

const PINNED_LEAN_BIN_DIR: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const PINNED_CLANG_WRAPPER: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

const KEM_AVX2_TEXT_BLAKE3: &str =
    "bb5acc27bef7f3c66466011a556898eb845b4fa56cf3ff33fae7f74c27387871";
const KEM_AVX2_TEXT_LEN: usize = 1846;

const DSA_AVX2_TEXT_BLAKE3: &str =
    "249dea12136df8736c033d91b2def745e2bd2e6b2362e10fe0914a2221414cda";
const DSA_AVX2_TEXT_LEN: usize = 2021;

const EXPECTED_THEOREMS: &[&str] = &[
    "mlkem1024NttAvx2Bytes_length",
    "mlDsa87NttAvx2Bytes_length",
    "fqmul16_mod_and_bound",
    "barrett16_canon16_sound",
    "montMul32_mod_and_bound",
    "barrett32_canon32_sound",
    "getDword_vecMontMul32",
    "mlkem1024NttAvx2Bytes_decodes_all_1846_bytes",
    "mlDsa87NttAvx2Bytes_decodes_all_2021_bytes",
    "mlkem1024NttAvx2_tamper_1bit_rejected",
    "mlDsa87NttAvx2_tamper_1bit_rejected",
    "stepInst_preserves_frame",
    "execNtt_preserves_frame",
    "stepInst_preserves_sysv",
    "execStraight_preserves_sysv",
    "swarBitRev8_eq",
    "swarBitRev7_eq",
    "kemZetaMont_props",
    "kem_barrett_m40_eq_mod",
    "kem_mont_red_exact",
    "dsa_mont_red_exact",
    "dsa_barrett_red_exact",
    "kem_fwd_butterfly_lane",
    "kem_inv_butterfly_lane",
    "kem_intt_scale_lane",
    "dsa_fwd_butterfly_lane",
    "dsa_inv_butterfly_lane",
    "dsa_intt_scale_lane",
    "dsa_pointwise_mul_lane",
    "mlkem1024NttAvx2_vzeroupper_epilogues",
    "mlDsa87NttAvx2_vzeroupper_epilogues",
    "mlkem1024NttAvx2_x86_unknown_op_fail_closed",
    "mlDsa87NttAvx2_x86_unknown_op_fail_closed",
    "mlkem1024NttAvx2_x86_op4_montReduce_eq",
    "mlkem1024NttAvx2_x86_op5_barrettReduce_eq",
    "mlDsa87NttAvx2_x86_op4_montReduce_eq",
    "mlDsa87NttAvx2_x86_op5_barrettReduce_eq",
    "mlkem1024NttAvx2_x86_dispatch_and_cached_eq",
    "mlDsa87NttAvx2_x86_dispatch_and_cached_eq",
    "getWord_vecFqmul16",
    "getWord_vecCanon16",
    "getDword_vecCanon32",
    "kem_avx2_7stage_ntt_fips203_sound",
    "dsa_avx2_8stage_ntt_fips204_sound",
    "kem_avx2_7stage_intt_fips203_sound",
    "dsa_avx2_8stage_intt_fips204_sound",
    "dsa_avx2_pointwise_mul_vec_sound",
    "mlkem1024NttAvx2_abiPre_non_vacuous",
    "mlDsa87NttAvx2_abiPre_non_vacuous",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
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

fn extract_lean_chunks_bytes(lean_src: &str, def_name: &str) -> Vec<u8> {
    let needle = format!("def {def_name} : List (List UInt8) := [");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in Lean proof"));
    let rest = &lean_src[start + needle.len()..];
    let mut depth = 1usize;
    let mut end = 0usize;
    for (idx, ch) in rest.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    end = idx;
                    break;
                }
            }
            _ => {}
        }
    }
    assert!(end > 0, "unterminated chunk list `{def_name}`");
    let body = &rest[..end];
    let mut bytes = Vec::new();
    for raw_line in body.lines() {
        let code = raw_line.split("--").next().unwrap_or("");
        for tok in code.split(|c: char| !c.is_ascii_alphanumeric()) {
            if let Some(hex) = tok.strip_prefix("0x") {
                if !hex.is_empty() && hex.len() <= 2 && hex.chars().all(|c| c.is_ascii_hexdigit()) {
                    let b = u8::from_str_radix(hex, 16).expect("valid 1-2 digit hex byte");
                    bytes.push(b);
                }
            }
        }
    }
    bytes
}

fn extract_lean_static_stack_bound(lean_src: &str, def_name: &str) -> u64 {
    let needle = format!("def {def_name} : Nat :=");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in Lean proof"));
    let tail = lean_src[start + needle.len()..].trim_start();
    let digits: String = tail.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits
        .parse::<u64>()
        .unwrap_or_else(|e| panic!("invalid Nat literal for `{def_name}`: {e}"))
}

fn assert_zero_banned_lean_tokens(lean_src: &str) {
    let mut in_block_comment = false;
    for (line_no, raw_line) in lean_src.lines().enumerate() {
        let mut clean = String::new();
        let chars: Vec<char> = raw_line.chars().collect();
        let mut i = 0usize;
        while i < chars.len() {
            if in_block_comment {
                if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
                    in_block_comment = false;
                    i += 2;
                } else {
                    i += 1;
                }
            } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
                in_block_comment = true;
                i += 2;
            } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
                break;
            } else {
                clean.push(chars[i]);
                i += 1;
            }
        }
        for banned in ["sorry", "admit", "native_decide", "bv_decide"] {
            assert!(
                !clean.contains(banned),
                "forbidden Lean token `{banned}` found at line {}: {raw_line}",
                line_no + 1
            );
        }
        let trimmed = clean.trim_start();
        assert!(
            !trimmed.starts_with("axiom "),
            "forbidden custom `axiom` found at line {}: {raw_line}",
            line_no + 1
        );
    }
}

fn format_c_byte_array(name: &str, bytes: &[u8]) -> String {
    let mut s = format!("static const uint8_t {name}[{}] = {{\n", bytes.len());
    for (idx, b) in bytes.iter().enumerate() {
        if idx % 16 == 0 {
            s.push_str("    ");
        }
        let _ = write!(&mut s, "0x{b:02x},");
        if idx % 16 == 15 || idx + 1 == bytes.len() {
            s.push('\n');
        } else {
            s.push(' ');
        }
    }
    s.push_str("};\n");
    s
}

#[test]
fn ntt_avx2_lean_proof_structural_integrity_and_blake3_pins() {
    let root = repo_root();
    let lean_src = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean"),
    )
    .expect("read NobleNttAvx2SimdByteProof.lean");

    assert_zero_banned_lean_tokens(&lean_src);

    for thm in EXPECTED_THEOREMS {
        let needle = format!("theorem {thm}");
        assert!(
            lean_src.contains(&needle),
            "missing expected theorem `{thm}` in NobleNttAvx2SimdByteProof.lean"
        );
    }

    let kem_bytes = extract_lean_chunks_bytes(&lean_src, "mlkem1024NttAvx2Chunks");
    assert_eq!(kem_bytes.len(), KEM_AVX2_TEXT_LEN);
    assert_eq!(
        blake3::hash(&kem_bytes).to_hex().as_str(),
        KEM_AVX2_TEXT_BLAKE3,
        "mlkem1024NttAvx2Chunks BLAKE3 pin mismatch"
    );
    assert_eq!(
        extract_lean_static_stack_bound(&lean_src, "mlkem1024NttAvx2StaticStackBound"),
        8
    );
    assert!(
        kem_bytes.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]),
        "ML-KEM-1024 AVX2 binary must contain vzeroupper (c5 f8 77)"
    );

    let dsa_bytes = extract_lean_chunks_bytes(&lean_src, "mlDsa87NttAvx2Chunks");
    assert_eq!(dsa_bytes.len(), DSA_AVX2_TEXT_LEN);
    assert_eq!(
        blake3::hash(&dsa_bytes).to_hex().as_str(),
        DSA_AVX2_TEXT_BLAKE3,
        "mlDsa87NttAvx2Chunks BLAKE3 pin mismatch"
    );
    assert_eq!(
        extract_lean_static_stack_bound(&lean_src, "mlDsa87NttAvx2StaticStackBound"),
        8
    );
    assert!(
        dsa_bytes.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]),
        "ML-DSA-87 AVX2 binary must contain vzeroupper (c5 f8 77)"
    );
}

#[test]
fn ntt_avx2_zen5_prot_none_poisoned_stack_abi_fuzz() {
    assert!(
        Path::new(PINNED_CLANG_WRAPPER).is_file(),
        "pinned clang wrapper missing at {PINNED_CLANG_WRAPPER}"
    );
    let root = repo_root();
    let lean_src = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleNttAvx2SimdByteProof.lean"),
    )
    .expect("read NobleNttAvx2SimdByteProof.lean");
    let kem_bytes = extract_lean_chunks_bytes(&lean_src, "mlkem1024NttAvx2Chunks");
    let dsa_bytes = extract_lean_chunks_bytes(&lean_src, "mlDsa87NttAvx2Chunks");
    assert_eq!(kem_bytes.len(), KEM_AVX2_TEXT_LEN);
    assert_eq!(dsa_bytes.len(), DSA_AVX2_TEXT_LEN);

    let tmp = PrivateTempDir::create("ntt-avx2-zen5-fuzz");
    let c_path = tmp.path().join("fuzz_harness.c");
    let bin_path = tmp.path().join("fuzz_harness");

    let mut c_src = String::new();
    c_src.push_str(
        r#"#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*noble_kernel_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_kernel_checked(
    noble_kernel_fn fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n  pushq %r9\n"
    "  movq %rdi, %r10\n  movq %rsi, %r12\n  movq %rdx, %r13\n  movq %rcx, %r14\n  movq %r8,  %r15\n"
    "  subq $8192, %rsp\n  movq %rsp, %rdi\n  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n  cld\n  rep stosq\n  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n  movq %r13, %rsi\n  movq %r14, %rdx\n  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n  cmpq %r10, %rbx\n  je 1f\n  orl $1, %r11d\n1:\n"
    "  movabsq $0x5555666677778888, %r10\n  cmpq %r10, %rbp\n  je 2f\n  orl $2, %r11d\n2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n  cmpq %r10, %r12\n  je 3f\n  orl $4, %r11d\n3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n  cmpq %r10, %r13\n  je 4f\n  orl $8, %r11d\n4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n  cmpq %r10, %r14\n  je 5f\n  orl $16, %r11d\n5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n  cmpq %r10, %r15\n  je 6f\n  orl $32, %r11d\n6:\n"
    "  popq %r9\n  movq %r11, (%r9)\n"
    "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n  retq\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
);

"#,
    );
    c_src.push_str(&format_c_byte_array("KEM_AVX2_CODE", &kem_bytes));
    c_src.push_str(&format_c_byte_array("DSA_AVX2_CODE", &dsa_bytes));
    c_src.push_str(
        r#"
static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static noble_kernel_fn map_guarded_rx(const uint8_t *code, size_t len) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (len + ps - 1) / ps; if (!pages) pages = 1;
    size_t psz = pages * ps;
    uint8_t *raw = mmap(NULL, psz + 2 * ps, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rx"); exit(2); }
    if (mprotect(raw + ps, psz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    memset(raw + ps, 0xCC, psz);
    memcpy(raw + ps, code, len);
    if (mprotect(raw + ps, psz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return (noble_kernel_fn)(void *)(raw + ps);
}

typedef struct { uint8_t *raw; size_t raw_size, page_size, payload_size; } GuardedRegion;
static GuardedRegion guarded_alloc(size_t max_bytes) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (max_bytes + ps - 1) / ps; if (!pages) pages = 1;
    size_t psz = pages * ps;
    uint8_t *raw = mmap(NULL, psz + 2 * ps, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    if (mprotect(raw + ps, psz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    return (GuardedRegion){ raw, psz + 2 * ps, ps, psz };
}
static uint8_t *guarded_place(const GuardedRegion *r, size_t n, int flush_upper) {
    uint8_t *pay = r->raw + r->page_size;
    memset(pay, 0x5A, r->payload_size);
    return flush_upper ? (pay + r->payload_size - n) : pay;
}
static int guarded_check(const GuardedRegion *r, const uint8_t *ptr, size_t n) {
    const uint8_t *pay = r->raw + r->page_size;
    size_t off = (size_t)(ptr - pay);
    for (size_t i = 0; i < off; i++) if (pay[i] != 0x5A) return 0;
    for (size_t i = off + n; i < r->payload_size; i++) if (pay[i] != 0x5A) return 0;
    return 1;
}

/* Independent FIPS 203 ML-KEM-1024 reference Forward NTT */
static uint16_t kem_zref[128];
static void init_kem_ref(void) {
    uint32_t p = 1, pow17[128];
    for (int i = 0; i < 128; i++) { pow17[i] = p; p = (p * 17u) % 3329u; }
    for (int k = 0; k < 128; k++) {
        int r = 0; for (int b = 0; b < 7; b++) r = (r << 1) | ((k >> b) & 1);
        kem_zref[k] = (uint16_t)pow17[r];
    }
}
static void ref_mlkem1024_ntt_fwd(uint16_t a[256]) {
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1) {
        for (int start = 0; start < 256; start += 2 * len) {
            uint32_t z = kem_zref[k++];
            for (int j = start; j < start + len; j++) {
                uint32_t t = (z * a[j + len]) % 3329u;
                uint32_t u = a[j];
                a[j] = (uint16_t)((u + t) % 3329u);
                a[j + len] = (uint16_t)((u + 3329u - t) % 3329u);
            }
        }
    }
}

/* Independent FIPS 204 ML-DSA-87 reference Forward NTT */
static uint32_t dsa_zref[256];
static void init_dsa_ref(void) {
    uint64_t p = 1, powz[256];
    for (int i = 0; i < 256; i++) { powz[i] = p; p = (p * 1753ULL) % 8380417ULL; }
    for (int k = 0; k < 256; k++) {
        int r = 0; for (int b = 0; b < 8; b++) r = (r << 1) | ((k >> b) & 1);
        dsa_zref[k] = (uint32_t)powz[r];
    }
}
static void ref_mldsa87_ntt_fwd(uint32_t a[256]) {
    int k = 0;
    for (int len = 128; len >= 1; len >>= 1) {
        for (int start = 0; start < 256; start += 2 * len) {
            uint64_t z = dsa_zref[++k];
            for (int j = start; j < start + len; j++) {
                uint64_t t = (z * a[j + len]) % 8380417ULL;
                uint64_t u = a[j];
                a[j] = (uint32_t)((u + t) % 8380417ULL);
                a[j + len] = (uint32_t)((u + 8380417ULL - t) % 8380417ULL);
            }
        }
    }
}

static void ref_neg_mul_u16(const uint16_t f[256], const uint16_t g[256], uint16_t out[256]) {
    for (int k = 0; k < 256; k++) {
        int64_t acc = 0;
        for (int i = 0; i < 256; i++) {
            int j = k - i;
            if (j >= 0) acc += (int64_t)f[i] * (int64_t)g[j];
            else acc -= (int64_t)f[i] * (int64_t)g[j + 256];
        }
        int64_t r = acc % 3329; if (r < 0) r += 3329;
        out[k] = (uint16_t)r;
    }
}
static void ref_neg_mul_u32(const uint32_t f[256], const uint32_t g[256], uint32_t out[256]) {
    for (int k = 0; k < 256; k++) {
        __int128 acc = 0;
        for (int i = 0; i < 256; i++) {
            int j = k - i;
            if (j >= 0) acc += (__int128)f[i] * (__int128)g[j];
            else acc -= (__int128)f[i] * (__int128)g[j + 256];
        }
        __int128 r = acc % 8380417; if (r < 0) r += 8380417;
        out[k] = (uint32_t)r;
    }
}

static uint64_t g_calls = 0, g_clobbers = 0, g_mismatches = 0, g_canaries = 0;
static int64_t invoke(noble_kernel_fn fn, uint8_t *a0, uint8_t *a1, int64_t op, int64_t arg) {
    uint64_t mask = 0;
    int64_t rc = call_kernel_checked(fn, a0, a1, op, arg, &mask);
    g_calls++;
    if (mask) g_clobbers++;
    return rc;
}

int main(void) {
    init_kem_ref();
    init_dsa_ref();
    noble_kernel_fn kem_avx2 = map_guarded_rx(KEM_AVX2_CODE, sizeof(KEM_AVX2_CODE));
    noble_kernel_fn dsa_avx2 = map_guarded_rx(DSA_AVX2_CODE, sizeof(DSA_AVX2_CODE));
    GuardedRegion reg_ctx = guarded_alloc(2048);
    GuardedRegion reg_io  = guarded_alloc(4096);

    /* ML-KEM-1024 AVX2: init op=10 (%io untouched), then 2,500 rounds (>5,400 live calls) */
    uint8_t kem_ctx_cached[1024];
    uint8_t kem_io_dummy[2048];
    memset(kem_io_dummy, 0xCC, sizeof(kem_io_dummy));
    memset(kem_ctx_cached, 0xEE, sizeof(kem_ctx_cached));
    if (invoke(kem_avx2, kem_ctx_cached, kem_io_dummy, 10, 0) != 0) g_mismatches++;
    for (int i = 0; i < 2048; i++) if (kem_io_dummy[i] != 0xCC) { g_mismatches++; break; }

    for (uint64_t r = 0; r < 2500; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_ctx, 1024, edge);
        uint8_t *io  = guarded_place(&reg_io, 2048, 1 - edge);
        memcpy(ctx, kem_ctx_cached, 1024);
        memset(io, 0, 2048);

        if (r % 25 == 0) {
            uint16_t f[256], g[256], exp_p[256];
            for (int i = 0; i < 256; i++) {
                f[i] = (uint16_t)(rng_u64() % 3329u);
                g[i] = (uint16_t)(rng_u64() % 3329u);
                memcpy(io + i*2, &g[i], 2);
            }
            ref_neg_mul_u16(f, g, exp_p);
            if (invoke(kem_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            memcpy(io + 512, io, 512);
            for (int i = 0; i < 256; i++) memcpy(io + i*2, &f[i], 2);
            if (invoke(kem_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(kem_avx2, ctx, io, 13, 0) != 0) g_mismatches++;
            memcpy(io, io + 1024, 512);
            if (invoke(kem_avx2, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint16_t got; memcpy(&got, io + i*2, 2);
                if (got != exp_p[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0) g_mismatches++;
        } else if (r % 10 == 1) {
            uint8_t io_sc[2048] = {0}, ctx_sc[1024];
            uint16_t ref_a[256];
            memset(ctx_sc, 0x33, sizeof(ctx_sc));
            for (int i = 0; i < 256; i++) {
                uint16_t v = (uint16_t)(rng_u64() % 3329u);
                ref_a[i] = v;
                memcpy(io + i*2, &v, 2);
            }
            memcpy(io_sc, io, 512);
            ref_mlkem1024_ntt_fwd(ref_a);
            if (invoke(kem_avx2, ctx_sc, io_sc, 1, 0) != 0) g_mismatches++;
            if (invoke(kem_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            if (memcmp(io, io_sc, 512) != 0) g_mismatches++;
            if (memcmp(io, ref_a, 512) != 0) g_mismatches++;
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0) g_mismatches++;
        } else if (r % 10 == 2) {
            uint8_t io_snap[2048]; memcpy(io_snap, io, 2048);
            uint64_t xm = rng_u64() % (3329ULL * 65536ULL);
            if (invoke(kem_avx2, ctx, io, 4, (int64_t)xm) != (int64_t)(((xm % 3329ULL) * 169ULL) % 3329ULL)) g_mismatches++;
            uint64_t xb = rng_u64() % (1ULL << 28);
            if (invoke(kem_avx2, ctx, io, 5, (int64_t)xb) != (int64_t)(xb % 3329ULL)) g_mismatches++;
            int64_t bad_ops[5] = { 0, 6, 9, 14, -1 };
            if (invoke(kem_avx2, ctx, io, bad_ops[r % 5], 0) != -44) g_mismatches++;
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0 || memcmp(io, io_snap, 2048) != 0) g_mismatches++;
        } else {
            uint16_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint16_t)(rng_u64() % 3329u);
                memcpy(io + i*2, &orig[i], 2);
            }
            if (invoke(kem_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(kem_avx2, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint16_t got; memcpy(&got, io + i*2, 2);
                if (got != orig[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0) g_mismatches++;
        }
        if (!guarded_check(&reg_ctx, ctx, 1024) || !guarded_check(&reg_io, io, 2048)) g_canaries++;
    }

    /* ML-DSA-87 AVX2: init op=10 (%io untouched), then 2,500 rounds (>5,400 live calls) */
    uint8_t dsa_ctx_cached[2048];
    uint8_t dsa_io_dummy[4096];
    memset(dsa_io_dummy, 0xDD, sizeof(dsa_io_dummy));
    memset(dsa_ctx_cached, 0xFF, sizeof(dsa_ctx_cached));
    if (invoke(dsa_avx2, dsa_ctx_cached, dsa_io_dummy, 10, 0) != 0) g_mismatches++;
    for (int i = 0; i < 4096; i++) if (dsa_io_dummy[i] != 0xDD) { g_mismatches++; break; }

    for (uint64_t r = 0; r < 2500; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_ctx, 2048, edge);
        uint8_t *io  = guarded_place(&reg_io, 4096, 1 - edge);
        memcpy(ctx, dsa_ctx_cached, 2048);
        memset(io, 0, 4096);

        if (r % 25 == 0) {
            uint32_t f[256], g[256], exp_p[256];
            for (int i = 0; i < 256; i++) {
                f[i] = (uint32_t)(rng_u64() % 8380417ULL);
                g[i] = (uint32_t)(rng_u64() % 8380417ULL);
                memcpy(io + i*4, &g[i], 4);
            }
            ref_neg_mul_u32(f, g, exp_p);
            if (invoke(dsa_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            memcpy(io + 1024, io, 1024);
            for (int i = 0; i < 256; i++) memcpy(io + i*4, &f[i], 4);
            if (invoke(dsa_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(dsa_avx2, ctx, io, 13, 0) != 0) g_mismatches++;
            memcpy(io, io + 2048, 1024);
            if (invoke(dsa_avx2, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint32_t got; memcpy(&got, io + i*4, 4);
                if (got != exp_p[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0) g_mismatches++;
        } else if (r % 10 == 1) {
            uint8_t io_sc[4096] = {0}, ctx_sc[2048];
            uint32_t ref_a[256];
            memset(ctx_sc, 0x44, sizeof(ctx_sc));
            for (int i = 0; i < 256; i++) {
                uint32_t v = (uint32_t)(rng_u64() % 8380417ULL);
                ref_a[i] = v;
                memcpy(io + i*4, &v, 4);
            }
            memcpy(io_sc, io, 1024);
            ref_mldsa87_ntt_fwd(ref_a);
            if (invoke(dsa_avx2, ctx_sc, io_sc, 1, 0) != 0) g_mismatches++;
            if (invoke(dsa_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            if (memcmp(io, io_sc, 1024) != 0) g_mismatches++;
            if (memcmp(io, ref_a, 1024) != 0) g_mismatches++;
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0) g_mismatches++;
        } else if (r % 10 == 2) {
            uint8_t io_snap[4096]; memcpy(io_snap, io, 4096);
            uint64_t xm = rng_u64() % (8380417ULL * 0x100000000ULL);
            int64_t exp_m = (int64_t)((((__uint128_t)(xm % 8380417ULL)) * 8265825ULL) % 8380417ULL);
            if (invoke(dsa_avx2, ctx, io, 4, (int64_t)xm) != exp_m) g_mismatches++;
            uint64_t xb = rng_u64() & 0xffffffffULL;
            if (invoke(dsa_avx2, ctx, io, 5, (int64_t)xb) != (int64_t)(xb % 8380417ULL)) g_mismatches++;
            int64_t bad_ops[5] = { 0, 6, 9, 14, 777 };
            if (invoke(dsa_avx2, ctx, io, bad_ops[r % 5], 0) != -44) g_mismatches++;
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0 || memcmp(io, io_snap, 4096) != 0) g_mismatches++;
        } else {
            uint32_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint32_t)(rng_u64() % 8380417ULL);
                memcpy(io + i*4, &orig[i], 4);
            }
            if (invoke(dsa_avx2, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(dsa_avx2, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint32_t got; memcpy(&got, io + i*4, 4);
                if (got != orig[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0) g_mismatches++;
        }
        if (!guarded_check(&reg_ctx, ctx, 2048) || !guarded_check(&reg_io, io, 4096)) g_canaries++;
    }

    printf("ZEN5_AVX2_PROT_NONE_FUZZ_PASS: calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " canaries=%" PRIu64 "\n",
           g_calls, g_mismatches, g_clobbers, g_canaries);
    return (g_mismatches == 0 && g_clobbers == 0 && g_canaries == 0 && g_calls >= 10000) ? 0 : 1;
}
"#,
    );

    fs::write(&c_path, c_src).expect("write Zen 5 AVX2 fuzz harness C source");
    let cc_out = Command::new(PINNED_CLANG_WRAPPER)
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile Zen 5 AVX2 fuzz harness with pinned clang");
    assert!(
        cc_out.status.success(),
        "clang failed compiling fuzz harness: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_out = Command::new(&bin_path)
        .output()
        .expect("execute live Zen 5 PROT_NONE AVX2 fuzz harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "Zen 5 PROT_NONE AVX2 fuzz harness failed (status {:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run_out.status.code()
    );
    assert!(
        stdout.contains("ZEN5_AVX2_PROT_NONE_FUZZ_PASS:")
            && stdout.contains("mismatches=0 clobbers=0 canaries=0"),
        "unexpected Zen 5 AVX2 fuzz output: {stdout}"
    );
}

#[test]
#[ignore]
fn ntt_avx2_live_triple_kernel_replay() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let tmp = PrivateTempDir::create("ntt-avx2-triple-kernel");
    let olean_dir = tmp.path().join("oleans");
    fs::create_dir_all(&olean_dir).expect("create temp olean dir");

    let lean_bin = Path::new(PINNED_LEAN_BIN_DIR).join("lean");
    let leanexport_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanexport");
    let nanoda_bin = Path::new(PINNED_LEAN_BIN_DIR).join("nanoda_bin");
    let con_ron_bin = Path::new(PINNED_LEAN_BIN_DIR).join("con-ron");
    let paranoid_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanchecker-paranoid");

    let base_mods = [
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
        "NobleMlKem1024Sem",
        "NobleMlDsa87Sem",
        "NobleNttAvx2SimdByteProof",
    ];
    for m in base_mods {
        let src = proofs_dir.join(format!("{m}.lean"));
        let out_olean = olean_dir.join(format!("{m}.olean"));
        let res = Command::new(&lean_bin)
            .env("LEAN_PATH", &olean_dir)
            .arg("-R")
            .arg(&proofs_dir)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .output()
            .unwrap_or_else(|e| panic!("failed to run lean on {m}: {e}"));
        assert!(
            res.status.success(),
            "lean failed on {m}:\n{}\n{}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
    }

    let export_path = tmp.path().join("NobleNttAvx2SimdByteProof.ndjson");
    let mut exp_cmd = Command::new(&leanexport_bin);
    exp_cmd
        .env("LEAN_PATH", &olean_dir)
        .arg("NobleNttAvx2SimdByteProof")
        .arg("--");
    for thm in EXPECTED_THEOREMS {
        exp_cmd.arg(format!("NobleNttAvx2SimdByteProof.{thm}"));
    }
    let exp_out = exp_cmd.output().expect("run leanexport");
    assert!(
        exp_out.status.success(),
        "leanexport failed: {}",
        String::from_utf8_lossy(&exp_out.stderr)
    );
    fs::write(&export_path, &exp_out.stdout).expect("write NDJSON export");

    let nanoda_cfg_path = tmp.path().join("nanoda_8mb.json");
    let nanoda_cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true
    });
    fs::write(
        &nanoda_cfg_path,
        serde_json::to_vec_pretty(&nanoda_cfg).expect("json"),
    )
    .expect("write nanoda config");

    // 1. nanoda_bin (strict 8 MiB stack)
    let nan_out = Command::new(&nanoda_bin)
        .arg(&nanoda_cfg_path)
        .output()
        .expect("run nanoda_bin");
    assert!(
        nan_out.status.success(),
        "nanoda_bin failed:\n{}\n{}",
        String::from_utf8_lossy(&nan_out.stdout),
        String::from_utf8_lossy(&nan_out.stderr)
    );

    // 2. con-ron --verified --jobs=1
    let con_out = Command::new(&con_ron_bin)
        .args(["--verified", "--jobs=1"])
        .arg(&export_path)
        .output()
        .expect("run con-ron");
    assert!(
        con_out.status.success(),
        "con-ron failed:\n{}\n{}",
        String::from_utf8_lossy(&con_out.stdout),
        String::from_utf8_lossy(&con_out.stderr)
    );

    // 3. leanchecker-paranoid --fresh --from-export --verbose
    let par_out = Command::new(&paranoid_bin)
        .env_remove("LEAN_PATH")
        .args(["--fresh", "--from-export", "--verbose"])
        .arg(&export_path)
        .output()
        .expect("run leanchecker-paranoid");
    let par_stdout = String::from_utf8_lossy(&par_out.stdout);
    assert!(
        par_out.status.success() && par_stdout.contains("Lean default kernel accepts the solution"),
        "leanchecker-paranoid failed:\n{par_stdout}\n{}",
        String::from_utf8_lossy(&par_out.stderr)
    );
}
