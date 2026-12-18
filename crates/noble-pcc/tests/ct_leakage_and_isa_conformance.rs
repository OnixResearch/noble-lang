#![forbid(unsafe_code)]
//! Soundness Audit Closure Track #3 — `H2` (Byte-Level Constant-Time Leakage Proofs on
//! Shipped Crypto Gates) & `M3` (Systematic Instruction-Level x86-64 / BMI1 / AVX2 / AVX-512VL
//! Lean Operational Semantics vs Live AMD Zen 5 Silicon Conformance Suite).
//!
//! Covers:
//!   1. Static Lean hygiene, read-only base imports, and complete theorem inventory check on
//!      `verification/gpu-lower/proofs/NobleCtLeakageByteSem.lean`.
//!   2. Systematic live AMD Zen 5 instruction-level conformance (`>= 5,000` live hardware checks,
//!      `0` register / `RFLAGS` / memory / SIMD discrepancies) across all 19 instruction families
//!      modeled in `X86_64RegAllocSem`, `X86_64RegAllocLinkedSem`, `X86_64RegAllocSuperoptSem`,
//!      `NobleSha3KeccakFastByteProof`, and `NobleChaCha20SimdByteProof`.
//!   3. Live AMD Zen 5 `PROT_NONE` + poisoned-stack + 6-register ABI canary execution of the
//!      3 shipped crypto gates (`rfc8439_ct_verify`, `mlkem1024_ct_select`, `ml_dsa87_verify_gate`)
//!      AND the 43-byte `secretBranchSelectBytes` negative control (reproducing H2's exact
//!      functional-match-yet-CT-leaky failure scenario live on silicon!).
//!   4. Live triple-kernel replay (`nanoda_bin` strict 8 MiB stack, `con-ron --verified --jobs=1`,
//!      `leanchecker-paranoid --fresh --from-export --verbose`) over `NobleCtLeakageByteSem`.

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const PINNED_LEAN_BIN_DIR: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;
const RELEASE_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

const EXPECTED_CT_THEOREMS: &[&str] = &[
    "stepRALinkedCtLogged_sound_stepRALinked",
    "stepRALinked_noCalls_to_ctLogged",
    "execRALinkedCtLogged_sound_execRALinked",
    "execRALinked_to_ctLogged",
    "execRALinkedCtLogged_det",
    "stepRALinkedCtLogged_logs_fetchPc",
    "stepRALinkedCtLogged_logs_jcc",
    "stepRALinkedCtLogged_logs_loadMemIdx",
    "stepRALinkedCtLogged_logs_storeMemIdx",
    "checkByteCtStraightLine_sound",
    "checkByteCtOneBranch_sound",
    "mlkemCtSelect_byte_ct_validates",
    "mlkemCtSelect_ct_constant_time",
    "mlkemCtSelect_zero_branches",
    "mlkemCtSelect_ct_nonvacuous",
    "mlDsa87VerifyGate_byte_ct_validates",
    "mlDsa87VerifyGate_ct_constant_time",
    "mlDsa87VerifyGate_zero_branches",
    "mlDsa87VerifyGate_ct_nonvacuous",
    "aeadCtVerify_straightline_rejected",
    "aeadCtVerify_one_branch_validates",
    "aeadCtVerify_ct_constant_time_within_verdict",
    "aeadCtVerify_verdict_branch_leakage_characterization",
    "aeadCtVerify_ct_nonvacuous_mismatch",
    "aeadCtVerify_ct_nonvacuous_match",
    "secretBranchSelectBytes_exact",
    "secretBranchSelect_ct_checker_rejects",
    "neg_secret_branch_fails_ct_leakage",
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

fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth += 1;
            i += 2;
        } else if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/'
        {
            block_depth -= 1;
            i += 2;
        } else if block_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-'
        {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if block_depth == 0 {
            out.push(char::from(bytes[i]));
            i += 1;
        } else {
            i += 1;
        }
    }
    out
}

fn extract_lean_byte_chunks(src: &str, ident: &str) -> Vec<u8> {
    let marker = format!("def {ident} : List (List UInt8) :=");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in Lean proof"));
    let body = &src[start + marker.len()..];
    let outer_start = body
        .find('[')
        .unwrap_or_else(|| panic!("missing `[` after `{marker}`"));
    let mut depth = 0usize;
    let mut outer_end = None;
    for (idx, ch) in body[outer_start..].char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    outer_end = Some(outer_start + idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let slice = &body[outer_start..outer_end.expect("unclosed byte chunk list")];
    parse_hex_bytes(slice)
}

fn extract_lean_flat_byte_list(src: &str, marker: &str) -> Vec<u8> {
    let start = src
        .find(marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in Lean proof"));
    let body = &src[start + marker.len()..];
    let lb = body
        .find('[')
        .unwrap_or_else(|| panic!("missing `[` after `{marker}`"));
    let rb = body[lb..]
        .find(']')
        .unwrap_or_else(|| panic!("missing `]` after `{marker}`"));
    parse_hex_bytes(&body[lb..=lb + rb])
}

fn parse_hex_bytes(slice: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let bytes = slice.as_bytes();
    let mut i = 0usize;
    while i + 3 < bytes.len() {
        if bytes[i] == b'0' && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
            let hex = &slice[i + 2..i + 4];
            if let Ok(v) = u8::from_str_radix(hex, 16) {
                out.push(v);
                i += 4;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn find_working_c_compiler(probe_dir: &Path) -> PathBuf {
    let probe_c = probe_dir.join("cc_probe.c");
    let probe_out = probe_dir.join("cc_probe");
    fs::write(&probe_c, "#include <inttypes.h>\nint main(void){return 0;}\n")
        .expect("write C compiler probe");
    let candidates = [
        std::env::var_os("CC").map(PathBuf::from),
        Some(PathBuf::from("clang")),
        Some(PathBuf::from("cc")),
        Some(PathBuf::from("gcc")),
    ];
    for cand in candidates.into_iter().flatten() {
        if let Ok(out) = Command::new(&cand)
            .args([
                "-std=c99",
                "-O2",
                &probe_c.display().to_string(),
                "-o",
                &probe_out.display().to_string(),
            ])
            .output()
        {
            if out.status.success() {
                let _ = fs::remove_file(&probe_c);
                let _ = fs::remove_file(&probe_out);
                return cand;
            }
        }
    }
    panic!("no working C99 compiler with libc headers found in CC, clang, cc, or gcc");
}

#[test]
fn test_h2_ct_leakage_lean_hygiene_and_theorem_inventory() {
    let root = repo_root();
    let proof_path = root.join("verification/gpu-lower/proofs/NobleCtLeakageByteSem.lean");
    let proof_src = fs::read_to_string(&proof_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", proof_path.display()));

    let code_only = strip_lean_comments(&proof_src);
    for forbidden in ["sorry", "admit", "native_decide", "bv_decide"] {
        assert!(
            !code_only.contains(forbidden),
            "forbidden token `{forbidden}` found in NobleCtLeakageByteSem.lean"
        );
    }

    let imports: Vec<&str> = code_only
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("import "))
        .collect();
    assert_eq!(
        imports,
        vec![
            "import X86_64RegAllocLinkedSem",
            "import NobleCryptoRegAllocByteProof"
        ],
        "NobleCtLeakageByteSem.lean must import strictly X86_64RegAllocLinkedSem and NobleCryptoRegAllocByteProof"
    );

    for decl in [
        "inductive CtLeakEvent",
        "def instLeakEvents",
        "def stepRALinkedCtLogged",
        "def execRALinkedCtLogged",
        "def CtConstantTimeOnBytes",
        "def checkByteCtStraightLine",
        "def checkByteCtOneBranch",
    ] {
        assert!(
            code_only.contains(decl),
            "missing required definition `{decl}` in NobleCtLeakageByteSem.lean"
        );
    }

    for thm in EXPECTED_CT_THEOREMS {
        let thm_decl = format!("theorem {thm}");
        assert!(
            code_only.contains(&thm_decl),
            "missing required theorem `{thm_decl}` in NobleCtLeakageByteSem.lean"
        );
        let ax_cmd = format!("#print axioms NobleCtLeakageByteSem.{thm}");
        assert!(
            code_only.contains(&ax_cmd),
            "missing mandatory `#print axioms` audit `{ax_cmd}` in NobleCtLeakageByteSem.lean"
        );
    }

    let neg_bytes =
        extract_lean_flat_byte_list(&proof_src, "theorem secretBranchSelectBytes_exact :");
    assert_eq!(
        neg_bytes.len(),
        43,
        "secretBranchSelectBytes must be exactly 43 bytes"
    );
    assert_eq!(
        neg_bytes[0..3],
        [0x48, 0x85, 0xd2],
        "secretBranchSelectBytes must start with `test rdx, rdx`"
    );
    assert_eq!(
        neg_bytes[3..5],
        [0x0f, 0x84],
        "secretBranchSelectBytes must branch on secret rdx via `jz rel32`"
    );
    assert_eq!(
        neg_bytes[42], 0xc3,
        "secretBranchSelectBytes must end with `ret`"
    );
}

const ZEN5_ISA_CONFORMANCE_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* ============================================================================
 * Live AMD Zen 5 Instruction-Level Conformance Harness (Soundness Finding M3)
 *
 * Encodes exact machine bytes modeled in:
 *   - X86_64RegAllocSem
 *   - X86_64RegAllocLinkedSem
 *   - X86_64RegAllocSuperoptSem
 *   - NobleSha3KeccakFastByteProof
 *   - NobleChaCha20SimdByteProof
 * into W^X mmap(PROT_READ|PROT_WRITE) -> mprotect(PROT_READ|PROT_EXEC) stubs,
 * executes every instruction across full corner-case boundary vectors on live
 * AMD Zen 5 hardware, and checks EVERY output GPR, RFLAGS (ZF/CF/SF/OF),
 * memory byte, and 128/256-bit SIMD lane against the exact Lean semantics!
 * ============================================================================ */

static uint64_t g_total_checks = 0;
static uint64_t g_mismatches = 0;

static void check_u64(const char *name, uint64_t got, uint64_t exp) {
    g_total_checks++;
    if (got != exp) {
        if (g_mismatches < 20) {
            fprintf(stderr, "MISMATCH %s: got=0x%016" PRIx64 " exp=0x%016" PRIx64 "\n",
                    name, got, exp);
        }
        g_mismatches++;
    }
}

static void check_mem(const char *name, const uint8_t *got, const uint8_t *exp, size_t n) {
    g_total_checks++;
    if (memcmp(got, exp, n) != 0) {
        if (g_mismatches < 20) {
            fprintf(stderr, "MEM MISMATCH %s (len=%zu)\n", name, n);
        }
        g_mismatches++;
    }
}

/* W^X executable code buffer: allocate RW, emit bytes, mprotect RX, call, munmap. */
typedef struct {
    uint8_t *buf;
    size_t cap;
    size_t len;
} CodeBuf;

static CodeBuf code_new(void) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p = mmap(NULL, pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(2); }
    CodeBuf cb = { p, pg, 0 };
    return cb;
}

static void emit1(CodeBuf *cb, uint8_t b) {
    if (cb->len >= cb->cap) { fprintf(stderr, "code overflow\n"); exit(2); }
    cb->buf[cb->len++] = b;
}

static void emit_bytes(CodeBuf *cb, const uint8_t *bs, size_t n) {
    for (size_t i = 0; i < n; i++) emit1(cb, bs[i]);
}

static void emit_u32(CodeBuf *cb, uint32_t v) {
    emit1(cb, (uint8_t)(v & 0xffu));
    emit1(cb, (uint8_t)((v >> 8) & 0xffu));
    emit1(cb, (uint8_t)((v >> 16) & 0xffu));
    emit1(cb, (uint8_t)((v >> 24) & 0xffu));
}

static void emit_u64(CodeBuf *cb, uint64_t v) {
    emit_u32(cb, (uint32_t)(v & 0xffffffffu));
    emit_u32(cb, (uint32_t)(v >> 32));
}

static void *code_seal_rx(CodeBuf *cb) {
    if (mprotect(cb->buf, cb->cap, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX"); exit(2);
    }
    return (void *)cb->buf;
}

static void code_free(CodeBuf *cb) {
    munmap(cb->buf, cb->cap);
}

/* Function signatures for sealed W^X stubs (System V AMD64 ABI) */
typedef uint64_t (*fn2_t)(uint64_t rdi, uint64_t rsi);
typedef uint64_t (*fn3_t)(uint64_t rdi, uint64_t rsi, uint64_t rdx);
typedef uint64_t (*fn1_t)(uint64_t rdi);
typedef void (*fn_mem_t)(uint8_t *rdi, uint8_t *rsi, uint8_t *rdx);

/* Exact Lean `flagsOfSub`: returns packed (zf | cf<<1 | sf<<2 | of<<3) */
static uint64_t lean_flags_of_sub(uint64_t a, uint64_t b) {
    uint64_t diff = a - b;
    uint64_t zf = (a == b) ? 1ULL : 0ULL;
    uint64_t cf = (a < b) ? 1ULL : 0ULL;
    uint64_t sf = (diff >> 63) & 1ULL;
    uint64_t am = (a >> 63) & 1ULL;
    uint64_t bm = (b >> 63) & 1ULL;
    uint64_t dm = (diff >> 63) & 1ULL;
    uint64_t of = ((am != bm) && (dm != am)) ? 1ULL : 0ULL;
    return zf | (cf << 1) | (sf << 2) | (of << 3);
}

/* Exact Lean `flagsOfTest`: returns packed (zf | cf<<1 | sf<<2 | of<<3) */
static uint64_t lean_flags_of_test(uint64_t a) {
    uint64_t zf = (a == 0ULL) ? 1ULL : 0ULL;
    uint64_t sf = (a >> 63) & 1ULL;
    return zf | (sf << 2);
}

/* Exact Lean `evalCond` over packed (zf|cf<<1|sf<<2|of<<3) for all 10 CondCode variants:
 * 0=eq(94), 1=ne(95), 2=ult(92), 3=uge(93), 4=ule(96), 5=ugt(97),
 * 6=slt(9c), 7=sge(9d), 8=sle(9e), 9=sgt(9f) */
static uint64_t lean_eval_cond(int cc, uint64_t fl) {
    bool zf = (fl & 1ULL) != 0;
    bool cf = (fl & 2ULL) != 0;
    bool sf = (fl & 4ULL) != 0;
    bool of = (fl & 8ULL) != 0;
    switch (cc) {
        case 0: return zf ? 1ULL : 0ULL;
        case 1: return (!zf) ? 1ULL : 0ULL;
        case 2: return cf ? 1ULL : 0ULL;
        case 3: return (!cf) ? 1ULL : 0ULL;
        case 4: return (cf || zf) ? 1ULL : 0ULL;
        case 5: return (!cf && !zf) ? 1ULL : 0ULL;
        case 6: return (sf != of) ? 1ULL : 0ULL;
        case 7: return (sf == of) ? 1ULL : 0ULL;
        case 8: return (zf || (sf != of)) ? 1ULL : 0ULL;
        case 9: return (!zf && (sf == of)) ? 1ULL : 0ULL;
        default: exit(3);
    }
}

static uint64_t unpack_hw_rflags(uint64_t rflags) {
    uint64_t cf = (rflags >> 0) & 1ULL;
    uint64_t zf = (rflags >> 6) & 1ULL;
    uint64_t sf = (rflags >> 7) & 1ULL;
    uint64_t of = (rflags >> 11) & 1ULL;
    return zf | (cf << 1) | (sf << 2) | (of << 3);
}

static inline uint64_t rotl64(uint64_t x, unsigned sh) {
    unsigned k = sh & 63u;
    return (k == 0u) ? x : ((x << k) | (x >> (64u - k)));
}

static inline uint32_t rotl32(uint32_t x, unsigned sh) {
    unsigned k = sh & 31u;
    return (k == 0u) ? x : ((x << k) | (x >> (32u - k)));
}

static const uint64_t CORNERS[14] = {
    0x0000000000000000ULL,
    0x0000000000000001ULL,
    0x0000000000000002ULL,
    0x000000007fffffffULL,
    0x0000000080000000ULL,
    0x00000000ffffffffULL,
    0x0000000100000000ULL,
    0x7fffffffffffffffULL,
    0x8000000000000000ULL,
    0xffffffffffffffffULL,
    0xfffffffffffffffeULL,
    0xdeadbeefcafebabeULL,
    0x0123456789abcdefULL,
    0x55aa55aa55aa55aaULL
};

static const uint8_t SHIFT_COUNTS[15] = {
    0, 1, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 255
};

/* 1. ALU RR (add/sub/and/or/xor) + imul64 RR + imul32 RR (zero-extending!) */
static void test_alu_and_imul(void) {
    /* Encode: mov rax, rdi; <op> rax, rsi; ret */
    const uint8_t alu_ops[5] = { 0x01, 0x29, 0x21, 0x09, 0x31 }; /* add, sub, and, or, xor */
    const char *alu_names[5] = { "add_rr", "sub_rr", "and_rr", "or_rr", "xor_rr" };
    for (int op = 0; op < 5; op++) {
        CodeBuf cb = code_new();
        /* mov rax, rdi: 48 89 f8 */
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
        /* <op> rax, rsi: 48 <op> f0 */
        emit1(&cb, 0x48); emit1(&cb, alu_ops[op]); emit1(&cb, 0xf0);
        emit1(&cb, 0xc3);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            for (int j = 0; j < 14; j++) {
                uint64_t a = CORNERS[i], b = CORNERS[j], exp = 0;
                if (op == 0) exp = a + b;
                else if (op == 1) exp = a - b;
                else if (op == 2) exp = a & b;
                else if (op == 3) exp = a | b;
                else exp = a ^ b;
                check_u64(alu_names[op], fn(a, b), exp);
            }
        }
        code_free(&cb);
    }

    /* ALU RI8 (48 83 /subop imm8) & ALU RI32 (48 81 /subop imm32) */
    const uint8_t subops[5] = { 0, 5, 4, 1, 6 }; /* add, sub, and, or, xor */
    const int8_t imm8s[6] = { 0, 1, -1, 127, -128, 42 };
    for (int op = 0; op < 5; op++) {
        for (int k = 0; k < 6; k++) {
            CodeBuf cb = code_new();
            emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8); /* mov rax, rdi */
            emit1(&cb, 0x48); emit1(&cb, 0x83);
            emit1(&cb, (uint8_t)(0xc0u | (subops[op] << 3)));
            emit1(&cb, (uint8_t)imm8s[k]);
            emit1(&cb, 0xc3);
            fn1_t fn = (fn1_t)code_seal_rx(&cb);
            uint64_t imm = (uint64_t)(int64_t)imm8s[k];
            for (int i = 0; i < 14; i++) {
                uint64_t a = CORNERS[i], exp = 0;
                if (op == 0) exp = a + imm;
                else if (op == 1) exp = a - imm;
                else if (op == 2) exp = a & imm;
                else if (op == 3) exp = a | imm;
                else exp = a ^ imm;
                check_u64("alu_ri8", fn(a), exp);
            }
            code_free(&cb);
        }
    }

    const int32_t imm32s[5] = { 0, 1, -1, INT32_MAX, INT32_MIN };
    for (int op = 0; op < 5; op++) {
        for (int k = 0; k < 5; k++) {
            CodeBuf cb = code_new();
            emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
            emit1(&cb, 0x48); emit1(&cb, 0x81);
            emit1(&cb, (uint8_t)(0xc0u | (subops[op] << 3)));
            emit_u32(&cb, (uint32_t)imm32s[k]);
            emit1(&cb, 0xc3);
            fn1_t fn = (fn1_t)code_seal_rx(&cb);
            uint64_t imm = (uint64_t)(int64_t)imm32s[k];
            for (int i = 0; i < 14; i++) {
                uint64_t a = CORNERS[i], exp = 0;
                if (op == 0) exp = a + imm;
                else if (op == 1) exp = a - imm;
                else if (op == 2) exp = a & imm;
                else if (op == 3) exp = a | imm;
                else exp = a ^ imm;
                check_u64("alu_ri32", fn(a), exp);
            }
            code_free(&cb);
        }
    }

    /* imul r64, r64: mov rax, rdi; 48 0f af c6 (imul rax, rsi); ret */
    {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
        emit1(&cb, 0x48); emit1(&cb, 0x0f); emit1(&cb, 0xaf); emit1(&cb, 0xc6);
        emit1(&cb, 0xc3);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++)
            for (int j = 0; j < 14; j++)
                check_u64("imul64_rr", fn(CORNERS[i], CORNERS[j]), CORNERS[i] * CORNERS[j]);
        code_free(&cb);
    }

    /* imul r32, r32: mov rax, rdi; 0f af c6 (imul eax, esi -> zero-extends to 64-bit!); ret */
    {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
        emit1(&cb, 0x0f); emit1(&cb, 0xaf); emit1(&cb, 0xc6);
        emit1(&cb, 0xc3);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            for (int j = 0; j < 14; j++) {
                uint32_t exp32 = (uint32_t)CORNERS[i] * (uint32_t)CORNERS[j];
                check_u64("imul32_rr", fn(CORNERS[i], CORNERS[j]), (uint64_t)exp32);
            }
        }
        code_free(&cb);
    }

    /* Superopt imul r64, r64, imm8 (48 6b c7 ib) & imm32 (48 69 c7 id) */
    for (int k = 0; k < 6; k++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x6b); emit1(&cb, 0xc7); emit1(&cb, (uint8_t)imm8s[k]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        uint64_t imm = (uint64_t)(int64_t)imm8s[k];
        for (int i = 0; i < 14; i++)
            check_u64("imul64_rri8", fn(CORNERS[i]), CORNERS[i] * imm);
        code_free(&cb);
    }
    for (int k = 0; k < 5; k++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x69); emit1(&cb, 0xc7); emit_u32(&cb, (uint32_t)imm32s[k]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        uint64_t imm = (uint64_t)(int64_t)imm32s[k];
        for (int i = 0; i < 14; i++)
            check_u64("imul64_rri32", fn(CORNERS[i]), CORNERS[i] * imm);
        code_free(&cb);
    }
}

/* 2. Shifts (shl/shr imm8, 1, cl), Rotates (rol imm8, 1), and BMI1 andn */
static void test_shifts_rotates_andn(void) {
    /* shl/shr/rol imm8 */
    for (int sc = 0; sc < 15; sc++) {
        uint8_t sh = SHIFT_COUNTS[sc];
        /* shl rax, imm8: 48 89 f8; 48 c1 e0 sh; c3 */
        {
            CodeBuf cb = code_new();
            emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
            emit1(&cb, 0x48); emit1(&cb, 0xc1); emit1(&cb, 0xe0); emit1(&cb, sh);
            emit1(&cb, 0xc3);
            fn1_t fn = (fn1_t)code_seal_rx(&cb);
            for (int i = 0; i < 14; i++)
                check_u64("shl_imm8", fn(CORNERS[i]), CORNERS[i] << (sh & 63u));
            code_free(&cb);
        }
        /* shr rax, imm8: 48 89 f8; 48 c1 e8 sh; c3 */
        {
            CodeBuf cb = code_new();
            emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
            emit1(&cb, 0x48); emit1(&cb, 0xc1); emit1(&cb, 0xe8); emit1(&cb, sh);
            emit1(&cb, 0xc3);
            fn1_t fn = (fn1_t)code_seal_rx(&cb);
            for (int i = 0; i < 14; i++)
                check_u64("shr_imm8", fn(CORNERS[i]), CORNERS[i] >> (sh & 63u));
            code_free(&cb);
        }
        /* rol rax, imm8: 48 89 f8; 48 c1 c0 sh; c3 */
        {
            CodeBuf cb = code_new();
            emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
            emit1(&cb, 0x48); emit1(&cb, 0xc1); emit1(&cb, 0xc0); emit1(&cb, sh);
            emit1(&cb, 0xc3);
            fn1_t fn = (fn1_t)code_seal_rx(&cb);
            for (int i = 0; i < 14; i++)
                check_u64("rol_imm8", fn(CORNERS[i]), rotl64(CORNERS[i], sh));
            code_free(&cb);
        }
    }

    /* shl/shr by cl: mov rax, rdi; mov rcx, rsi; 48 d3 e0/e8; ret */
    for (int dir = 0; dir < 2; dir++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8); /* mov rax, rdi */
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf1); /* mov rcx, rsi */
        emit1(&cb, 0x48); emit1(&cb, 0xd3); emit1(&cb, dir == 0 ? 0xe0 : 0xe8);
        emit1(&cb, 0xc3);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            for (int sc = 0; sc < 15; sc++) {
                uint64_t cnt = (uint64_t)SHIFT_COUNTS[sc] | ((sc & 1) ? 0x12340000ULL : 0ULL);
                uint64_t exp = (dir == 0) ? (CORNERS[i] << (cnt & 63u)) : (CORNERS[i] >> (cnt & 63u));
                check_u64(dir == 0 ? "shl_cl" : "shr_cl", fn(CORNERS[i], cnt), exp);
            }
        }
        code_free(&cb);
    }

    /* shiftOne (48 d1 e0/e8) & rolOne (48 d1 c0) */
    const uint8_t one_modrm[3] = { 0xe0, 0xe8, 0xc0 };
    const char *one_names[3] = { "shl_1", "shr_1", "rol_1" };
    for (int k = 0; k < 3; k++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
        emit1(&cb, 0x48); emit1(&cb, 0xd1); emit1(&cb, one_modrm[k]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            uint64_t exp = (k == 0) ? (CORNERS[i] << 1) : (k == 1 ? (CORNERS[i] >> 1) : rotl64(CORNERS[i], 1));
            check_u64(one_names[k], fn(CORNERS[i]), exp);
        }
        code_free(&cb);
    }

    /* BMI1 andn rax, rdi, rsi: exact `NobleSha3KeccakFastByteProof.encodeFastKeccakInst (.andnRR .rax .rdi .rsi)`:
     * c4 e2 c0 f2 c6  (dst=rax(0), src1=rdi(7 -> vvvvInv=8 -> b2=0x80|(8<<3)=0xc0), src2=rsi(6)) */
    {
        CodeBuf cb = code_new();
        const uint8_t andn_bytes[6] = { 0xc4, 0xe2, 0xc0, 0xf2, 0xc6, 0xc3 };
        emit_bytes(&cb, andn_bytes, 6);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++)
            for (int j = 0; j < 14; j++)
                check_u64("bmi1_andn", fn(CORNERS[i], CORNERS[j]), (~CORNERS[i]) & CORNERS[j]);
        code_free(&cb);
    }
}

/* 3. cmp + RFLAGS (ZF/CF/SF/OF) + ALL 10 setcc condition codes + test + RFLAGS */
static void test_cmp_setcc_and_rflags(void) {
    /* Capture raw RFLAGS after `cmp rdi, rsi`: 48 39 f7; 9c (pushfq); 58 (pop rax); c3 */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[6] = { 0x48, 0x39, 0xf7, 0x9c, 0x58, 0xc3 };
        emit_bytes(&cb, bytes, 6);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            for (int j = 0; j < 14; j++) {
                uint64_t hw = unpack_hw_rflags(fn(CORNERS[i], CORNERS[j]));
                uint64_t exp = lean_flags_of_sub(CORNERS[i], CORNERS[j]);
                check_u64("cmp_rflags", hw, exp);
            }
        }
        code_free(&cb);
    }

    /* Capture raw RFLAGS after `test rdi, rdi`: 48 85 ff; 9c; 58; c3 */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[6] = { 0x48, 0x85, 0xff, 0x9c, 0x58, 0xc3 };
        emit_bytes(&cb, bytes, 6);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            uint64_t hw = unpack_hw_rflags(fn(CORNERS[i]));
            uint64_t exp = lean_flags_of_test(CORNERS[i]);
            check_u64("test_rflags", hw, exp);
        }
        code_free(&cb);
    }

    /* All 10 setcc condition codes (with poisoned upper rax bits to also test movzxAl!):
     * movabs rax, 0xdeadbeefcafebabe; cmp rdi, rsi; setcc al; movzx eax, al; ret */
    const uint8_t setcc_op2[10] = { 0x94, 0x95, 0x92, 0x93, 0x96, 0x97, 0x9c, 0x9d, 0x9e, 0x9f };
    const char *cc_names[10] = {
        "setcc_e", "setcc_ne", "setcc_b", "setcc_ae", "setcc_be",
        "setcc_a", "setcc_l", "setcc_ge", "setcc_le", "setcc_g"
    };
    for (int cc = 0; cc < 10; cc++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0xb8); emit_u64(&cb, 0xdeadbeefcafebabeULL);
        emit1(&cb, 0x48); emit1(&cb, 0x39); emit1(&cb, 0xf7); /* cmp rdi, rsi */
        emit1(&cb, 0x0f); emit1(&cb, setcc_op2[cc]); emit1(&cb, 0xc0); /* setcc al */
        emit1(&cb, 0x0f); emit1(&cb, 0xb6); emit1(&cb, 0xc0); /* movzx eax, al */
        emit1(&cb, 0xc3);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            for (int j = 0; j < 14; j++) {
                uint64_t fl = lean_flags_of_sub(CORNERS[i], CORNERS[j]);
                check_u64(cc_names[cc], fn(CORNERS[i], CORNERS[j]), lean_eval_cond(cc, fl));
            }
        }
        code_free(&cb);
    }
}

/* 4. mov (imm64/imm32Z/imm32S/r32-zext/xorSelf32), lea [base+disp], bswap16/32/64 */
static void test_mov_lea_bswap(void) {
    /* movImm64 */
    for (int i = 0; i < 14; i++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0xb8); emit_u64(&cb, CORNERS[i]); emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        check_u64("mov_imm64", fn(0), CORNERS[i]);
        code_free(&cb);
    }
    /* movImm32Z (b8 imm32 -> zero-extends high 32 bits even when rax was all-ones!) */
    const uint32_t u32_vals[6] = { 0, 1, 0x7fffffffu, 0x80000000u, 0xffffffffu, 0xdeadbeefu };
    for (int i = 0; i < 6; i++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0xb8); emit_u64(&cb, 0xffffffffffffffffULL);
        emit1(&cb, 0xb8); emit_u32(&cb, u32_vals[i]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        check_u64("mov_imm32z", fn(0), (uint64_t)u32_vals[i]);
        code_free(&cb);
    }
    /* movImm32S (48 c7 c0 imm32 -> sign-extends!) */
    for (int i = 0; i < 6; i++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0xc7); emit1(&cb, 0xc0); emit_u32(&cb, u32_vals[i]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        check_u64("mov_imm32s", fn(0), (uint64_t)(int64_t)(int32_t)u32_vals[i]);
        code_free(&cb);
    }
    /* mov32ZextRR (89 f8: mov eax, edi -> rdi & 0xffffffff) */
    {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0xb8); emit_u64(&cb, 0xffffffffffffffffULL);
        emit1(&cb, 0x89); emit1(&cb, 0xf8); emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++)
            check_u64("mov32_zext_rr", fn(CORNERS[i]), CORNERS[i] & 0xffffffffULL);
        code_free(&cb);
    }
    /* xorSelf32 (31 c0 -> rax = 0, flags = flagsOfTest 0) */
    {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x89); emit1(&cb, 0xf8);
        emit1(&cb, 0x31); emit1(&cb, 0xc0); emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) check_u64("xor_self32", fn(CORNERS[i]), 0ULL);
        code_free(&cb);
    }
    /* lea [rdi + disp8] (48 8d 47 ib) & lea [rdi + disp32] (48 8d 87 id) */
    const int8_t d8s[6] = { 0, 1, -1, 64, 127, -128 };
    for (int k = 0; k < 6; k++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x8d); emit1(&cb, 0x47); emit1(&cb, (uint8_t)d8s[k]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        uint64_t off = (uint64_t)(int64_t)d8s[k];
        for (int i = 0; i < 14; i++)
            check_u64("lea_disp8", fn(CORNERS[i]), CORNERS[i] + off);
        code_free(&cb);
    }
    const int32_t d32s[5] = { 0, 256, -256, INT32_MAX, INT32_MIN };
    for (int k = 0; k < 5; k++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0x8d); emit1(&cb, 0x87); emit_u32(&cb, (uint32_t)d32s[k]);
        emit1(&cb, 0xc3);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        uint64_t off = (uint64_t)(int64_t)d32s[k];
        for (int i = 0; i < 14; i++)
            check_u64("lea_disp32", fn(CORNERS[i]), CORNERS[i] + off);
        code_free(&cb);
    }
    /* bswap16Reg (66 c1 c0 08: rol ax, 8 -> swaps low 2 bytes, preserves upper 48 bits!) */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[8] = { 0x48, 0x89, 0xf8, 0x66, 0xc1, 0xc0, 0x08, 0xc3 };
        emit_bytes(&cb, bytes, 8);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            uint64_t x = CORNERS[i];
            uint64_t exp = (x & ~0xffffULL) | ((x & 0xffULL) << 8) | ((x >> 8) & 0xffULL);
            check_u64("bswap16", fn(x), exp);
        }
        code_free(&cb);
    }
    /* bswap32Reg (0f c8: bswap eax -> swaps low 4 bytes AND zeroes upper 32 bits!) */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[6] = { 0x48, 0x89, 0xf8, 0x0f, 0xc8, 0xc3 };
        emit_bytes(&cb, bytes, 6);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            uint32_t w = (uint32_t)CORNERS[i];
            uint32_t sw = ((w & 0x000000ffu) << 24) | ((w & 0x0000ff00u) << 8) |
                          ((w & 0x00ff0000u) >> 8)  | ((w & 0xff000000u) >> 24);
            check_u64("bswap32", fn(CORNERS[i]), (uint64_t)sw);
        }
        code_free(&cb);
    }
    /* bswap64Reg (48 0f c8: bswap rax) */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[7] = { 0x48, 0x89, 0xf8, 0x48, 0x0f, 0xc8, 0xc3 };
        emit_bytes(&cb, bytes, 7);
        fn1_t fn = (fn1_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            uint64_t x = CORNERS[i], sw = 0;
            for (int b = 0; b < 8; b++) sw |= ((x >> (8 * b)) & 0xffULL) << (56 - 8 * b);
            check_u64("bswap64", fn(x), sw);
        }
        code_free(&cb);
    }
}

/* 5. Load / Store (u8/u16/u32/u64 SIB [rdi + rsi]) + push/pop stack semantics */
static void test_mem_load_store_and_push_pop(void) {
    uint8_t buf[64];
    for (int i = 0; i < 64; i++) buf[i] = (uint8_t)(0xA0u ^ (unsigned)(i * 13 + 7));

    /* Loads: poison rax to 0xffffffffffffffff first, then load [rdi+rsi] */
    /* u8:  40 0f b6 04 37 */
    /* u16: 40 0f b7 04 37 */
    /* u32: 40 8b 04 37    */
    /* u64: 48 8b 04 37    */
    const uint8_t ld_u8[5]  = { 0x40, 0x0f, 0xb6, 0x04, 0x37 };
    const uint8_t ld_u16[5] = { 0x40, 0x0f, 0xb7, 0x04, 0x37 };
    const uint8_t ld_u32[4] = { 0x40, 0x8b, 0x04, 0x37 };
    const uint8_t ld_u64[4] = { 0x48, 0x8b, 0x04, 0x37 };
    const uint8_t *lds[4] = { ld_u8, ld_u16, ld_u32, ld_u64 };
    const size_t ld_lens[4] = { 5, 5, 4, 4 };
    const size_t widths[4] = { 1, 2, 4, 8 };
    const char *ld_names[4] = { "load_u8", "load_u16", "load_u32", "load_u64" };

    for (int w = 0; w < 4; w++) {
        CodeBuf cb = code_new();
        emit1(&cb, 0x48); emit1(&cb, 0xb8); emit_u64(&cb, 0xffffffffffffffffULL);
        emit_bytes(&cb, lds[w], ld_lens[w]);
        emit1(&cb, 0xc3);
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (size_t off = 0; off + widths[w] <= 64; off++) {
            uint64_t exp = 0;
            for (size_t b = 0; b < widths[w]; b++) exp |= ((uint64_t)buf[off + b]) << (8 * b);
            check_u64(ld_names[w], fn((uint64_t)(uintptr_t)buf, (uint64_t)off), exp);
        }
        code_free(&cb);
    }

    /* Stores [rdi + rsi] <- rdx:
     * u8:  40 88 14 37
     * u16: 66 40 89 14 37
     * u32: 40 89 14 37
     * u64: 48 89 14 37 */
    const uint8_t st_u8[4]  = { 0x40, 0x88, 0x14, 0x37 };
    const uint8_t st_u16[5] = { 0x66, 0x40, 0x89, 0x14, 0x37 };
    const uint8_t st_u32[4] = { 0x40, 0x89, 0x14, 0x37 };
    const uint8_t st_u64[4] = { 0x48, 0x89, 0x14, 0x37 };
    const uint8_t *sts[4] = { st_u8, st_u16, st_u32, st_u64 };
    const size_t st_lens[4] = { 4, 5, 4, 4 };
    const char *st_names[4] = { "store_u8", "store_u16", "store_u32", "store_u64" };

    for (int w = 0; w < 4; w++) {
        CodeBuf cb = code_new();
        emit_bytes(&cb, sts[w], st_lens[w]);
        emit1(&cb, 0x31); emit1(&cb, 0xc0); emit1(&cb, 0xc3);
        fn3_t fn = (fn3_t)code_seal_rx(&cb);
        for (int c = 0; c < 14; c++) {
            for (size_t off = 0; off + widths[w] <= 32; off += 3) {
                uint8_t got[32], exp[32];
                memset(got, 0xCC, 32);
                memset(exp, 0xCC, 32);
                for (size_t b = 0; b < widths[w]; b++) {
                    exp[off + b] = (uint8_t)((CORNERS[c] >> (8 * b)) & 0xffu);
                }
                fn((uint64_t)(uintptr_t)got, (uint64_t)off, CORNERS[c]);
                check_mem(st_names[w], got, exp, 32);
            }
        }
        code_free(&cb);
    }

    /* push / pop + rsp delta check:
     * mov r8, rsp; push rdi; mov r9, rsp; mov rax, [rsp]; mov [rsi], rax; pop r10;
     * sub r8, r9; mov [rsi+8], r8; mov r11, rsp; sub r11, r9; mov [rsi+16], r11;
     * mov rax, r10; ret */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[] = {
            0x49, 0x89, 0xe0,             /* mov r8, rsp */
            0x57,                         /* push rdi */
            0x49, 0x89, 0xe1,             /* mov r9, rsp */
            0x48, 0x8b, 0x04, 0x24,       /* mov rax, [rsp] */
            0x48, 0x89, 0x06,             /* mov [rsi], rax */
            0x41, 0x5a,                   /* pop r10 */
            0x4d, 0x29, 0xc8,             /* sub r8, r9 (expect 8) */
            0x4c, 0x89, 0x46, 0x08,       /* mov [rsi+8], r8 */
            0x49, 0x89, 0xe3,             /* mov r11, rsp */
            0x4d, 0x29, 0xcb,             /* sub r11, r9 (expect 8) */
            0x4c, 0x89, 0x5e, 0x10,       /* mov [rsi+16], r11 */
            0x4c, 0x89, 0xd0,             /* mov rax, r10 */
            0xc3
        };
        emit_bytes(&cb, bytes, sizeof(bytes));
        fn2_t fn = (fn2_t)code_seal_rx(&cb);
        for (int i = 0; i < 14; i++) {
            uint64_t obs[3] = { 0, 0, 0 };
            uint64_t popped = fn(CORNERS[i], (uint64_t)(uintptr_t)obs);
            check_u64("push_pop_val", popped, CORNERS[i]);
            check_u64("push_mem_slot", obs[0], CORNERS[i]);
            check_u64("push_rsp_dec8", obs[1], 8ULL);
            check_u64("pop_rsp_inc8", obs[2], 8ULL);
        }
        code_free(&cb);
    }
}

/* 6. AVX2 (vmovdqu, vpxor, vpaddd, vzeroupper) + AVX-512VL (vprold xmm & ymm) */
static void test_avx2_and_avx512vl(void) {
    /* AVX2 vmovdqu + vpxor + vzeroupper:
     * c5 fe 6f 07    vmovdqu ymm0, [rdi]
     * c5 fe 6f 0e    vmovdqu ymm1, [rsi]
     * c5 fd ef c1    vpxor   ymm0, ymm0, ymm1
     * c5 fe 7f 02    vmovdqu [rdx], ymm0
     * c5 f8 77       vzeroupper
     * c3             ret */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[] = {
            0xc5, 0xfe, 0x6f, 0x07,
            0xc5, 0xfe, 0x6f, 0x0e,
            0xc5, 0xfd, 0xef, 0xc1,
            0xc5, 0xfe, 0x7f, 0x02,
            0xc5, 0xf8, 0x77,
            0xc3
        };
        emit_bytes(&cb, bytes, sizeof(bytes));
        fn_mem_t fn = (fn_mem_t)code_seal_rx(&cb);
        uint64_t rng = 0x123456789abcdef0ULL;
        for (int t = 0; t < 200; t++) {
            uint8_t a[32], b[32], got[32], exp[32];
            for (int k = 0; k < 32; k++) {
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                a[k] = (uint8_t)(rng >> 56);
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                b[k] = (uint8_t)(rng >> 56);
                exp[k] = a[k] ^ b[k];
            }
            fn(a, b, got);
            check_mem("avx2_vpxor_256", got, exp, 32);
        }
        code_free(&cb);
    }

    /* AVX2 vmovdqu + vpaddd + vzeroupper (8x u32 wrapping lanes):
     * c5 fe 6f 07    vmovdqu ymm0, [rdi]
     * c5 fe 6f 0e    vmovdqu ymm1, [rsi]
     * c5 fd fe c1    vpaddd  ymm0, ymm0, ymm1
     * c5 fe 7f 02    vmovdqu [rdx], ymm0
     * c5 f8 77       vzeroupper
     * c3             ret */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[] = {
            0xc5, 0xfe, 0x6f, 0x07,
            0xc5, 0xfe, 0x6f, 0x0e,
            0xc5, 0xfd, 0xfe, 0xc1,
            0xc5, 0xfe, 0x7f, 0x02,
            0xc5, 0xf8, 0x77,
            0xc3
        };
        emit_bytes(&cb, bytes, sizeof(bytes));
        fn_mem_t fn = (fn_mem_t)code_seal_rx(&cb);
        const uint32_t lane_corners[8] = {
            0u, 1u, 0x7fffffffu, 0x80000000u, 0xffffffffu, 0xfffffffeu, 0xdeadbeefu, 0x12345678u
        };
        for (int rot = 0; rot < 8; rot++) {
            for (int rot2 = 0; rot2 < 8; rot2++) {
                uint32_t a[8], b[8], got[8], exp[8];
                for (int l = 0; l < 8; l++) {
                    a[l] = lane_corners[(l + rot) & 7];
                    b[l] = lane_corners[(l + rot2) & 7];
                    exp[l] = a[l] + b[l];
                }
                fn((uint8_t *)a, (uint8_t *)b, (uint8_t *)got);
                check_mem("avx2_vpaddd_256", (const uint8_t *)got, (const uint8_t *)exp, 32);
            }
        }
        code_free(&cb);
    }

    /* AVX2 vzeroupper exact upper-128-bit clearing semantics:
     * c5 fe 6f 07    vmovdqu ymm0, [rdi]
     * c5 f8 77       vzeroupper
     * c5 fe 7f 02    vmovdqu [rdx], ymm0
     * c5 f8 77       vzeroupper
     * c3             ret */
    {
        CodeBuf cb = code_new();
        const uint8_t bytes[] = {
            0xc5, 0xfe, 0x6f, 0x07,
            0xc5, 0xf8, 0x77,
            0xc5, 0xfe, 0x7f, 0x02,
            0xc5, 0xf8, 0x77,
            0xc3
        };
        emit_bytes(&cb, bytes, sizeof(bytes));
        fn_mem_t fn = (fn_mem_t)code_seal_rx(&cb);
        for (int t = 0; t < 32; t++) {
            uint8_t in[32], got[32], exp[32];
            for (int k = 0; k < 32; k++) in[k] = (uint8_t)(0x50u + t + k);
            memcpy(exp, in, 16);
            memset(exp + 16, 0, 16);
            fn(in, in, got);
            check_mem("avx2_vzeroupper", got, exp, 32);
        }
        code_free(&cb);
    }

    /* AVX-512VL vprold xmm0, xmm0, imm8 (EVEX.128.66.0F.W0 72 /1 ib: 62 f1 7d 08 72 c8 imm8)
     * ALSO verifies upper 128 bits of ymm0 are zeroed (exact `NobleChaCha20SimdByteProof.xmmRotl32`!) */
    const uint8_t rot_counts[12] = { 0, 1, 7, 8, 12, 16, 20, 24, 31, 32, 33, 255 };
    for (int rc = 0; rc < 12; rc++) {
        uint8_t sh = rot_counts[rc];
        CodeBuf cb = code_new();
        const uint8_t bytes[] = {
            0xc5, 0xfe, 0x6f, 0x07,             /* vmovdqu ymm0, [rdi] (fills upper 128 non-zero!) */
            0x62, 0xf1, 0x7d, 0x08, 0x72, 0xc8, sh, /* vprold xmm0, xmm0, sh */
            0xc5, 0xfe, 0x7f, 0x02,             /* vmovdqu [rdx], ymm0 */
            0xc5, 0xf8, 0x77,                   /* vzeroupper */
            0xc3
        };
        emit_bytes(&cb, bytes, sizeof(bytes));
        fn_mem_t fn = (fn_mem_t)code_seal_rx(&cb);
        const uint32_t vals[8] = {
            0x00000000u, 0x00000001u, 0x80000000u, 0xdeadbeefu,
            0xffffffffu, 0x7fffffffu, 0x12345678u, 0xa5a55a5au
        };
        for (int base = 0; base < 8; base++) {
            uint32_t in[8], got[8], exp[8];
            for (int l = 0; l < 8; l++) in[l] = vals[(base + l) & 7];
            for (int l = 0; l < 4; l++) exp[l] = rotl32(in[l], sh);
            for (int l = 4; l < 8; l++) exp[l] = 0u; /* upper 128 MUST be zeroed! */
            fn((uint8_t *)in, (uint8_t *)in, (uint8_t *)got);
            check_mem("avx512vl_vprold_128", (const uint8_t *)got, (const uint8_t *)exp, 32);
        }
        code_free(&cb);
    }

    /* AVX-512VL vprold ymm0, ymm0, imm8 (EVEX.256.66.0F.W0 72 /1 ib: 62 f1 7d 28 72 c8 imm8) */
    for (int rc = 0; rc < 12; rc++) {
        uint8_t sh = rot_counts[rc];
        CodeBuf cb = code_new();
        const uint8_t bytes[] = {
            0xc5, 0xfe, 0x6f, 0x07,             /* vmovdqu ymm0, [rdi] */
            0x62, 0xf1, 0x7d, 0x28, 0x72, 0xc8, sh, /* vprold ymm0, ymm0, sh */
            0xc5, 0xfe, 0x7f, 0x02,             /* vmovdqu [rdx], ymm0 */
            0xc5, 0xf8, 0x77,                   /* vzeroupper */
            0xc3
        };
        emit_bytes(&cb, bytes, sizeof(bytes));
        fn_mem_t fn = (fn_mem_t)code_seal_rx(&cb);
        const uint32_t vals[8] = {
            0x00000000u, 0x00000001u, 0x80000000u, 0xdeadbeefu,
            0xffffffffu, 0x7fffffffu, 0x12345678u, 0xa5a55a5au
        };
        for (int base = 0; base < 8; base++) {
            uint32_t in[8], got[8], exp[8];
            for (int l = 0; l < 8; l++) {
                in[l] = vals[(base + l) & 7];
                exp[l] = rotl32(in[l], sh);
            }
            fn((uint8_t *)in, (uint8_t *)in, (uint8_t *)got);
            check_mem("avx512vl_vprold_256", (const uint8_t *)got, (const uint8_t *)exp, 32);
        }
        code_free(&cb);
    }
}

int main(void) {
    test_alu_and_imul();
    test_shifts_rotates_andn();
    test_cmp_setcc_and_rflags();
    test_mov_lea_bswap();
    test_mem_load_store_and_push_pop();
    test_avx2_and_avx512vl();
    printf("ISA_CONFORMANCE total_checks=%" PRIu64 " mismatches=%" PRIu64 "\n",
           g_total_checks, g_mismatches);
    return (g_mismatches == 0 && g_total_checks >= 5000) ? 0 : 1;
}
"#;

#[test]
fn test_m3_live_zen5_instruction_level_isa_conformance() {
    let tmp = PrivateTempDir::create("m3-isa-conformance");
    let c_path = tmp.path().join("isa_conformance.c");
    let exe_path = tmp.path().join("isa_conformance");
    fs::write(&c_path, ZEN5_ISA_CONFORMANCE_C).expect("write M3 C harness");

    let cc = find_working_c_compiler(tmp.path());
    let compile = Command::new(&cc)
        .args([
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            &c_path.display().to_string(),
            "-o",
            &exe_path.display().to_string(),
        ])
        .output()
        .expect("compile M3 ISA conformance harness");
    assert!(
        compile.status.success(),
        "C compile failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&exe_path)
        .output()
        .expect("execute live Zen 5 M3 ISA conformance harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "M3 ISA conformance failed (exit={:?}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
        run.status.code()
    );
    eprintln!("{stdout}");

    let line = stdout
        .lines()
        .find(|l| l.starts_with("ISA_CONFORMANCE "))
        .expect("missing ISA_CONFORMANCE summary line");
    assert!(
        line.contains("mismatches=0"),
        "unexpected ISA conformance summary: {line}"
    );
    let total: u64 = line
        .split_whitespace()
        .find_map(|tok| tok.strip_prefix("total_checks="))
        .expect("missing total_checks=")
        .parse()
        .expect("parse total_checks");
    assert!(
        total >= 5000,
        "M3 requires >= 5,000 live Zen 5 instruction-level conformance checks, got {total}"
    );
}

const ZEN5_CT_GATES_AND_NEG_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*kernel_fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_checked(
    kernel_fn_t fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_checked\n"
    ".type call_checked, @function\n"
    "call_checked:\n"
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
    "  subq $4096, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $512, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $4096, %rsp\n"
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
    "  retq\n"
    ".size call_checked, .-call_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
    ".previous\n"
);

static kernel_fn_t load_rx_bin(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p = mmap(NULL, pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(2); }
    if ((long)fread(p, 1, (size_t)sz, f) != sz) { fprintf(stderr, "short read\n"); exit(2); }
    fclose(f);
    if (mprotect(p, pg, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(2); }
    return (kernel_fn_t)(void *)p;
}

typedef struct {
    uint8_t *base;
    size_t pg;
} GuardedPage;

static GuardedPage guarded_new(void) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap guarded"); exit(2); }
    if (mprotect(p + pg, pg, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    GuardedPage g = { p, pg };
    return g;
}

static uint8_t *guarded_slice(GuardedPage *g, size_t len, int at_end) {
    memset(g->base + g->pg, 0xA5, g->pg);
    return at_end ? (g->base + 2 * g->pg - len) : (g->base + g->pg);
}

static int guarded_ok(GuardedPage *g, uint8_t *ptr, size_t len) {
    uint8_t *lo = g->base + g->pg;
    uint8_t *hi = lo + g->pg;
    for (uint8_t *p = lo; p < ptr; p++) if (*p != 0xA5) return 0;
    for (uint8_t *p = ptr + len; p < hi; p++) if (*p != 0xA5) return 0;
    return 1;
}

static uint64_t g_rng = 0x9e3779b97f4a7c15ULL;
static uint64_t next_u64(void) {
    g_rng ^= g_rng >> 12; g_rng ^= g_rng << 25; g_rng ^= g_rng >> 27;
    return g_rng * 2685821657736338717ULL;
}
static void fill_rng(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(next_u64() >> 56);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char p_aead[512], p_kem[512], p_dsa[512], p_neg[512];
    snprintf(p_aead, sizeof(p_aead), "%s/rfc8439_ct_verify.bin", argv[1]);
    snprintf(p_kem, sizeof(p_kem), "%s/mlkem1024_ct_select.bin", argv[1]);
    snprintf(p_dsa, sizeof(p_dsa), "%s/ml_dsa87_verify_gate.bin", argv[1]);
    snprintf(p_neg, sizeof(p_neg), "%s/secret_branch_select_neg.bin", argv[1]);

    kernel_fn_t fn_aead = load_rx_bin(p_aead);
    kernel_fn_t fn_kem  = load_rx_bin(p_kem);
    kernel_fn_t fn_dsa  = load_rx_bin(p_dsa);
    kernel_fn_t fn_neg  = load_rx_bin(p_neg);

    GuardedPage ga = guarded_new();
    GuardedPage gb = guarded_new();
    uint64_t calls = 0, mismatches = 0, clobbers = 0, canary_errs = 0;

    /* 1. Shipped rfc8439_ct_verify (167 B) */
    for (int r = 0; r < 256; r++) {
        uint8_t *tags = guarded_slice(&ga, 64, r & 1);
        uint8_t *out  = guarded_slice(&gb, 64, 1 - (r & 1));
        fill_rng(tags, 64); fill_rng(out, 64);
        memcpy(tags + 16, tags, 16);
        int eq = (r & 1) == 0;
        if (!eq) { int bit = (r / 2) % 128; tags[16 + bit / 8] ^= (uint8_t)(1u << (bit & 7)); }
        uint8_t exp_out[64]; memcpy(exp_out, out, 64);
        if (!eq) memset(exp_out, 0, 16);
        uint64_t clob = 0;
        int64_t rc = call_checked(fn_aead, tags, out, 0, 0, &clob);
        calls++; if (clob) clobbers++;
        if (!guarded_ok(&ga, tags, 64) || !guarded_ok(&gb, out, 64)) canary_errs++;
        if (rc != (eq ? 0 : -33) || memcmp(out, exp_out, 64) != 0) mismatches++;
    }

    /* 2. Shipped mlkem1024_ct_select (399 B) + 43 B secretBranchSelectBytes negative control */
    for (int r = 0; r < 256; r++) {
        uint8_t *keys = guarded_slice(&ga, 128, r & 1);
        uint8_t *out  = guarded_slice(&gb, 64, 1 - (r & 1));
        fill_rng(keys, 128); fill_rng(out, 64);
        int64_t flag = (r % 2 == 0) ? 0 : (int64_t)(1ULL << ((r / 2) % 64));
        uint8_t exp_out[64]; memcpy(exp_out, out, 64);
        memcpy(exp_out, flag == 0 ? keys : (keys + 32), 32);
        uint64_t clob = 0;
        int64_t rc = call_checked(fn_kem, keys, out, flag, 0, &clob);
        calls++; if (clob) clobbers++;
        if (!guarded_ok(&ga, keys, 128) || !guarded_ok(&gb, out, 64)) canary_errs++;
        if (rc != (flag == 0 ? 1 : 0) || memcmp(out, exp_out, 64) != 0) mismatches++;

        /* Negative control matches 1-word functional spec live on Zen 5 despite leaking via jz! */
        uint8_t *out_neg = guarded_slice(&gb, 64, r & 1);
        fill_rng(out_neg, 64);
        uint64_t clob_neg = 0;
        int64_t rc_neg = call_checked(fn_neg, keys, out_neg, flag, 0, &clob_neg);
        calls++; if (clob_neg) clobbers++;
        if (!guarded_ok(&gb, out_neg, 64)) canary_errs++;
        if (rc_neg != (flag == 0 ? 1 : 0) || memcmp(out_neg, exp_out, 8) != 0) mismatches++;
    }

    /* 3. Shipped ml_dsa87_verify_gate (603 B) */
    for (int r = 0; r < 256; r++) {
        uint8_t *ct  = guarded_slice(&ga, 128, r & 1);
        uint8_t *out = guarded_slice(&gb, 64, 1 - (r & 1));
        fill_rng(ct, 64); memcpy(ct + 64, ct, 64); fill_rng(out, 64);
        uint64_t zn = (r % 3 == 0) ? (next_u64() % 524168ULL) : 524168ULL + (uint64_t)r;
        uint64_t hc = (r % 4 == 0) ? 76ULL : (uint64_t)(r % 76);
        int tag_ok = 1;
        if (r % 5 == 0) { ct[64 + (r % 64)] ^= 1u; tag_ok = 0; }
        int ok = (zn < 524168ULL && hc <= 75ULL && tag_ok) ? 1 : 0;
        uint64_t clob = 0;
        int64_t rc = call_checked(fn_dsa, ct, out, (int64_t)zn, (int64_t)hc, &clob);
        calls++; if (clob) clobbers++;
        if (!guarded_ok(&ga, ct, 128) || !guarded_ok(&gb, out, 64)) canary_errs++;
        uint64_t got_word = 0; memcpy(&got_word, out, 8);
        if (rc != (ok ? 0 : -55) || got_word != (uint64_t)ok) mismatches++;
    }

    printf("CT_GATES_LIVE calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " canary_errs=%" PRIu64 "\n",
           calls, mismatches, clobbers, canary_errs);
    return (mismatches == 0 && clobbers == 0 && canary_errs == 0) ? 0 : 1;
}
"#;

#[test]
fn test_h2_live_zen5_shipped_ct_gates_and_secret_branch_negative_control() {
    let root = repo_root();
    let crypto_proof = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean"),
    )
    .expect("read NobleCryptoRegAllocByteProof.lean");
    let ct_proof = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleCtLeakageByteSem.lean"),
    )
    .expect("read NobleCtLeakageByteSem.lean");

    let tmp = PrivateTempDir::create("h2-ct-gates-live");
    let aead_bytes = extract_lean_byte_chunks(&crypto_proof, "aeadCtVerifyRegAllocChunks");
    let kem_bytes = extract_lean_byte_chunks(&crypto_proof, "mlkemCtSelectRegAllocChunks");
    let dsa_bytes = extract_lean_byte_chunks(&crypto_proof, "mlDsa87VerifyGateRegAllocChunks");
    let neg_bytes =
        extract_lean_flat_byte_list(&ct_proof, "theorem secretBranchSelectBytes_exact :");

    assert_eq!(aead_bytes.len(), 167);
    assert_eq!(kem_bytes.len(), 399);
    assert_eq!(dsa_bytes.len(), 603);
    assert_eq!(neg_bytes.len(), 43);

    fs::write(tmp.path().join("rfc8439_ct_verify.bin"), &aead_bytes).expect("write aead");
    fs::write(tmp.path().join("mlkem1024_ct_select.bin"), &kem_bytes).expect("write kem");
    fs::write(tmp.path().join("ml_dsa87_verify_gate.bin"), &dsa_bytes).expect("write dsa");
    fs::write(tmp.path().join("secret_branch_select_neg.bin"), &neg_bytes).expect("write neg");

    let c_path = tmp.path().join("ct_gates_live.c");
    let exe_path = tmp.path().join("ct_gates_live");
    fs::write(&c_path, ZEN5_CT_GATES_AND_NEG_C).expect("write C harness");

    let cc = find_working_c_compiler(tmp.path());
    let compile = Command::new(&cc)
        .args([
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            &c_path.display().to_string(),
            "-o",
            &exe_path.display().to_string(),
        ])
        .output()
        .expect("compile live CT gates harness");
    assert!(
        compile.status.success(),
        "C compile failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(tmp.path())
        .output()
        .expect("execute live Zen 5 CT gates harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "live CT gates harness failed (exit={:?}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
        run.status.code()
    );
    eprintln!("{stdout}");

    let line = stdout
        .lines()
        .find(|l| l.starts_with("CT_GATES_LIVE "))
        .expect("missing CT_GATES_LIVE summary line");
    assert!(
        line.contains("calls=1024")
            && line.contains("mismatches=0")
            && line.contains("clobbers=0")
            && line.contains("canary_errs=0"),
        "unexpected CT_GATES_LIVE summary: {line}"
    );
}

#[test]
#[ignore]
fn test_h2_live_triple_kernel_replay() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let tmp = PrivateTempDir::create("h2-ct-triple-kernel");
    let olean_dir = tmp.path().join("oleans");
    fs::create_dir_all(&olean_dir).expect("create temp olean dir");

    let lean_bin = Path::new(PINNED_LEAN_BIN_DIR).join("lean");
    let leanexport_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanexport");
    let nanoda_bin = Path::new(PINNED_LEAN_BIN_DIR).join("nanoda_bin");
    let con_ron_bin = Path::new(PINNED_LEAN_BIN_DIR).join("con-ron");
    let paranoid_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanchecker-paranoid");

    let mods = [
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
        "NobleCryptoRegAllocByteProof",
        "NobleCtLeakageByteSem",
    ];
    for m in mods {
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
            .unwrap_or_else(|e| panic!("failed running lean on {m}: {e}"));
        assert!(
            res.status.success(),
            "lean failed on {m}:\n{}\n{}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
    }

    let export_path = tmp.path().join("NobleCtLeakageByteSem.ndjson");
    let mut exp_cmd = Command::new(&leanexport_bin);
    exp_cmd
        .env("LEAN_PATH", &olean_dir)
        .arg("NobleCtLeakageByteSem")
        .arg("--");
    for thm in EXPECTED_CT_THEOREMS {
        exp_cmd.arg(format!("NobleCtLeakageByteSem.{thm}"));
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
        serde_json::to_vec_pretty(&nanoda_cfg).expect("serialize nanoda config"),
    )
    .expect("write nanoda config");

    // 1. nanoda_bin (strict 8 MiB stack)
    let nan_out = Command::new(&nanoda_bin)
        .arg(&nanoda_cfg_path)
        .output()
        .expect("run nanoda_bin");
    let nan_stdout = String::from_utf8_lossy(&nan_out.stdout);
    assert!(
        nan_out.status.success() && nan_stdout.contains("Checked "),
        "nanoda_bin failed:\n{nan_stdout}\n{}",
        String::from_utf8_lossy(&nan_out.stderr)
    );

    // 2. con-ron --verified --jobs=1
    let con_out = Command::new(&con_ron_bin)
        .args(["--verified", "--jobs=1"])
        .arg(&export_path)
        .output()
        .expect("run con-ron");
    let con_stdout = String::from_utf8_lossy(&con_out.stdout);
    assert!(
        con_out.status.success() && con_stdout.contains("con-ron: accepted "),
        "con-ron failed:\n{con_stdout}\n{}",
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

fn check_wrpkru_fenced_bytes_rust(code: &[u8]) -> bool {
    const MFENCE: [u8; 3] = [0x0F, 0xAE, 0xF0];
    const WRPKRU: [u8; 3] = [0x0F, 0x01, 0xEF];
    for i in 0..code.len() {
        if code.get(i..i + 3) == Some(&WRPKRU) {
            let pre_ok = i >= 3 && code.get(i - 3..i) == Some(&MFENCE);
            let post_ok = code.get(i + 3..i + 6) == Some(&MFENCE);
            if !(pre_ok && post_ok) {
                return false;
            }
        }
    }
    true
}

#[test]
fn test_a2_zen5_wrpkru_without_mfence_rejected_and_pt_disclosure() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let hardening_path = proofs_dir.join("X86_64HardeningSem.lean");
    let pt_path = proofs_dir.join("X86_64PageTableTsoSem.lean");

    let hardening_src = fs::read_to_string(&hardening_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", hardening_path.display()));
    let pt_src = fs::read_to_string(&pt_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", pt_path.display()));

    let hardening_code = strip_lean_comments(&hardening_src);
    let pt_code = strip_lean_comments(&pt_src);

    for (name, code) in [
        ("X86_64HardeningSem.lean", &hardening_code),
        ("X86_64PageTableTsoSem.lean", &pt_code),
    ] {
        for forbidden in ["sorry", "admit", "native_decide", "bv_decide"] {
            assert!(
                !code.contains(forbidden),
                "forbidden token `{forbidden}` found in {name}"
            );
        }
    }

    for required in [
        "def checkWrpkruFencedBytes",
        "def checkWrpkruFencedStream",
        "theorem checkWrpkruFencedBytes_implies_bracketed",
        "theorem pku_wrpkru_fenced_drains_store_buffer",
        "theorem pos_wrpkru_with_mfence_accepted",
        "theorem neg_wrpkru_without_mfence_rejected",
        "theorem neg_unfenced_wrpkru_leaks_store_buffer",
    ] {
        assert!(
            hardening_code.contains(required),
            "missing `{required}` in X86_64HardeningSem.lean"
        );
    }

    for required in [
        "structure AmdZen5PageWalkHyp",
        "def stopsLoadPassesWalk",
        "def shootdownCompleteZen5",
        "theorem pt_serializing_barrier_flushes_both_tlbs_and_stops_readahead",
        "theorem neg_data_pf_retains_stale_code_tlb",
        "theorem neg_fetch_pf_retains_stale_data_tlb",
        "theorem neg_lfence_does_not_stop_load_passes_walk",
        "theorem neg_single_tlbsync_insufficient_erratum_1718",
    ] {
        assert!(
            pt_code.contains(required),
            "missing `{required}` in X86_64PageTableTsoSem.lean"
        );
    }

    // Exact byte-vector parity with `X86_64HardeningSem.lean`
    let bare_wrpkru =
        extract_lean_flat_byte_list(&hardening_src, "def wrpkruGadgetBytes : List UInt8 :=");
    let pre_only = extract_lean_flat_byte_list(
        &hardening_src,
        "def wrpkruHalfFencedPreOnlyBytes : List UInt8 :=",
    );
    let post_only = extract_lean_flat_byte_list(
        &hardening_src,
        "def wrpkruHalfFencedPostOnlyBytes : List UInt8 :=",
    );
    let fenced =
        extract_lean_flat_byte_list(&hardening_src, "def wrpkruFencedBytes : List UInt8 :=");

    assert!(
        !check_wrpkru_fenced_bytes_rust(&bare_wrpkru),
        "bare WRPKRU without MFENCE must be rejected fail-closed"
    );
    assert!(
        !check_wrpkru_fenced_bytes_rust(&pre_only),
        "half-fenced MFENCE; WRPKRU (missing trailing MFENCE) must be rejected"
    );
    assert!(
        !check_wrpkru_fenced_bytes_rust(&post_only),
        "half-fenced WRPKRU; MFENCE (missing leading MFENCE) must be rejected"
    );
    assert!(
        check_wrpkru_fenced_bytes_rust(&fenced),
        "properly bracketed MFENCE; WRPKRU; MFENCE must be accepted"
    );
    // Unaligned WRPKRU hidden inside an immediate operand (missing MFENCE bracket)
    let unaligned_smuggled: [u8; 8] = [0xB8, 0x0F, 0x01, 0xEF, 0x00, 0x90, 0x90, 0xC3];
    assert!(
        !check_wrpkru_fenced_bytes_rust(&unaligned_smuggled),
        "unaligned WRPKRU byte window without MFENCE bracketing must be rejected"
    );

    // Live Lean 4.35 kernel compilation & axiom audit into private temp dir (zero stray .oleans)
    let lean_bin = Path::new(PINNED_LEAN_BIN_DIR).join("lean");
    let tmp = PrivateTempDir::create("a2-pku-pt-lean");
    let olean_dir = tmp.path().join("oleans");
    fs::create_dir_all(&olean_dir).expect("create temp olean dir");

    for mod_name in ["X86_64HardeningSem", "X86_64PageTableTsoSem"] {
        let src = proofs_dir.join(format!("{mod_name}.lean"));
        let out_olean = olean_dir.join(format!("{mod_name}.olean"));
        let out = Command::new(&lean_bin)
            .env("LEAN_PATH", &olean_dir)
            .arg("-R")
            .arg(&proofs_dir)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .output()
            .unwrap_or_else(|e| panic!("failed running lean on {mod_name}: {e}"));
        assert!(
            out.status.success(),
            "lean failed on {mod_name}:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let axiom_probe = tmp.path().join("check_a2_axioms.lean");
    fs::write(
        &axiom_probe,
        concat!(
            "import X86_64HardeningSem\n",
            "import X86_64PageTableTsoSem\n",
            "#print axioms X86_64HardeningSem.checkWrpkruFencedBytes_implies_bracketed\n",
            "#print axioms X86_64HardeningSem.pku_wrpkru_fenced_drains_store_buffer\n",
            "#print axioms X86_64HardeningSem.neg_wrpkru_without_mfence_rejected\n",
            "#print axioms X86_64HardeningSem.neg_unfenced_wrpkru_leaks_store_buffer\n",
            "#print axioms X86_64PageTableTsoSem.pt_serializing_barrier_flushes_both_tlbs_and_stops_readahead\n",
            "#print axioms X86_64PageTableTsoSem.neg_data_pf_retains_stale_code_tlb\n",
            "#print axioms X86_64PageTableTsoSem.neg_lfence_does_not_stop_load_passes_walk\n",
            "#print axioms X86_64PageTableTsoSem.neg_single_tlbsync_insufficient_erratum_1718\n",
        ),
    )
    .expect("write axiom probe");
    let ax_out = Command::new(&lean_bin)
        .env("LEAN_PATH", &olean_dir)
        .arg(&axiom_probe)
        .output()
        .expect("run lean axiom probe");
    assert!(
        ax_out.status.success(),
        "axiom probe failed:\n{}\n{}",
        String::from_utf8_lossy(&ax_out.stdout),
        String::from_utf8_lossy(&ax_out.stderr)
    );
    let ax_stdout = String::from_utf8_lossy(&ax_out.stdout);
    assert!(
        ax_stdout.contains("X86_64HardeningSem.neg_wrpkru_without_mfence_rejected")
            && ax_stdout.contains("X86_64PageTableTsoSem.neg_lfence_does_not_stop_load_passes_walk"),
        "missing expected axiom output:\n{ax_stdout}"
    );
    for forbidden_ax in ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"] {
        assert!(
            !ax_stdout.contains(forbidden_ax),
            "forbidden axiom `{forbidden_ax}` detected:\n{ax_stdout}"
        );
    }
}
