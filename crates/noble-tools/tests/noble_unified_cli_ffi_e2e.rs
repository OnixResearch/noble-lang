#![forbid(unsafe_code)]
//! Comprehensive E2E tests for the unified `noble` CLI (`init`, `export-ffi`, `prove`, `publish`)
//! and the drop-in stdlib FFI library pack (`libnoble_verified.so` + C/Rust/Python/JS bindings
//! + `manifest.json` + fail-closed `verify_ffi_pack`).
//!
//! Includes a live C11 + x86-64 ABI trampoline harness compiled directly against the generated
//! `libnoble_verified.so` and `noble_verified.h`, performing >= 5,000 randomized parity calls
//! across ALL 8 exported kernels with `PROT_NONE` guard pages and `0xA5A5A5A5DEADBEEF` poisoned
//! stack frames (`0` mismatches, `0` crashes, `0` callee-saved/RSP clobbers).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_tools::stdlib_ffi_pack::{
    compute_manifest_content_blake3, export_ffi_pack, probe_c_compiler, verify_ffi_pack,
    FfiPackConfig, FfiPackManifest, StdlibFfiKernelId, E_FFI_PACK_BINDING_DIGEST_MISMATCH,
    E_FFI_PACK_BLOB_DIGEST_MISMATCH, E_FFI_PACK_FORGED_ADMISSION, E_FFI_PACK_INVALID_MANIFEST,
    E_FFI_PACK_MANIFEST_DIGEST_MISMATCH, E_FFI_PACK_SO_DIGEST_MISMATCH, FFI_PACK_HEADER_FILENAME,
    FFI_PACK_JS_FILENAME, FFI_PACK_MANIFEST_FILENAME, FFI_PACK_PYTHON_FILENAME,
    FFI_PACK_RUST_FILENAME, FFI_PACK_SCHEMA_V1, FFI_PACK_SO_FILENAME,
};
use serde_json::Value;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = env::temp_dir().join(format!("noble-unified-cli-ffi-e2e-{label}-{pid}-{seq}"));
    if dir.exists() {
        let _ = fs::remove_dir_all(&dir);
    }
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).expect("mkdir dst");
    for entry in fs::read_dir(src).expect("read_dir src") {
        let entry = entry.expect("dir entry");
        let ty = entry.file_type().expect("file_type");
        let dst_path = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &dst_path);
        } else {
            fs::copy(entry.path(), dst_path).expect("copy file");
        }
    }
}

#[test]
fn test_noble_init_and_check_positive_and_fail_closed() {
    let base = fresh_temp_dir("init");
    let proj_dir = base.join("starter_proj");

    // 1. Positive: `noble init` creates starter project (`kernel` template)
    let init_out = Command::new(noble_bin())
        .args([
            "init",
            proj_dir.to_str().expect("utf8 path"),
            "--name",
            "demo_kernel",
            "--template",
            "kernel",
            "--json",
        ])
        .output()
        .expect("run noble init");
    assert!(
        init_out.status.success(),
        "noble init failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&init_out.stdout),
        String::from_utf8_lossy(&init_out.stderr)
    );
    let init_doc: Value = serde_json::from_slice(&init_out.stdout).expect("parse init json");
    assert_eq!(init_doc["ok"], Value::Bool(true));
    assert_eq!(init_doc["name"], Value::String("demo_kernel".to_string()));
    assert_eq!(init_doc["template"], Value::String("kernel".to_string()));
    assert_eq!(init_doc["admitted"], Value::Bool(false));

    for rel in [
        "noble.json",
        "kernels/starter.nssa",
        ".gitignore",
        "README.md",
    ] {
        assert!(
            proj_dir.join(rel).is_file(),
            "expected starter file `{rel}` to exist"
        );
    }

    // 2. Generated starter `.nssa` MUST pass `noble check` with zero errors & zero CT hazards
    let check_out = Command::new(noble_bin())
        .arg("check")
        .arg(proj_dir.join("kernels/starter.nssa"))
        .arg("--json")
        .output()
        .expect("run noble check on starter");
    assert!(
        check_out.status.success(),
        "noble check failed on starter kernel:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_doc: Value = serde_json::from_slice(&check_out.stdout).expect("parse check json");
    assert_eq!(check_doc["ok"], Value::Bool(true));
    assert_eq!(
        check_doc["fn_name"],
        Value::String("noble_starter_checksum".to_string())
    );
    assert_eq!(check_doc["whole_input_exhausted"], Value::Bool(true));
    assert_eq!(check_doc["definite_assignment_ok"], Value::Bool(true));
    assert_eq!(check_doc["linearity_ok"], Value::Bool(true));
    assert_eq!(check_doc["ct_hazard_count"], Value::from(0u64));
    assert_eq!(check_doc["execution_admitted"], Value::Bool(false));

    // 3. Fail-closed: non-empty directory rejected without `--force`
    let reject_out = Command::new(noble_bin())
        .args(["init", proj_dir.to_str().expect("utf8 path")])
        .output()
        .expect("run noble init on non-empty dir");
    assert!(
        !reject_out.status.success(),
        "noble init must fail closed on non-empty dir without --force"
    );
    let reject_stderr = String::from_utf8_lossy(&reject_out.stderr);
    assert!(
        reject_stderr.contains("E_NOBLE_INIT_DIR_NOT_EMPTY"),
        "expected E_NOBLE_INIT_DIR_NOT_EMPTY, got: {reject_stderr}"
    );

    // 4. Positive with `--force` and `--template stdlib-ffi`
    let force_out = Command::new(noble_bin())
        .args([
            "init",
            proj_dir.to_str().expect("utf8 path"),
            "--name",
            "demo_ffi",
            "--template",
            "stdlib-ffi",
            "--force",
            "--json",
        ])
        .output()
        .expect("run noble init --force --template stdlib-ffi");
    assert!(
        force_out.status.success(),
        "noble init --force failed: {}",
        String::from_utf8_lossy(&force_out.stderr)
    );
    let noble_json: Value =
        serde_json::from_str(&fs::read_to_string(proj_dir.join("noble.json")).expect("read json"))
            .expect("parse noble.json");
    assert_eq!(
        noble_json["template"],
        Value::String("stdlib-ffi".to_string())
    );
    assert_eq!(
        noble_json["ffi_pack"]["schema"],
        Value::String(FFI_PACK_SCHEMA_V1.to_string())
    );
    assert_eq!(
        noble_json["ffi_pack"]["kernels"].as_array().map(Vec::len),
        Some(8)
    );

    // 5. Fail-closed: unknown template rejected
    let bad_tpl = Command::new(noble_bin())
        .args([
            "init",
            base.join("other").to_str().expect("utf8 path"),
            "--template",
            "nonexistent",
        ])
        .output()
        .expect("run noble init invalid template");
    assert!(!bad_tpl.status.success());
    assert!(String::from_utf8_lossy(&bad_tpl.stderr).contains("E_NOBLE_CLI_USAGE"));

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn test_noble_prove_and_publish_strict_forwarding() {
    let base = fresh_temp_dir("forwarding");
    let empty_bin_dir = base.join("empty_bins");
    fs::create_dir_all(&empty_bin_dir).expect("mkdir empty_bins");

    // 1. Fail-closed missing binary checks
    for (sub_args, expected_bin) in [
        (vec!["prove", "--help"], "noble-pcc"),
        (vec!["prove", "witness", "--help"], "noble-witness-check"),
        (
            vec!["prove", "verify-receipt", "--help"],
            "noble-witness-check",
        ),
        (vec!["publish", "--help"], "noble-iroh-store"),
    ] {
        let out = Command::new(noble_bin())
            .arg("--bin-dir")
            .arg(&empty_bin_dir)
            .args(&sub_args)
            .output()
            .expect("run noble dispatch negative control");
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("E_NOBLE_CLI_BIN_NOT_FOUND") && stderr.contains(expected_bin),
            "expected E_NOBLE_CLI_BIN_NOT_FOUND naming `{expected_bin}`, got: {stderr}"
        );
    }

    // 2. Compile a tiny C argv-echo stub binary into mock_bins to prove exact Command::new
    //    argument forwarding with zero shell interpolation.
    let mock_bin_dir = base.join("mock_bins");
    fs::create_dir_all(&mock_bin_dir).expect("mkdir mock_bins");
    let echo_c = base.join("argv_echo.c");
    fs::write(
        &echo_c,
        r#"#include <stdio.h>
int main(int argc, char **argv) {
    for (int i = 0; i < argc; i++) {
        printf("ARG[%d]=%s\n", i, argv[i]);
    }
    return 0;
}
"#,
    )
    .expect("write argv_echo.c");

    let cc = probe_c_compiler().expect("probe C compiler");
    for bin_name in ["noble-pcc", "noble-witness-check", "noble-iroh-store"] {
        let exe = mock_bin_dir.join(bin_name);
        let st = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
            .arg(&exe)
            .arg(&echo_c)
            .output()
            .expect("compile argv_echo stub");
        assert!(
            st.status.success(),
            "compile stub `{bin_name}` failed: {}",
            String::from_utf8_lossy(&st.stderr)
        );
    }

    // `noble prove` -> `noble-pcc` with metacharacters preserved verbatim (never `sh -c`)
    let prove_out = Command::new(noble_bin())
        .arg("--bin-dir")
        .arg(&mock_bin_dir)
        .args(["prove", "--flag", "val; echo INJECTED", "$(id)"])
        .output()
        .expect("run noble prove");
    assert!(prove_out.status.success());
    let prove_stdout = String::from_utf8_lossy(&prove_out.stdout);
    assert!(prove_stdout.contains("noble-pcc"));
    assert!(prove_stdout.contains("ARG[1]=--flag\n"));
    assert!(prove_stdout.contains("ARG[2]=val; echo INJECTED\n"));
    assert!(prove_stdout.contains("ARG[3]=$(id)\n"));

    // `noble prove verify-receipt` -> `noble-witness-check`
    let witness_out = Command::new(noble_bin())
        .arg("--bin-dir")
        .arg(&mock_bin_dir)
        .args(["prove", "verify-receipt", "--receipt", "r.json"])
        .output()
        .expect("run noble prove verify-receipt");
    assert!(witness_out.status.success());
    let witness_stdout = String::from_utf8_lossy(&witness_out.stdout);
    assert!(witness_stdout.contains("noble-witness-check"));
    assert!(witness_stdout.contains("ARG[1]=verify-receipt\n"));
    assert!(witness_stdout.contains("ARG[2]=--receipt\n"));
    assert!(witness_stdout.contains("ARG[3]=r.json\n"));

    // `noble publish` -> `noble-iroh-store`
    let pub_out = Command::new(noble_bin())
        .arg("--bin-dir")
        .arg(&mock_bin_dir)
        .args(["publish", "put", "--artifact", "pkg.npkg"])
        .output()
        .expect("run noble publish");
    assert!(pub_out.status.success());
    let pub_stdout = String::from_utf8_lossy(&pub_out.stdout);
    assert!(pub_stdout.contains("noble-iroh-store"));
    assert!(pub_stdout.contains("ARG[1]=put\n"));
    assert!(pub_stdout.contains("ARG[2]=--artifact\n"));
    assert!(pub_stdout.contains("ARG[3]=pkg.npkg\n"));

    let _ = fs::remove_dir_all(&base);
}

const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

const FFI_PACK_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#include "noble_verified.h"

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes };
    return g;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

/* --- 1. Reference Adler-32 --- */
static int64_t ref_adler32(int64_t init, const uint8_t *data, uint64_t len) {
    if (len > 1073741824ULL) return -1;
    uint64_t s1 = ((uint64_t)init) & 0xFFFFULL;
    uint64_t s2 = (((uint64_t)init) >> 16) & 0xFFFFULL;
    if (s1 >= 65521ULL) s1 -= 65521ULL;
    if (s2 >= 65521ULL) s2 -= 65521ULL;
    for (uint64_t i = 0; i < len; i++) {
        s1 += data[i];
        if (s1 >= 65521ULL) s1 -= 65521ULL;
        s2 += s1;
        if (s2 >= 65521ULL) s2 -= 65521ULL;
    }
    return (int64_t)((s2 << 16) | s1);
}

/* --- 2. Reference BLAKE3 compress --- */
static uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32U - n));
}
static uint32_t load_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}
static void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}
static void ref_blake3_compress(const uint8_t ctx[48], const uint8_t blk[64], uint8_t out[64]) {
    static const uint32_t IV[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    static const uint8_t SCHED[7][16] = {
        {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},
        {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},
        {3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1},
        {10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6},
        {12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4},
        {9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7},
        {11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13}
    };
    uint32_t cv[8], m[16], s[16];
    for (int i = 0; i < 8; i++) cv[i] = load_le32(ctx + i * 4);
    for (int i = 0; i < 16; i++) m[i] = load_le32(blk + i * 4);
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = IV[0]; s[9] = IV[1]; s[10] = IV[2]; s[11] = IV[3];
    s[12] = load_le32(ctx + 32);
    s[13] = load_le32(ctx + 36);
    s[14] = load_le32(ctx + 40);
    s[15] = load_le32(ctx + 44);
    for (int r = 0; r < 7; r++) {
        const uint8_t *p = SCHED[r];
        b3_g(s, 0, 4,  8, 12, m[p[0]],  m[p[1]]);
        b3_g(s, 1, 5,  9, 13, m[p[2]],  m[p[3]]);
        b3_g(s, 2, 6, 10, 14, m[p[4]],  m[p[5]]);
        b3_g(s, 3, 7, 11, 15, m[p[6]],  m[p[7]]);
        b3_g(s, 0, 5, 10, 15, m[p[8]],  m[p[9]]);
        b3_g(s, 1, 6, 11, 12, m[p[10]], m[p[11]]);
        b3_g(s, 2, 7,  8, 13, m[p[12]], m[p[13]]);
        b3_g(s, 3, 4,  9, 14, m[p[14]], m[p[15]]);
    }
    for (int i = 0; i < 8; i++) {
        store_le32(out + i * 4, s[i] ^ s[i + 8]);
        store_le32(out + (i + 8) * 4, s[i + 8] ^ cv[i]);
    }
}

/* --- 3. Reference Levenshtein --- */
static int64_t ref_levenshtein(const uint8_t *x, size_t m, const uint8_t *y, size_t n) {
    uint32_t dp[513];
    for (size_t j = 0; j <= n; j++) dp[j] = (uint32_t)j;
    for (size_t i = 1; i <= m; i++) {
        uint32_t prev = dp[0];
        dp[0] = (uint32_t)i;
        for (size_t j = 1; j <= n; j++) {
            uint32_t tmp = dp[j];
            uint32_t cost = (x[i - 1] == y[j - 1]) ? 0U : 1U;
            uint32_t a = dp[j] + 1U;
            uint32_t b = dp[j - 1] + 1U;
            uint32_t c = prev + cost;
            uint32_t best = a < b ? a : b;
            if (c < best) best = c;
            dp[j] = best;
            prev = tmp;
        }
    }
    return (int64_t)dp[n];
}

/* --- 4. Reference Literal Find --- */
static int64_t ref_literal_find(const uint8_t *needle, uint64_t nlen, const uint8_t *hay, uint64_t hlen) {
    if (hlen > 65536ULL || nlen == 0 || nlen > 64ULL) return -1;
    if (nlen > hlen) return -2;
    for (uint64_t i = 0; i + nlen <= hlen; i++) {
        if (memcmp(hay + i, needle, (size_t)nlen) == 0) return (int64_t)i;
    }
    return -2;
}

/* --- 5. Reference UTF-8 Validate --- */
static int64_t ref_utf8_validate(const uint8_t *buf, uint64_t len) {
    if (len > 65536ULL) return -1;
    uint64_t i = 0;
    while (i < len) {
        uint8_t b0 = buf[i];
        if (b0 < 0x80) {
            i += 1;
        } else if (b0 >= 0xC2 && b0 <= 0xDF) {
            if (i + 1 >= len || (buf[i + 1] & 0xC0) != 0x80) return -2;
            i += 2;
        } else if (b0 == 0xE0) {
            if (i + 2 >= len || buf[i + 1] < 0xA0 || buf[i + 1] > 0xBF || (buf[i + 2] & 0xC0) != 0x80) return -2;
            i += 3;
        } else if ((b0 >= 0xE1 && b0 <= 0xEC) || (b0 >= 0xEE && b0 <= 0xEF)) {
            if (i + 2 >= len || (buf[i + 1] & 0xC0) != 0x80 || (buf[i + 2] & 0xC0) != 0x80) return -2;
            i += 3;
        } else if (b0 == 0xED) {
            if (i + 2 >= len || buf[i + 1] < 0x80 || buf[i + 1] > 0x9F || (buf[i + 2] & 0xC0) != 0x80) return -2;
            i += 3;
        } else if (b0 == 0xF0) {
            if (i + 3 >= len || buf[i + 1] < 0x90 || buf[i + 1] > 0xBF || (buf[i + 2] & 0xC0) != 0x80 || (buf[i + 3] & 0xC0) != 0x80) return -2;
            i += 4;
        } else if (b0 >= 0xF1 && b0 <= 0xF3) {
            if (i + 3 >= len || (buf[i + 1] & 0xC0) != 0x80 || (buf[i + 2] & 0xC0) != 0x80 || (buf[i + 3] & 0xC0) != 0x80) return -2;
            i += 4;
        } else if (b0 == 0xF4) {
            if (i + 3 >= len || buf[i + 1] < 0x80 || buf[i + 1] > 0x8F || (buf[i + 2] & 0xC0) != 0x80 || (buf[i + 3] & 0xC0) != 0x80) return -2;
            i += 4;
        } else {
            return -2;
        }
    }
    return 0;
}

/* --- 6. Reference LZ4 Raw Block Decompress --- */
static int64_t ref_lz4_decompress(uint8_t *dst, const uint8_t *src, uint64_t dst_cap, uint64_t src_len) {
    if (dst_cap > 65536ULL || src_len > 65536ULL) return -1;
    uint64_t sp = 0, dp = 0;
    while (sp < src_len) {
        uint8_t tok = src[sp++];
        uint64_t lit = (tok >> 4) & 0x0FU;
        if (lit == 15) {
            uint8_t ext = 255;
            while (ext == 255) {
                if (sp >= src_len) return -5;
                ext = src[sp++];
                if (lit > 65536ULL) return -4;
                lit += ext;
            }
        }
        if (lit > src_len - sp) return -5;
        if (lit > dst_cap - dp) return -4;
        if (lit > 0) {
            memcpy(dst + dp, src + sp, (size_t)lit);
            sp += lit;
            dp += lit;
        }
        if (sp == src_len) {
            if ((tok & 0x0FU) != 0) return -5;
            return (int64_t)dp;
        }
        if (src_len - sp < 2) return -5;
        uint64_t off = (uint64_t)src[sp] | ((uint64_t)src[sp + 1] << 8);
        sp += 2;
        if (off == 0) return -2;
        if (off > dp) return -3;
        uint64_t mlen = (tok & 0x0FU) + 4U;
        if ((tok & 0x0FU) == 15) {
            uint8_t ext = 255;
            while (ext == 255) {
                if (sp >= src_len) return -5;
                ext = src[sp++];
                if (mlen > 65536ULL) return -4;
                mlen += ext;
            }
        }
        if (mlen > dst_cap - dp) return -4;
        for (uint64_t k = 0; k < mlen; k++) {
            dst[dp] = dst[dp - off];
            dp++;
        }
    }
    return (int64_t)dp;
}

/* --- 7. Reference SHA-256 Compress --- */
static uint32_t load_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}
static void store_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);  p[3] = (uint8_t)(v & 0xFFU);
}
static void ref_sha256_compress(uint8_t state[32], const uint8_t *blocks, uint64_t nblocks) {
    static const uint32_t K[64] = {
        0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
        0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
        0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
        0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
        0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
        0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
        0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
        0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
    };
    uint32_t h[8];
    for (int i = 0; i < 8; i++) h[i] = load_be32(state + i * 4);
    for (uint64_t b = 0; b < nblocks; b++) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++) w[i] = load_be32(blocks + b * 64 + i * 4);
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0], bv=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hv=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hv + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & bv) ^ (a & c) ^ (bv & c);
            uint32_t t2 = S0 + maj;
            hv = g; g = f; f = e; e = d + t1;
            d = c; c = bv; bv = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=bv; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hv;
    }
    for (int i = 0; i < 8; i++) store_be32(state + i * 4, h[i]);
}

/* --- 8. Reference JSON Validate --- */
typedef struct { const uint8_t *buf; size_t len; size_t pos; int depth; } JsonRef;
static void jws(JsonRef *j) {
    while (j->pos < j->len) {
        uint8_t c = j->buf[j->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') j->pos++; else break;
    }
}
static int is_hex(uint8_t c) {
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f');
}
static int jstr(JsonRef *j) {
    if (j->pos >= j->len || j->buf[j->pos] != '"') return -3;
    j->pos++;
    size_t start = j->pos;
    while (j->pos < j->len) {
        uint8_t c = j->buf[j->pos++];
        if (c == '"') {
            if (ref_utf8_validate(j->buf + start, (j->pos - 1) - start) != 0) return -4;
            return 0;
        }
        if (c == '\\') {
            if (j->pos >= j->len) return -4;
            uint8_t e = j->buf[j->pos++];
            if (e=='"'||e=='\\'||e=='/'||e=='b'||e=='f'||e=='n'||e=='r'||e=='t') continue;
            if (e == 'u') {
                if (j->len - j->pos < 4) return -4;
                for (int k = 0; k < 4; k++) if (!is_hex(j->buf[j->pos++])) return -4;
            } else return -4;
        } else if (c < 0x20) return -4;
    }
    return -2;
}
static int jval(JsonRef *j) {
    jws(j);
    if (j->pos >= j->len) return -2;
    uint8_t c = j->buf[j->pos];
    if (c == '"') return jstr(j);
    if (c == '{') {
        if (j->depth >= 64) return -6;
        j->depth++; j->pos++; jws(j);
        if (j->pos < j->len && j->buf[j->pos] == '}') { j->pos++; j->depth--; return 0; }
        for (;;) {
            jws(j); if (j->pos >= j->len) return -2;
            int rc = jstr(j); if (rc != 0) return rc;
            jws(j); if (j->pos >= j->len) return -2;
            if (j->buf[j->pos] != ':') return -3;
            j->pos++;
            rc = jval(j); if (rc != 0) return rc;
            jws(j); if (j->pos >= j->len) return -2;
            if (j->buf[j->pos] == '}') { j->pos++; j->depth--; return 0; }
            if (j->buf[j->pos] == ',') { j->pos++; continue; }
            return -3;
        }
    }
    if (c == '[') {
        if (j->depth >= 64) return -6;
        j->depth++; j->pos++; jws(j);
        if (j->pos < j->len && j->buf[j->pos] == ']') { j->pos++; j->depth--; return 0; }
        for (;;) {
            int rc = jval(j); if (rc != 0) return rc;
            jws(j); if (j->pos >= j->len) return -2;
            if (j->buf[j->pos] == ']') { j->pos++; j->depth--; return 0; }
            if (j->buf[j->pos] == ',') { j->pos++; continue; }
            return -3;
        }
    }
    if (c == 't') { if (j->len - j->pos < 4) return -2; if (memcmp(j->buf + j->pos, "true", 4) != 0) return -3; j->pos += 4; return 0; }
    if (c == 'f') { if (j->len - j->pos < 5) return -2; if (memcmp(j->buf + j->pos, "false", 5) != 0) return -3; j->pos += 5; return 0; }
    if (c == 'n') { if (j->len - j->pos < 4) return -2; if (memcmp(j->buf + j->pos, "null", 4) != 0) return -3; j->pos += 4; return 0; }
    if (c == '-' || (c >= '0' && c <= '9')) {
        if (c == '-') j->pos++;
        if (j->pos >= j->len) return -5;
        if (j->buf[j->pos] == '0') {
            j->pos++;
            if (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') return -5;
        } else if (j->buf[j->pos] >= '1' && j->buf[j->pos] <= '9') {
            j->pos++;
            while (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') j->pos++;
        } else return -5;
        if (j->pos < j->len && j->buf[j->pos] == '.') {
            j->pos++;
            if (j->pos >= j->len || j->buf[j->pos] < '0' || j->buf[j->pos] > '9') return -5;
            while (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') j->pos++;
        }
        if (j->pos < j->len && (j->buf[j->pos] == 'e' || j->buf[j->pos] == 'E')) {
            j->pos++;
            if (j->pos < j->len && (j->buf[j->pos] == '+' || j->buf[j->pos] == '-')) j->pos++;
            if (j->pos >= j->len || j->buf[j->pos] < '0' || j->buf[j->pos] > '9') return -5;
            while (j->pos < j->len && j->buf[j->pos] >= '0' && j->buf[j->pos] <= '9') j->pos++;
        }
        return 0;
    }
    return -3;
}
static int64_t ref_json_validate(const uint8_t *buf, uint64_t len) {
    if (len > 65536ULL) return -1;
    JsonRef j = { buf, (size_t)len, 0, 0 };
    int rc = jval(&j);
    if (rc != 0) return (int64_t)rc;
    jws(&j);
    if (j.pos != j.len) return -3;
    return 0;
}

int main(void) {
    GuardedMem ctx_g = alloc_guarded_rw(65536);
    GuardedMem io_g  = alloc_guarded_rw(65536);
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint64_t total_calls = 0;
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;

    /* 1. noble_adler32: 800 guarded randomized + edge calls */
    for (int i = 0; i < 800; i++) {
        size_t len = (i == 0) ? 0 : (i == 1) ? 1 : (i == 2) ? 63 : (i == 3) ? 64
                   : (i == 4) ? 256 : (i == 5) ? 5552 : (size_t)(xorshift64(&rng) % 2048);
        uint8_t *io = io_g.data + io_g.data_size - len;
        for (size_t k = 0; k < len; k++) io[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        int64_t init = (i % 4 == 0) ? 1 : (int64_t)(xorshift64(&rng) & 0xFFFFFFFFULL);
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_adler32, (uint64_t)(uintptr_t)ctx_g.base,
                                       (uint64_t)(uintptr_t)io, (uint64_t)init, (uint64_t)len, &clob);
        int64_t exp = ref_adler32(init, io, (uint64_t)len);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != exp) { fprintf(stderr, "MISMATCH adler32 i=%d got=%lld exp=%lld\n", i, (long long)got, (long long)exp); mismatches++; }
    }
    /* Negative control: len > 2^30 => -1 with PROT_NONE pointers */
    {
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_adler32, (uint64_t)(uintptr_t)ctx_g.base,
                                       (uint64_t)(uintptr_t)io_g.base, 1, 1073741825ULL, &clob);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != -1) mismatches++;
    }

    /* 2. noble_blake3_compress: 800 guarded randomized + op=1/2/invalid calls */
    for (int i = 0; i < 800; i++) {
        uint8_t *ctx = ctx_g.data + ctx_g.data_size - 48;
        uint8_t *io  = io_g.data + io_g.data_size - 128;
        for (int k = 0; k < 48; k++) ctx[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        for (int k = 0; k < 128; k++) io[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        uint8_t ref_out[64];
        ref_blake3_compress(ctx, io, ref_out);
        int64_t op = (i % 10 == 0) ? 99 : ((i % 2 == 0) ? 1 : 2);
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_blake3_compress, (uint64_t)(uintptr_t)ctx,
                                       (uint64_t)(uintptr_t)io, (uint64_t)op, 64, &clob);
        total_calls++;
        if (clob != 0) clobbers++;
        if (op == 1) {
            if (got != 64 || memcmp(io + 64, ref_out, 64) != 0) mismatches++;
        } else if (op == 2) {
            if (got != 32 || memcmp(io + 64, ref_out, 32) != 0) mismatches++;
        } else {
            if (got != -44) mismatches++;
        }
    }

    /* 3. noble_levenshtein: 800 guarded randomized + multi-word calls */
    for (int i = 0; i < 800; i++) {
        size_t a = (i == 0) ? 0 : (i == 1) ? 1 : (i == 2) ? 64 : (i == 3) ? 200 : (size_t)(xorshift64(&rng) % 260);
        size_t b = (i == 0) ? 5 : (i == 1) ? 1 : (i == 2) ? 64 : (i == 3) ? 256 : (size_t)(xorshift64(&rng) % 260);
        size_t m = a < b ? a : b;
        size_t n = a < b ? b : a;
        size_t need_ctx = 16 + 2048 + 40 * m;
        size_t aligned_ctx = (need_ctx + 15ULL) & ~15ULL;
        uint8_t *ctx = ctx_g.data + ctx_g.data_size - aligned_ctx;
        memset(ctx, 0xCC, aligned_ctx);
        uint64_t xo = 0, yo = (uint64_t)m;
        memcpy(ctx + 0, &xo, 8);
        memcpy(ctx + 8, &yo, 8);
        size_t io_len = m + n;
        uint8_t *io = io_g.data + io_g.data_size - io_len;
        uint8_t alph = (i % 3 == 0) ? 4 : 26;
        for (size_t k = 0; k < io_len; k++) io[k] = (uint8_t)('a' + (xorshift64(&rng) % alph));
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_levenshtein, (uint64_t)(uintptr_t)ctx,
                                       (uint64_t)(uintptr_t)io, (uint64_t)m, (uint64_t)n, &clob);
        int64_t exp = ref_levenshtein(io, m, io + m, n);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != exp) { fprintf(stderr, "MISMATCH lev i=%d m=%zu n=%zu got=%lld exp=%lld\n", i, m, n, (long long)got, (long long)exp); mismatches++; }
    }

    /* 4. noble_literal_find: 800 guarded randomized + planted/unplanted needle calls */
    for (int i = 0; i < 800; i++) {
        size_t nlen = (i == 0) ? 1 : (i == 1) ? 64 : (size_t)(1 + (xorshift64(&rng) % 64));
        size_t hlen = (i == 0) ? 0 : (i == 1) ? 64 : (size_t)(xorshift64(&rng) % 1024);
        uint8_t *ctx = ctx_g.data + ctx_g.data_size - (8 + nlen);
        uint64_t nlen64 = (uint64_t)nlen;
        memcpy(ctx, &nlen64, 8);
        uint8_t alph = (i % 3 == 0) ? 4 : 26;
        for (size_t k = 0; k < nlen; k++) ctx[8 + k] = (uint8_t)('A' + (xorshift64(&rng) % alph));
        uint8_t *io = io_g.data + io_g.data_size - hlen;
        for (size_t k = 0; k < hlen; k++) io[k] = (uint8_t)('A' + (xorshift64(&rng) % alph));
        if ((i % 2 == 0) && hlen >= nlen) {
            size_t pos = (size_t)(xorshift64(&rng) % (hlen - nlen + 1));
            memcpy(io + pos, ctx + 8, nlen);
        }
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_literal_find, (uint64_t)(uintptr_t)ctx,
                                       (uint64_t)(uintptr_t)io, 1, (uint64_t)hlen, &clob);
        int64_t exp = ref_literal_find(ctx + 8, nlen64, io, (uint64_t)hlen);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != exp) { fprintf(stderr, "MISMATCH litfind i=%d nlen=%zu hlen=%zu got=%lld exp=%lld\n", i, nlen, hlen, (long long)got, (long long)exp); mismatches++; }
    }

    /* 5. noble_utf8_validate: 800 guarded randomized valid + malformed calls */
    for (int i = 0; i < 800; i++) {
        size_t len = (i == 0) ? 0 : (size_t)(1 + (xorshift64(&rng) % 512));
        uint8_t *ctx = ctx_g.data + ctx_g.data_size - 64;
        uint8_t *io  = io_g.data + io_g.data_size - len;
        if (i % 2 == 0) {
            size_t p = 0;
            while (p < len) {
                uint64_t r = xorshift64(&rng) % 10;
                if (r < 6 || len - p < 2) {
                    io[p++] = (uint8_t)(xorshift64(&rng) & 0x7FU);
                } else if (r < 8 || len - p < 3) {
                    io[p++] = (uint8_t)(0xC2U + (xorshift64(&rng) % 0x1EU));
                    io[p++] = (uint8_t)(0x80U | (xorshift64(&rng) & 0x3FU));
                } else {
                    io[p++] = (uint8_t)(0xE1U + (xorshift64(&rng) % 10U));
                    io[p++] = (uint8_t)(0x80U | (xorshift64(&rng) & 0x3FU));
                    io[p++] = (uint8_t)(0x80U | (xorshift64(&rng) & 0x3FU));
                }
            }
        } else {
            for (size_t k = 0; k < len; k++) io[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        }
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_utf8_validate, (uint64_t)(uintptr_t)ctx,
                                       (uint64_t)(uintptr_t)io, 1, (uint64_t)len, &clob);
        int64_t exp = ref_utf8_validate(io, (uint64_t)len);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != exp) { fprintf(stderr, "MISMATCH utf8 i=%d len=%zu got=%lld exp=%lld\n", i, len, (long long)got, (long long)exp); mismatches++; }
    }

    /* 6. noble_lz4_decompress: 800 guarded randomized valid + RLE + hostile calls */
    for (int i = 0; i < 800; i++) {
        uint8_t src_tmp[512];
        size_t slen = 0;
        if (i % 2 == 0) {
            /* Construct valid LZ4 stream with literals + RLE/backref match */
            uint8_t lit_n = (uint8_t)(1 + (xorshift64(&rng) % 14));
            uint8_t m_extra = (uint8_t)(xorshift64(&rng) % 14);
            src_tmp[slen++] = (uint8_t)((lit_n << 4) | m_extra);
            for (uint8_t k = 0; k < lit_n; k++) src_tmp[slen++] = (uint8_t)(xorshift64(&rng) & 0xFFU);
            uint16_t off = (uint16_t)(1 + (xorshift64(&rng) % lit_n));
            src_tmp[slen++] = (uint8_t)(off & 0xFFU);
            src_tmp[slen++] = (uint8_t)(off >> 8);
            uint8_t tail_lit = (uint8_t)(xorshift64(&rng) % 10);
            src_tmp[slen++] = (uint8_t)(tail_lit << 4);
            for (uint8_t k = 0; k < tail_lit; k++) src_tmp[slen++] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        } else {
            slen = (size_t)(xorshift64(&rng) % 128);
            for (size_t k = 0; k < slen; k++) src_tmp[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        }
        size_t dcap = (i % 5 == 0) ? (size_t)(xorshift64(&rng) % 32) : 512;
        uint8_t *dst = ctx_g.data + ctx_g.data_size - dcap;
        uint8_t *src = io_g.data + io_g.data_size - slen;
        if (slen > 0) memcpy(src, src_tmp, slen);
        uint8_t ref_dst[512];
        memset(ref_dst, 0xAA, sizeof(ref_dst));
        if (dcap > 0) memset(dst, 0xAA, dcap);
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_lz4_decompress, (uint64_t)(uintptr_t)dst,
                                       (uint64_t)(uintptr_t)src, (uint64_t)dcap, (uint64_t)slen, &clob);
        int64_t exp = ref_lz4_decompress(ref_dst, src, (uint64_t)dcap, (uint64_t)slen);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != exp) {
            fprintf(stderr, "MISMATCH lz4 i=%d dcap=%zu slen=%zu got=%lld exp=%lld\n", i, dcap, slen, (long long)got, (long long)exp);
            mismatches++;
        } else if (got > 0 && memcmp(dst, ref_dst, (size_t)got) != 0) {
            fprintf(stderr, "MISMATCH lz4 bytes i=%d\n", i);
            mismatches++;
        }
    }

    /* 7. noble_sha256_compress: 800 guarded randomized multi-block + op=2 IV init calls */
    for (int i = 0; i < 800; i++) {
        uint8_t *st = ctx_g.data + ctx_g.data_size - 32;
        uint64_t nb = (i % 10 == 0) ? 0 : (1 + (xorshift64(&rng) % 6));
        size_t blen = (size_t)(nb * 64ULL);
        uint8_t *blks = io_g.data + io_g.data_size - blen;
        for (int k = 0; k < 32; k++) st[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        for (size_t k = 0; k < blen; k++) blks[k] = (uint8_t)(xorshift64(&rng) & 0xFFU);
        uint8_t ref_st[32];
        memcpy(ref_st, st, 32);
        ref_sha256_compress(ref_st, blks, nb);
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_sha256_compress, (uint64_t)(uintptr_t)st,
                                       (uint64_t)(uintptr_t)blks, 1, nb, &clob);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != (int64_t)(nb * 64ULL) || memcmp(st, ref_st, 32) != 0) mismatches++;
    }

    /* 8. noble_json_scan_validate: 800 guarded valid + adversarial JSON calls */
    static const char *JSON_CORPUS[] = {
        "{}", "[]", "true", "false", "null", "0", "-0", "42", "-3.14e+2",
        "\"hello\\n\\u0041\"", "{\"k\":[1,2,{\"nested\":true},null]}",
        "", "   ", "{", "}", "[1,]", "{\"a\":1,}", "01", "-01", "1.", "1e",
        "\"unterminated", "\"bad\\x00\"", "[1,2] trailing", "{\"a\" 1}"
    };
    size_t corpus_n = sizeof(JSON_CORPUS) / sizeof(JSON_CORPUS[0]);
    for (int i = 0; i < 800; i++) {
        uint8_t jbuf[256];
        size_t jlen = 0;
        if (i < (int)corpus_n) {
            jlen = strlen(JSON_CORPUS[i]);
            memcpy(jbuf, JSON_CORPUS[i], jlen);
        } else if (i % 2 == 0) {
            int v1 = (int)(xorshift64(&rng) % 10000);
            int v2 = (int)(xorshift64(&rng) % 1000);
            jlen = (size_t)snprintf((char *)jbuf, sizeof(jbuf),
                "{\"id\":%d,\"ok\":%s,\"vals\":[%d,-%d,\"s_%d\"]}",
                v1, (v1 & 1) ? "true" : "false", v2, v1, v2);
        } else {
            jlen = (size_t)(xorshift64(&rng) % 64);
            for (size_t k = 0; k < jlen; k++) {
                static const char A[] = "{}[]\":,0123456789-+.eEtfn \\ab";
                jbuf[k] = (uint8_t)A[xorshift64(&rng) % (sizeof(A) - 1)];
            }
        }
        uint8_t *ctx = ctx_g.data + ctx_g.data_size - 128;
        uint8_t *io  = io_g.data + io_g.data_size - jlen;
        if (jlen > 0) memcpy(io, jbuf, jlen);
        uint64_t clob = 0;
        int64_t got = call_abi_checked((void *)noble_json_scan_validate, (uint64_t)(uintptr_t)ctx,
                                       (uint64_t)(uintptr_t)io, 1, (uint64_t)jlen, &clob);
        int64_t exp = ref_json_validate(io, (uint64_t)jlen);
        total_calls++;
        if (clob != 0) clobbers++;
        if (got != exp) { fprintf(stderr, "MISMATCH json i=%d jlen=%zu got=%lld exp=%lld input='%.*s'\n", i, jlen, (long long)got, (long long)exp, (int)jlen, (const char *)io); mismatches++; }
    }

    printf("SUMMARY calls=%llu mismatches=%llu clobbers=%llu\n",
           (unsigned long long)total_calls,
           (unsigned long long)mismatches,
           (unsigned long long)clobbers);
    if (mismatches != 0 || clobbers != 0 || total_calls < 5000) {
        return 1;
    }
    return 0;
}
"#;

#[test]
fn test_noble_export_ffi_all_eight_kernels_and_live_zen5_prot_none_parity() {
    let base = fresh_temp_dir("export-ffi");
    let pack_dir = base.join("ffi_pack");

    // 1. Run `noble export-ffi --out-dir <pack_dir> --verify --json`
    let exp_out = Command::new(noble_bin())
        .args([
            "export-ffi",
            "--out-dir",
            pack_dir.to_str().expect("utf8 path"),
            "--verify",
            "--json",
        ])
        .output()
        .expect("run noble export-ffi");
    assert!(
        exp_out.status.success(),
        "noble export-ffi failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&exp_out.stdout),
        String::from_utf8_lossy(&exp_out.stderr)
    );

    let doc: Value = serde_json::from_slice(&exp_out.stdout).expect("parse export-ffi json");
    assert_eq!(doc["ok"], Value::Bool(true));
    assert_eq!(doc["schema"], Value::String(FFI_PACK_SCHEMA_V1.to_string()));
    assert_eq!(doc["integrity_verified"], Value::Bool(true));
    assert_eq!(doc["independent_kernel_verified"], Value::Bool(false));
    assert_eq!(doc["admitted"], Value::Bool(false));
    assert_eq!(doc["kernel_count"], Value::from(8u64));

    // Verify all expected files exist
    for rel in [
        FFI_PACK_SO_FILENAME,
        FFI_PACK_HEADER_FILENAME,
        FFI_PACK_RUST_FILENAME,
        FFI_PACK_PYTHON_FILENAME,
        FFI_PACK_JS_FILENAME,
        FFI_PACK_MANIFEST_FILENAME,
        "kernels/adler32.bin",
        "kernels/blake3.bin",
        "kernels/levenshtein.bin",
        "kernels/literal_find.bin",
        "kernels/utf8_validate.bin",
        "kernels/lz4_decompress.bin",
        "kernels/sha256_compress.bin",
        "kernels/json_scan_validate.bin",
    ] {
        assert!(
            pack_dir.join(rel).is_file(),
            "missing exported FFI artifact `{rel}`"
        );
    }

    // Verify honest verification_tier labels in manifest.json
    let kernels = doc["kernels"].as_array().expect("kernels array");
    assert_eq!(kernels.len(), 8);
    for row in kernels {
        let name = row["name"].as_str().expect("kernel name");
        let tier = row["verification_tier"]
            .as_str()
            .expect("verification_tier");
        match name {
            "adler32" | "blake3" | "levenshtein" | "literal_find" => {
                assert_eq!(tier, "T1_NATIVE_BYTES", "{name} should be T1_NATIVE_BYTES");
                assert!(row["proof_module"].is_string());
            }
            "utf8_validate" | "lz4_decompress" | "sha256_compress" | "json_scan_validate" => {
                assert_eq!(
                    tier, "COMPILED_STDLIB_UNPROVED",
                    "{name} must carry honest COMPILED_STDLIB_UNPROVED label"
                );
                assert!(row["proof_module"].is_null());
            }
            other => panic!("unexpected kernel `{other}`"),
        }
    }

    // 2. Test subset selection (`--kernels adler32,blake3,utf8_validate`) + unknown rejection
    let subset_dir = base.join("ffi_subset");
    let sub_out = Command::new(noble_bin())
        .args([
            "export-ffi",
            "--out-dir",
            subset_dir.to_str().expect("utf8 path"),
            "--kernels",
            "adler32,blake3,utf8_validate",
            "--verify",
            "--json",
        ])
        .output()
        .expect("run subset export-ffi");
    assert!(sub_out.status.success());
    let sub_doc: Value = serde_json::from_slice(&sub_out.stdout).expect("parse subset json");
    assert_eq!(sub_doc["kernel_count"], Value::from(3u64));
    assert_eq!(sub_doc["integrity_verified"], Value::Bool(true));

    let bad_k = Command::new(noble_bin())
        .args([
            "export-ffi",
            "--out-dir",
            base.join("bad_k").to_str().expect("utf8 path"),
            "--kernels",
            "adler32,no_such_kernel",
        ])
        .output()
        .expect("run unknown kernel export-ffi");
    assert!(!bad_k.status.success());
    assert!(String::from_utf8_lossy(&bad_k.stderr).contains("E_FFI_PACK_UNKNOWN_KERNEL"));

    // 3. Compile & run live C11 + x86-64 ABI trampoline harness against libnoble_verified.so + noble_verified.h
    let tramp_s = base.join("abi_tramp.S");
    let harness_c = base.join("ffi_harness.c");
    let harness_exe = base.join("ffi_harness");
    fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    fs::write(&harness_c, FFI_PACK_HARNESS_C).expect("write ffi_harness.c");

    let cc = probe_c_compiler().expect("probe C compiler");
    let rpath_arg = format!("-Wl,-rpath,{}", pack_dir.display());
    let compile_out = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-I"])
        .arg(&pack_dir)
        .arg(&harness_c)
        .arg(&tramp_s)
        .arg("-L")
        .arg(&pack_dir)
        .arg(&rpath_arg)
        .args(["-lnoble_verified", "-o"])
        .arg(&harness_exe)
        .output()
        .expect("compile C11 FFI harness");
    assert!(
        compile_out.status.success(),
        "C11 harness compile against libnoble_verified.so + noble_verified.h failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let run_out = Command::new(&harness_exe)
        .output()
        .expect("run live C11 PROT_NONE FFI harness");
    let run_stdout = String::from_utf8_lossy(&run_out.stdout);
    let run_stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "live C11 PROT_NONE harness failed ({}):\nstdout={run_stdout}\nstderr={run_stderr}",
        run_out.status
    );
    eprintln!("LIVE FFI PACK PROT_NONE HARNESS: {}", run_stdout.trim());
    assert!(
        run_stdout.contains("SUMMARY calls=6401 mismatches=0 clobbers=0"),
        "expected 6401 live guarded calls with 0 mismatches & 0 clobbers, got: {run_stdout}"
    );

    // 4. If BUN_BIN is set, verify the generated `noble_verified.mjs` loads and executes cleanly in Bun
    if let Ok(bun_bin) = env::var("BUN_BIN") {
        if Path::new(&bun_bin).is_file() {
            let bun_script = format!(
                "import {{ loadNobleVerified }} from {:?}; \
                 const syms = loadNobleVerified(); \
                 const data = new TextEncoder().encode('Wikipedia'); \
                 const rc = Number(syms.noble_adler32(0, data, 1n, BigInt(data.length))); \
                 if (rc !== 0x11e60398) {{ console.error('bad adler32', rc); process.exit(1); }} \
                 console.log('BUN_FFI_OK', rc.toString(16));",
                pack_dir.join(FFI_PACK_JS_FILENAME).display().to_string()
            );
            let bun_out = Command::new(&bun_bin)
                .args(["-e", &bun_script])
                .output()
                .expect("run bun FFI smoke");
            assert!(
                bun_out.status.success(),
                "Bun FFI smoke failed:\nstdout={}\nstderr={}",
                String::from_utf8_lossy(&bun_out.stdout),
                String::from_utf8_lossy(&bun_out.stderr)
            );
            assert!(String::from_utf8_lossy(&bun_out.stdout).contains("BUN_FFI_OK 11e60398"));
        }
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn test_verify_ffi_pack_fail_closed_negative_controls() {
    let base = fresh_temp_dir("neg-controls");
    let clean_dir = base.join("clean");

    let exported = export_ffi_pack(&FfiPackConfig {
        out_dir: clean_dir.clone(),
        kernels: StdlibFfiKernelId::ALL.to_vec(),
    })
    .expect("export clean FFI pack");
    assert_eq!(exported.manifest.kernels.len(), 8);

    let report = verify_ffi_pack(&clean_dir).expect("clean pack must verify");
    assert!(report.integrity_verified());
    assert!(!report.independent_kernel_verified());
    assert!(!report.admitted());
    assert_eq!(report.kernel_count(), 8);

    // Control 1: Flip 1 byte in libnoble_verified.so -> E_FFI_PACK_SO_DIGEST_MISMATCH
    let dir_so = base.join("tamper_so");
    copy_dir_recursive(&clean_dir, &dir_so);
    let so_path = dir_so.join(FFI_PACK_SO_FILENAME);
    let mut so_bytes = fs::read(&so_path).expect("read .so");
    let mid = so_bytes.len() / 2;
    so_bytes[mid] ^= 0x01;
    fs::write(&so_path, &so_bytes).expect("write tampered .so");
    let err = verify_ffi_pack(&dir_so).expect_err("tampered .so must fail closed");
    assert_eq!(err.code, E_FFI_PACK_SO_DIGEST_MISMATCH, "err={err}");

    // Control 2: Flip 1 byte in kernels/adler32.bin -> E_FFI_PACK_BLOB_DIGEST_MISMATCH
    let dir_bin = base.join("tamper_bin");
    copy_dir_recursive(&clean_dir, &dir_bin);
    let bin_path = dir_bin.join("kernels/adler32.bin");
    let mut bin_bytes = fs::read(&bin_path).expect("read adler32.bin");
    bin_bytes[0] ^= 0x80;
    fs::write(&bin_path, &bin_bytes).expect("write tampered adler32.bin");
    let err = verify_ffi_pack(&dir_bin).expect_err("tampered .bin must fail closed");
    assert_eq!(err.code, E_FFI_PACK_BLOB_DIGEST_MISMATCH, "err={err}");

    // Control 3: Tamper manifest.json digest without updating self-digest -> E_FFI_PACK_MANIFEST_DIGEST_MISMATCH
    let dir_man = base.join("tamper_manifest_digest");
    copy_dir_recursive(&clean_dir, &dir_man);
    let man_path = dir_man.join(FFI_PACK_MANIFEST_FILENAME);
    let mut man: FfiPackManifest =
        serde_json::from_str(&fs::read_to_string(&man_path).expect("read manifest"))
            .expect("parse manifest");
    man.so_blake3 = "0".repeat(64);
    fs::write(
        &man_path,
        serde_json::to_string_pretty(&man).expect("serialize"),
    )
    .expect("write tampered manifest");
    let err = verify_ffi_pack(&dir_man).expect_err("tampered manifest digest must fail closed");
    assert_eq!(err.code, E_FFI_PACK_MANIFEST_DIGEST_MISMATCH, "err={err}");

    // Control 4: Tamper manifest.json artifact_blake3 AND recompute self-digest -> E_FFI_PACK_BLOB_DIGEST_MISMATCH
    let dir_man_rehash = base.join("tamper_manifest_rehash");
    copy_dir_recursive(&clean_dir, &dir_man_rehash);
    let man_path = dir_man_rehash.join(FFI_PACK_MANIFEST_FILENAME);
    let mut man: FfiPackManifest =
        serde_json::from_str(&fs::read_to_string(&man_path).expect("read manifest"))
            .expect("parse manifest");
    man.kernels[0].artifact_blake3 = "f".repeat(64);
    man.manifest_content_blake3 = compute_manifest_content_blake3(&man);
    fs::write(
        &man_path,
        serde_json::to_string_pretty(&man).expect("serialize"),
    )
    .expect("write rehashed tampered manifest");
    let err = verify_ffi_pack(&dir_man_rehash)
        .expect_err("rehashed tampered artifact_blake3 must fail closed");
    assert_eq!(err.code, E_FFI_PACK_BLOB_DIGEST_MISMATCH, "err={err}");

    // Control 5: Forged admission (`admitted: true` with recomputed self-digest) -> E_FFI_PACK_FORGED_ADMISSION
    let dir_admit = base.join("tamper_admitted");
    copy_dir_recursive(&clean_dir, &dir_admit);
    let man_path = dir_admit.join(FFI_PACK_MANIFEST_FILENAME);
    let mut man: FfiPackManifest =
        serde_json::from_str(&fs::read_to_string(&man_path).expect("read manifest"))
            .expect("parse manifest");
    man.admitted = true;
    man.manifest_content_blake3 = compute_manifest_content_blake3(&man);
    fs::write(
        &man_path,
        serde_json::to_string_pretty(&man).expect("serialize"),
    )
    .expect("write forged admission manifest");
    let err = verify_ffi_pack(&dir_admit).expect_err("forged admission must fail closed");
    assert_eq!(err.code, E_FFI_PACK_FORGED_ADMISSION, "err={err}");

    // Control 6: Forged tier upgrade on stdlib kernel -> E_FFI_PACK_FORGED_ADMISSION
    let dir_tier = base.join("tamper_tier");
    copy_dir_recursive(&clean_dir, &dir_tier);
    let man_path = dir_tier.join(FFI_PACK_MANIFEST_FILENAME);
    let mut man: FfiPackManifest =
        serde_json::from_str(&fs::read_to_string(&man_path).expect("read manifest"))
            .expect("parse manifest");
    let utf8 = man
        .kernels
        .iter_mut()
        .find(|k| k.name == "utf8_validate")
        .expect("utf8_validate entry");
    utf8.verification_tier = "T1_NATIVE_BYTES".to_string();
    man.manifest_content_blake3 = compute_manifest_content_blake3(&man);
    fs::write(
        &man_path,
        serde_json::to_string_pretty(&man).expect("serialize"),
    )
    .expect("write forged tier manifest");
    let err = verify_ffi_pack(&dir_tier).expect_err("forged tier upgrade must fail closed");
    assert_eq!(err.code, E_FFI_PACK_FORGED_ADMISSION, "err={err}");

    // Control 7: Flip 1 byte in noble_verified.h -> E_FFI_PACK_BINDING_DIGEST_MISMATCH
    let dir_hdr = base.join("tamper_header");
    copy_dir_recursive(&clean_dir, &dir_hdr);
    let hdr_path = dir_hdr.join(FFI_PACK_HEADER_FILENAME);
    let mut hdr_bytes = fs::read(&hdr_path).expect("read header");
    hdr_bytes[0] ^= 0x01;
    fs::write(&hdr_path, &hdr_bytes).expect("write tampered header");
    let err = verify_ffi_pack(&dir_hdr).expect_err("tampered header must fail closed");
    assert_eq!(err.code, E_FFI_PACK_BINDING_DIGEST_MISMATCH, "err={err}");

    // Control 8: Duplicate JSON key in manifest.json -> E_FFI_PACK_INVALID_MANIFEST
    let dir_dup = base.join("tamper_dup_key");
    copy_dir_recursive(&clean_dir, &dir_dup);
    let man_path = dir_dup.join(FFI_PACK_MANIFEST_FILENAME);
    let raw = fs::read_to_string(&man_path).expect("read manifest");
    let dup = raw.replacen(
        "\"schema\":",
        "\"schema\": \"noble-stdlib-ffi-pack/v1\", \"schema\":",
        1,
    );
    fs::write(&man_path, dup).expect("write dup-key manifest");
    let err = verify_ffi_pack(&dir_dup).expect_err("duplicate JSON key must fail closed");
    assert_eq!(err.code, E_FFI_PACK_INVALID_MANIFEST, "err={err}");

    let _ = fs::remove_dir_all(&base);
}
