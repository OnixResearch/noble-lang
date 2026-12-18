#![forbid(unsafe_code)]
//! Live end-to-end test of the Verified Multi-Target Compute Fabric (`x86-64 <-> wasm32`).
//!
//! Compiles ONE canonical source per kernel with the untrusted `noble-lower`
//! (`compile-store-world-superopt` -> native x86-64 bytes, `compile-wasm` -> `wasm32`):
//!   - `kernels/gatekeeper/agent_eval_admit.nssa` (self-hosted admission gate), and
//!   - `kernels/os/os_cont_suspend.nssa` (64-byte POD linear continuation kernel),
//!
//! binds them into `FabricCapsule`s, and drives `VerifiedFabricRunner` against LIVE targets:
//!   - a native x86-64 executor process that maps the compiled bytes `PROT_READ|PROT_EXEC`, places
//!     every buffer flush against `PROT_NONE` guard pages (alternating low/high), poisons the callee
//!     stack with `0xA5A5A5A5DEADBEEF`, and checks all 6 callee-saved GPRs + caller stack sentinels
//!     on every call;
//!   - a live Bun `wasm32` executor process (host WASM JIT outside the Lean TCB).
//!
//! Proves: self-hosted admission -> x86-64 suspend -> sealed linear token -> wasm32 single-use
//! resume (and the reverse) with 100% bit-identical state (every port call is shadow-checked
//! byte-for-byte against the Rust reference oracle, plus direct x86-64 vs wasm32 cross-ISA
//! comparison), all fail-closed adversarial controls, and `>= 5,000` live `PROT_NONE` calls.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Instant;

use noble_execd::fabric_runner::{
    reference, AdmissionRequest, Blake3Digest, CompiledArtifactInput, ContOp, ContStep,
    FabricCapsule, FabricError, FabricExecPort, FabricRunnerConfig, FabricTarget, GateDenial,
    LinearContinuationToken, PortFault, ReferenceFabricPort, ResumeRequest, SuspendRequest,
    TargetPolicy, VerifiedFabricRunner, CAP_CONT_TELEPORT, CAP_EVAL_PURE, CAP_NET_RAW,
    CAP_READ_INPUT, CAP_WRITE_OUTPUT, CONT_IO_BYTES, CONT_TABLE_BYTES, E_FABRIC_CAP_ESCALATION,
    E_FABRIC_CONTINUATION_REPLAY, E_FABRIC_CONTINUATION_TAMPER, GATE_MANIFEST_BYTES,
    GATE_MANIFEST_MAGIC, GATE_POLICY_BYTES, ISA_AVX2, ISA_AVX512F, ISA_BMI1_BMI2, ISA_WASM32_V1,
    ISA_X86_64_BASE, TOKEN_WIRE_BYTES,
};

const X86: FabricTarget = FabricTarget::X86_64Native;
const WASM: FabricTarget = FabricTarget::Wasm32Portable;

// ----------------------------------------------------------------------------------------------
// Environment helpers
// ----------------------------------------------------------------------------------------------

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn artifact_dir() -> (PathBuf, bool) {
    if let Ok(dir) = std::env::var("NOBLE_FABRIC_ARTIFACT_DIR") {
        let p = PathBuf::from(dir);
        fs::create_dir_all(&p).expect("create NOBLE_FABRIC_ARTIFACT_DIR");
        return (p, false);
    }
    let p = std::env::temp_dir().join(format!("noble-fabric-teleport-{}", std::process::id()));
    fs::create_dir_all(&p).expect("create temp artifact dir");
    (p, true)
}

fn tool_works(cand: &str) -> bool {
    Command::new(cand)
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

fn resolve_cc() -> String {
    for key in ["NOBLE_CLANG", "NOBLE_HOST_CC", "CC"] {
        if let Ok(c) = std::env::var(key) {
            if !c.is_empty() && (Path::new(&c).is_file() || tool_works(&c)) {
                return c;
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if tool_works(cand) {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn resolve_bun() -> String {
    for key in ["NOBLE_BUN_BIN", "BUN_BIN"] {
        if let Ok(b) = std::env::var(key) {
            if !b.is_empty() && (Path::new(&b).is_file() || tool_works(&b)) {
                return b;
            }
        }
    }
    if tool_works("bun") {
        return "bun".to_string();
    }
    let mut fallbacks: Vec<PathBuf> = Vec::new();
    if let Ok(home) = std::env::var("HOME") {
        fallbacks.push(PathBuf::from(&home).join(".bun/bin/bun"));
        fallbacks.push(PathBuf::from(&home).join(".nix-profile/bin/bun"));
    }
    fallbacks.push(PathBuf::from("/run/current-system/sw/bin/bun"));
    for cand in fallbacks {
        if cand.is_file() {
            return cand.to_string_lossy().into_owned();
        }
    }
    "bun".to_string()
}

fn host_has_avx512f() -> bool {
    fs::read_to_string("/proc/cpuinfo")
        .map(|s| {
            s.lines()
                .any(|l| l.starts_with("flags") && l.contains(" avx512f"))
        })
        .unwrap_or(false)
}

fn hex_encode(bytes: &[u8]) -> String {
    const D: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(char::from(D[usize::from(b >> 4)]));
        s.push(char::from(D[usize::from(b & 15)]));
    }
    s
}

fn hex_decode_into(hex: &str, out: &mut [u8]) -> Result<(), String> {
    let raw = hex.as_bytes();
    if raw.len() != out.len() * 2 {
        return Err(format!("hex length {} != {}", raw.len(), out.len() * 2));
    }
    for (i, pair) in raw.chunks_exact(2).enumerate() {
        let s = std::str::from_utf8(pair).map_err(|e| e.to_string())?;
        out[i] = u8::from_str_radix(s, 16).map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn rd64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().expect("8 bytes"))
}

fn wr64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

struct XorShift(u64);
impl XorShift {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

// ----------------------------------------------------------------------------------------------
// Compilation via the untrusted `noble-lower` CLI
// ----------------------------------------------------------------------------------------------

struct CompiledKernel {
    fn_name: String,
    ssa_blake3: String,
    x86_bytes: Vec<u8>,
    x86_path: PathBuf,
    x86_raw_blake3: String,
    x86_trust_role: String,
    wasm_bytes: Vec<u8>,
    wasm_path: PathBuf,
    wasm_raw_blake3: String,
    wasm_tier: String,
    wasm_host_jit: bool,
}

impl CompiledKernel {
    fn x86_input(&self) -> CompiledArtifactInput<'_> {
        CompiledArtifactInput {
            target: X86,
            fn_name: &self.fn_name,
            ssa_blake3_hex: &self.ssa_blake3,
            bytes: &self.x86_bytes,
            reported_raw_blake3_hex: &self.x86_raw_blake3,
            reported_trust_label: &self.x86_trust_role,
            reported_host_wasm_jit_outside_lean_tcb: false,
        }
    }
    fn wasm_input(&self) -> CompiledArtifactInput<'_> {
        CompiledArtifactInput {
            target: WASM,
            fn_name: &self.fn_name,
            ssa_blake3_hex: &self.ssa_blake3,
            bytes: &self.wasm_bytes,
            reported_raw_blake3_hex: &self.wasm_raw_blake3,
            reported_trust_label: &self.wasm_tier,
            reported_host_wasm_jit_outside_lean_tcb: self.wasm_host_jit,
        }
    }
}

fn run_noble_lower(root: &Path, args: &[&std::ffi::OsStr]) -> serde_json::Value {
    let out = Command::new("cargo")
        .arg("--offline")
        .arg("run")
        .arg("--quiet")
        .arg("--manifest-path")
        .arg(root.join("Cargo.toml"))
        .args(["-p", "noble-lower", "--bin", "noble-lower", "--"])
        .args(args)
        .output()
        .expect("invoke noble-lower");
    assert!(
        out.status.success(),
        "noble-lower {:?} failed:\nstdout: {}\nstderr: {}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse noble-lower json")
}

fn compile_kernel(root: &Path, rel: &str, stem: &str, out_dir: &Path) -> CompiledKernel {
    let nssa = root.join(rel);
    assert!(nssa.is_file(), "missing kernel {}", nssa.display());
    let x86_path = out_dir.join(format!("{stem}.superopt.bin"));
    let elf_path = out_dir.join(format!("{stem}.superopt.so"));
    let wasm_path = out_dir.join(format!("{stem}.wasm"));

    let sj = run_noble_lower(
        root,
        &[
            "compile-store-world-superopt".as_ref(),
            "--ssa".as_ref(),
            nssa.as_os_str(),
            "--out-bin".as_ref(),
            x86_path.as_os_str(),
            "--out-elf".as_ref(),
            elf_path.as_os_str(),
        ],
    );
    let wj = run_noble_lower(
        root,
        &[
            "compile-wasm".as_ref(),
            "--ssa".as_ref(),
            nssa.as_os_str(),
            "--out".as_ref(),
            wasm_path.as_os_str(),
        ],
    );
    assert_eq!(sj["status"].as_str(), Some("ok"));
    assert_eq!(wj["status"].as_str(), Some("ok"));
    let x86_bytes = fs::read(&x86_path).expect("read x86 bin");
    assert_eq!(
        u64::try_from(x86_bytes.len()).expect("len"),
        sj["text_bytes"].as_u64().expect("text_bytes")
    );
    assert!(
        x86_bytes.len() <= 4096,
        "x86-64 kernel must fit one 4 KiB RX page"
    );
    let wasm_bytes = fs::read(&wasm_path).expect("read wasm");
    CompiledKernel {
        fn_name: sj["fn_name"].as_str().expect("fn_name").to_string(),
        ssa_blake3: sj["ssa_blake3"].as_str().expect("ssa").to_string(),
        x86_bytes,
        x86_path,
        x86_raw_blake3: sj["raw_text_blake3"]
            .as_str()
            .expect("raw_text_blake3")
            .to_string(),
        x86_trust_role: sj["trust_role"].as_str().expect("trust_role").to_string(),
        wasm_bytes,
        wasm_path,
        wasm_raw_blake3: wj["wasm_raw_blake3"]
            .as_str()
            .expect("wasm_raw_blake3")
            .to_string(),
        wasm_tier: wj["verification_tier"].as_str().expect("tier").to_string(),
        wasm_host_jit: wj["host_wasm_jit_outside_lean_tcb"]
            .as_bool()
            .expect("jit flag"),
    }
}

// ----------------------------------------------------------------------------------------------
// Live executors
// ----------------------------------------------------------------------------------------------

const X86_EXECUTOR_C: &str = r#"
#define _GNU_SOURCE
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*abi4_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);

static uint8_t* map_rx_code(const char* path) {
    FILE* f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = ((size_t)sz + page - 1) & ~(page - 1);
    if (map_sz == 0) map_sz = page;
    uint8_t* p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap code"); exit(2); }
    if ((long)fread(p, 1, (size_t)sz, f) != sz) { perror("fread code"); exit(2); }
    fclose(f);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    return p;
}

static uint8_t* alloc_guarded_page(size_t data_sz) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t* raw = mmap(NULL, page + data_sz + page, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap guard"); exit(2); }
    if (mprotect(raw, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(raw + page + data_sz, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    return raw + page;
}

__attribute__((noinline))
static void poison_callee_stack(void) {
    volatile uint64_t dirty[256];
    for (int i = 0; i < 256; i++) dirty[i] = 0xA5A5A5A5DEADBEEFULL;
    __asm__ volatile("" : : "r"(dirty) : "memory");
}

__attribute__((noinline))
static int64_t call_checked(abi4_fn_t fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                            int* abi_err) {
    volatile uint64_t sentinel[64];
    for (int i = 0; i < 64; i++) sentinel[i] = 0xA5A5A5A5DEADBEEFULL;
    uint64_t pre[6], post[6];
    poison_callee_stack();
    __asm__ volatile(
        "movq %%rbx, 0(%[pre])\n\t"
        "movq %%rbp, 8(%[pre])\n\t"
        "movq %%r12, 16(%[pre])\n\t"
        "movq %%r13, 24(%[pre])\n\t"
        "movq %%r14, 32(%[pre])\n\t"
        "movq %%r15, 40(%[pre])\n\t"
        : : [pre] "r"(pre) : "memory");
    int64_t ret = fn(a0, a1, a2, a3);
    __asm__ volatile(
        "movq %%rbx, 0(%[post])\n\t"
        "movq %%rbp, 8(%[post])\n\t"
        "movq %%r12, 16(%[post])\n\t"
        "movq %%r13, 24(%[post])\n\t"
        "movq %%r14, 32(%[post])\n\t"
        "movq %%r15, 40(%[post])\n\t"
        : : [post] "r"(post) : "memory");
    for (int i = 0; i < 6; i++) if (pre[i] != post[i]) *abi_err |= 1;
    for (int i = 0; i < 64; i++) if (sentinel[i] != 0xA5A5A5A5DEADBEEFULL) *abi_err |= 2;
    return ret;
}

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int parse_hex(const char* s, size_t n, uint8_t* out) {
    if (s == NULL || strlen(s) != n * 2) return -1;
    for (size_t i = 0; i < n; i++) {
        int hi = hexval(s[2 * i]);
        int lo = hexval(s[2 * i + 1]);
        if (hi < 0 || lo < 0) return -1;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return 0;
}

static void emit_hex(const uint8_t* p, size_t n) {
    static const char d[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        fputc(d[p[i] >> 4], stdout);
        fputc(d[p[i] & 15], stdout);
    }
}

static double now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static void wr64(uint8_t* p, size_t off, uint64_t v) { memcpy(p + off, &v, 8); }

static char line[32768];

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    abi4_fn_t gate = (abi4_fn_t)(uintptr_t)map_rx_code(argv[1]);
    abi4_fn_t cont = (abi4_fn_t)(uintptr_t)map_rx_code(argv[2]);
    uint8_t* man_pg = alloc_guarded_page(4096);
    uint8_t* pol_pg = alloc_guarded_page(4096);
    uint8_t* tbl_pg = alloc_guarded_page(4096);
    uint8_t* io_pg = alloc_guarded_page(4096);
    uint64_t calls = 0, abi_errs = 0, hi_calls = 0, lo_calls = 0;
    setvbuf(stdout, NULL, _IOFBF, 1 << 16);

    while (fgets(line, sizeof line, stdin)) {
        size_t len = strlen(line);
        if (len > 0 && line[len - 1] == '\n') line[--len] = 0;
        else if (len == sizeof line - 1) { printf("E line_too_long\n"); fflush(stdout); return 3; }
        char* save = NULL;
        char* cmd = strtok_r(line, " ", &save);
        if (cmd == NULL) continue;
        if (strcmp(cmd, "Q") == 0) break;
        int hi = (int)(calls & 1u);
        if (strcmp(cmd, "G") == 0) {
            char* t_mlen = strtok_r(NULL, " ", &save);
            char* t_flags = strtok_r(NULL, " ", &save);
            char* t_man = strtok_r(NULL, " ", &save);
            char* t_pol = strtok_r(NULL, " ", &save);
            uint8_t hdr[128], pol[128];
            if (!t_mlen || !t_flags || parse_hex(t_man, 128, hdr) || parse_hex(t_pol, 128, pol)) {
                printf("E bad_gate_request\n"); fflush(stdout); continue;
            }
            uint64_t mlen = strtoull(t_mlen, NULL, 10);
            uint64_t flags = strtoull(t_flags, NULL, 10);
            size_t span = mlen < 128 ? 128 : (mlen > 4096 ? 4096 : (size_t)mlen);
            memset(man_pg, 0, 4096);
            uint8_t* m = hi ? man_pg + 4096 - span : man_pg;
            memcpy(m, hdr, 128);
            memset(pol_pg, 0x5A, 4096);
            uint8_t* p = hi ? pol_pg + 4096 - 128 : pol_pg;
            memcpy(p, pol, 128);
            int abi = 0;
            int64_t rc = call_checked(gate, (uint64_t)(uintptr_t)m, (uint64_t)(uintptr_t)p, mlen,
                                      flags, &abi);
            if (memcmp(m, hdr, 128) != 0) abi |= 4;
            calls++;
            if (hi) hi_calls++; else lo_calls++;
            if (abi) abi_errs++;
            printf("R %lld %d ", (long long)rc, abi);
            emit_hex(p, 128);
            fputc('\n', stdout);
            fflush(stdout);
        } else if (strcmp(cmd, "C") == 0) {
            char* t_op = strtok_r(NULL, " ", &save);
            char* t_tbl = strtok_r(NULL, " ", &save);
            char* t_io = strtok_r(NULL, " ", &save);
            uint8_t* t = hi ? tbl_pg + 2048 : tbl_pg;
            uint8_t* io = hi ? io_pg + 4096 - 64 : io_pg;
            memset(tbl_pg, 0x5A, 4096);
            memset(io_pg, 0x5A, 4096);
            if (!t_op || parse_hex(t_tbl, 2048, t) || parse_hex(t_io, 64, io)) {
                printf("E bad_cont_request\n"); fflush(stdout); continue;
            }
            int64_t op = strtoll(t_op, NULL, 10);
            int abi = 0;
            int64_t rc = call_checked(cont, (uint64_t)(uintptr_t)t, (uint64_t)(uintptr_t)io,
                                      (uint64_t)op, 0, &abi);
            calls++;
            if (hi) hi_calls++; else lo_calls++;
            if (abi) abi_errs++;
            printf("R %lld %d ", (long long)rc, abi);
            emit_hex(t, 2048);
            fputc(' ', stdout);
            emit_hex(io, 64);
            fputc('\n', stdout);
            fflush(stdout);
        } else if (strcmp(cmd, "B") == 0) {
            char* t_man = strtok_r(NULL, " ", &save);
            char* t_pol = strtok_r(NULL, " ", &save);
            uint8_t hdr[128], pol[128];
            if (parse_hex(t_man, 128, hdr) || parse_hex(t_pol, 128, pol)) {
                printf("E bad_bench_request\n"); fflush(stdout); continue;
            }
            int pinned = -1;
            cpu_set_t set;
            CPU_ZERO(&set);
            CPU_SET(2, &set);
            if (sched_setaffinity(0, sizeof(set), &set) == 0) pinned = 2;
            memcpy(man_pg, hdr, 128);
            memcpy(pol_pg, pol, 128);
            uint64_t m = (uint64_t)(uintptr_t)man_pg, p = (uint64_t)(uintptr_t)pol_pg;
            int64_t sink = 0;
            for (int i = 0; i < 20000; i++) sink |= gate(m, p, 128, 1);
            const uint64_t AI = 2000000ULL;
            double t0 = now_ns();
            for (uint64_t i = 0; i < AI; i++) sink |= gate(m, p, 128, 1);
            double admit_ns = (now_ns() - t0) / (double)AI;
            memset(tbl_pg, 0, 4096);
            memset(io_pg, 0, 4096);
            uint64_t tb = (uint64_t)(uintptr_t)tbl_pg, ib = (uint64_t)(uintptr_t)io_pg;
            const uint64_t CI = 500000ULL;
            int64_t csink = 0;
            double t1 = now_ns();
            for (uint64_t i = 0; i < CI; i++) {
                wr64(io_pg, 0, 7); wr64(io_pg, 8, 1); wr64(io_pg, 16, 9);
                wr64(io_pg, 24, i); wr64(io_pg, 32, 3);
                csink |= cont(tb, ib, 1, 0);
                wr64(io_pg, 0, 0); wr64(io_pg, 8, 9); wr64(io_pg, 16, 1);
                csink |= (cont(tb, ib, 2, 0) < 0) ? 1 : 0;
                wr64(tbl_pg, 64, 0);
            }
            double cont_pair_ns = (now_ns() - t1) / (double)CI;
            printf("{\"admit_ns\":%.3f,\"cont_pair_ns\":%.3f,\"pinned_cpu\":%d,\"admit_iters\":%llu,\"cont_iters\":%llu,\"admit_sink\":%lld,\"cont_sink\":%lld}\n",
                   admit_ns, cont_pair_ns, pinned, (unsigned long long)AI, (unsigned long long)CI,
                   (long long)sink, (long long)csink);
            fflush(stdout);
        } else if (strcmp(cmd, "S") == 0) {
            printf("{\"calls\":%llu,\"abi_errs\":%llu,\"hi_guard_calls\":%llu,\"lo_guard_calls\":%llu}\n",
                   (unsigned long long)calls, (unsigned long long)abi_errs,
                   (unsigned long long)hi_calls, (unsigned long long)lo_calls);
            fflush(stdout);
        } else {
            printf("E unknown_command\n");
            fflush(stdout);
        }
    }
    return abi_errs == 0 ? 0 : 1;
}
"#;

const WASM_EXECUTOR_JS: &str = r#"
import fs from 'node:fs';
import readline from 'node:readline';

function load(path, name) {
  const bytes = new Uint8Array(fs.readFileSync(path));
  if (!WebAssembly.validate(bytes)) throw new Error('WebAssembly.validate false: ' + path);
  const mod = new WebAssembly.Module(bytes);
  if (WebAssembly.Module.imports(mod).length !== 0) throw new Error('unexpected imports');
  const inst = new WebAssembly.Instance(mod, {});
  const fn = inst.exports[name];
  if (typeof fn !== 'function') throw new Error('missing export ' + name);
  return { fn, u8: new Uint8Array(inst.exports.memory.buffer) };
}

const gate = load(process.argv[1], 'agent_eval_admit');
const cont = load(process.argv[2], 'os_cont_suspend_exec');
const HEX = [];
for (let i = 0; i < 256; i++) HEX.push(i.toString(16).padStart(2, '0'));
function writeHex(u8, base, hex) {
  const n = hex.length >>> 1;
  for (let i = 0; i < n; i++) u8[base + i] = parseInt(hex.substr(i * 2, 2), 16);
}
function readHex(u8, base, len) {
  let s = '';
  for (let i = 0; i < len; i++) s += HEX[u8[base + i]];
  return s;
}
const contDv = new DataView(cont.u8.buffer);
function wr64(off, v) {
  contDv.setBigUint64(off, v, true);
}

const M_OFF = 0x1000, P_OFF = 0x3000, T_OFF = 0x1000, IO_OFF = 0x2000;
let calls = 0;
const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  const parts = line.split(' ');
  const cmd = parts[0];
  if (cmd === 'Q') break;
  if (cmd === 'G') {
    gate.u8.fill(0, M_OFF, M_OFF + 4096);
    gate.u8.fill(0x5a, P_OFF, P_OFF + 128);
    writeHex(gate.u8, M_OFF, parts[3]);
    writeHex(gate.u8, P_OFF, parts[4]);
    const rc = gate.fn(BigInt(M_OFF), BigInt(P_OFF),
      BigInt.asIntN(64, BigInt(parts[1])), BigInt.asIntN(64, BigInt(parts[2])));
    const abi = readHex(gate.u8, M_OFF, 128) === parts[3] ? 0 : 4;
    calls++;
    process.stdout.write(`R ${rc} ${abi} ${readHex(gate.u8, P_OFF, 128)}\n`);
  } else if (cmd === 'C') {
    writeHex(cont.u8, T_OFF, parts[2]);
    writeHex(cont.u8, IO_OFF, parts[3]);
    const rc = cont.fn(BigInt(T_OFF), BigInt(IO_OFF), BigInt.asIntN(64, BigInt(parts[1])), 0n);
    calls++;
    process.stdout.write(`R ${rc} 0 ${readHex(cont.u8, T_OFF, 2048)} ${readHex(cont.u8, IO_OFF, 64)}\n`);
  } else if (cmd === 'B') {
    writeHex(gate.u8, M_OFF, parts[1]);
    writeHex(gate.u8, P_OFF, parts[2]);
    const m = BigInt(M_OFF), p = BigInt(P_OFF);
    let sink = 0n;
    for (let i = 0; i < 20000; i++) sink |= gate.fn(m, p, 128n, 1n);
    const AI = 1000000;
    let t0 = performance.now();
    for (let i = 0; i < AI; i++) sink |= gate.fn(m, p, 128n, 1n);
    const admitNs = (performance.now() - t0) * 1e6 / AI;
    cont.u8.fill(0, T_OFF, T_OFF + 2048);
    const t = BigInt(T_OFF), io = BigInt(IO_OFF);
    const CI = 200000;
    let csink = 0n;
    t0 = performance.now();
    for (let i = 0; i < CI; i++) {
      wr64(IO_OFF, 7n); wr64(IO_OFF + 8, 1n); wr64(IO_OFF + 16, 9n);
      wr64(IO_OFF + 24, BigInt(i)); wr64(IO_OFF + 32, 3n);
      csink |= cont.fn(t, io, 1n, 0n);
      wr64(IO_OFF, 0n); wr64(IO_OFF + 8, 9n); wr64(IO_OFF + 16, 1n);
      csink |= (cont.fn(t, io, 2n, 0n) < 0n) ? 1n : 0n;
      wr64(T_OFF + 64, 0n);
    }
    const contPairNs = (performance.now() - t0) * 1e6 / CI;
    process.stdout.write(JSON.stringify({ admit_ns: admitNs, cont_pair_ns: contPairNs,
      admit_iters: AI, cont_iters: CI, admit_sink: sink.toString(), cont_sink: csink.toString() }) + '\n');
  } else if (cmd === 'S') {
    process.stdout.write(JSON.stringify({ calls, abi_errs: 0 }) + '\n');
  } else {
    process.stdout.write('E unknown_command\n');
  }
}
process.exit(0);
"#;

struct Executor {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    calls: u64,
}

impl Executor {
    fn spawn(mut cmd: Command) -> Self {
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn executor");
        let stdin = child.stdin.take().expect("stdin");
        let stdout = BufReader::new(child.stdout.take().expect("stdout"));
        Self {
            child,
            stdin,
            stdout,
            calls: 0,
        }
    }

    fn roundtrip(&mut self, line: &str) -> Result<String, PortFault> {
        let fault = |d: String| PortFault { detail: d };
        self.stdin
            .write_all(line.as_bytes())
            .and_then(|()| self.stdin.write_all(b"\n"))
            .and_then(|()| self.stdin.flush())
            .map_err(|e| fault(format!("write: {e}")))?;
        let mut resp = String::new();
        let n = self
            .stdout
            .read_line(&mut resp)
            .map_err(|e| fault(format!("read: {e}")))?;
        if n == 0 {
            return Err(fault(
                "executor closed stdout (crash / SIGSEGV?)".to_string(),
            ));
        }
        Ok(resp.trim_end().to_string())
    }

    fn json(&mut self, line: &str) -> serde_json::Value {
        let r = self.roundtrip(line).expect("executor json roundtrip");
        serde_json::from_str(&r).unwrap_or_else(|e| panic!("bad executor json `{r}`: {e}"))
    }

    fn quit(mut self) -> std::process::ExitStatus {
        let _ = self.stdin.write_all(b"Q\n");
        let _ = self.stdin.flush();
        drop(self.stdin);
        self.child.wait().expect("wait executor")
    }
}

/// Live two-target execution port (native x86-64 process + Bun wasm32 process).
struct LiveFabricPort {
    x86: Executor,
    wasm: Executor,
}

fn parse_r_prefix(resp: &str, want_fields: usize) -> Result<(i64, Vec<&str>), PortFault> {
    let fault = |d: String| PortFault { detail: d };
    let parts: Vec<&str> = resp.split(' ').collect();
    if parts.len() != want_fields || parts[0] != "R" {
        return Err(fault(format!(
            "bad executor response: {}",
            &resp[..resp.len().min(80)]
        )));
    }
    let rc: i64 = parts[1]
        .parse()
        .map_err(|e| fault(format!("rc parse: {e}")))?;
    if parts[2] != "0" {
        return Err(fault(format!("ABI / guard violation flag {}", parts[2])));
    }
    Ok((rc, parts))
}

impl LiveFabricPort {
    fn exec(&mut self, target: FabricTarget) -> &mut Executor {
        match target {
            FabricTarget::X86_64Native => &mut self.x86,
            FabricTarget::Wasm32Portable => &mut self.wasm,
        }
    }

    fn gate_raw(
        &mut self,
        target: FabricTarget,
        manifest: &[u8; GATE_MANIFEST_BYTES],
        policy: &mut [u8; GATE_POLICY_BYTES],
        mlen: u64,
        flags: u64,
    ) -> Result<i64, PortFault> {
        let line = format!(
            "G {mlen} {flags} {} {}",
            hex_encode(manifest),
            hex_encode(policy)
        );
        let ex = self.exec(target);
        let resp = ex.roundtrip(&line)?;
        ex.calls += 1;
        let (rc, parts) = parse_r_prefix(&resp, 4)?;
        hex_decode_into(parts[3], policy).map_err(|d| PortFault { detail: d })?;
        Ok(rc)
    }

    fn cont_raw(
        &mut self,
        target: FabricTarget,
        tbl: &mut [u8; CONT_TABLE_BYTES],
        io: &mut [u8; CONT_IO_BYTES],
        op: i64,
    ) -> Result<i64, PortFault> {
        let line = format!("C {op} {} {}", hex_encode(tbl), hex_encode(io));
        let ex = self.exec(target);
        let resp = ex.roundtrip(&line)?;
        ex.calls += 1;
        let (rc, parts) = parse_r_prefix(&resp, 5)?;
        hex_decode_into(parts[3], tbl).map_err(|d| PortFault { detail: d })?;
        hex_decode_into(parts[4], io).map_err(|d| PortFault { detail: d })?;
        Ok(rc)
    }
}

impl FabricExecPort for LiveFabricPort {
    fn run_gate(
        &mut self,
        target: FabricTarget,
        manifest: &[u8; GATE_MANIFEST_BYTES],
        policy: &mut [u8; GATE_POLICY_BYTES],
        manifest_len: u64,
        flags: u64,
    ) -> Result<i64, PortFault> {
        self.gate_raw(target, manifest, policy, manifest_len, flags)
    }

    fn run_cont(
        &mut self,
        target: FabricTarget,
        tbl: &mut [u8; CONT_TABLE_BYTES],
        io: &mut [u8; CONT_IO_BYTES],
        op: ContOp,
    ) -> Result<i64, PortFault> {
        self.cont_raw(target, tbl, io, op.code())
    }
}

fn start_live_port(gate: &CompiledKernel, cont: &CompiledKernel, out_dir: &Path) -> LiveFabricPort {
    let c_path = out_dir.join("fabric_x86_executor.c");
    let bin_path = out_dir.join("fabric_x86_executor");
    fs::write(&c_path, X86_EXECUTOR_C).expect("write executor C");
    let cc = resolve_cc();
    let cc_out = Command::new(&cc)
        .args(["-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile x86 executor");
    assert!(
        cc_out.status.success(),
        "{cc} failed compiling x86 executor:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let mut xcmd = Command::new(&bin_path);
    xcmd.arg(&gate.x86_path).arg(&cont.x86_path);
    let mut wcmd = Command::new(resolve_bun());
    wcmd.arg("-e")
        .arg(WASM_EXECUTOR_JS)
        .arg(&gate.wasm_path)
        .arg(&cont.wasm_path);
    LiveFabricPort {
        x86: Executor::spawn(xcmd),
        wasm: Executor::spawn(wcmd),
    }
}

// ----------------------------------------------------------------------------------------------
// Fabric fixtures
// ----------------------------------------------------------------------------------------------

fn x86_policy() -> TargetPolicy {
    let mut isa = ISA_X86_64_BASE | ISA_AVX2 | ISA_BMI1_BMI2;
    if host_has_avx512f() {
        isa |= ISA_AVX512F;
    }
    TargetPolicy {
        grant_rights: CAP_EVAL_PURE | CAP_READ_INPUT | CAP_WRITE_OUTPUT | CAP_CONT_TELEPORT,
        max_stack_bytes: 8192,
        max_mem_bytes: 1 << 20,
        max_fuel: 1 << 20,
        host_isa_mask: isa,
    }
}

fn wasm_policy() -> TargetPolicy {
    TargetPolicy {
        grant_rights: CAP_EVAL_PURE | CAP_READ_INPUT | CAP_WRITE_OUTPUT | CAP_CONT_TELEPORT,
        max_stack_bytes: 8192,
        max_mem_bytes: 1 << 20,
        max_fuel: 1 << 20,
        host_isa_mask: ISA_WASM32_V1,
    }
}

const SUSPEND_RIGHTS: u64 = CAP_EVAL_PURE | CAP_CONT_TELEPORT;

fn native_isa(t: FabricTarget) -> u64 {
    match t {
        FabricTarget::X86_64Native => ISA_X86_64_BASE,
        FabricTarget::Wasm32Portable => ISA_WASM32_V1,
    }
}

fn req_for<P: FabricExecPort>(
    r: &VerifiedFabricRunner<P>,
    t: FabricTarget,
    rights: u64,
) -> AdmissionRequest {
    AdmissionRequest::for_target(r.workload_capsule(), t, rights, native_isa(t))
}

fn other(t: FabricTarget) -> FabricTarget {
    match t {
        FabricTarget::X86_64Native => FabricTarget::Wasm32Portable,
        FabricTarget::Wasm32Portable => FabricTarget::X86_64Native,
    }
}

/// Independent closed-form oracle (NOT the library reference) for the resume result.
fn expected_resume(step: ContStep, s0: u64, s1: u64, reply: u64, generation: u64) -> i64 {
    let v = match step {
        ContStep::AfterIpc => s0.wrapping_add(reply) ^ s1,
        ContStep::AfterNvme => s0.wrapping_mul(31).wrapping_add(s1).wrapping_add(reply),
        ContStep::AfterTimer => (s0 ^ (s1 << 3)).wrapping_add(reply),
        ContStep::AfterMigrate => {
            (s0.wrapping_add(s1) ^ reply.wrapping_mul(17)).wrapping_add(generation)
        }
    };
    i64::from_le_bytes(v.to_le_bytes())
}

// ----------------------------------------------------------------------------------------------
// Fuzz corpora (direct x86-64 vs wasm32 vs reference, PROT_NONE guarded)
// ----------------------------------------------------------------------------------------------

fn fuzz_gate_case(rng: &mut XorShift, iter: u32) -> ([u8; 128], [u8; 128], u64, u64) {
    let (r0, r1, r2, r3) = (rng.next(), rng.next(), rng.next(), rng.next());
    let mut m = [0u8; 128];
    let mut p = [if iter & 1 == 1 { 0xCCu8 } else { 0x5A }; 128];
    let trailer = if r0 & 3 != 0 { 0 } else { r1 % 3969 };
    let total = 128 + trailer;
    wr64(&mut m, 0, GATE_MANIFEST_MAGIC);
    m[8..12].copy_from_slice(&1u32.to_le_bytes());
    m[12..16].copy_from_slice(&128u32.to_le_bytes());
    wr64(&mut m, 16, total);
    for (i, r) in [r0, r1, r2, r3].into_iter().enumerate() {
        wr64(&mut m, 32 + i * 8, r);
        wr64(&mut p, i * 8, r);
    }
    let grant = r0 | 1;
    let req_r = (r1 & grant) | 1;
    let max_stk = 1024 + (r2 & 0xFFFF);
    let max_mem = 4096 + (r3 & 0xF_FFFF);
    let max_fuel = 10_000 + (r0 & 0xF_FFFF);
    let host_isa = r1 | 1;
    let req_isa = (r2 & host_isa) | 1;
    let last_nonce = r3 >> 1;
    let nonce = last_nonce + 1 + (r0 & 0xFF);
    wr64(&mut m, 64, req_r);
    wr64(&mut m, 72, 1 + r0 % max_stk);
    wr64(&mut m, 80, 1 + r1 % max_mem);
    wr64(&mut m, 88, 1 + r2 % max_fuel);
    wr64(&mut m, 96, req_isa);
    wr64(&mut m, 104, nonce);
    wr64(&mut m, 112, trailer);
    wr64(&mut p, 32, grant);
    wr64(&mut p, 40, max_stk);
    wr64(&mut p, 48, max_mem);
    wr64(&mut p, 56, max_fuel);
    wr64(&mut p, 64, host_isa);
    wr64(&mut p, 72, 4096);
    wr64(&mut p, 80, 0);
    wr64(&mut p, 88, last_nonce);
    let mut mlen = total;
    let mut flags = r2 & 1;
    match iter % 15 {
        1 => mlen = r0 % 128,
        2 => mlen = 4097 + (r0 & 0xFFF),
        3 => wr64(&mut m, 0, GATE_MANIFEST_MAGIC ^ (1 << (r0 & 63))),
        4 => m[8..12].copy_from_slice(&(if r0 & 1 == 1 { 0u32 } else { 2u32 }).to_le_bytes()),
        5 => wr64(&mut m, 112, (u64::MAX - 127).wrapping_add(total)),
        6 => m[32 + usize::try_from(r0 & 31).expect("idx")] ^= 1 << (r1 & 7),
        7 => {
            wr64(&mut p, 32, grant & !(1 << 5));
            wr64(&mut m, 64, req_r | (1 << 5));
        }
        8 => wr64(&mut m, 72, max_stk + 1),
        9 => wr64(&mut m, 80, max_mem + 1),
        10 => wr64(&mut m, 88, max_fuel + 1),
        11 => {
            wr64(&mut p, 64, host_isa & !(1 << 3));
            wr64(&mut m, 96, req_isa | (1 << 3));
        }
        12 => wr64(&mut m, 104, last_nonce.wrapping_sub(r0 & 1)),
        13 => flags = 2 | (r0 & 0xFF),
        14 => {
            m[32 + usize::try_from(r0 & 31).expect("idx")] ^= 0x80;
            wr64(&mut m, 88, max_fuel + 7);
            wr64(&mut m, 104, last_nonce);
        }
        _ => {}
    }
    (m, p, mlen, flags)
}

struct FuzzCounts {
    gate_cases: u64,
    cont_cases: u64,
    allow: u64,
    deny: u64,
    cont_neg: u64,
}

fn run_cross_isa_fuzz(port: &mut LiveFabricPort, gate_iters: u32, cont_iters: u32) -> FuzzCounts {
    let mut rng = XorShift(0x9E37_79B9_7F4A_7C15);
    let mut counts = FuzzCounts {
        gate_cases: 0,
        cont_cases: 0,
        allow: 0,
        deny: 0,
        cont_neg: 0,
    };
    for iter in 0..gate_iters {
        let (m, p, mlen, flags) = fuzz_gate_case(&mut rng, iter);
        let mut p_ref = p;
        let rc_ref = reference::agent_eval_admit(&m, &mut p_ref, mlen, flags);
        for t in FabricTarget::ALL {
            let mut p_t = p;
            let rc = port
                .gate_raw(t, &m, &mut p_t, mlen, flags)
                .expect("live gate call");
            assert_eq!(
                rc,
                rc_ref,
                "gate fuzz rc divergence on {} iter {iter}",
                t.name()
            );
            assert_eq!(
                p_t,
                p_ref,
                "gate fuzz policy divergence on {} iter {iter}",
                t.name()
            );
        }
        counts.gate_cases += 1;
        if rc_ref == 0 {
            counts.allow += 1;
        } else {
            counts.deny += 1;
        }
    }

    let mut tbl = [0u8; CONT_TABLE_BYTES];
    for iter in 0..cont_iters {
        if iter % 64 == 0 {
            tbl = [0u8; CONT_TABLE_BYTES];
        }
        if iter % 37 == 11 {
            let s = usize::try_from(rng.next() % 16).expect("slot");
            let base = 64 + s * 64;
            wr64(&mut tbl, base, rng.next() % 4);
            wr64(&mut tbl, base + 8, rng.next() % 4);
            wr64(&mut tbl, base + 16, rng.next() % 6);
            for off in [24usize, 32, 40, 48, 56] {
                wr64(&mut tbl, base + off, rng.next());
            }
        }
        let sel = rng.next() % 11;
        let slot = rng.next() % 18;
        let s_base = 64 + usize::try_from((slot << 6) & 0x3C0).expect("off");
        let mut io = [0u8; CONT_IO_BYTES];
        for k in 0..8 {
            wr64(&mut io, k * 8, rng.next());
        }
        let op: i64 = match sel {
            0..=2 => {
                wr64(&mut io, 0, rng.next() % 4);
                wr64(&mut io, 8, rng.next() % 6);
                1
            }
            3..=5 => {
                wr64(&mut io, 0, slot);
                if !rng.next().is_multiple_of(4) {
                    wr64(&mut io, 8, rd64(&tbl, s_base + 24));
                }
                2
            }
            6 => {
                wr64(&mut io, 0, slot);
                if !rng.next().is_multiple_of(4) {
                    wr64(&mut io, 8, rd64(&tbl, s_base + 8));
                }
                3
            }
            7 | 8 => {
                wr64(&mut io, 0, slot);
                4
            }
            9 => [0i64, 5, -1, i64::MIN, 6][usize::try_from(rng.next() % 5).expect("i")],
            _ => {
                wr64(&mut io, 0, slot);
                2
            }
        };
        let mut t_ref = tbl;
        let mut io_ref = io;
        let rc_ref = reference::os_cont_suspend_exec(&mut t_ref, &mut io_ref, op);
        for t in FabricTarget::ALL {
            let mut tt = tbl;
            let mut it = io;
            let rc = port
                .cont_raw(t, &mut tt, &mut it, op)
                .expect("live cont call");
            assert_eq!(
                rc,
                rc_ref,
                "cont fuzz rc divergence on {} iter {iter} op {op}",
                t.name()
            );
            assert!(
                tt == t_ref,
                "cont fuzz table divergence on {} iter {iter}",
                t.name()
            );
            assert_eq!(
                it,
                io_ref,
                "cont fuzz io divergence on {} iter {iter}",
                t.name()
            );
        }
        if matches!(rc_ref, -2 | -30 | -64 | -65) {
            counts.cont_neg += 1;
        }
        counts.cont_cases += 1;
        tbl = t_ref;
    }
    counts
}

// ----------------------------------------------------------------------------------------------
// The live end-to-end test
// ----------------------------------------------------------------------------------------------

fn median_us(v: &mut [f64]) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).expect("finite"));
    v[v.len() / 2]
}

fn expect_err<T: std::fmt::Debug>(r: Result<T, FabricError>, what: &str) -> FabricError {
    match r {
        Ok(v) => panic!("{what}: expected fail-closed error, got Ok({v:?})"),
        Err(e) => e,
    }
}

#[test]
fn fabric_teleport_x86_wasm_linear_continuations_e2e() {
    let root = repo_root();
    let (out_dir, cleanup) = artifact_dir();

    // 1. Dual-compile both kernels from ONE canonical source each.
    let gate_k = compile_kernel(
        &root,
        "kernels/gatekeeper/agent_eval_admit.nssa",
        "agent_eval_admit",
        &out_dir,
    );
    let cont_k = compile_kernel(
        &root,
        "kernels/os/os_cont_suspend.nssa",
        "os_cont_suspend",
        &out_dir,
    );

    // 2. Bind capsules with honest trust labels; capsule-level negative controls.
    let gate_cap =
        FabricCapsule::bind(&gate_k.x86_input(), &gate_k.wasm_input()).expect("bind gate capsule");
    let cont_cap =
        FabricCapsule::bind(&cont_k.x86_input(), &cont_k.wasm_input()).expect("bind cont capsule");
    for cap in [&gate_cap, &cont_cap] {
        let w = cap.artifact(WASM);
        assert_eq!(
            w.verification_tier().canonical_name(),
            "T2_PORTABLE_BYTECODE"
        );
        assert!(w.host_wasm_jit_outside_lean_tcb());
        assert!(!cap.artifact(X86).host_wasm_jit_outside_lean_tcb());
    }
    let mut negatives: Vec<(&'static str, &'static str)> = Vec::new();
    let e = FabricCapsule::bind(&gate_k.x86_input(), &cont_k.wasm_input())
        .expect_err("cross-kernel bind");
    assert_eq!(e, FabricError::SsaMismatch);
    negatives.push(("capsule_cross_source_ssa_mismatch", e.name()));
    let mut lie = cont_k.wasm_input();
    lie.reported_host_wasm_jit_outside_lean_tcb = false;
    let e = FabricCapsule::bind(&cont_k.x86_input(), &lie).expect_err("jit lie");
    assert_eq!(e, FabricError::DishonestTrustLabel { target: WASM });
    negatives.push(("capsule_wasm_jit_inside_tcb_lie", e.name()));
    let mut lie = cont_k.x86_input();
    lie.reported_trust_label = "T1_NATIVE_BYTES";
    let e = FabricCapsule::bind(&lie, &cont_k.wasm_input()).expect_err("tier lie");
    assert_eq!(e, FabricError::DishonestTrustLabel { target: X86 });
    negatives.push(("capsule_x86_unproven_claims_t1", e.name()));
    let mut lie = cont_k.x86_input();
    lie.reported_raw_blake3_hex = &cont_k.wasm_raw_blake3;
    let e = FabricCapsule::bind(&lie, &cont_k.wasm_input()).expect_err("digest lie");
    assert_eq!(e, FabricError::ArtifactDigestMismatch { target: X86 });
    negatives.push(("capsule_artifact_digest_mismatch", e.name()));

    let secret = *blake3::hash(b"noble-fabric-teleport-e2e-session/v1").as_bytes();
    let e = VerifiedFabricRunner::new(FabricRunnerConfig {
        gate: cont_cap.clone(),
        workload: gate_cap.clone(),
        port: ReferenceFabricPort,
        session_secret: secret,
        x86_policy: x86_policy(),
        wasm_policy: wasm_policy(),
    })
    .expect_err("swapped kernels");
    assert_eq!(e, FabricError::WrongKernel);
    negatives.push(("runner_swapped_gate_and_workload", e.name()));

    // 3. Live targets + runner.
    let port = start_live_port(&gate_k, &cont_k, &out_dir);
    let mut runner = VerifiedFabricRunner::new(FabricRunnerConfig {
        gate: gate_cap.clone(),
        workload: cont_cap.clone(),
        port,
        session_secret: secret,
        x86_policy: x86_policy(),
        wasm_policy: wasm_policy(),
    })
    .expect("runner");

    // 4. Cross-ISA teleport parity: identical inputs via x86->wasm AND wasm->x86.
    let mut rng = XorShift(0xD1B5_4A32_D192_ED03);
    let mut parity_pairs = 0u64;
    let mut teleports = 0u64;
    let mut suspend_us: Vec<f64> = Vec::new();
    let mut resume_us: Vec<f64> = Vec::new();
    const PAIRS_PER_STEP: u64 = 48;
    for step in ContStep::ALL {
        for i in 0..PAIRS_PER_STEP {
            let sreq = SuspendRequest {
                owner_sip: 7 + (i % 5),
                step,
                cap_ticket: rng.next() | 1,
                state0: rng.next(),
                state1: rng.next(),
            };
            let reply = rng.next();
            let mut results = Vec::new();
            let mut pods = Vec::new();
            let mut checksums = Vec::new();
            for origin in FabricTarget::ALL {
                let dest = other(origin);
                let sr = req_for(&runner, origin, SUSPEND_RIGHTS);
                let t0 = Instant::now();
                let tok = runner.suspend(origin, &sr, &sreq).expect("suspend");
                suspend_us.push(t0.elapsed().as_secs_f64() * 1e6);
                assert_eq!(tok.origin_unverified(), Some(origin));
                let pod = tok.pod_bytes();
                let generation = rd64(&pod, 56);
                let rr = req_for(&runner, dest, CAP_EVAL_PURE);
                let t1 = Instant::now();
                let rec = runner
                    .teleport_resume(
                        tok,
                        dest,
                        &rr,
                        &ResumeRequest {
                            cap_ticket: sreq.cap_ticket,
                            reply_val: reply,
                        },
                    )
                    .expect("teleport resume");
                resume_us.push(t1.elapsed().as_secs_f64() * 1e6);
                assert_eq!(rec.origin, origin);
                assert_eq!(rec.dest, dest);
                assert_eq!(rec.src_checksum, rec.dest_checksum);
                assert_eq!(
                    rec.result,
                    expected_resume(step, sreq.state0, sreq.state1, reply, generation),
                    "closed-form oracle mismatch {origin:?}->{dest:?} {step:?}"
                );
                assert_eq!(rec.admission.effective_rights, CAP_EVAL_PURE);
                results.push(rec.result);
                pods.push(pod);
                checksums.push(rec.src_checksum);
                teleports += 1;
            }
            assert_eq!(
                results[0], results[1],
                "x86->wasm vs wasm->x86 result divergence"
            );
            assert_eq!(
                pods[0], pods[1],
                "x86 vs wasm suspended 64-byte POD divergence"
            );
            assert_eq!(
                checksums[0], checksums[1],
                "x86 vs wasm SERIALIZE_CHECK divergence"
            );
            parity_pairs += 1;
        }
    }
    assert_eq!(runner.outstanding_tokens(), 0);

    // 5. Fail-closed adversarial controls on live teleports.
    let mut tamper_rejections = 0u64;
    for origin in FabricTarget::ALL {
        let dest = other(origin);
        let sreq = SuspendRequest {
            owner_sip: 9,
            step: ContStep::AfterMigrate,
            cap_ticket: 0x5EED,
            state0: 42,
            state1: 100,
        };
        let sr = req_for(&runner, origin, SUSPEND_RIGHTS);
        let tok = runner
            .suspend(origin, &sr, &sreq)
            .expect("suspend for negatives");
        let wire = tok.to_wire();
        let good = ResumeRequest {
            cap_ticket: 0x5EED,
            reply_val: 7,
        };

        // (a) Every single-bit tamper of the sealed token (incl. all 512 bits of the 64-byte POD).
        for bit in 0..TOKEN_WIRE_BYTES * 8 {
            let mut bad = wire;
            bad[bit / 8] ^= 1 << (bit % 8);
            let e = expect_err(
                runner.teleport_resume(
                    LinearContinuationToken::from_wire(bad),
                    dest,
                    &req_for(&runner, dest, CAP_EVAL_PURE),
                    &good,
                ),
                "1-bit tamper",
            );
            assert_eq!(e.code(), E_FABRIC_CONTINUATION_TAMPER, "bit {bit}: {e}");
            tamper_rejections += 1;
        }
        negatives.push((
            "token_1bit_tamper_all_1408_bits",
            "E_FABRIC_CONTINUATION_TAMPER",
        ));

        // (b) Foreign session key (token sealed by another fabric session).
        let mut foreign = VerifiedFabricRunner::new(FabricRunnerConfig {
            gate: gate_cap.clone(),
            workload: cont_cap.clone(),
            port: ReferenceFabricPort,
            session_secret: [0x42; 32],
            x86_policy: x86_policy(),
            wasm_policy: wasm_policy(),
        })
        .expect("foreign runner");
        let freq = req_for(&foreign, dest, CAP_EVAL_PURE);
        let e = expect_err(
            foreign.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &freq, &good),
            "foreign key",
        );
        assert_eq!(e.code(), E_FABRIC_CONTINUATION_TAMPER);
        negatives.push(("token_foreign_session_key", e.name()));

        // (c) Capability escalation across teleport (dest grants WRITE_OUTPUT, token sealed without it).
        for extra in [CAP_WRITE_OUTPUT, CAP_NET_RAW, CAP_READ_INPUT] {
            let e = expect_err(
                runner.teleport_resume(
                    LinearContinuationToken::from_wire(wire),
                    dest,
                    &req_for(&runner, dest, CAP_EVAL_PURE | extra),
                    &good,
                ),
                "cap escalation",
            );
            assert_eq!(e.code(), E_FABRIC_CAP_ESCALATION, "{e}");
            negatives.push(("teleport_cap_escalation", e.name()));
        }

        // (d) Bad manifest digest: 1-bit flip and cross-target artifact digest.
        let mut rq = req_for(&runner, dest, CAP_EVAL_PURE);
        let mut d = *rq.artifact_blake3.as_bytes();
        d[17] ^= 0x10;
        rq.artifact_blake3 = Blake3Digest::from_bytes(d);
        let e = expect_err(
            runner.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &rq, &good),
            "bad digest",
        );
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: dest,
                denial: GateDenial::DigestMismatch
            }
        );
        negatives.push(("teleport_bad_manifest_digest_1bit", e.name()));
        let mut rq = req_for(&runner, dest, CAP_EVAL_PURE);
        rq.artifact_blake3 = runner.workload_capsule().artifact(origin).artifact_blake3();
        let e = expect_err(
            runner.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &rq, &good),
            "cross digest",
        );
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: dest,
                denial: GateDenial::DigestMismatch
            }
        );
        negatives.push(("teleport_cross_target_digest", e.name()));
        let mut rq = req_for(&runner, dest, CAP_EVAL_PURE);
        rq.artifact_blake3 = runner.gate_capsule().artifact(dest).artifact_blake3();
        let e = expect_err(
            runner.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &rq, &good),
            "gate digest",
        );
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: dest,
                denial: GateDenial::DigestMismatch
            }
        );
        negatives.push(("teleport_wrong_kernel_digest", e.name()));

        // (e) ISA mismatch on the destination.
        let mut rq = req_for(&runner, dest, CAP_EVAL_PURE);
        rq.required_isa = match dest {
            FabricTarget::Wasm32Portable => ISA_AVX512F,
            FabricTarget::X86_64Native => ISA_WASM32_V1,
        };
        let e = expect_err(
            runner.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &rq, &good),
            "isa",
        );
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: dest,
                denial: GateDenial::IsaMismatch
            }
        );
        negatives.push(("teleport_isa_mismatch", e.name()));

        // (f) Resource budgets.
        let mut rq = req_for(&runner, dest, CAP_EVAL_PURE);
        rq.req_fuel = (1 << 20) + 1;
        let e = expect_err(
            runner.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &rq, &good),
            "fuel",
        );
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: dest,
                denial: GateDenial::FuelExceeded
            }
        );
        negatives.push(("teleport_fuel_bomb", e.name()));
        let mut rq = req_for(&runner, dest, CAP_EVAL_PURE);
        rq.req_stack_bytes = 8193;
        let e = expect_err(
            runner.teleport_resume(LinearContinuationToken::from_wire(wire), dest, &rq, &good),
            "stack",
        );
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: dest,
                denial: GateDenial::StackExceeded
            }
        );
        negatives.push(("teleport_stack_exceeded", e.name()));

        // (g) Forged capability ticket: kernel denies with zero mutation, token stays live.
        let e = expect_err(
            runner.teleport_resume(
                LinearContinuationToken::from_wire(wire),
                dest,
                &req_for(&runner, dest, CAP_EVAL_PURE),
                &ResumeRequest {
                    cap_ticket: 0x5EEC,
                    reply_val: 7,
                },
            ),
            "forged ticket",
        );
        assert_eq!(e, FabricError::CapTicketDenied { target: dest });
        negatives.push(("teleport_forged_cap_ticket", e.name()));
        assert_eq!(
            runner.outstanding_tokens(),
            1,
            "denials must not burn the token"
        );

        // (h) The genuine single-use resume now succeeds...
        let generation = rd64(&tok.pod_bytes(), 56);
        let rec = runner
            .teleport_resume(tok, dest, &req_for(&runner, dest, CAP_EVAL_PURE), &good)
            .expect("genuine resume after negatives");
        assert_eq!(
            rec.result,
            expected_resume(ContStep::AfterMigrate, 42, 100, 7, generation)
        );

        // (i) ...and every replay (both targets) fails closed with -64.
        for t in FabricTarget::ALL {
            let e = expect_err(
                runner.teleport_resume(
                    LinearContinuationToken::from_wire(wire),
                    t,
                    &req_for(&runner, t, CAP_EVAL_PURE),
                    &good,
                ),
                "replay",
            );
            assert_eq!(e.code(), E_FABRIC_CONTINUATION_REPLAY);
            assert_eq!(
                e,
                FabricError::ContinuationReplay {
                    token_id: rec.token_id
                }
            );
            negatives.push(("teleport_double_resume_replay", e.name()));
        }

        // (j) Kernel-level linearity on the LIVE destination target: resuming the consumed slot
        //     directly returns -64 (ERR_CONT_ALREADY_CONSUMED) on BOTH ISAs.
        let mut io = [0u8; CONT_IO_BYTES];
        wr64(&mut io, 0, rec.dest_slot);
        wr64(&mut io, 8, 0x5EED);
        wr64(&mut io, 16, 7);
        for t in FabricTarget::ALL {
            let mut tbl = *runner.table(dest);
            let mut io_t = io;
            let rc = runner
                .port_mut()
                .cont_raw(t, &mut tbl, &mut io_t, 2)
                .expect("raw resume");
            assert_eq!(rc, -64, "kernel double-resume on {}", t.name());
            assert!(
                tbl == *runner.table(dest),
                "kernel double-resume must not mutate"
            );
            negatives.push((
                "kernel_double_resume_consumed_slot",
                "ERR_CONT_ALREADY_CONSUMED",
            ));
        }

        // (k) Admission on execution: ISA mismatch / bad digest on the SUSPEND side.
        let mut rq = req_for(&runner, origin, SUSPEND_RIGHTS);
        rq.required_isa = match origin {
            FabricTarget::Wasm32Portable => ISA_X86_64_BASE,
            FabricTarget::X86_64Native => ISA_WASM32_V1,
        };
        let e = expect_err(runner.suspend(origin, &rq, &sreq), "suspend isa");
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: origin,
                denial: GateDenial::IsaMismatch
            }
        );
        negatives.push(("suspend_isa_mismatch", e.name()));
        let mut rq = req_for(&runner, origin, SUSPEND_RIGHTS);
        rq.artifact_blake3 = Blake3Digest::from_bytes([0u8; 32]);
        let e = expect_err(runner.suspend(origin, &rq, &sreq), "suspend digest");
        assert_eq!(
            e,
            FabricError::AdmitDenied {
                target: origin,
                denial: GateDenial::DigestMismatch
            }
        );
        negatives.push(("suspend_bad_manifest_digest", e.name()));
        let e = expect_err(
            runner.suspend(
                origin,
                &req_for(&runner, origin, SUSPEND_RIGHTS | CAP_NET_RAW),
                &sreq,
            ),
            "suspend escalation",
        );
        assert_eq!(e.code(), E_FABRIC_CAP_ESCALATION);
        negatives.push(("suspend_cap_escalation", e.name()));
    }
    assert_eq!(runner.outstanding_tokens(), 0);

    // 6. >= 5,000 live PROT_NONE calls per target: direct x86-64 vs wasm32 vs reference fuzz.
    let fuzz = run_cross_isa_fuzz(runner.port_mut(), 3000, 3000);

    // 7. Native + wasm32 hot-path latency (self-hosted admission + suspend/resume pair).
    let bench_m = {
        let req = req_for(&runner, X86, CAP_EVAL_PURE);
        let mut m = [0u8; 128];
        wr64(&mut m, 0, GATE_MANIFEST_MAGIC);
        m[8..12].copy_from_slice(&1u32.to_le_bytes());
        m[12..16].copy_from_slice(&128u32.to_le_bytes());
        wr64(&mut m, 16, 128);
        m[32..64].copy_from_slice(req.artifact_blake3.as_bytes());
        wr64(&mut m, 64, CAP_EVAL_PURE);
        wr64(&mut m, 72, 512);
        wr64(&mut m, 80, 2048);
        wr64(&mut m, 88, 4096);
        wr64(&mut m, 96, ISA_X86_64_BASE);
        wr64(&mut m, 104, u64::MAX);
        m
    };
    let bench_p = {
        let mut p = [0u8; 128];
        p[0..32].copy_from_slice(&bench_m[32..64]);
        wr64(&mut p, 32, CAP_EVAL_PURE);
        wr64(&mut p, 40, 8192);
        wr64(&mut p, 48, 1 << 20);
        wr64(&mut p, 56, 1 << 20);
        wr64(&mut p, 64, ISA_X86_64_BASE | ISA_WASM32_V1);
        wr64(&mut p, 72, 128);
        p
    };
    let mut chk = bench_p;
    assert_eq!(
        reference::agent_eval_admit(&bench_m, &mut chk, 128, 1),
        0,
        "bench case must ALLOW"
    );
    let bline = format!("B {} {}", hex_encode(&bench_m), hex_encode(&bench_p));
    let xb = runner.port_mut().x86.json(&bline);
    let wb = runner.port_mut().wasm.json(&bline);
    assert_eq!(
        xb["admit_sink"].as_i64(),
        Some(0),
        "native bench admission must ALLOW every call"
    );
    assert_eq!(
        xb["cont_sink"].as_i64(),
        Some(0),
        "native bench suspend/resume must succeed"
    );
    assert_eq!(wb["admit_sink"].as_str(), Some("0"));
    assert_eq!(wb["cont_sink"].as_str(), Some("0"));

    // 8. Final live-executor accounting.
    let xs = runner.port_mut().x86.json("S");
    let x86_calls = xs["calls"].as_u64().expect("calls");
    let x86_abi = xs["abi_errs"].as_u64().expect("abi_errs");
    let hi_calls = xs["hi_guard_calls"].as_u64().expect("hi");
    let lo_calls = xs["lo_guard_calls"].as_u64().expect("lo");
    let ws = runner.port_mut().wasm.json("S");
    let wasm_calls = ws["calls"].as_u64().expect("wasm calls");
    let stats = runner.stats();
    assert!(
        x86_calls >= 5_000,
        "expected >= 5,000 live PROT_NONE x86-64 calls, got {x86_calls}"
    );
    assert!(
        wasm_calls >= 5_000,
        "expected >= 5,000 live wasm32 calls, got {wasm_calls}"
    );
    assert_eq!(
        x86_abi, 0,
        "callee-saved / poisoned-stack / manifest-mutation errors must be 0"
    );
    assert!(hi_calls > 0 && lo_calls > 0);

    let LiveFabricPort { x86, wasm } = runner.into_port();
    let x86_status = x86.quit();
    let wasm_status = wasm.quit();
    assert!(
        x86_status.success(),
        "x86-64 executor exit (SIGSEGV / ABI errors?): {x86_status:?}"
    );
    assert!(
        wasm_status.success(),
        "wasm32 executor exit: {wasm_status:?}"
    );

    if cleanup {
        let _ = fs::remove_dir_all(&out_dir);
    }

    let neg_total = u64::try_from(negatives.len()).expect("len") + tamper_rejections;
    eprintln!(
        "FABRIC_TELEPORT_E2E_PASSED gate_ssa={} cont_ssa={} gate_x86_bytes={} gate_wasm_bytes={} cont_x86_bytes={} cont_wasm_bytes={} \
         teleports={} parity_pairs={} shadow_parity_checks={} suspend_median_us={:.1} resume_median_us={:.1} \
         x86_admit_ns={:.3} x86_cont_pair_ns={:.3} pinned_cpu={} wasm_admit_ns={:.3} wasm_cont_pair_ns={:.3} \
         tamper_rejections={} named_negative_controls={} negative_total={} fail_closed_rejections={} \
         fuzz_gate_cases={} (allow={} deny={}) fuzz_cont_cases={} (neg={}) x86_prot_none_calls={} wasm_calls={} \
         abi_errs=0 sigsegv=0",
        gate_cap.ssa_blake3().to_hex(),
        cont_cap.ssa_blake3().to_hex(),
        gate_cap.artifact(X86).byte_len(),
        gate_cap.artifact(WASM).byte_len(),
        cont_cap.artifact(X86).byte_len(),
        cont_cap.artifact(WASM).byte_len(),
        teleports,
        parity_pairs,
        stats.shadow_parity_checks,
        median_us(&mut suspend_us),
        median_us(&mut resume_us),
        xb["admit_ns"].as_f64().expect("admit_ns"),
        xb["cont_pair_ns"].as_f64().expect("cont_pair_ns"),
        xb["pinned_cpu"].as_i64().expect("pinned"),
        wb["admit_ns"].as_f64().expect("wasm admit_ns"),
        wb["cont_pair_ns"].as_f64().expect("wasm cont_pair_ns"),
        tamper_rejections,
        negatives.len(),
        neg_total,
        stats.fail_closed_rejections,
        fuzz.gate_cases,
        fuzz.allow,
        fuzz.deny,
        fuzz.cont_cases,
        fuzz.cont_neg,
        x86_calls,
        wasm_calls,
    );
}
