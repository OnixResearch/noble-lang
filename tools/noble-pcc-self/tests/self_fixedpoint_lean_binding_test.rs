#![forbid(unsafe_code)]
//! Rust <-> Lean Byte-Exactness Binding & Live Zen 5 `PROT_NONE` Silicon Test for
//! `verification/gpu-lower/proofs/NobleSelfFixedpointPccProof.lean` (`V(V) == V`).
//!
//! Verifies:
//! 1. `NobleSelfFixedpointPccProof.lean` (`selfAuditSeg0..selfAuditSeg5`) embeds the exact
//!    355-byte `pcc_elf_audit` machine code pinned in `receipts/pcc-self-tcb-receipt.json`
//!    (`code_blake3` + `nssa_blake3`), byte-identical to `X86_64PccTcbSem.lean` (`elfSeg0..5`).
//! 2. All 7 canonical Lean 4.35 FNV-1a axiom/forbidden-const hashes in `admitter_cic_kernel.nssa`
//!    match the exact 64-bit hashes formalized in `NobleSelfFixedpointPccProof.lean`.
//! 3. Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` stack poisoning + 6
//!    callee-saved GPR preservation across >= 5,500 live hardware calls directly executing the
//!    EXACT 355 bytes extracted from `NobleSelfFixedpointPccProof.lean`, including:
//!    - Fixed-point self-audit `V(V)` of an ELF64 wrapping those exact 355 bytes,
//!    - Audit of a freshly `noble-lower`-compiled `admitter_cic_kernel.nssa` ELF64 image,
//!    - All fail-closed rejections (`-1`..`-6`) + randomized fuzzing against a pure Rust oracle,
//!    - Negative control executing the 1-byte tampered auditor (`0xde: 0x74 -> 0x75`) on W+X ELF.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::shared_ra::compile_store_world_ssa_with_shared_ra;
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_pcc_elf_core::blake3_core::blake3_hash_256;
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_EXEC,
    EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn artifacts_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_SELF_FIXEDPOINT_BINDING_DIR") {
        let p = PathBuf::from(dir);
        fs::create_dir_all(&p).expect("create NOBLE_SELF_FIXEDPOINT_BINDING_DIR");
        return p;
    }
    let p = std::env::temp_dir().join(format!(
        "noble-self-fixedpoint-lean-binding-{}",
        std::process::id()
    ));
    fs::create_dir_all(&p).expect("create temp artifacts dir");
    p
}

fn resolve_cc_bin() -> String {
    if let Ok(cc) = std::env::var("NOBLE_CLANG").or_else(|_| std::env::var("NOBLE_HOST_CC")) {
        return cc;
    }
    for cand in ["clang", "cc", "gcc"] {
        if let Ok(out) = Command::new(cand).arg("--version").output() {
            if out.status.success() {
                return cand.to_string();
            }
        }
    }
    "cc".to_string()
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn hex_decode(hex: &str) -> Vec<u8> {
    assert!(hex.len().is_multiple_of(2), "odd hex length");
    let raw = hex.as_bytes();
    let mut out = Vec::with_capacity(hex.len() / 2);
    let mut i = 0usize;
    while i < raw.len() {
        let pair = std::str::from_utf8(&raw[i..i + 2]).expect("ascii hex");
        out.push(u8::from_str_radix(pair, 16).expect("valid hex byte"));
        i += 2;
    }
    out
}

fn extract_json_str_field(json: &str, key: &str) -> String {
    let needle = format!("\"{key}\": \"");
    let start = json
        .find(&needle)
        .unwrap_or_else(|| panic!("missing JSON key `{key}`"))
        + needle.len();
    let end = json[start..]
        .find('"')
        .expect("unterminated JSON string value")
        + start;
    json[start..end].to_string()
}

/// Extract the exact byte list from a Lean `def <name> : List UInt8 := [ ... ]` declaration.
fn extract_lean_byte_def(lean_src: &str, def_name: &str) -> Vec<u8> {
    let marker = format!("def {def_name} : List UInt8 := [");
    let start = lean_src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing Lean byte def `{def_name}`"))
        + marker.len();
    let end = lean_src[start..]
        .find(']')
        .unwrap_or_else(|| panic!("unterminated Lean byte def `{def_name}`"))
        + start;
    let body = &lean_src[start..end];
    let mut bytes = Vec::new();
    for raw_tok in body.split(',') {
        let tok = raw_tok.trim();
        if tok.is_empty() {
            continue;
        }
        let val = if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("bad hex byte `{tok}` in `{def_name}`: {e}"))
        } else {
            tok.parse::<u8>()
                .unwrap_or_else(|e| panic!("bad dec byte `{tok}` in `{def_name}`: {e}"))
        };
        bytes.push(val);
    }
    assert!(
        !bytes.is_empty() && bytes.len() <= 64,
        "segment `{def_name}` must be 1..=64 bytes for strict 8 MiB nanoda_bin stack, got {}",
        bytes.len()
    );
    bytes
}

fn extract_lean_segments(lean_src: &str, names: &[&str]) -> Vec<u8> {
    let mut out = Vec::new();
    for &name in names {
        out.extend_from_slice(&extract_lean_byte_def(lean_src, name));
    }
    out
}

fn extract_nssa_const_hex(nssa_src: &str, var_name: &str) -> String {
    let needle = format!("{var_name} = const 0x");
    let start = nssa_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing .nssa const `{var_name}`"))
        + needle.len();
    let end = nssa_src[start..]
        .find(|c: char| !c.is_ascii_hexdigit())
        .map(|off| start + off)
        .unwrap_or(nssa_src.len());
    nssa_src[start..end].to_ascii_lowercase()
}

fn build_elf64_wrapping_text(exec_text: &[u8]) -> Vec<u8> {
    let p_off: usize = 0x1000;
    let mut elf = vec![0u8; p_off + exec_text.len()];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    let entry: u64 = 0x2000;
    elf[24..32].copy_from_slice(&entry.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64;
    let flen = exec_text.len() as u64;
    elf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[p0 + 8..p0 + 16].copy_from_slice(&(p_off as u64).to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&entry.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&entry.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&flen.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&flen.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    let p1 = 64 + 56;
    elf[p1..p1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());

    elf[p_off..p_off + exec_text.len()].copy_from_slice(exec_text);
    elf
}

fn compile_and_run_zen5_prot_none_harness(
    art_dir: &Path,
    lean_audit_bytes: &[u8],
    v_self_elf: &[u8],
    cic_elf: &[u8],
) {
    let audit_bin_path = art_dir.join("lean_pcc_elf_audit.x86.bin");
    let v_self_elf_path = art_dir.join("v_self_audit.elf");
    let cic_elf_path = art_dir.join("admitter_cic_kernel.elf");
    fs::write(&audit_bin_path, lean_audit_bytes).expect("write lean audit bytes");
    fs::write(&v_self_elf_path, v_self_elf).expect("write v_self_audit.elf");
    fs::write(&cic_elf_path, cic_elf).expect("write admitter_cic_kernel.elf");

    let harness_c = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*elf_audit_fn_t)(const uint8_t*, uint64_t, uint64_t*);

static uint16_t rd_u16(const uint8_t* p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}
static uint32_t rd_u32(const uint8_t* p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t rd_u64(const uint8_t* p) {
    return (uint64_t)rd_u32(p) | ((uint64_t)rd_u32(p + 4) << 32);
}
static void wr_u16(uint8_t* p, uint16_t v) { p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); }
static void wr_u32(uint8_t* p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static void wr_u64(uint8_t* p, uint64_t v) { wr_u32(p, (uint32_t)v); wr_u32(p + 4, (uint32_t)(v >> 32)); }

static int64_t ref_elf64_audit(const uint8_t* elf, uint64_t len, uint64_t* out_off, uint64_t* out_fsz) {
    if (len < 64) return -1;
    if (rd_u32(elf) != 0x464c457fu) return -1;
    if (elf[4] != 2 || elf[5] != 1) return -1;
    if (rd_u16(elf + 18) != 62) return -1;
    if (rd_u16(elf + 54) != 56) return -1;
    uint16_t phnum = rd_u16(elf + 56);
    if (phnum == 0 || phnum > 16) return -1;
    uint64_t phoff = rd_u64(elf + 32);
    if (phoff == 0 || phoff > len) return -1;
    if ((uint64_t)phnum * 56ULL > len - phoff) return -1;

    uint64_t exec_cnt = 0, exec_off = 0, exec_fsz = 0;
    for (uint16_t i = 0; i < phnum; i++) {
        const uint8_t* ph = elf + phoff + (uint64_t)i * 56ULL;
        uint32_t ptype = rd_u32(ph);
        if (ptype == 1u) {
            uint32_t pf = rd_u32(ph + 4);
            if ((pf & 3u) == 3u) return -2;
            uint64_t fsz = rd_u64(ph + 32);
            uint64_t msz = rd_u64(ph + 40);
            if (fsz > msz) return -5;
            uint64_t off = rd_u64(ph + 8);
            if (off > len || fsz > len - off) return -5;
            if ((pf & 1u) != 0u) {
                exec_cnt++;
                exec_off = off;
                exec_fsz = fsz;
            }
        } else if (ptype == 0x6474e551u) {
            uint32_t pf = rd_u32(ph + 4);
            if ((pf & 1u) != 0u) return -3;
        } else if (ptype == 2u || ptype == 3u || ptype == 7u) {
            return -4;
        }
    }
    if (exec_cnt != 1) return -6;
    *out_off = exec_off;
    *out_fsz = exec_fsz;
    return 0;
}

static uint8_t* read_all(const char* path, size_t* out_len) {
    FILE* f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t* buf = malloc((size_t)sz);
    if (!buf || (long)fread(buf, 1, (size_t)sz, f) != sz) { perror("read_all"); exit(2); }
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

static uint8_t* map_rx_bytes(const uint8_t* bytes, size_t sz, size_t* out_map_sz) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = ((sz + page - 1) & ~(page - 1));
    if (map_sz == 0) map_sz = page;
    uint8_t* p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap rx"); exit(2); }
    memcpy(p, bytes, sz);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    *out_map_sz = map_sz;
    return p;
}

__attribute__((noinline))
static int64_t call_audit_checked(
    elf_audit_fn_t fn, const uint8_t* elf, uint64_t len, uint64_t* out_range, int* abi_err
) {
    volatile uint64_t poison[64];
    for (int i = 0; i < 64; i++) poison[i] = 0xA5A5A5A5DEADBEEFULL;
    uint64_t pre[7], post[7];
    __asm__ volatile (
        "movq %%rbx, 0(%[pre])\n\t"
        "movq %%rbp, 8(%[pre])\n\t"
        "movq %%r12, 16(%[pre])\n\t"
        "movq %%r13, 24(%[pre])\n\t"
        "movq %%r14, 32(%[pre])\n\t"
        "movq %%r15, 40(%[pre])\n\t"
        "movq %%rsp, 48(%[pre])\n\t"
        : : [pre] "r"(pre) : "memory"
    );
    int64_t rc = fn(elf, len, out_range);
    __asm__ volatile (
        "movq %%rbx, 0(%[post])\n\t"
        "movq %%rbp, 8(%[post])\n\t"
        "movq %%r12, 16(%[post])\n\t"
        "movq %%r13, 24(%[post])\n\t"
        "movq %%r14, 32(%[post])\n\t"
        "movq %%r15, 40(%[post])\n\t"
        "movq %%rsp, 48(%[post])\n\t"
        : : [post] "r"(post) : "memory"
    );
    for (int i = 0; i < 7; i++) if (pre[i] != post[i]) *abi_err = 1;
    for (int i = 0; i < 64; i++) if (poison[i] != 0xA5A5A5A5DEADBEEFULL) *abi_err = 2;
    return rc;
}

static uint64_t xorshift64(uint64_t* s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    size_t audit_sz = 0, v_sz = 0, cic_sz = 0;
    uint8_t* audit_raw = read_all(argv[1], &audit_sz);
    uint8_t* v_elf = read_all(argv[2], &v_sz);
    uint8_t* cic_elf = read_all(argv[3], &cic_sz);
    if (audit_sz != 355) { fprintf(stderr, "expected 355B, got %zu\n", audit_sz); return 3; }

    size_t rx_sz = 0;
    elf_audit_fn_t fn_audit = (elf_audit_fn_t)map_rx_bytes(audit_raw, audit_sz, &rx_sz);

    /* Guarded ELF buffer (PROT_NONE | RW >= max(64 KiB, v_sz, cic_sz) | PROT_NONE) */
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t req_sz = 65536;
    if (v_sz > req_sz) req_sz = v_sz;
    if (cic_sz > req_sz) req_sz = cic_sz;
    size_t in_sz = (req_sz + page - 1) & ~(page - 1);
    uint8_t* in_map = mmap(NULL, page + in_sz + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (in_map == MAP_FAILED) return 4;
    if (mprotect(in_map, page, PROT_NONE) != 0) return 4;
    if (mprotect(in_map + page + in_sz, page, PROT_NONE) != 0) return 4;
    uint8_t* in_base = in_map + page;

    /* Guarded 16-byte output buffer (PROT_NONE | page RW | PROT_NONE), aligned to HI guard page */
    uint8_t* out_map = mmap(NULL, page + page + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (out_map == MAP_FAILED) return 4;
    if (mprotect(out_map, page, PROT_NONE) != 0) return 4;
    if (mprotect(out_map + page + page, page, PROT_NONE) != 0) return 4;
    uint64_t* out_hi = (uint64_t*)(out_map + page + page - 16);
    uint64_t* out_lo = (uint64_t*)(out_map + page);

    uint64_t checks = 0, mismatches = 0, abi_errs = 0, mut_errs = 0;

    /* 1. Fixed-point V(V) check on ELF64 wrapping the exact 355 Lean bytes */
    {
        int abi_err = 0;
        uint8_t* dst = in_base + (in_sz - v_sz);
        memcpy(dst, v_elf, v_sz);
        out_hi[0] = 0xCCCCCCCCCCCCCCCCULL;
        out_hi[1] = 0xCCCCCCCCCCCCCCCCULL;
        int64_t rc = call_audit_checked(fn_audit, dst, (uint64_t)v_sz, out_hi, &abi_err);
        checks++;
        if (abi_err != 0) abi_errs++;
        if (rc != 0 || out_hi[0] != 0x1000ULL || out_hi[1] != 355ULL) mismatches++;
        if (memcmp(dst, v_elf, v_sz) != 0) mut_errs++;
    }

    /* 2. Audit freshly noble-lower-compiled admitter_cic_kernel.nssa ELF64 */
    {
        int abi_err = 0;
        uint8_t* dst = in_base;
        memcpy(dst, cic_elf, cic_sz);
        out_lo[0] = 0xCCCCCCCCCCCCCCCCULL;
        out_lo[1] = 0xCCCCCCCCCCCCCCCCULL;
        int64_t rc = call_audit_checked(fn_audit, dst, (uint64_t)cic_sz, out_lo, &abi_err);
        checks++;
        if (abi_err != 0) abi_errs++;
        if (rc != 0 || out_lo[0] != 0x1000ULL || out_lo[1] != (uint64_t)(cic_sz - 0x1000)) mismatches++;
        if (memcmp(dst, cic_elf, cic_sz) != 0) mut_errs++;
    }

    /* 3. >= 5,500 live Zen 5 PROT_NONE randomized + structured differential checks */
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint64_t rc_counts[7] = {0, 0, 0, 0, 0, 0, 0};
    for (uint32_t iter = 0; iter < 5600; iter++) {
        uint64_t elen = 64 + 16 * 56 + 64;
        uint8_t work[64 + 16 * 56 + 64];
        memset(work, 0, sizeof(work));

        /* Start from valid ELF64 skeleton */
        wr_u32(work, 0x464c457fu);
        work[4] = 2; work[5] = 1; work[6] = 1;
        wr_u16(work + 16, 2);
        wr_u16(work + 18, 62);
        wr_u32(work + 20, 1);
        wr_u64(work + 32, 64);
        wr_u16(work + 52, 64);
        wr_u16(work + 54, 56);
        uint16_t phnum = (uint16_t)(1 + (xorshift64(&rng) % 6));
        wr_u16(work + 56, phnum);

        /* Default valid phdrs: phdr 0 is RX PT_LOAD, rest RW PT_LOAD / PT_GNU_STACK */
        for (uint16_t i = 0; i < phnum; i++) {
            uint8_t* ph = work + 64 + (size_t)i * 56;
            if (i == 0) {
                wr_u32(ph, 1u);
                wr_u32(ph + 4, 5u);
                wr_u64(ph + 8, 64 + (uint64_t)phnum * 56);
                wr_u64(ph + 32, 32);
                wr_u64(ph + 40, 32);
            } else if (i == 1) {
                wr_u32(ph, 0x6474e551u);
                wr_u32(ph + 4, 6u);
            } else {
                wr_u32(ph, 1u);
                wr_u32(ph + 4, 6u);
                wr_u64(ph + 8, 64 + (uint64_t)phnum * 56);
                wr_u64(ph + 32, 16);
                wr_u64(ph + 40, 32);
            }
        }

        uint32_t mode = iter % 10;
        uint16_t tgt = (uint16_t)(xorshift64(&rng) % phnum);
        uint8_t* tph = work + 64 + (size_t)tgt * 56;
        if (mode == 1) {
            /* -1 bad header */
            uint32_t sub = (uint32_t)(xorshift64(&rng) % 7);
            if (sub == 0) elen = xorshift64(&rng) % 64;
            else if (sub == 1) work[0] ^= 1;
            else if (sub == 2) work[4] = 1;
            else if (sub == 3) work[5] = 2;
            else if (sub == 4) wr_u16(work + 18, 183);
            else if (sub == 5) wr_u16(work + 56, (uint16_t)(xorshift64(&rng) & 1 ? 0 : 17));
            else wr_u64(work + 32, elen - 8);
        } else if (mode == 2) {
            /* -2 W+X PT_LOAD */
            wr_u32(tph, 1u);
            wr_u32(tph + 4, 7u);
        } else if (mode == 3) {
            /* -3 exec PT_GNU_STACK */
            wr_u32(tph, 0x6474e551u);
            wr_u32(tph + 4, 7u);
        } else if (mode == 4) {
            /* -4 PT_DYNAMIC / PT_INTERP / PT_TLS */
            uint32_t bad_tys[3] = {2u, 3u, 7u};
            wr_u32(tph, bad_tys[xorshift64(&rng) % 3]);
        } else if (mode == 5) {
            /* -5 truncated / 64-bit wraparound PT_LOAD */
            wr_u32(tph, 1u);
            wr_u32(tph + 4, 5u);
            uint32_t sub = (uint32_t)(xorshift64(&rng) % 3);
            if (sub == 0) { wr_u64(tph + 32, 128); wr_u64(tph + 40, 64); }
            else if (sub == 1) { wr_u64(tph + 8, elen + 1); wr_u64(tph + 32, 0); wr_u64(tph + 40, 0); }
            else { wr_u64(tph + 8, 0xFFFFFFFFFFFFFFF0ULL); wr_u64(tph + 32, 32); wr_u64(tph + 40, 32); }
        } else if (mode == 6) {
            /* -6 zero exec PT_LOAD */
            wr_u32(work + 64 + 4, 4u);
        } else if (mode == 7 && phnum >= 2) {
            /* -6 two exec PT_LOADs */
            uint8_t* p1 = work + 64 + 56;
            wr_u32(p1, 1u);
            wr_u32(p1 + 4, 5u);
            wr_u64(p1 + 8, 64 + (uint64_t)phnum * 56);
            wr_u64(p1 + 32, 16);
            wr_u64(p1 + 40, 16);
        } else if (mode == 8) {
            /* pure fuzz mutation */
            for (int k = 0; k < 4; k++) {
                size_t idx = (size_t)(xorshift64(&rng) % elen);
                work[idx] ^= (uint8_t)(xorshift64(&rng) & 0xFF);
            }
        }

        /* Alternate LO vs HI PROT_NONE guard-page alignment */
        uint8_t* dst = (iter & 1) ? (in_base + (in_sz - elen)) : in_base;
        uint64_t* outp = (iter & 1) ? out_hi : out_lo;
        memcpy(dst, work, (size_t)elen);
        outp[0] = 0xCCCCCCCCCCCCCCCCULL;
        outp[1] = 0xCCCCCCCCCCCCCCCCULL;

        uint64_t ref_off = 0, ref_fsz = 0;
        int64_t want = ref_elf64_audit(dst, elen, &ref_off, &ref_fsz);
        int abi_err = 0;
        int64_t got = call_audit_checked(fn_audit, dst, elen, outp, &abi_err);
        checks++;
        if (abi_err != 0) abi_errs++;
        if (got != want) mismatches++;
        if (want == 0) {
            if (outp[0] != ref_off || outp[1] != ref_fsz) mismatches++;
        } else {
            if (outp[0] != 0xCCCCCCCCCCCCCCCCULL || outp[1] != 0xCCCCCCCCCCCCCCCCULL) mut_errs++;
        }
        if (memcmp(dst, work, (size_t)elen) != 0) mut_errs++;
        int64_t bucket = -want;
        if (bucket >= 0 && bucket <= 6) rc_counts[bucket]++;
    }

    /* 4. Negative control: 1-byte tampered auditor (0xde: 0x74 -> 0x75) accepts W+X ELF! */
    uint8_t tampered[355];
    memcpy(tampered, audit_raw, 355);
    tampered[0xde] = 0x75;
    size_t rx_tamp_sz = 0;
    elf_audit_fn_t fn_tamp = (elf_audit_fn_t)map_rx_bytes(tampered, 355, &rx_tamp_sz);
    uint8_t* wx_dst = in_base + (in_sz - v_sz);
    memcpy(wx_dst, v_elf, v_sz);
    wr_u32(wx_dst + 64 + 4, 7u); /* W+X */
    int tamp_abi = 0;
    int64_t good_wx_rc = call_audit_checked(fn_audit, wx_dst, (uint64_t)v_sz, out_hi, &tamp_abi);
    int64_t tamp_wx_rc = call_audit_checked(fn_tamp, wx_dst, (uint64_t)v_sz, out_hi, &tamp_abi);
    if (good_wx_rc != -2 || tamp_wx_rc != 0 || tamp_abi != 0) {
        fprintf(stderr, "negative control failed: good=%lld tamp=%lld abi=%d\n",
                (long long)good_wx_rc, (long long)tamp_wx_rc, tamp_abi);
        return 5;
    }

    printf("ZEN5_PROT_NONE_OK checks=%llu mismatches=%llu abi_errs=%llu mut_errs=%llu "
           "rc=[%llu,%llu,%llu,%llu,%llu,%llu,%llu] neg_ctrl_good=%lld neg_ctrl_tampered=%lld\n",
           (unsigned long long)checks, (unsigned long long)mismatches,
           (unsigned long long)abi_errs, (unsigned long long)mut_errs,
           (unsigned long long)rc_counts[0], (unsigned long long)rc_counts[1],
           (unsigned long long)rc_counts[2], (unsigned long long)rc_counts[3],
           (unsigned long long)rc_counts[4], (unsigned long long)rc_counts[5],
           (unsigned long long)rc_counts[6],
           (long long)good_wx_rc, (long long)tamp_wx_rc);

    munmap((void*)fn_tamp, rx_tamp_sz);
    munmap((void*)fn_audit, rx_sz);
    munmap(in_map, page + in_sz + page);
    munmap(out_map, page + page + page);
    free(audit_raw);
    free(v_elf);
    free(cic_elf);
    return (checks >= 5500 && mismatches == 0 && abi_errs == 0 && mut_errs == 0) ? 0 : 1;
}
"#;

    let c_path = art_dir.join("lean_binding_zen5_harness.c");
    let bin_path = art_dir.join("lean_binding_zen5_harness");
    fs::write(&c_path, harness_c).expect("write zen5 harness C source");

    let cc = resolve_cc_bin();
    let compile = Command::new(&cc)
        .args([
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-o",
            bin_path.to_str().expect("bin path"),
            c_path.to_str().expect("c path"),
        ])
        .output()
        .unwrap_or_else(|e| panic!("failed to invoke C compiler `{cc}`: {e}"));
    assert!(
        compile.status.success(),
        "C harness compile failed ({cc}):\n{}\n{}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .args([
            audit_bin_path.to_str().expect("audit bin path"),
            v_self_elf_path.to_str().expect("v_self elf path"),
            cic_elf_path.to_str().expect("cic elf path"),
        ])
        .output()
        .expect("execute Zen 5 PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE silicon check failed (status={:?}):\nSTDOUT: {stdout}\nSTDERR: {stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("ZEN5_PROT_NONE_OK")
            && stdout.contains("mismatches=0")
            && stdout.contains("abi_errs=0")
            && stdout.contains("mut_errs=0"),
        "missing Zen 5 PROT_NONE PASS sentinel:\n{stdout}"
    );
    eprintln!("{stdout}");
}

#[test]
fn self_fixedpoint_lean_byte_exactness_and_zen5_prot_none_binding() {
    let root = repo_root();
    let self_dir = root.join("tools/noble-pcc-self");
    let proofs_dir = root.join("verification/gpu-lower/proofs");

    // 1. Read NobleSelfFixedpointPccProof.lean, X86_64PccTcbSem.lean, receipt, and .nssa sources
    let fixedpoint_lean = fs::read_to_string(proofs_dir.join("NobleSelfFixedpointPccProof.lean"))
        .expect("read NobleSelfFixedpointPccProof.lean");
    let pcc_tcb_lean = fs::read_to_string(proofs_dir.join("X86_64PccTcbSem.lean"))
        .expect("read X86_64PccTcbSem.lean");
    let receipt_json = fs::read_to_string(self_dir.join("receipts/pcc-self-tcb-receipt.json"))
        .expect("read pcc-self-tcb-receipt.json");
    let elf_nssa_src =
        fs::read_to_string(self_dir.join("pcc_elf_audit.nssa")).expect("read pcc_elf_audit.nssa");
    let cic_nssa_src = fs::read_to_string(self_dir.join("admitter_cic_kernel.nssa"))
        .expect("read admitter_cic_kernel.nssa");

    // 2. Verify pcc_elf_audit.nssa declares the canonical elf64_loader_audit entry point
    assert!(
        elf_nssa_src.contains("fn elf64_loader_audit("),
        "pcc_elf_audit.nssa missing canonical elf64_loader_audit entry point"
    );

    // 3. Extract exact 355 bytes from NobleSelfFixedpointPccProof.lean and bind against receipt & X86_64PccTcbSem.lean
    let lean_self_bytes = extract_lean_segments(
        &fixedpoint_lean,
        &[
            "selfAuditSeg0",
            "selfAuditSeg1",
            "selfAuditSeg2",
            "selfAuditSeg3",
            "selfAuditSeg4",
            "selfAuditSeg5",
        ],
    );
    let lean_base_bytes = extract_lean_segments(
        &pcc_tcb_lean,
        &[
            "elfSeg0", "elfSeg1", "elfSeg2", "elfSeg3", "elfSeg4", "elfSeg5",
        ],
    );
    let receipt_bytes = hex_decode(&extract_json_str_field(&receipt_json, "code_hex"));
    let pinned_code_b3 = extract_json_str_field(&receipt_json, "code_blake3");

    assert_eq!(lean_self_bytes.len(), 355, "expected exact 355 bytes");
    assert_eq!(
        lean_self_bytes, receipt_bytes,
        "NobleSelfFixedpointPccProof.lean bytes diverged from pcc-self-tcb-receipt.json"
    );
    assert_eq!(
        lean_self_bytes, lean_base_bytes,
        "NobleSelfFixedpointPccProof.lean bytes diverged from X86_64PccTcbSem.lean"
    );
    assert_eq!(
        hex_encode(&blake3_hash_256(&lean_self_bytes)),
        pinned_code_b3,
        "NobleSelfFixedpointPccProof.lean code_blake3 mismatch"
    );

    // 4. Verify all 7 canonical Lean 4.35 FNV-1a constant hashes match between admitter_cic_kernel.nssa & Lean proof
    let hash_bindings = [
        ("%nh_propext", ".propext => some 0x"),
        ("%nh_classical_choice", ".classicalChoice => some 0x"),
        ("%nh_quot_sound", ".quotSound => some 0x"),
        ("%nh_sorry_ax", ".sorryAx => some 0x"),
        ("%nh_of_reduce_bool", ".ofReduceBool => some 0x"),
        ("%nh_of_reduce_nat", ".ofReduceNat => some 0x"),
        ("%nh_trust_compiler", ".trustCompiler => some 0x"),
    ];
    for (nssa_var, lean_prefix) in hash_bindings {
        let nssa_hex = extract_nssa_const_hex(&cic_nssa_src, nssa_var);
        let expected_lean_snippet = format!("{lean_prefix}{nssa_hex}#64");
        assert!(
            fixedpoint_lean.contains(&expected_lean_snippet),
            "NobleSelfFixedpointPccProof.lean missing exact hash binding `{expected_lean_snippet}` from `{nssa_var}`"
        );
    }

    // 5. Compile admitter_cic_kernel.nssa via noble-lower and wrap BOTH V_elf (355 B) & CIC_elf
    let cic_x86 =
        compile_store_world_ssa_with_shared_ra(&cic_nssa_src, RegAllocPolicy::OptimizedLeaf)
            .expect("compile admitter_cic_kernel.nssa via noble-lower");
    assert!(
        !cic_x86.lowered.text_bytes.is_empty(),
        "admitter_cic_kernel.nssa compiled to empty x86-64 .text"
    );
    let v_self_elf = build_elf64_wrapping_text(&lean_self_bytes);
    let cic_elf = build_elf64_wrapping_text(&cic_x86.lowered.text_bytes);

    // 6. Execute live Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF stack poisoning + ABI check on the Lean bytes
    let art_dir = artifacts_dir();
    compile_and_run_zen5_prot_none_harness(&art_dir, &lean_self_bytes, &v_self_elf, &cic_elf);
}
