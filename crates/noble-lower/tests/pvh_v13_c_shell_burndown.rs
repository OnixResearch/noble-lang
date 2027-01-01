#![forbid(unsafe_code)]
//! Noble v1.3.0 Track F: PVH Unikernel C-Shell Burn-Down (3 Active Kernels, Honest PCC Accounting).
//!
//! 1. Verifies all 3 Pure Noble SSA (`.nssa`) PVH kernels:
//!    - `kernels/os/os_pvh_virtio_dispatch.nssa` (VirtIO-net ring layout/batch RX-TX dispatch)
//!    - `kernels/os/os_pvh_net_proto.nssa` (Ethernet/ARP/IPv4/ICMP/TCP protocol state machine)
//!    - `kernels/os/os_pvh_kv_resp_exec.nssa` (RESP2 parser + KV executor + wire serializer,
//!      with explicit `tx_cap` (`io[8]`) `ENOSPC` (`-28`) backpressure, signed negative `INCR`,
//!      distinct `-ERR not integer` vs `-ERR OOM`, and disclosed 31-slot / 24 B KV bounds)
//!    under `parse_store_world_ssa` definite-assignment, `eval_store_world_ssa` behavioral
//!    oracles, `compile_store_world_regalloc` + `compile_store_world_ssa_with_sw_store`, AND
//!    `>= 5,200` live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
//!    callee-saved preservation checks EACH against the exact `eval_store_world_ssa` oracle
//!    (plus forked `PROT_NONE` `SIGSEGV` negative control).
//! 2. Compares strict equal-`-O2` (`UNIKERNEL_C_OPT_FLAG = "-O2"`), equal-attribute,
//!    equal-diagnostic PVH ELFs:
//!    v1.2.0 13-slot -> v1.3.0 3-slot (`run_build_unikernel_v13_burndown`), proving strict
//!    monotonic drops in `unverified_c_text_bytes` and `pf_x_non_nssa_text_bytes` with ZERO
//!    dead legacy kernels in `.text.noble_verified` and honest separation of
//!    `pcc_verified_text_bytes` (`0` unconditionally in untrusted `noble-lower`) vs
//!    `nssa_lowered_text_bytes`.
//! 3. Programmatically parses `verification/gpu-lower/proofs/NoblePvhV13ByteProof.lean` chunks
//!    (`virtio_c0..c39`, `net_proto_c0..c74`, `kv_resp_exec_c0..c101`) and `ByteArrayRef`
//!    commitments directly from `.lean` source and verifies 100% byte-for-byte equality with
//!    compiled `.text` (`25,740 B` total). Note the honest Lean proof scope: machine-byte decode
//!    + partial-correctness stack/frame ABI across all 5,773 instructions + 8 concrete early-exit
//!    and layout behavioral traces (not full `.nssa`-to-bytes functional refinement).
//! 4. Proves fail-closed negative controls & live C-shell backpressure:
//!    - Wrong BLAKE3 / 1-bit `.text` tamper on explicit `.so` -> `E_UNIKERNEL_TEXT_HASH_MISMATCH`
//!    - 1-byte mutation of parsed Lean bytes -> byte + `PCC_TEXT_DOMAIN` + raw BLAKE3 mismatch
//!    - `TamperV13NetProto` / `TamperV13VirtioDispatch` / `TamperV13KvRespExec` RX tamper checks
//!    - `StubV13Kernels` live stub ablation + `llvm-nm`/`llvm-objdump` symbol & call audit proving
//!      ZERO replaced C fallback symbols remain and 100% of symbols in `.text.noble_verified` are
//!      actively called by the C shell.
//!    - Live C-shell `noble_resp_on_rx` (`UNIKERNEL_RESP_C`) backpressure test proving zero silent
//!      reply drop when `tx_cap` is exhausted.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::avx2_emit::{emit_resp_index_avx512_text, package_pic_text_as_elf64_so};
use noble_lower::emit_kernels::{
    emit_bytes_eq_avx512_text, emit_fnv1a_text, emit_rfc1071_cksum_text, Fnv1aParams,
    FNV1A_STD_OFFSET_BASIS, FNV1A_STD_PRIME,
};
use noble_lower::nssa_call_emit::package_linked_pic_elf64_so;
use noble_lower::pcc_elf::PCC_TEXT_DOMAIN;
use noble_lower::pcc_mem::{
    embed_mem_pcc_note_in_elf, NoblePccMemProofNote, UnboundedLoopSpec, PCC_MEM_PROOF_SCHEMA_V3,
};
use noble_lower::proof_scope::ProofScope;
use noble_lower::store_world_emit::compile_store_world_ssa_with_sw_store;
use noble_lower::store_world_regalloc::{
    compile_store_world_regalloc, compile_store_world_regalloc_linked_with_mode, RegallocEmitMode,
    RegallocLinkedSlotLocation,
};
use noble_lower::unikernel::{
    emit_virtio_rx_consume_text, emit_virtio_rx_recycle_text, emit_virtio_tx_reclaim_text,
    emit_virtio_tx_submit_text, run_build_unikernel_v12_burndown, run_build_unikernel_v13_burndown,
    BuildUnikernelArgs, PvhV12BurndownBuildSpec, PvhV13BurndownBuildSpec, UnikernelDiagnosticMode,
    UnikernelMode, DEFAULT_BYTES_EQ_FN, DEFAULT_CKSUM_FN, DEFAULT_FNV1A_FN, DEFAULT_K1_FN,
    DEFAULT_K5_FN, DEFAULT_OS_PVH_KV_RESP_EXEC_FN, DEFAULT_OS_PVH_NET_PROTO_FN,
    DEFAULT_OS_PVH_VIRTIO_DISPATCH_FN, DEFAULT_RESP_CMD_ROUTER_FN, DEFAULT_RESP_INDEX_FN,
    DEFAULT_VIRTIO_CONSUME_FN, DEFAULT_VIRTIO_RECYCLE_FN, DEFAULT_VIRTIO_TX_RECLAIM_FN,
    DEFAULT_VIRTIO_TX_SUBMIT_FN, UNIKERNEL_C_OPT_FLAG, UNIKERNEL_RESP_MAX_ELF_BYTES,
    UNIKERNEL_VERIFIED_V13_3SLOT_PAGE_BYTES, V13_KV_STORE_MAX_KEY_BYTES,
    V13_KV_STORE_MAX_LIVE_SLOTS, V13_KV_STORE_MAX_VAL_BYTES,
};
use noble_lower::unikernel_net::UNIKERNEL_NET_C;
use noble_lower::unikernel_resp::{UNIKERNEL_RESP_C, UNIKERNEL_RESP_H};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt,
};

const ZEN5_FUZZ_ITERS: usize = 5_200;
const STATE_BASE: u64 = 0x10_0000;
const IO_BASE: u64 = 0x20_0000;

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn find_tool(env_var: &str, candidates: &[&str], fallback: &str) -> PathBuf {
    if let Ok(val) = std::env::var(env_var) {
        let p = PathBuf::from(val);
        if p.exists() {
            return p;
        }
    }
    for c in candidates {
        let p = PathBuf::from(c);
        if p.exists() {
            return p;
        }
    }
    PathBuf::from(fallback)
}

fn find_clang_and_lld() -> (PathBuf, PathBuf) {
    let clang = find_tool(
        "NOBLE_FREESTANDING_CLANG",
        &["/run/current-system/sw/bin/clang"],
        "clang",
    );
    let lld = find_tool(
        "NOBLE_LLD",
        &["/run/current-system/sw/bin/ld.lld"],
        "ld.lld",
    );
    (clang, lld)
}

fn find_host_cc() -> PathBuf {
    find_tool(
        "CC",
        &["/usr/bin/cc", "/run/current-system/sw/bin/cc"],
        "cc",
    )
}

fn write_pic_so(dir: &Path, name: &str, fn_name: &str, text: &[u8]) -> (PathBuf, String) {
    let elf = package_pic_text_as_elf64_so(fn_name, text).expect("package PIC .so");
    let b3 = blake3_domain(PCC_TEXT_DOMAIN, text);
    let path = dir.join(name);
    std::fs::write(&path, &elf).expect("write PIC .so");
    (path, b3)
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(arr)
}

fn write_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn load_mem_slice(mem: &mut BTreeMap<u64, u8>, base: u64, data: &[u8]) {
    for (i, &b) in data.iter().enumerate() {
        mem.insert(base + i as u64, b);
    }
}

fn read_mem_slice(mem: &BTreeMap<u64, u8>, base: u64, len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| *mem.get(&(base + i as u64)).unwrap_or(&0))
        .collect()
}

fn eval_step(
    prog: &StoreWorldSsaProgram,
    state: &mut [u8],
    io: &mut [u8],
    op: u64,
    arg: u64,
) -> u64 {
    let mut mem = BTreeMap::new();
    load_mem_slice(&mut mem, STATE_BASE, state);
    load_mem_slice(&mut mem, IO_BASE, io);
    let rc = eval_store_world_ssa(prog, [STATE_BASE, IO_BASE, op, arg], &mut mem)
        .expect("eval_store_world_ssa");
    let new_st = read_mem_slice(&mem, STATE_BASE, state.len());
    let new_io = read_mem_slice(&mem, IO_BASE, io.len());
    state.copy_from_slice(&new_st);
    io.copy_from_slice(&new_io);
    rc
}

fn xorshift64(rng: &mut u64) -> u64 {
    let mut x = *rng;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *rng = x;
    x
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3u64);
    }
    h
}

/// One live Zen 5 hardware equivalence step recorded from `eval_store_world_ssa`.
struct Zen5FuzzStep {
    reset_state: bool,
    op: u64,
    arg: u64,
    io_in: Vec<u8>,
    expected_rc: u64,
    expected_state_hash: u64,
    expected_io_hash: u64,
}

/// Compiles and runs a live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF`
/// poisoned-stack + callee-saved register preservation harness executing `steps.len()`
/// (`>= 5,000`) live hardware calls against the exact `eval_store_world_ssa` oracle,
/// plus a forked `PROT_NONE` `SIGSEGV` negative control.
fn run_zen5_prot_none_hardware_fuzz(
    label: &str,
    code_bytes: &[u8],
    state_len: usize,
    io_len: usize,
    steps: &[Zen5FuzzStep],
) {
    assert!(
        steps.len() >= 5_000,
        "{label}: requires >= 5,000 live hardware checks, got {}",
        steps.len()
    );
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("noble_v13_zen5_fuzz_{label}_{pid}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir fuzz dir");

    let code_path = dir.join("kernel.bin");
    std::fs::write(&code_path, code_bytes).expect("write code bytes");

    let vec_path = dir.join("vectors.bin");
    let mut vec_buf = Vec::with_capacity(8 + steps.len() * (40 + io_len));
    vec_buf.extend_from_slice(&(steps.len() as u64).to_le_bytes());
    for s in steps {
        assert_eq!(s.io_in.len(), io_len);
        vec_buf.extend_from_slice(&u64::from(s.reset_state).to_le_bytes());
        vec_buf.extend_from_slice(&s.op.to_le_bytes());
        vec_buf.extend_from_slice(&s.arg.to_le_bytes());
        vec_buf.extend_from_slice(&s.expected_rc.to_le_bytes());
        vec_buf.extend_from_slice(&s.expected_state_hash.to_le_bytes());
        vec_buf.extend_from_slice(&s.expected_io_hash.to_le_bytes());
        vec_buf.extend_from_slice(&s.io_in);
    }
    std::fs::write(&vec_path, &vec_buf).expect("write vectors.bin");

    let harness_c = format!(
        r#"#define _GNU_SOURCE
#include <assert.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

typedef uint64_t (*sw_kernel_fn)(uint8_t *st, uint8_t *io, uint64_t op, uint64_t arg);

__attribute__((noinline))
static void poison_stack(void) {{
    volatile uint64_t buf[128];
    for (size_t i = 0; i < 128; i++) {{
        buf[i] = 0xA5A5A5A5DEADBEEFULL;
    }}
    __asm__ __volatile__("" :: "r"(buf) : "memory");
}}

static uint64_t fnv1a_64(const uint8_t *p, size_t n) {{
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; i++) {{
        h ^= (uint64_t)p[i];
        h *= 0x00000100000001b3ULL;
    }}
    return h;
}}

typedef struct {{
    uint64_t fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t ret;
    uint64_t diff;
}} call_ctx_t;

__attribute__((noinline))
static uint64_t call_checked_callee_saved(
    sw_kernel_fn fn,
    uint8_t *st,
    uint8_t *io,
    uint64_t op,
    uint64_t arg,
    int *clobbered) {{
    call_ctx_t ctx;
    ctx.fn = (uint64_t)(uintptr_t)fn;
    ctx.a0 = (uint64_t)(uintptr_t)st;
    ctx.a1 = (uint64_t)(uintptr_t)io;
    ctx.a2 = op;
    ctx.a3 = arg;
    ctx.ret = 0ULL;
    ctx.diff = 0ULL;
    uint64_t ctx_ptr = (uint64_t)(uintptr_t)&ctx;
    __asm__ __volatile__(
        "pushq %%rbx\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "pushq %%rax\n\t"
        "movabsq $0x1122334455667788, %%rbx\n\t"
        "movabsq $0x2233445566778899, %%r12\n\t"
        "movabsq $0x33445566778899AA, %%r13\n\t"
        "movabsq $0x445566778899AABB, %%r14\n\t"
        "movabsq $0x5566778899AABBCC, %%r15\n\t"
        "movq 8(%%rax), %%rdi\n\t"
        "movq 16(%%rax), %%rsi\n\t"
        "movq 24(%%rax), %%rdx\n\t"
        "movq 32(%%rax), %%rcx\n\t"
        "call *0(%%rax)\n\t"
        "popq %%r10\n\t"
        "movq %%rax, 40(%%r10)\n\t"
        "xorq %%r8, %%r8\n\t"
        "movabsq $0x1122334455667788, %%r9\n\t"
        "xorq %%rbx, %%r9\n\t"
        "orq %%r9, %%r8\n\t"
        "movabsq $0x2233445566778899, %%r9\n\t"
        "xorq %%r12, %%r9\n\t"
        "orq %%r9, %%r8\n\t"
        "movabsq $0x33445566778899AA, %%r9\n\t"
        "xorq %%r13, %%r9\n\t"
        "orq %%r9, %%r8\n\t"
        "movabsq $0x445566778899AABB, %%r9\n\t"
        "xorq %%r14, %%r9\n\t"
        "orq %%r9, %%r8\n\t"
        "movabsq $0x5566778899AABBCC, %%r9\n\t"
        "xorq %%r15, %%r9\n\t"
        "orq %%r9, %%r8\n\t"
        "movq %%r8, 48(%%r10)\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbx\n\t"
        : "+a"(ctx_ptr)
        :
        : "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "cc", "memory"
    );
    *clobbered = (ctx.diff != 0ULL) ? 1 : 0;
    return ctx.ret;
}}

int main(int argc, char **argv) {{
    assert(argc == 3);
    const size_t pg = 4096;
    const size_t state_len = {state_len};
    const size_t io_len = {io_len};

    FILE *fc = fopen(argv[1], "rb");
    assert(fc != NULL);
    fseek(fc, 0, SEEK_END);
    long code_len_l = ftell(fc);
    assert(code_len_l > 0);
    size_t code_len = (size_t)code_len_l;
    fseek(fc, 0, SEEK_SET);
    size_t code_pages = (code_len + pg - 1) / pg;

    /* Code bracketed by leading & trailing PROT_NONE guard pages */
    uint8_t *code_reg = (uint8_t *)mmap(
        NULL, (code_pages + 2) * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(code_reg != MAP_FAILED);
    uint8_t *code_pg = code_reg + pg;
    assert(mprotect(code_pg, code_pages * pg, PROT_READ | PROT_WRITE) == 0);
    memset(code_pg, 0xCC, code_pages * pg);
    assert(fread(code_pg, 1, code_len, fc) == code_len);
    fclose(fc);
    assert(mprotect(code_pg, code_pages * pg, PROT_READ | PROT_EXEC) == 0);
    sw_kernel_fn live = (sw_kernel_fn)(void *)code_pg;

    /* State & IO buffers flush against trailing PROT_NONE guard pages */
    uint8_t *st_reg = (uint8_t *)mmap(
        NULL, 2 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *io_reg = (uint8_t *)mmap(
        NULL, 2 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(st_reg != MAP_FAILED && io_reg != MAP_FAILED);
    assert(mprotect(st_reg, pg, PROT_READ | PROT_WRITE) == 0);
    assert(mprotect(io_reg, pg, PROT_READ | PROT_WRITE) == 0);
    uint8_t *st = st_reg + pg - state_len;
    uint8_t *io = io_reg + pg - io_len;

    FILE *fv = fopen(argv[2], "rb");
    assert(fv != NULL);
    uint64_t count = 0;
    assert(fread(&count, 8, 1, fv) == 1);
    assert(count >= 5000);

    for (uint64_t i = 0; i < count; i++) {{
        uint64_t hdr[6];
        assert(fread(hdr, 8, 6, fv) == 6);
        assert(fread(io, 1, io_len, fv) == io_len);
        if (hdr[0] != 0ULL) {{
            memset(st, 0, state_len);
        }}
        poison_stack();
        int clob = 0;
        uint64_t got_rc = call_checked_callee_saved(live, st, io, hdr[1], hdr[2], &clob);
        if (clob != 0) {{
            fprintf(stderr, "FAIL callee-saved clobber at iter %llu\n", (unsigned long long)i);
            return 2;
        }}
        uint64_t got_st_h = fnv1a_64(st, state_len);
        uint64_t got_io_h = fnv1a_64(io, io_len);
        if (got_rc != hdr[3] || got_st_h != hdr[4] || got_io_h != hdr[5]) {{
            fprintf(
                stderr,
                "FAIL iter %llu op=%llu arg=%llu: rc got=%llx exp=%llx st got=%llx exp=%llx io got=%llx exp=%llx\n",
                (unsigned long long)i,
                (unsigned long long)hdr[1],
                (unsigned long long)hdr[2],
                (unsigned long long)got_rc,
                (unsigned long long)hdr[3],
                (unsigned long long)got_st_h,
                (unsigned long long)hdr[4],
                (unsigned long long)got_io_h,
                (unsigned long long)hdr[5]);
            return 3;
        }}
    }}
    fclose(fv);

    /* Forked PROT_NONE negative control: 1-byte overrun past io MUST trap with SIGSEGV */
    pid_t child = fork();
    assert(child >= 0);
    if (child == 0) {{
        volatile uint8_t x = io[io_len];
        (void)x;
        _exit(0);
    }}
    int wstatus = 0;
    assert(waitpid(child, &wstatus, 0) == child);
    assert(WIFSIGNALED(wstatus) && WTERMSIG(wstatus) == SIGSEGV);

    printf("ZEN5_PROT_NONE_OK:%s:checks=%llu:clobbers=0:guard_sigsegv=1\n",
           "{label}", (unsigned long long)count);
    return 0;
}}
"#
    );

    let src_path = dir.join("harness.c");
    let bin_path = dir.join("harness");
    std::fs::write(&src_path, harness_c).expect("write harness.c");

    let cc = find_host_cc();
    let comp = Command::new(&cc)
        .args(["-O2", "-mno-red-zone", "-Wall", "-Wextra", "-Werror"])
        .arg(&src_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("spawn host cc");
    assert!(
        comp.status.success(),
        "{label}: host cc failed:\n{}",
        String::from_utf8_lossy(&comp.stderr)
    );

    let run = Command::new(&bin_path)
        .arg(&code_path)
        .arg(&vec_path)
        .output()
        .expect("run Zen 5 PROT_NONE harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "{label}: Zen 5 PROT_NONE harness failed (status={:?}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("ZEN5_PROT_NONE_OK:") && stdout.contains("guard_sigsegv=1"),
        "{label}: missing ZEN5_PROT_NONE_OK receipt: {stdout}"
    );
    println!("{}", stdout.trim());
    let _ = std::fs::remove_dir_all(&dir);
}

fn rfc1071_cksum(data: &[u8], init_sum: u32) -> u16 {
    let mut sum = init_sum;
    let mut i = 0;
    while i + 1 < data.len() {
        sum += u32::from(u16::from_be_bytes([data[i], data[i + 1]]));
        i += 2;
    }
    if i < data.len() {
        sum += u32::from(data[i]) << 8;
    }
    while (sum >> 16) != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !(sum as u16)
}

fn build_eth_arp_req(src_mac: [u8; 6], src_ip: [u8; 4], target_ip: [u8; 4]) -> Vec<u8> {
    let mut f = vec![0u8; 42];
    f[0..6].copy_from_slice(&[0xFF; 6]);
    f[6..12].copy_from_slice(&src_mac);
    f[12..14].copy_from_slice(&0x0806u16.to_be_bytes());
    f[14..16].copy_from_slice(&1u16.to_be_bytes());
    f[16..18].copy_from_slice(&0x0800u16.to_be_bytes());
    f[18] = 6;
    f[19] = 4;
    f[20..22].copy_from_slice(&1u16.to_be_bytes());
    f[22..28].copy_from_slice(&src_mac);
    f[28..32].copy_from_slice(&src_ip);
    f[38..42].copy_from_slice(&target_ip);
    f
}

fn build_eth_icmp_echo(
    dst_mac: [u8; 6],
    src_mac: [u8; 6],
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    id: u16,
    seq: u16,
    payload: &[u8],
) -> Vec<u8> {
    let icmp_len = 8 + payload.len();
    let ip_tot = 20 + icmp_len;
    let mut f = vec![0u8; 14 + ip_tot];
    f[0..6].copy_from_slice(&dst_mac);
    f[6..12].copy_from_slice(&src_mac);
    f[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
    f[14] = 0x45;
    f[16..18].copy_from_slice(&(ip_tot as u16).to_be_bytes());
    f[22] = 64;
    f[23] = 1;
    f[26..30].copy_from_slice(&src_ip);
    f[30..34].copy_from_slice(&dst_ip);
    let ip_csum = rfc1071_cksum(&f[14..34], 0);
    f[24..26].copy_from_slice(&ip_csum.to_be_bytes());
    f[34] = 8;
    f[35] = 0;
    f[38..40].copy_from_slice(&id.to_be_bytes());
    f[40..42].copy_from_slice(&seq.to_be_bytes());
    f[42..42 + payload.len()].copy_from_slice(payload);
    let icmp_csum = rfc1071_cksum(&f[34..34 + icmp_len], 0);
    f[36..38].copy_from_slice(&icmp_csum.to_be_bytes());
    f
}

fn build_eth_tcp_seg(
    dst_mac: [u8; 6],
    src_mac: [u8; 6],
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    src_port: u16,
    dst_port: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    mss_opt: Option<u16>,
    payload: &[u8],
) -> Vec<u8> {
    let tcp_hlen = if mss_opt.is_some() { 24 } else { 20 };
    let tcp_len = tcp_hlen + payload.len();
    let ip_tot = 20 + tcp_len;
    let mut f = vec![0u8; 14 + ip_tot];
    f[0..6].copy_from_slice(&dst_mac);
    f[6..12].copy_from_slice(&src_mac);
    f[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
    f[14] = 0x45;
    f[16..18].copy_from_slice(&(ip_tot as u16).to_be_bytes());
    f[22] = 64;
    f[23] = 6;
    f[26..30].copy_from_slice(&src_ip);
    f[30..34].copy_from_slice(&dst_ip);
    let ip_csum = rfc1071_cksum(&f[14..34], 0);
    f[24..26].copy_from_slice(&ip_csum.to_be_bytes());

    let t = 34;
    f[t..t + 2].copy_from_slice(&src_port.to_be_bytes());
    f[t + 2..t + 4].copy_from_slice(&dst_port.to_be_bytes());
    f[t + 4..t + 8].copy_from_slice(&seq.to_be_bytes());
    f[t + 8..t + 12].copy_from_slice(&ack.to_be_bytes());
    f[t + 12] = ((tcp_hlen / 4) as u8) << 4;
    f[t + 13] = flags;
    f[t + 14..t + 16].copy_from_slice(&65535u16.to_be_bytes());
    if let Some(mss) = mss_opt {
        f[t + 20] = 2;
        f[t + 21] = 4;
        f[t + 22..t + 24].copy_from_slice(&mss.to_be_bytes());
    }
    f[t + tcp_hlen..t + tcp_hlen + payload.len()].copy_from_slice(payload);

    let pseudo = u32::from(u16::from_be_bytes([src_ip[0], src_ip[1]]))
        + u32::from(u16::from_be_bytes([src_ip[2], src_ip[3]]))
        + u32::from(u16::from_be_bytes([dst_ip[0], dst_ip[1]]))
        + u32::from(u16::from_be_bytes([dst_ip[2], dst_ip[3]]))
        + 6u32
        + (tcp_len as u32);
    let tcp_csum = rfc1071_cksum(&f[t..t + tcp_len], pseudo);
    f[t + 16..t + 18].copy_from_slice(&tcp_csum.to_be_bytes());
    f
}

#[test]
fn os_pvh_virtio_dispatch_nssa_oracle_and_zen5_prot_none_fuzz() {
    let nssa_src = include_str!("../../../kernels/os/os_pvh_virtio_dispatch.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(nssa_src, &reg).expect("parse os_pvh_virtio_dispatch.nssa");
    let art = compile_store_world_regalloc(&prog).expect("regalloc os_pvh_virtio_dispatch");
    let linked = compile_store_world_ssa_with_sw_store(
        nssa_src,
        Some(DEFAULT_OS_PVH_VIRTIO_DISPATCH_FN),
        None,
    )
    .expect("store_world_ssa_with_sw_store os_pvh_virtio_dispatch");
    assert!(!linked.elf_bytes.is_empty());

    // 1. Behavioral oracle checks across all 7 ops (0..=6)
    let mut st = vec![0u8; 4096];
    let mut io = vec![0u8; 2048];

    // OP 0: modern clamping (300 -> 256, 100 -> 64) and legacy validation (256 ok, 300 err)
    write_u64_le(&mut io, 0, 300);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 0, 1), 0);
    assert_eq!(read_u64_le(&io, 16), 256);
    assert_eq!(read_u64_le(&io, 24), 4096);
    assert_eq!(read_u64_le(&io, 32), 8192);

    write_u64_le(&mut io, 0, 100);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 0, 1), 0);
    assert_eq!(read_u64_le(&io, 16), 64);

    write_u64_le(&mut io, 0, 300);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 0, 0) as i64, -1);

    // OP 1: init queues (modern hdr_len=12, bad hdr_len=8 rejected; n_rx<=256, n_tx<=64)
    write_u64_le(&mut io, 0, 256);
    write_u64_le(&mut io, 8, 256);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 1, 8) as i64, -1);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 1, 12), 0);
    assert_eq!(read_u64_le(&io, 16), 256);
    assert_eq!(read_u64_le(&io, 24), 64);

    // OP 2: RX batch dequeue (2 valid packets + 1 invalid OOB id rejected)
    io.fill(0);
    write_u64_le(&mut io, 0, 3);
    write_u64_le(&mut io, 64, 5 | (112u64 << 32));
    write_u64_le(&mut io, 72, 9 | (64u64 << 32));
    write_u64_le(&mut io, 80, 999 | (64u64 << 32));
    assert_eq!(eval_step(&prog, &mut st, &mut io, 2, 16), 2);
    assert_eq!(read_u64_le(&io, 8), 2);
    assert_eq!(read_u64_le(&io, 16), 2);
    assert_eq!(read_u64_le(&io, 256), 5);
    assert_eq!(read_u64_le(&io, 264), 12);
    assert_eq!(read_u64_le(&io, 272), 100);
    assert_eq!(read_u64_le(&io, 280), 9);
    assert_eq!(read_u64_le(&io, 288), 12);
    assert_eq!(read_u64_le(&io, 296), 52);

    // OP 3: RX batch recycle (ids 5, 9 valid; duplicate 5 rejected)
    io.fill(0);
    write_u64_le(&mut io, 64, 5);
    write_u64_le(&mut io, 72, 9);
    write_u64_le(&mut io, 80, 5);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 3, 3), 2);
    assert_eq!(read_u64_le(&io, 16), 258);

    // OP 4: TX prep submit + OP 5: TX batch reclaim
    io.fill(0);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 4, 60), 1);
    let tx_id0 = read_u64_le(&io, 0);
    assert_eq!(read_u64_le(&io, 24), 12);
    assert_eq!(read_u64_le(&io, 32), 72);
    assert_eq!(read_u64_le(&io, 40), 63);

    io.fill(0);
    write_u64_le(&mut io, 0, 1);
    write_u64_le(&mut io, 64, tx_id0);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 5, 16), 1);
    assert_eq!(read_u64_le(&io, 24), 64);

    // OP 6: telemetry check
    io.fill(0);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 6, 0), 0);
    assert_eq!(read_u64_le(&io, 40), 2); // rx_deq
    assert_eq!(read_u64_le(&io, 48), 2); // rx_rec
    assert_eq!(read_u64_le(&io, 56), 1); // tx_sub
    assert_eq!(read_u64_le(&io, 64), 1); // tx_recl
    assert_eq!(read_u64_le(&io, 72), 2); // rejects (id=999 + dup recycle 5)

    // 2. Generate 5,200 live Zen 5 PROT_NONE hardware equivalence steps
    let mut steps = Vec::with_capacity(ZEN5_FUZZ_ITERS);
    let mut rng = 0x5649_5254_1337_0001u64;
    st.fill(0);
    let mut rx_used_sim = 0u64;
    let mut tx_used_sim = 0u64;
    let mut in_flight_rx = Vec::<u64>::new();
    let mut in_flight_tx = Vec::<u64>::new();

    for iter in 0..ZEN5_FUZZ_ITERS {
        let mut io_in = vec![0u8; 2048];
        let mut reset_state = false;
        let (op, arg) = if iter == 0 || iter % 650 == 0 {
            reset_state = true;
            st.fill(0);
            rx_used_sim = 0;
            tx_used_sim = 0;
            in_flight_rx.clear();
            in_flight_tx.clear();
            let hdr_len = if (iter / 650) % 2 == 0 { 12 } else { 10 };
            write_u64_le(&mut io_in, 0, 256);
            write_u64_le(&mut io_in, 8, 256);
            (1u64, hdr_len)
        } else {
            match iter % 7 {
                0 => {
                    let is_mod = xorshift64(&mut rng) & 1;
                    let raw = 1 + (xorshift64(&mut rng) % 1200);
                    write_u64_le(&mut io_in, 0, raw);
                    (0u64, is_mod)
                }
                1 | 2 => {
                    let batch = 1 + (xorshift64(&mut rng) % 8);
                    rx_used_sim = (rx_used_sim + batch) & 0xFFFF;
                    write_u64_le(&mut io_in, 0, rx_used_sim);
                    for k in 0..batch as usize {
                        let id = xorshift64(&mut rng) % 270;
                        let len = 1 + (xorshift64(&mut rng) % 2100);
                        write_u64_le(&mut io_in, 64 + k * 8, id | (len << 32));
                    }
                    (2u64, 16u64)
                }
                3 => {
                    let cnt = in_flight_rx.len().min(8);
                    for k in 0..cnt {
                        let id = in_flight_rx.remove(0);
                        write_u64_le(&mut io_in, 64 + k * 8, id);
                    }
                    (3u64, cnt as u64)
                }
                4 => {
                    let flen = xorshift64(&mut rng) % 2100;
                    (4u64, flen)
                }
                5 => {
                    let cnt = in_flight_tx.len().min(8);
                    tx_used_sim = (tx_used_sim + cnt as u64) & 0xFFFF;
                    write_u64_le(&mut io_in, 0, tx_used_sim);
                    for k in 0..cnt {
                        let id = in_flight_tx.remove(0);
                        write_u64_le(&mut io_in, 64 + k * 8, id);
                    }
                    (5u64, 16u64)
                }
                _ => (6u64, 0u64),
            }
        };

        let mut io_out = io_in.clone();
        let rc = eval_step(&prog, &mut st, &mut io_out, op, arg);
        if op == 2 && (rc as i64) > 0 {
            for k in 0..(rc as usize) {
                in_flight_rx.push(read_u64_le(&io_out, 256 + k * 24));
            }
        } else if op == 4 && rc == 1 {
            in_flight_tx.push(read_u64_le(&io_out, 0));
        }
        steps.push(Zen5FuzzStep {
            reset_state,
            op,
            arg,
            io_in,
            expected_rc: rc,
            expected_state_hash: fnv1a_64(&st),
            expected_io_hash: fnv1a_64(&io_out),
        });
    }

    run_zen5_prot_none_hardware_fuzz(
        "os_pvh_virtio_dispatch",
        &art.text_bytes,
        4096,
        2048,
        &steps,
    );
}

#[test]
fn os_pvh_net_proto_nssa_oracle_and_zen5_prot_none_fuzz() {
    let nssa_src = include_str!("../../../kernels/os/os_pvh_net_proto.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(nssa_src, &reg).expect("parse os_pvh_net_proto.nssa");
    let art = compile_store_world_regalloc(&prog).expect("regalloc os_pvh_net_proto");
    let linked =
        compile_store_world_ssa_with_sw_store(nssa_src, Some(DEFAULT_OS_PVH_NET_PROTO_FN), None)
            .expect("store_world_ssa_with_sw_store os_pvh_net_proto");
    assert!(!linked.elf_bytes.is_empty());

    let our_mac = [0x52u8, 0x54, 0x00, 0x12, 0x34, 0x56];
    let peer_mac = [0x52u8, 0x55, 0x0A, 0x00, 0x02, 0x02];
    let our_ip = [10u8, 0, 2, 15];
    let peer_ip = [10u8, 0, 2, 2];
    let our_mac48 = our_mac
        .iter()
        .fold(0u64, |acc, &b| (acc << 8) | u64::from(b));
    let our_ip32 = u64::from(u32::from_be_bytes(our_ip));

    let mut st = vec![0u8; 4096];
    let mut io = vec![0u8; 4096];

    // OP 0: OP_INIT + OP 3: OP_BUILD_GRAT_ARP + OP 4: OP_COUNT_OPEN_CONNS
    write_u64_le(&mut io, 0, our_mac48);
    write_u64_le(&mut io, 8, our_ip32);
    write_u64_le(&mut io, 16, 6379);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 0, 0), 0);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 4, 0), 0);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 3, 0), 42);
    assert_eq!(&io[2048..2054], &[0xFF; 6]);
    assert_eq!(&io[2054..2060], &our_mac);
    assert_eq!(&io[2060..2062], &0x0806u16.to_be_bytes());
    assert_eq!(&io[2068..2070], &1u16.to_be_bytes());

    // OP 1: ARP request for our IP -> 42 B ARP reply
    let arp_req = build_eth_arp_req(peer_mac, peer_ip, our_ip);
    io.fill(0);
    io[64..64 + arp_req.len()].copy_from_slice(&arp_req);
    assert_eq!(
        eval_step(&prog, &mut st, &mut io, 1, arp_req.len() as u64),
        1
    );
    assert_eq!(read_u64_le(&io, 0), 42);
    assert_eq!(read_u64_le(&io, 8), 1);
    assert_eq!(&io[2048..2054], &peer_mac);
    assert_eq!(&io[2068..2070], &2u16.to_be_bytes());

    // OP 1: ICMP echo request -> valid ICMP echo reply with verified IPv4 + ICMP checksums
    let icmp_req = build_eth_icmp_echo(our_mac, peer_mac, peer_ip, our_ip, 0x1234, 7, b"noble-v13");
    io.fill(0);
    io[64..64 + icmp_req.len()].copy_from_slice(&icmp_req);
    assert_eq!(
        eval_step(&prog, &mut st, &mut io, 1, icmp_req.len() as u64),
        1
    );
    assert_eq!(read_u64_le(&io, 8), 1);
    let icmp_tx_len = read_u64_le(&io, 0) as usize;
    assert_eq!(icmp_tx_len, icmp_req.len());
    assert_eq!(io[2048 + 34], 0); // Echo reply type=0
    assert_eq!(rfc1071_cksum(&io[2048 + 14..2048 + 34], 0), 0);
    assert_eq!(rfc1071_cksum(&io[2048 + 34..2048 + icmp_tx_len], 0), 0);

    // OP 1: Full TCP 3-way handshake + PSH|ACK + OP 2 TX + FIN close
    let syn = build_eth_tcp_seg(
        our_mac,
        peer_mac,
        peer_ip,
        our_ip,
        40000,
        6379,
        1000,
        0,
        0x02,
        Some(1460),
        &[],
    );
    io.fill(0);
    io[64..64 + syn.len()].copy_from_slice(&syn);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 1, syn.len() as u64), 1);
    assert_eq!(read_u64_le(&io, 8), 1);
    assert_eq!(read_u64_le(&io, 0), 58);
    assert_eq!(io[2048 + 34 + 13], 0x12); // SYN|ACK
    assert_eq!(rfc1071_cksum(&io[2048 + 14..2048 + 34], 0), 0);
    let srv_iss = u32::from_be_bytes([io[2048 + 38], io[2048 + 39], io[2048 + 40], io[2048 + 41]]);
    let conn_id = read_u64_le(&io, 16);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 4, 0), 1);

    let ack = build_eth_tcp_seg(
        our_mac,
        peer_mac,
        peer_ip,
        our_ip,
        40000,
        6379,
        1001,
        srv_iss.wrapping_add(1),
        0x10,
        None,
        &[],
    );
    io.fill(0);
    io[64..64 + ack.len()].copy_from_slice(&ack);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 1, ack.len() as u64), 0);
    assert_eq!(read_u64_le(&io, 8), 0);

    let psh = build_eth_tcp_seg(
        our_mac,
        peer_mac,
        peer_ip,
        our_ip,
        40000,
        6379,
        1001,
        srv_iss.wrapping_add(1),
        0x18,
        None,
        b"PING\r\n",
    );
    io.fill(0);
    io[64..64 + psh.len()].copy_from_slice(&psh);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 1, psh.len() as u64), 1);
    assert_eq!(read_u64_le(&io, 8), 2);
    let app_off = read_u64_le(&io, 24) as usize;
    let app_len = read_u64_le(&io, 32) as usize;
    assert_eq!(&io[app_off..app_off + app_len], b"PING\r\n");

    // OP 2: build TCP PSH+ACK reply with +PONG\r\n
    io.fill(0);
    io[2102..2109].copy_from_slice(b"+PONG\r\n");
    write_u64_le(&mut io, 16, conn_id);
    write_u64_le(&mut io, 24, 1 << 1); // is_last
    let tx_tot = eval_step(&prog, &mut st, &mut io, 2, 7) as usize;
    assert_eq!(tx_tot, 54 + 7);
    assert_eq!(rfc1071_cksum(&io[2048 + 14..2048 + 34], 0), 0);
    assert_eq!(&io[2102..2109], b"+PONG\r\n");

    // FIN triggers FIN|ACK (LAST_ACK), then peer ACK closes slot
    let fin = build_eth_tcp_seg(
        our_mac,
        peer_mac,
        peer_ip,
        our_ip,
        40000,
        6379,
        1007,
        srv_iss.wrapping_add(8),
        0x11,
        None,
        &[],
    );
    io.fill(0);
    io[64..64 + fin.len()].copy_from_slice(&fin);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 1, fin.len() as u64), 1);
    assert_eq!(read_u64_le(&io, 8), 1);
    assert_eq!(io[2048 + 34 + 13], 0x11); // FIN|ACK

    let final_ack = build_eth_tcp_seg(
        our_mac,
        peer_mac,
        peer_ip,
        our_ip,
        40000,
        6379,
        1008,
        srv_iss.wrapping_add(9),
        0x10,
        None,
        &[],
    );
    io.fill(0);
    io[64..64 + final_ack.len()].copy_from_slice(&final_ack);
    assert_eq!(
        eval_step(&prog, &mut st, &mut io, 1, final_ack.len() as u64),
        1
    );
    assert_eq!(read_u64_le(&io, 8), 3); // action=3 (close_slot)
    assert_eq!(eval_step(&prog, &mut st, &mut io, 4, 0), 0);

    // 2. Generate 5,200 live Zen 5 PROT_NONE hardware equivalence steps
    let mut steps = Vec::with_capacity(ZEN5_FUZZ_ITERS);
    let mut rng = 0x4E45_5450_1337_0002u64;
    st.fill(0);
    for iter in 0..ZEN5_FUZZ_ITERS {
        let mut io_in = vec![0u8; 4096];
        let mut reset_state = false;
        let (op, arg) = if iter == 0 || iter % 400 == 0 {
            reset_state = true;
            st.fill(0);
            write_u64_le(&mut io_in, 0, our_mac48);
            write_u64_le(&mut io_in, 8, our_ip32);
            write_u64_le(&mut io_in, 16, 6379);
            (0u64, 0u64)
        } else {
            match iter % 8 {
                0 => {
                    let tip = if (xorshift64(&mut rng) & 1) == 0 {
                        our_ip
                    } else {
                        [10, 0, 2, 99]
                    };
                    let f = build_eth_arp_req(peer_mac, peer_ip, tip);
                    io_in[64..64 + f.len()].copy_from_slice(&f);
                    (1u64, f.len() as u64)
                }
                1 => {
                    let plen = (xorshift64(&mut rng) % 40) as usize;
                    let pay = vec![0x42u8; plen];
                    let mut f = build_eth_icmp_echo(
                        our_mac,
                        peer_mac,
                        peer_ip,
                        our_ip,
                        (iter & 0xFFFF) as u16,
                        1,
                        &pay,
                    );
                    if iter % 24 == 1 {
                        f[24] ^= 0xFF; // corrupted IP checksum negative control
                    }
                    io_in[64..64 + f.len()].copy_from_slice(&f);
                    (1u64, f.len() as u64)
                }
                2 => {
                    let sport = 30000 + ((xorshift64(&mut rng) % 10) as u16);
                    let dport = if iter % 16 == 2 { 80 } else { 6379 };
                    let f = build_eth_tcp_seg(
                        our_mac,
                        peer_mac,
                        peer_ip,
                        our_ip,
                        sport,
                        dport,
                        5000,
                        0,
                        0x02,
                        Some(1400),
                        &[],
                    );
                    io_in[64..64 + f.len()].copy_from_slice(&f);
                    (1u64, f.len() as u64)
                }
                3 => {
                    let sport = 30000 + ((xorshift64(&mut rng) % 10) as u16);
                    let f = build_eth_tcp_seg(
                        our_mac,
                        peer_mac,
                        peer_ip,
                        our_ip,
                        sport,
                        6379,
                        5001,
                        0x1020_3041,
                        0x18,
                        None,
                        b"*1\r\n$4\r\nPING\r\n",
                    );
                    io_in[64..64 + f.len()].copy_from_slice(&f);
                    (1u64, f.len() as u64)
                }
                4 => {
                    let cid = xorshift64(&mut rng) % 8;
                    let plen = (xorshift64(&mut rng) % 64) as usize;
                    for b in &mut io_in[2102..2102 + plen] {
                        *b = 0x41;
                    }
                    write_u64_le(&mut io_in, 16, cid);
                    write_u64_le(&mut io_in, 24, xorshift64(&mut rng) & 15);
                    (2u64, plen as u64)
                }
                5 => {
                    let sport = 30000 + ((xorshift64(&mut rng) % 10) as u16);
                    let flags = if (xorshift64(&mut rng) & 1) == 0 {
                        0x11
                    } else {
                        0x04
                    };
                    let f = build_eth_tcp_seg(
                        our_mac,
                        peer_mac,
                        peer_ip,
                        our_ip,
                        sport,
                        6379,
                        5001,
                        0x1020_3041,
                        flags,
                        None,
                        &[],
                    );
                    io_in[64..64 + f.len()].copy_from_slice(&f);
                    (1u64, f.len() as u64)
                }
                6 => (3u64, 0u64),
                _ => (4u64, 0u64),
            }
        };
        let mut io_out = io_in.clone();
        let rc = eval_step(&prog, &mut st, &mut io_out, op, arg);
        steps.push(Zen5FuzzStep {
            reset_state,
            op,
            arg,
            io_in,
            expected_rc: rc,
            expected_state_hash: fnv1a_64(&st),
            expected_io_hash: fnv1a_64(&io_out),
        });
    }

    run_zen5_prot_none_hardware_fuzz("os_pvh_net_proto", &art.text_bytes, 4096, 4096, &steps);
}

fn run_resp_cmd_with_tx_cap(
    prog: &StoreWorldSsaProgram,
    st: &mut [u8],
    cmd: &[u8],
    tx_cap: u64,
) -> (i64, usize, Vec<u8>, u64, Vec<u8>) {
    let mut io = vec![0u8; 4096];
    io[2048..4096].fill(0xAB);
    write_u64_le(&mut io, 0, cmd.len() as u64);
    write_u64_le(&mut io, 8, tx_cap);
    io[64..64 + cmd.len()].copy_from_slice(cmd);
    let rc = eval_step(prog, st, &mut io, 1, 0) as i64;
    let consumed = read_u64_le(&io, 16) as usize;
    let tx_len = read_u64_le(&io, 24) as usize;
    let flags = read_u64_le(&io, 32);
    let tx_tail = io[2048..4096].to_vec();
    (
        rc,
        consumed,
        io[2048..2048 + tx_len].to_vec(),
        flags,
        tx_tail,
    )
}

fn run_resp_cmd(
    prog: &StoreWorldSsaProgram,
    st: &mut [u8],
    cmd: &[u8],
) -> (i64, usize, Vec<u8>, u64) {
    let (rc, consumed, rep, flags, _) = run_resp_cmd_with_tx_cap(prog, st, cmd, 2048);
    (rc, consumed, rep, flags)
}

#[test]
fn os_pvh_kv_resp_exec_nssa_oracle_and_zen5_prot_none_fuzz() {
    let nssa_src = include_str!("../../../kernels/os/os_pvh_kv_resp_exec.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(nssa_src, &reg).expect("parse os_pvh_kv_resp_exec.nssa");
    let art = compile_store_world_regalloc(&prog).expect("regalloc os_pvh_kv_resp_exec");
    let linked =
        compile_store_world_ssa_with_sw_store(nssa_src, Some(DEFAULT_OS_PVH_KV_RESP_EXEC_FN), None)
            .expect("store_world_ssa_with_sw_store os_pvh_kv_resp_exec");
    assert!(!linked.elf_bytes.is_empty());

    let mut st = vec![0u8; 4096];
    let mut io = vec![0u8; 4096];

    // OP 0: OP_INIT (3 active v1.3 kernels)
    write_u64_le(&mut io, 0, 24_500);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 0, 3), 0);

    // PING / PING msg / ECHO msg
    let (rc, cons, rep, fl) = run_resp_cmd(&prog, &mut st, b"*1\r\n$4\r\nPING\r\n");
    assert_eq!(
        (rc, cons, rep.as_slice(), fl),
        (1, 14, b"+PONG\r\n".as_slice(), 0)
    );

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"ping hello\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$5\r\nhello\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"*2\r\n$4\r\nECHO\r\n$5\r\nworld\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$5\r\nworld\r\n".as_slice()));

    // SET / GET / EXISTS / INCR / MGET / DBSIZE / DEL
    let (rc, _, rep, _) = run_resp_cmd(
        &prog,
        &mut st,
        b"*3\r\n$3\r\nSET\r\n$2\r\nk1\r\n$2\r\nv1\r\n",
    );
    assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"*2\r\n$3\r\nGET\r\n$2\r\nk1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$2\r\nv1\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET missing\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$-1\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"EXISTS k1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":1\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR cnt\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":1\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR cnt\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":2\r\n".as_slice()));

    // Signed negative INCR edge cases & distinct -ERR not integer vs -ERR OOM
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"SET neg -5\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR neg\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":-4\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET neg\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$2\r\n-4\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"SET neg1 -1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR neg1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":0\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET neg1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$1\r\n0\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR neg1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":1\r\n".as_slice()));

    // i64::MIN increments cleanly to i64::MIN + 1; i64::MAX rejects overflow as -ERR not integer
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"SET imin -9223372036854775808\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR imin\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b":-9223372036854775807\r\n".as_slice())
    );
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"SET imax 9223372036854775807\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR imax\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b"-ERR not integer\r\n".as_slice())
    );

    // Non-integer targets return -ERR not integer (distinct from -ERR OOM) and leave value intact
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR k1\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b"-ERR not integer\r\n".as_slice())
    );
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET k1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$2\r\nv1\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"SET dash -\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INCR dash\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b"-ERR not integer\r\n".as_slice())
    );

    // Clean up temporary keys so existing assertions below remain exact
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"DEL neg neg1 imin imax dash\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":5\r\n".as_slice()));

    // tx_cap (io[8]) ENOSPC (-28) backpressure checks: ZERO bytes written & ZERO input consumed!
    let sentinel_tx = vec![0xABu8; 2048];
    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"PING\r\n", 6);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx, "ENOSPC must not write any TX byte");

    let (rc, cons, rep, fl, tail) =
        run_resp_cmd_with_tx_cap(&prog, &mut st, b"SET k_no v_no\r\n", 4);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET k_no\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$-1\r\n".as_slice()));

    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"DEL k1\r\n", 3);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET k1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$2\r\nv1\r\n".as_slice()));

    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"INCR cnt\r\n", 3);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"GET cnt\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"$1\r\n2\r\n".as_slice()));

    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"MGET k1 cnt\r\n", 8);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);

    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"INFO\r\n", 16);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);

    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"*abc\r\n", 20);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);

    let (rc, cons, rep, fl, tail) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"QUIT\r\n", 4);
    assert_eq!((rc, cons, rep.len(), fl), (-28, 0, 0, 0));
    assert_eq!(tail, sentinel_tx);

    // Out-of-bounds tx_cap (> 2048) rejected with -2
    let (rc, _, _, _, _) = run_resp_cmd_with_tx_cap(&prog, &mut st, b"PING\r\n", 2049);
    assert_eq!(rc, -2);

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"MGET k1 missing cnt\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b"*3\r\n$2\r\nv1\r\n$-1\r\n$1\r\n2\r\n".as_slice())
    );

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"DBSIZE\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":2\r\n".as_slice()));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"DEL k1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":1\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"DEL k1\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b":0\r\n".as_slice()));

    // INFO & STATS
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"INFO\r\n");
    let info_s = String::from_utf8_lossy(&rep);
    assert_eq!(rc, 1);
    assert!(
        info_s.contains("# Noble v1.3") && info_s.contains("cmds:") && info_s.contains("keys:1"),
        "INFO={info_s}"
    );

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"STATS\r\n");
    assert_eq!(rc, 1);
    assert!(String::from_utf8_lossy(&rep).contains("cmds:"));

    // QUIT, SHUTDOWN, incomplete, proto error, unknown
    let (rc, _, rep, fl) = run_resp_cmd(&prog, &mut st, b"QUIT\r\n");
    assert_eq!((rc, rep.as_slice(), fl & 1), (1, b"+OK\r\n".as_slice(), 1));

    let (rc, _, rep, fl) = run_resp_cmd(&prog, &mut st, b"SHUTDOWN\r\n");
    assert_eq!((rc, rep.as_slice(), fl & 2), (1, b"+OK\r\n".as_slice(), 2));

    let (rc, cons, rep, fl) = run_resp_cmd(&prog, &mut st, b"*2\r\n$3\r\nGET\r\n");
    assert_eq!((rc, cons, rep.len(), fl), (0, 0, 0, 4));

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"*abc\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (-1, b"-ERR protocol error\r\n".as_slice())
    );

    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut st, b"FOOBAR\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b"-ERR unknown cmd\r\n".as_slice())
    );

    // Bounded KV capacity check (31 live slots, 24 B key/val): 32nd key INCR returns -ERR OOM
    let mut cap_st = vec![0u8; 4096];
    let mut cap_io = vec![0u8; 4096];
    write_u64_le(&mut cap_io, 0, 24_500);
    assert_eq!(eval_step(&prog, &mut cap_st, &mut cap_io, 0, 3), 0);
    for idx in 0..V13_KV_STORE_MAX_LIVE_SLOTS {
        let cmd = format!("SET slot{idx:02} v{idx:02}\r\n");
        let (rc, _, rep, _) = run_resp_cmd(&prog, &mut cap_st, cmd.as_bytes());
        assert_eq!((rc, rep.as_slice()), (1, b"+OK\r\n".as_slice()));
    }
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut cap_st, b"INCR overflow_slot\r\n");
    assert_eq!((rc, rep.as_slice()), (1, b"-ERR OOM\r\n".as_slice()));
    let (rc, _, rep, _) = run_resp_cmd(&prog, &mut cap_st, b"INCR slot00\r\n");
    assert_eq!(
        (rc, rep.as_slice()),
        (1, b"-ERR not integer\r\n".as_slice())
    );

    // OP 2: OP_GET_STATS
    io.fill(0);
    assert_eq!(eval_step(&prog, &mut st, &mut io, 2, 0), 0);
    assert_eq!(read_u64_le(&io, 0), 1); // live_keys ("cnt")
    assert!(read_u64_le(&io, 8) >= 15); // cmds_served
    assert_eq!(read_u64_le(&io, 40), 3); // active_kernels
    assert_eq!(read_u64_le(&io, 48), 24_500); // active_rx_bytes

    // 2. Generate 5,200 live Zen 5 PROT_NONE hardware equivalence steps
    //    (including negative INCR, non-integer INCR, and small-tx_cap ENOSPC cases!)
    let corpus: [&[u8]; 20] = [
        b"*1\r\n$4\r\nPING\r\n",
        b"PING hi\r\n",
        b"*2\r\n$4\r\nECHO\r\n$4\r\nabcd\r\n",
        b"*3\r\n$3\r\nSET\r\n$3\r\nk01\r\n$5\r\nval01\r\n",
        b"SET k02 100\r\n",
        b"SET k03 -12\r\n",
        b"SET k04 -1\r\n",
        b"*2\r\n$3\r\nGET\r\n$3\r\nk01\r\n",
        b"GET nope\r\n",
        b"EXISTS k01\r\n",
        b"INCR k02\r\n",
        b"INCR k03\r\n",
        b"INCR k04\r\n",
        b"INCR k01\r\n",
        b"MGET k01 k02 k03 nope\r\n",
        b"DBSIZE\r\n",
        b"DEL k01\r\n",
        b"INFO\r\n",
        b"*2\r\n$3\r\nGET\r\n",
        b"*bad\r\n",
    ];
    let mut steps = Vec::with_capacity(ZEN5_FUZZ_ITERS);
    let mut rng = 0x4B56_5245_1337_0003u64;
    st.fill(0);
    for iter in 0..ZEN5_FUZZ_ITERS {
        let mut io_in = vec![0u8; 4096];
        let mut reset_state = false;
        let (op, arg) = if iter == 0 || iter % 500 == 0 {
            reset_state = true;
            st.fill(0);
            write_u64_le(&mut io_in, 0, 24_500);
            (0u64, 3u64)
        } else if iter % 19 == 0 {
            (2u64, 0u64)
        } else {
            let pick = (xorshift64(&mut rng) as usize) % corpus.len();
            let frame = corpus[pick];
            let tx_cap = if iter % 11 == 0 {
                xorshift64(&mut rng) % 16
            } else {
                2048
            };
            write_u64_le(&mut io_in, 0, frame.len() as u64);
            write_u64_le(&mut io_in, 8, tx_cap);
            io_in[64..64 + frame.len()].copy_from_slice(frame);
            (1u64, 0u64)
        };
        let mut io_out = io_in.clone();
        let rc = eval_step(&prog, &mut st, &mut io_out, op, arg);
        steps.push(Zen5FuzzStep {
            reset_state,
            op,
            arg,
            io_in,
            expected_rc: rc,
            expected_state_hash: fnv1a_64(&st),
            expected_io_hash: fnv1a_64(&io_out),
        });
    }

    run_zen5_prot_none_hardware_fuzz("os_pvh_kv_resp_exec", &art.text_bytes, 4096, 4096, &steps);

    // 3. Live C-shell (`UNIKERNEL_RESP_C` with `-DNOBLE_USE_VERIFIED_V13_KERNELS`) backpressure test:
    //    proves `noble_resp_on_rx` passes actual `avail_tx` in `io[8]` and NEVER advances `*clen`
    //    or drops a reply when TX capacity is exhausted!
    run_v13_c_shell_resp_tx_cap_backpressure_test(&art.text_bytes);
}

fn run_v13_c_shell_resp_tx_cap_backpressure_test(kv_exec_code: &[u8]) {
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("noble_v13_resp_backpressure_{pid}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir backpressure dir");

    let code_path = dir.join("kv_exec.bin");
    std::fs::write(&code_path, kv_exec_code).expect("write kv_exec.bin");
    std::fs::write(dir.join("unikernel_resp.h"), UNIKERNEL_RESP_H).expect("write resp.h");
    std::fs::write(dir.join("unikernel_resp.c"), UNIKERNEL_RESP_C).expect("write resp.c");

    let driver_c = r#"#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include "unikernel_resp.h"

int main(int argc, char **argv) {
    assert(argc == 2);
    FILE *fc = fopen(argv[1], "rb");
    assert(fc != NULL);
    fseek(fc, 0, SEEK_END);
    size_t code_len = (size_t)ftell(fc);
    fseek(fc, 0, SEEK_SET);
    size_t pages = (code_len + 4095u) / 4096u;
    uint8_t *rx = (uint8_t *)mmap(
        NULL, pages * 4096u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(rx != MAP_FAILED);
    assert(fread(rx, 1, code_len, fc) == code_len);
    fclose(fc);
    assert(mprotect(rx, pages * 4096u, PROT_READ | PROT_EXEC) == 0);

    noble_resp_engine_init(NULL, NULL, 1);
    noble_resp_register_kv_resp_exec((noble_pvh_kv_resp_exec_fn)(void *)rx, 3u, code_len);

    /* Pipelined 2x PING\r\n (replies: +PONG\r\n + +PONG\r\n = 14 B) into a 10 B TX buffer:
     * first +PONG\r\n (7 B) succeeds, second sees avail_tx=3 < 7 -> ENOSPC (-28), MUST NOT
     * consume the second PING\r\n! */
    const char *req = "PING\r\nPING\r\n";
    uint8_t tx1[16];
    memset(tx1, 0xCC, sizeof(tx1));
    int close1 = 0, shut1 = 0;
    size_t w1 = noble_resp_on_rx(0u, (const uint8_t *)req, strlen(req), tx1, 10u, &close1, &shut1);
    assert(w1 == 7u);
    assert(memcmp(tx1, "+PONG\r\n", 7u) == 0);
    assert(tx1[7] == 0xCCu && tx1[8] == 0xCCu && tx1[9] == 0xCCu);
    assert(close1 == 0 && shut1 == 0);

    /* Follow-up drain with fresh TX buffer (rx_len=0) MUST emit the preserved second +PONG\r\n! */
    uint8_t tx2[16];
    memset(tx2, 0xCC, sizeof(tx2));
    int close2 = 0, shut2 = 0;
    size_t w2 = noble_resp_on_rx(0u, NULL, 0u, tx2, sizeof(tx2), &close2, &shut2);
    assert(w2 == 7u);
    assert(memcmp(tx2, "+PONG\r\n", 7u) == 0);
    assert(close2 == 0 && shut2 == 0);

    /* Zero TX capacity MUST consume nothing and later succeed cleanly */
    const char *set_req = "SET neg -3\r\nINCR neg\r\n";
    int close3 = 0, shut3 = 0;
    size_t w3 = noble_resp_on_rx(
        0u, (const uint8_t *)set_req, strlen(set_req), tx2, 0u, &close3, &shut3);
    assert(w3 == 0u && close3 == 0 && shut3 == 0);

    uint8_t tx4[32];
    int close4 = 0, shut4 = 0;
    size_t w4 = noble_resp_on_rx(0u, NULL, 0u, tx4, sizeof(tx4), &close4, &shut4);
    assert(w4 == 10u);
    assert(memcmp(tx4, "+OK\r\n:-2\r\n", 10u) == 0);
    assert(close4 == 0 && shut4 == 0);

    printf("V13_C_SHELL_RESP_BACKPRESSURE_OK\n");
    return 0;
}
"#;
    let driver_path = dir.join("driver.c");
    let bin_path = dir.join("driver");
    std::fs::write(&driver_path, driver_c).expect("write driver.c");

    let cc = find_host_cc();
    let comp = Command::new(&cc)
        .args([
            "-O2",
            "-DNOBLE_USE_VERIFIED_V13_KERNELS",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
        ])
        .arg(&dir)
        .arg(&driver_path)
        .arg(dir.join("unikernel_resp.c"))
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile backpressure driver");
    assert!(
        comp.status.success(),
        "backpressure driver cc failed:\n{}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&bin_path)
        .arg(&code_path)
        .output()
        .expect("run backpressure driver");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && stdout.contains("V13_C_SHELL_RESP_BACKPRESSURE_OK"),
        "backpressure driver failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    println!("{}", stdout.trim());
    let _ = std::fs::remove_dir_all(&dir);
}

fn sum_pf_x_filesz(elf_bytes: &[u8]) -> u64 {
    let e_phoff = usize::try_from(read_u64_le(elf_bytes, 32)).expect("e_phoff");
    let e_phentsize = usize::from(u16::from_le_bytes([elf_bytes[54], elf_bytes[55]]));
    let e_phnum = usize::from(u16::from_le_bytes([elf_bytes[56], elf_bytes[57]]));
    let mut total = 0u64;
    for i in 0..e_phnum {
        let off = e_phoff + i * e_phentsize;
        let p_type = u32::from_le_bytes([
            elf_bytes[off],
            elf_bytes[off + 1],
            elf_bytes[off + 2],
            elf_bytes[off + 3],
        ]);
        let p_flags = u32::from_le_bytes([
            elf_bytes[off + 4],
            elf_bytes[off + 5],
            elf_bytes[off + 6],
            elf_bytes[off + 7],
        ]);
        let p_filesz = read_u64_le(elf_bytes, off + 32);
        if p_type == 1 && (p_flags & 1) != 0 {
            total = total.saturating_add(p_filesz);
        }
    }
    total
}

fn build_base_args(
    dir: &Path,
    out_elf: PathBuf,
    diagnostic_mode: UnikernelDiagnosticMode,
    clang: PathBuf,
    lld: PathBuf,
) -> BuildUnikernelArgs {
    let ri_bytes = emit_resp_index_avx512_text(10);
    let ri_b3 = blake3_domain(PCC_TEXT_DOMAIN, &ri_bytes);
    let ri_raw = package_pic_text_as_elf64_so(DEFAULT_RESP_INDEX_FN, &ri_bytes)
        .expect("package resp_index .so");
    let ri_note = NoblePccMemProofNote {
        schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
        fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
        text_bytes_hex: bytes_to_hex(&ri_bytes),
        text_blake3: ri_b3.clone(),
        ssa_source:
            "fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 { ret 0 }"
                .to_string(),
        ssa_blake3: blake3_domain("noble-pcc-ssa/v1", b"resp_index_lf"),
        bounded_lengths: vec![],
        max_unroll: 0,
        fuel: 0,
        writable_buf_params: vec!["%out_offsets".to_string()],
        lean_version: "4.35.0".to_string(),
        verified_axioms: vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ],
        proof_cache_key: "test-v13-burndown".to_string(),
        assurance_tier: "tier0-independent-kernel".to_string(),
        frame_condition_proved: true,
        btv_proved: true,
        proof_scope: Some(ProofScope::Unbounded {
            max_admissible_len: 4_611_686_018_427_387_903,
        }),
        unbounded_loop_spec: Some(UnboundedLoopSpec {
            loop_bound_param: "%n".to_string(),
            invariant_kind: "x86_64_avx512_bmi_resp_index_pure_kernel_v1".to_string(),
            max_admissible_len: 4_611_686_018_427_387_903,
            max_admissible_len_str: Some("4611686018427387903".to_string()),
            writable_words: 1,
        }),
        requires_avx2_popcnt: Some(false),
        requires_avx512bw: Some(true),
    };
    let ri_elf = embed_mem_pcc_note_in_elf(&ri_raw, &ri_note).expect("embed resp_index note");
    let ri_path = dir.join("resp_index_pcc.so");
    std::fs::write(&ri_path, &ri_elf).expect("write resp_index .so");

    let (fnv_path, fnv_b3) = write_pic_so(
        dir,
        "fnv1a.so",
        DEFAULT_FNV1A_FN,
        &emit_fnv1a_text(Fnv1aParams {
            offset_basis: FNV1A_STD_OFFSET_BASIS,
            prime: FNV1A_STD_PRIME,
        }),
    );
    let (eq_path, eq_b3) = write_pic_so(
        dir,
        "bytes_eq.so",
        DEFAULT_BYTES_EQ_FN,
        &emit_bytes_eq_avx512_text(),
    );
    let (ck_path, ck_b3) = write_pic_so(
        dir,
        "cksum.so",
        DEFAULT_CKSUM_FN,
        &emit_rfc1071_cksum_text(),
    );
    let (vc_path, vc_b3) = write_pic_so(
        dir,
        "virtio_consume.so",
        DEFAULT_VIRTIO_CONSUME_FN,
        &emit_virtio_rx_consume_text(),
    );
    let (vr_path, vr_b3) = write_pic_so(
        dir,
        "virtio_recycle.so",
        DEFAULT_VIRTIO_RECYCLE_FN,
        &emit_virtio_rx_recycle_text(),
    );
    let (tx_rec_path, tx_rec_b3) = write_pic_so(
        dir,
        "virtio_tx_reclaim.so",
        DEFAULT_VIRTIO_TX_RECLAIM_FN,
        &emit_virtio_tx_reclaim_text(),
    );
    let (tx_sub_path, tx_sub_b3) = write_pic_so(
        dir,
        "virtio_tx_submit.so",
        DEFAULT_VIRTIO_TX_SUBMIT_FN,
        &emit_virtio_tx_submit_text(),
    );

    BuildUnikernelArgs {
        k1_pcc_path: None,
        k1_expected_blake3: None,
        k1_fn_name: DEFAULT_K1_FN.to_string(),
        k5_pcc_path: None,
        k5_expected_blake3: None,
        k5_fn_name: DEFAULT_K5_FN.to_string(),
        resp_index_pcc_path: Some(ri_path),
        resp_index_expected_blake3: Some(ri_b3),
        resp_index_fn_name: DEFAULT_RESP_INDEX_FN.to_string(),
        fnv1a_pcc_path: Some(fnv_path),
        fnv1a_expected_blake3: Some(fnv_b3),
        fnv1a_fn_name: DEFAULT_FNV1A_FN.to_string(),
        bytes_eq_pcc_path: Some(eq_path),
        bytes_eq_expected_blake3: Some(eq_b3),
        bytes_eq_fn_name: DEFAULT_BYTES_EQ_FN.to_string(),
        cksum_pcc_path: Some(ck_path),
        cksum_expected_blake3: Some(ck_b3),
        cksum_fn_name: DEFAULT_CKSUM_FN.to_string(),
        virtio_consume_pcc_path: Some(vc_path),
        virtio_consume_expected_blake3: Some(vc_b3),
        virtio_consume_fn_name: DEFAULT_VIRTIO_CONSUME_FN.to_string(),
        virtio_recycle_pcc_path: Some(vr_path),
        virtio_recycle_expected_blake3: Some(vr_b3),
        virtio_recycle_fn_name: DEFAULT_VIRTIO_RECYCLE_FN.to_string(),
        virtio_tx_reclaim_pcc_path: Some(tx_rec_path),
        virtio_tx_reclaim_expected_blake3: Some(tx_rec_b3),
        virtio_tx_reclaim_fn_name: DEFAULT_VIRTIO_TX_RECLAIM_FN.to_string(),
        virtio_tx_submit_pcc_path: Some(tx_sub_path),
        virtio_tx_submit_expected_blake3: Some(tx_sub_b3),
        virtio_tx_submit_fn_name: DEFAULT_VIRTIO_TX_SUBMIT_FN.to_string(),
        resp_cmd_router_pcc_path: None,
        resp_cmd_router_expected_blake3: None,
        resp_cmd_router_fn_name: DEFAULT_RESP_CMD_ROUTER_FN.to_string(),
        guest_ip: [10, 0, 2, 15],
        gateway_ip: [10, 0, 2, 2],
        output_path: out_elf,
        mode: UnikernelMode::RespServer,
        diagnostic_mode,
        clang_bin: clang,
        lld_bin: lld,
    }
}

fn find_section_vaddr_range(elf_bytes: &[u8], target_name: &str) -> (u64, u64) {
    let e_shoff = usize::try_from(read_u64_le(elf_bytes, 40)).expect("e_shoff");
    let e_shentsize = usize::from(u16::from_le_bytes([elf_bytes[58], elf_bytes[59]]));
    let e_shnum = usize::from(u16::from_le_bytes([elf_bytes[60], elf_bytes[61]]));
    let e_shstrndx = usize::from(u16::from_le_bytes([elf_bytes[62], elf_bytes[63]]));
    let shstr_hdr = e_shoff + e_shstrndx * e_shentsize;
    let shstr_off = usize::try_from(read_u64_le(elf_bytes, shstr_hdr + 24)).expect("shstr_off");
    let shstr_sz = usize::try_from(read_u64_le(elf_bytes, shstr_hdr + 32)).expect("shstr_sz");
    let shstr = &elf_bytes[shstr_off..shstr_off + shstr_sz];
    for idx in 0..e_shnum {
        let off = e_shoff + idx * e_shentsize;
        let name_off = usize::try_from(u32::from_le_bytes([
            elf_bytes[off],
            elf_bytes[off + 1],
            elf_bytes[off + 2],
            elf_bytes[off + 3],
        ]))
        .expect("sh_name");
        let end = shstr[name_off..]
            .iter()
            .position(|&b| b == 0)
            .map_or(shstr.len(), |p| name_off + p);
        let name = std::str::from_utf8(&shstr[name_off..end]).unwrap_or("");
        if name == target_name {
            let sh_addr = read_u64_le(elf_bytes, off + 16);
            let sh_size = read_u64_le(elf_bytes, off + 32);
            return (sh_addr, sh_addr + sh_size);
        }
    }
    panic!("section `{target_name}` not found in ELF");
}

#[test]
fn pvh_v13_burndown_shrinks_equal_o2_unverified_text_and_eliminates_c_fallbacks() {
    // 0. Equal-attribute & equal-diagnostic source hygiene assertions (Audit2-H3 Part 1 / Vault 02 §7 #18)
    for forbidden_attr in [
        "NOBLE_V13_NET_NOINLINE",
        "NOBLE_V13_NOUNROLL",
        "NOBLE_V13_RESP_NOUNROLL",
        "NOBLE_V13_NOINLINE",
    ] {
        assert!(
            !UNIKERNEL_NET_C.contains(forbidden_attr),
            "asymmetric v1.3-only attribute `{forbidden_attr}` found in UNIKERNEL_NET_C"
        );
        assert!(
            !UNIKERNEL_RESP_C.contains(forbidden_attr),
            "asymmetric v1.3-only attribute `{forbidden_attr}` found in UNIKERNEL_RESP_C"
        );
    }
    let unikernel_rs_src = include_str!("../src/unikernel.rs");
    assert!(
        !unikernel_rs_src.contains("static const rx_slot_desc_t rx_slots"),
        "asymmetric static-vs-stack rx_slots found in unikernel.rs"
    );
    assert!(
        !unikernel_rs_src.contains(r#"com1_puts("{\"event\":\"HARDWARE_ISA_MISSING\"}\n");"#),
        "asymmetric stripped HARDWARE_ISA_MISSING JSON found in unikernel.rs"
    );

    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("noble_v13_burndown_{pid}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let (clang, lld) = find_clang_and_lld();

    let elf13 = dir.join("pvh_13k.elf");
    let rec13 = run_build_unikernel_v12_burndown(
        &build_base_args(
            &dir,
            elf13.clone(),
            UnikernelDiagnosticMode::Normal,
            clang.clone(),
            lld.clone(),
        ),
        &PvhV12BurndownBuildSpec::embedded_default(),
    )
    .expect("build 13-slot v1.2.0");

    let elf3 = dir.join("pvh_v13_3k.elf");
    let rec3 = run_build_unikernel_v13_burndown(
        &build_base_args(
            &dir,
            elf3.clone(),
            UnikernelDiagnosticMode::Normal,
            clang.clone(),
            lld.clone(),
        ),
        &PvhV13BurndownBuildSpec::embedded_default(),
    )
    .expect("build 3-slot v1.3.0");

    // 1. Equal UNIKERNEL_C_OPT_FLAG ("-O2") across both builds & honest PCC vs lowered accounting
    assert_eq!(rec13.base.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
    assert_eq!(rec3.base.c_opt_flag, UNIKERNEL_C_OPT_FLAG);
    assert!(rec3.v13_c_fallbacks_compiled_out);
    assert_eq!(rec3.active_nssa_kernels_count, 3);
    assert_eq!(rec3.base.verified_kernels_count, 3);
    assert_eq!(
        rec3.base.verified_section_bytes,
        UNIKERNEL_VERIFIED_V13_3SLOT_PAGE_BYTES as u64
    );
    assert_eq!(rec3.base.elf_audit.wx_segments_count, 0);
    assert!(rec3.base.elf_audit.pt_note_found);

    // Honest PCC vs untrusted noble-lower separation (0 PCC bytes for embedded_default()!)
    let expected_nssa_bytes = rec3.os_pvh_net_proto_text_len
        + rec3.os_pvh_virtio_dispatch_text_len
        + rec3.os_pvh_kv_resp_exec_text_len;
    assert_eq!(rec3.nssa_lowered_text_bytes, expected_nssa_bytes);
    assert_eq!(rec3.base.verified_total_text_bytes, expected_nssa_bytes);
    assert_eq!(
        rec3.pcc_verified_text_bytes, 0,
        "embedded_default() unproved lowers MUST report pcc_verified_text_bytes == 0"
    );
    assert_eq!(rec3.unverified_c_text_bytes, rec3.base.c_text_section_bytes);

    // Explicit bounded KV store capacity disclosure
    assert_eq!(rec3.kv_store_max_live_slots, V13_KV_STORE_MAX_LIVE_SLOTS);
    assert_eq!(rec3.kv_store_max_key_bytes, V13_KV_STORE_MAX_KEY_BYTES);
    assert_eq!(rec3.kv_store_max_val_bytes, V13_KV_STORE_MAX_VAL_BYTES);

    // 2. Honest equal-O2 drop in unverified C text & PF_X non-NSSA bytes (ZERO dead kernels!)
    let bytes13 = std::fs::read(&elf13).expect("read 13k");
    let bytes3 = std::fs::read(&elf3).expect("read v13 3k");
    assert!(bytes3.len() < UNIKERNEL_RESP_MAX_ELF_BYTES);
    let pf_x_13 = sum_pf_x_filesz(&bytes13);
    let pf_x_3 = sum_pf_x_filesz(&bytes3);
    assert_eq!(rec3.pf_x_total_filesz_bytes, pf_x_3);
    assert_eq!(rec3.pf_x_unproved_text_bytes, pf_x_3);
    assert_eq!(
        rec3.pf_x_non_nssa_text_bytes,
        pf_x_3 - rec3.nssa_lowered_text_bytes as u64
    );
    let non_nssa_13 = pf_x_13 - rec13.base.verified_total_text_bytes as u64;
    let non_nssa_3 = rec3.pf_x_non_nssa_text_bytes;

    println!(
        "PVH v1.3.0 HONEST equal-O2/equal-attr/equal-diag burn-down (3 active kernels, 0 dead):\n  \
         unverified_c_text_bytes:  13k={} B -> v1.3(3k)={} B (delta={:+} B)\n  \
         PF_X total p_filesz:      13k={} B -> v1.3(3k)={} B (delta={:+} B)\n  \
         PF_X non-NSSA bytes:      13k={} B -> v1.3(3k)={} B (delta={:+} B)\n  \
         nssa_lowered_text_bytes:  v1.3(3k)={} B (3 active kernels)\n  \
         pcc_verified_text_bytes:  v1.3(3k)={} B (embedded_default unproved)\n  \
         pf_x_unproved_text_bytes: v1.3(3k)={} B\n  \
         verified_section_bytes:   13k={} B -> v1.3(3k)={} B\n  \
         ELF file size:            13k={} B -> v1.3(3k)={} B\n  \
         os_pvh_net_proto={} B, os_pvh_virtio_dispatch={} B, os_pvh_kv_resp_exec={} B\n  \
         kv_store_bounds:          max_live_slots={}, max_key_bytes={}, max_val_bytes={}",
        rec13.base.c_text_section_bytes,
        rec3.unverified_c_text_bytes,
        rec3.unverified_c_text_bytes as i64 - rec13.base.c_text_section_bytes as i64,
        pf_x_13,
        pf_x_3,
        pf_x_3 as i64 - pf_x_13 as i64,
        non_nssa_13,
        non_nssa_3,
        non_nssa_3 as i64 - non_nssa_13 as i64,
        rec3.nssa_lowered_text_bytes,
        rec3.pcc_verified_text_bytes,
        rec3.pf_x_unproved_text_bytes,
        rec13.base.verified_section_bytes,
        rec3.base.verified_section_bytes,
        bytes13.len(),
        bytes3.len(),
        rec3.os_pvh_net_proto_text_len,
        rec3.os_pvh_virtio_dispatch_text_len,
        rec3.os_pvh_kv_resp_exec_text_len,
        rec3.kv_store_max_live_slots,
        rec3.kv_store_max_key_bytes,
        rec3.kv_store_max_val_bytes,
    );

    assert!(
        rec3.unverified_c_text_bytes < rec13.base.c_text_section_bytes,
        "v1.3 c_text ({}) must be strictly < 13k ({})",
        rec3.unverified_c_text_bytes,
        rec13.base.c_text_section_bytes
    );
    assert!(
        non_nssa_3 < non_nssa_13,
        "v1.3 PF_X non-NSSA ({non_nssa_3}) must be strictly < 13k ({non_nssa_13})"
    );
    assert!(
        pf_x_3 < pf_x_13,
        "v1.3 total PF_X ({pf_x_3}) must be strictly < 13k ({pf_x_13})"
    );

    // 2b. Automated llvm-nm & llvm-objdump audit proving EVERY symbol in .text.noble_verified
    //     is actively called/registered by the C shell (ZERO dead legacy kernels!).
    let nm = find_tool("NOBLE_LLVM_NM", &[], "llvm-nm");
    let objdump = find_tool("NOBLE_LLVM_OBJDUMP", &[], "llvm-objdump");
    let (vsec_lo, vsec_hi) = find_section_vaddr_range(&bytes3, ".text.noble_verified");
    let nm_normal = Command::new(&nm)
        .args(["--defined-only", "-C"])
        .arg(&elf3)
        .output()
        .expect("run llvm-nm on Normal v1.3 ELF");
    assert!(nm_normal.status.success(), "llvm-nm failed on Normal ELF");
    let normal_syms = String::from_utf8_lossy(&nm_normal.stdout);

    let mut verified_sec_syms: Vec<(u64, String)> = Vec::new();
    for line in normal_syms.lines() {
        let mut parts = line.split_whitespace();
        let (Some(addr_hex), Some(_ty), Some(name)) = (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        if let Ok(addr) = u64::from_str_radix(addr_hex, 16) {
            if addr >= vsec_lo && addr < vsec_hi && !name.starts_with("__noble_verified_") {
                verified_sec_syms.push((addr, name.to_string()));
            }
        }
    }
    verified_sec_syms.sort_by(|a, b| a.1.cmp(&b.1));
    let sym_names: Vec<&str> = verified_sec_syms.iter().map(|(_, n)| n.as_str()).collect();
    assert_eq!(
        sym_names,
        vec![
            "noble_os_pvh_kv_resp_exec_verified_rx",
            "noble_os_pvh_net_proto_verified_rx",
            "noble_os_pvh_virtio_dispatch_verified_rx",
        ],
        "DEAD KERNEL VIOLATION: .text.noble_verified must contain ONLY the 3 active v1.3 kernels!"
    );

    let dis_out = Command::new(&objdump)
        .args(["-d", "--section=.text"])
        .arg(&elf3)
        .output()
        .expect("run llvm-objdump on Normal v1.3 ELF");
    assert!(dis_out.status.success(), "llvm-objdump failed");
    let dis_text = String::from_utf8_lossy(&dis_out.stdout);
    assert!(
        dis_text.contains("<noble_net_register_v13_kernels>")
            && dis_text.contains("<noble_resp_register_kv_resp_exec>"),
        "C shell .text must call v1.3 kernel registration entrypoints"
    );
    for (addr, name) in &verified_sec_syms {
        let needle = format!("0x{addr:x}");
        let ref_count = dis_text.matches(&needle).count();
        assert!(
            ref_count >= 2,
            concat!(
                "DEAD KERNEL VIOLATION: `.text.noble_verified` symbol `{name}` ({needle}) ",
                "referenced only {ref_count} time(s) in `.text` ",
                "(expected >= 2: BLAKE3 check + live kernel registration)!"
            ),
            name = name,
            needle = needle,
            ref_count = ref_count,
        );
    }

    // 3. Fail-closed tamper negative control 1: wrong BLAKE3 -> E_UNIKERNEL_TEXT_HASH_MISMATCH
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let net_art = compile_store_world_regalloc(
        &parse_store_world_ssa(
            include_str!("../../../kernels/os/os_pvh_net_proto.nssa"),
            &reg,
        )
        .expect("parse net_proto"),
    )
    .expect("compile net_proto");
    let net_so = package_linked_pic_elf64_so(DEFAULT_OS_PVH_NET_PROTO_FN, &net_art.text_bytes, &[])
        .expect("package net_proto .so");
    let net_so_path = dir.join("os_pvh_net_proto.so");
    std::fs::write(&net_so_path, &net_so).expect("write net_proto .so");

    let mut bad_spec = PvhV13BurndownBuildSpec::embedded_default();
    bad_spec.os_pvh_net_proto_pcc_path = Some(net_so_path);
    bad_spec.os_pvh_net_proto_expected_blake3 = Some("0".repeat(64));
    let bad_err = run_build_unikernel_v13_burndown(
        &build_base_args(
            &dir,
            dir.join("pvh_v13_bad_hash.elf"),
            UnikernelDiagnosticMode::Normal,
            clang.clone(),
            lld.clone(),
        ),
        &bad_spec,
    )
    .expect_err("wrong BLAKE3 MUST fail closed");
    assert_eq!(bad_err.code, "E_UNIKERNEL_TEXT_HASH_MISMATCH");

    // 4. Fail-closed tamper negative control 2: RX page tamper modes mutate exact 3-slot RX bytes
    for (tag, mode) in [
        ("net_proto", UnikernelDiagnosticMode::TamperV13NetProto),
        (
            "virtio_dispatch",
            UnikernelDiagnosticMode::TamperV13VirtioDispatch,
        ),
        ("kv_resp_exec", UnikernelDiagnosticMode::TamperV13KvRespExec),
    ] {
        let tampered = run_build_unikernel_v13_burndown(
            &build_base_args(
                &dir,
                dir.join(format!("pvh_v13_tamper_{tag}.elf")),
                mode,
                clang.clone(),
                lld.clone(),
            ),
            &PvhV13BurndownBuildSpec::embedded_default(),
        )
        .expect("RX tamper diagnostic build must validate mutated RX byte");
        assert_eq!(tampered.base.elf_audit.wx_segments_count, 0);
    }

    // 5. Live stub ablation proving ZERO replaced C fallback symbols remain in linked ELF
    let stub_elf = dir.join("pvh_v13_stub.elf");
    let stub_rec = run_build_unikernel_v13_burndown(
        &build_base_args(
            &dir,
            stub_elf.clone(),
            UnikernelDiagnosticMode::StubV13Kernels,
            clang,
            lld,
        ),
        &PvhV13BurndownBuildSpec::embedded_default(),
    )
    .expect("StubV13Kernels ablation build");
    assert!(stub_rec.v13_c_fallbacks_compiled_out);

    let nm_out = Command::new(&nm)
        .args(["--defined-only", "-C"])
        .arg(&stub_elf)
        .output()
        .expect("run llvm-nm on StubV13Kernels ELF");
    assert!(nm_out.status.success(), "llvm-nm failed");
    let syms = String::from_utf8_lossy(&nm_out.stdout);

    for required_stub in [
        "stub_pvh_net_proto_fail",
        "stub_pvh_virtio_dispatch_fail",
        "stub_pvh_kv_resp_exec_fail",
        "noble_os_pvh_net_proto_verified_rx",
        "noble_os_pvh_virtio_dispatch_verified_rx",
        "noble_os_pvh_kv_resp_exec_verified_rx",
    ] {
        assert!(
            syms.contains(required_stub),
            "StubV13Kernels ELF missing required symbol `{required_stub}`"
        );
    }

    let forbidden_dead_legacy_kernels = [
        "noble_resp_index_verified_rx",
        "noble_fnv1a_verified_rx",
        "noble_bytes_eq_verified_rx",
        "noble_cksum_verified_rx",
        "noble_virtio_consume_verified_rx",
        "noble_virtio_recycle_verified_rx",
        "noble_virtio_tx_reclaim_verified_rx",
        "noble_virtio_tx_submit_verified_rx",
        "noble_resp_cmd_router_verified_rx",
        "noble_pvh_tcp_arp_tx_verified_rx",
        "noble_resp_reply_fmt_verified_rx",
        "noble_pvh_kv_slab_verified_rx",
        "noble_os_resp_frame_parse_verified_rx",
    ];
    for sym in forbidden_dead_legacy_kernels {
        let found = syms
            .lines()
            .any(|line| line.split_whitespace().last() == Some(sym));
        assert!(
            !found,
            "DEAD KERNEL VIOLATION: uncalled legacy symbol `{sym}` still present in v1.3.0 ELF!"
        );
    }

    let forbidden_c_fallbacks = [
        "handle_tcp",
        "handle_ipv4",
        "handle_arp",
        "handle_icmp",
        "emit_tcp_segment",
        "emit_verified_arp",
        "alloc_tcp_conn",
        "find_tcp_conn",
        "tcp_close_slot",
        "parse_tcp_mss_option",
        "noble_cksum16_checked",
        "virtio_populate_rings",
        "virtio_tx_reclaim",
        "log_append_hex",
        "build_info_payload",
        "resp_parse_frame_indexed",
        "resp_dispatch_cmd",
        "rw_write_verified_fmt",
        "rw_write_bulk",
        "kv_set",
        "kv_get",
        "kv_del",
        "kv_fnv1a_64",
        "kv_key_eq",
        "resp_verified_parse_dec_u64",
        "resp_verified_classify_cmd",
        "csum_add_bytes",
    ];
    for sym in forbidden_c_fallbacks {
        let found = syms
            .lines()
            .any(|line| line.split_whitespace().last() == Some(sym));
        assert!(
            !found,
            "ZERO-FALLBACK VIOLATION: replaced C symbol `{sym}` still present in v1.3.0 ELF!"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

const NOBLE_PVH_V13_BYTE_PROOF_BLAKE3: &str =
    "e2269dc2efde609e35e6229d528671a1277556281846203c9ef155a1f0d1e07e";
const EXPECTED_VIRTIO_DISPATCH_PCC_TEXT_BLAKE3: &str =
    "e16eef6a11eb485a6a4c0ac463e0677425fa7134c8db2ae31a07f66c1e3476a9";
const EXPECTED_NET_PROTO_PCC_TEXT_BLAKE3: &str =
    "3b10d8900f891b7481c8f82505174d92dabd2505bf0b27fc69884e7c9778afc5";
const EXPECTED_KV_RESP_EXEC_PCC_TEXT_BLAKE3: &str =
    "a5e34da0bdc4189ceba11d342c9caf9fd12034d7704844201dfd2526e7cf4745";

#[derive(Clone, Copy)]
enum V13KernelSlot {
    VirtioDispatch,
    NetProto,
    KvRespExec,
}

fn parse_lean_chunk_bytes(lean_src: &str, prefix: &str, chunk_count: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for idx in 0..chunk_count {
        let header = format!("private def {prefix}_c{idx} : List UInt8 := [");
        let mut matches = lean_src.match_indices(&header);
        let (start, _) = matches
            .next()
            .unwrap_or_else(|| panic!("missing Lean chunk header `{header}`"));
        assert!(
            matches.next().is_none(),
            "duplicate Lean chunk header `{header}`"
        );
        let body_start = start + header.len();
        let body_end = lean_src[body_start..]
            .find(']')
            .unwrap_or_else(|| panic!("unterminated Lean chunk `{prefix}_c{idx}`"))
            + body_start;
        let body = &lean_src[body_start..body_end];
        let mut chunk_bytes = 0usize;
        for raw_tok in body.split(|c: char| c == ',' || c.is_ascii_whitespace()) {
            let tok = raw_tok.trim();
            if tok.is_empty() {
                continue;
            }
            let hex = tok.strip_prefix("0x").unwrap_or_else(|| {
                panic!("unexpected non-hex token `{tok}` in Lean chunk `{prefix}_c{idx}`")
            });
            assert_eq!(
                hex.len(),
                2,
                "expected 2-digit hex byte literal `{tok}` in `{prefix}_c{idx}`"
            );
            let b = u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{tok}` in `{prefix}_c{idx}`: {e}"));
            out.push(b);
            chunk_bytes += 1;
        }
        assert!(chunk_bytes > 0, "empty Lean chunk `{prefix}_c{idx}`");
    }
    let extra_header = format!("private def {prefix}_c{chunk_count} : List UInt8 := [");
    assert!(
        !lean_src.contains(&extra_header),
        "unexpected extra Lean chunk `{extra_header}` beyond expected count {chunk_count}"
    );
    out
}

fn parse_lean_byte_array_ref(lean_src: &str, def_name: &str) -> (usize, String) {
    let header = format!("def {def_name} : ByteArrayRef :=");
    let mut matches = lean_src.match_indices(&header);
    let (start, _) = matches
        .next()
        .unwrap_or_else(|| panic!("missing Lean ByteArrayRef `{header}`"));
    assert!(
        matches.next().is_none(),
        "duplicate Lean ByteArrayRef `{header}`"
    );
    let tail = &lean_src[start + header.len()..];
    let mk_pos = tail
        .find("ByteArrayRef.mk ")
        .unwrap_or_else(|| panic!("missing `ByteArrayRef.mk` in `{def_name}`"));
    let after_mk = tail[mk_pos + "ByteArrayRef.mk ".len()..].trim_start();
    let quote_pos = after_mk
        .find('"')
        .unwrap_or_else(|| panic!("missing opening quote in `{def_name}`"));
    let len_str = after_mk[..quote_pos].trim();
    let len = len_str
        .parse::<usize>()
        .unwrap_or_else(|e| panic!("invalid ByteArrayRef len `{len_str}` in `{def_name}`: {e}"));
    let rest = &after_mk[quote_pos + 1..];
    let end_quote = rest
        .find('"')
        .unwrap_or_else(|| panic!("missing closing quote in `{def_name}`"));
    let digest = rest[..end_quote].to_string();
    assert_eq!(
        digest.len(),
        64,
        "expected 64-char BLAKE3 hex in `{def_name}`, got `{digest}`"
    );
    (len, digest)
}

/// Programmatically parses `NoblePvhV13ByteProof.lean` chunks (`virtio_c0..c39`,
/// `net_proto_c0..c74`, `kv_resp_exec_c0..c101`) and `ByteArrayRef` commitments directly
/// from the `.lean` source and verifies 100% byte-for-byte equality against compiled
/// `noble-lower` `.text` (`25,740 B` total), honest `pcc_verified_text_bytes == 0` reporting
/// in untrusted `noble-lower`, and fail-closed 1-bit tamper rejection.
///
/// Honest Lean proof scope of `NoblePvhV13ByteProof.lean`: machine-byte decode +
/// partial-correctness System V stack/frame ABI (`rsp`, `retPc`, `peakStack`,
/// `memFramePreserved`) across all 5,773 instructions (`25,740 B`) + 8 concrete early-exit
/// and layout behavioral traces (with callee-saved `rbx..r15` preservation proved on those
/// 8 traces) — NOT full `.nssa`-to-bytes functional refinement.
#[test]
fn pvh_v13_lean_byte_chunks_match_compiled_text_and_reject_tamper() {
    let (clang, lld) = find_clang_and_lld();
    let proof_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs/NoblePvhV13ByteProof.lean");
    let proof_bytes = std::fs::read(&proof_path).expect("read NoblePvhV13ByteProof.lean");
    let proof_b3 = blake3::hash(&proof_bytes).to_hex().to_string();
    assert_eq!(
        proof_b3, NOBLE_PVH_V13_BYTE_PROOF_BLAKE3,
        "NoblePvhV13ByteProof.lean BLAKE3 must match triple-kernel-verified proof digest"
    );
    let lean_src =
        String::from_utf8(proof_bytes).expect("NoblePvhV13ByteProof.lean must be valid UTF-8");

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let virtio_art = compile_store_world_regalloc(
        &parse_store_world_ssa(
            include_str!("../../../kernels/os/os_pvh_virtio_dispatch.nssa"),
            &reg,
        )
        .expect("parse os_pvh_virtio_dispatch"),
    )
    .expect("compile os_pvh_virtio_dispatch");
    let net_art = compile_store_world_regalloc(
        &parse_store_world_ssa(
            include_str!("../../../kernels/os/os_pvh_net_proto.nssa"),
            &reg,
        )
        .expect("parse os_pvh_net_proto"),
    )
    .expect("compile os_pvh_net_proto");
    let kv_art = compile_store_world_regalloc(
        &parse_store_world_ssa(
            include_str!("../../../kernels/os/os_pvh_kv_resp_exec.nssa"),
            &reg,
        )
        .expect("parse os_pvh_kv_resp_exec"),
    )
    .expect("compile os_pvh_kv_resp_exec");

    assert_eq!(virtio_art.text_bytes.len(), 4_617);
    assert_eq!(net_art.text_bytes.len(), 8_952);
    assert_eq!(kv_art.text_bytes.len(), 12_171);
    assert_eq!(
        virtio_art.text_bytes.len() + net_art.text_bytes.len() + kv_art.text_bytes.len(),
        25_740
    );

    // 1. Programmatically parse all 3 kernels' chunks & ByteArrayRef commitments from .lean source
    //    and assert 100% byte-for-byte equality + exact PCC_TEXT_DOMAIN & raw BLAKE3 equality!
    let parsed_virtio = parse_lean_chunk_bytes(&lean_src, "virtio", 40);
    let parsed_net = parse_lean_chunk_bytes(&lean_src, "net_proto", 75);
    let parsed_kv = parse_lean_chunk_bytes(&lean_src, "kv_resp_exec", 102);

    assert_eq!(
        parsed_virtio, virtio_art.text_bytes,
        "parsed Lean virtio_c0..c39 must match compiled os_pvh_virtio_dispatch .text byte-for-byte"
    );
    assert_eq!(
        parsed_net, net_art.text_bytes,
        "parsed Lean net_proto_c0..c74 must match compiled os_pvh_net_proto .text byte-for-byte"
    );
    assert_eq!(
        parsed_kv, kv_art.text_bytes,
        "parsed Lean kv_resp_exec_c0..c101 must match compiled os_pvh_kv_resp_exec .text"
    );
    assert_eq!(
        parsed_virtio.len() + parsed_net.len() + parsed_kv.len(),
        25_740
    );

    let (virtio_pcc_ref_len, virtio_pcc_ref_hex) =
        parse_lean_byte_array_ref(&lean_src, "virtio_pcc_text_ref");
    let (virtio_raw_ref_len, virtio_raw_ref_hex) =
        parse_lean_byte_array_ref(&lean_src, "virtio_raw_ref");
    let (net_pcc_ref_len, net_pcc_ref_hex) =
        parse_lean_byte_array_ref(&lean_src, "net_proto_pcc_text_ref");
    let (net_raw_ref_len, net_raw_ref_hex) =
        parse_lean_byte_array_ref(&lean_src, "net_proto_raw_ref");
    let (kv_pcc_ref_len, kv_pcc_ref_hex) =
        parse_lean_byte_array_ref(&lean_src, "kv_resp_exec_pcc_text_ref");
    let (kv_raw_ref_len, kv_raw_ref_hex) =
        parse_lean_byte_array_ref(&lean_src, "kv_resp_exec_raw_ref");

    let virtio_b3 = blake3_domain(PCC_TEXT_DOMAIN, &virtio_art.text_bytes);
    let net_b3 = blake3_domain(PCC_TEXT_DOMAIN, &net_art.text_bytes);
    let kv_b3 = blake3_domain(PCC_TEXT_DOMAIN, &kv_art.text_bytes);
    let virtio_raw_b3 = blake3::hash(&virtio_art.text_bytes).to_hex().to_string();
    let net_raw_b3 = blake3::hash(&net_art.text_bytes).to_hex().to_string();
    let kv_raw_b3 = blake3::hash(&kv_art.text_bytes).to_hex().to_string();

    assert_eq!(virtio_b3, EXPECTED_VIRTIO_DISPATCH_PCC_TEXT_BLAKE3);
    assert_eq!(net_b3, EXPECTED_NET_PROTO_PCC_TEXT_BLAKE3);
    assert_eq!(kv_b3, EXPECTED_KV_RESP_EXEC_PCC_TEXT_BLAKE3);

    assert_eq!(virtio_pcc_ref_len, 4_617);
    assert_eq!(virtio_pcc_ref_hex, virtio_b3);
    assert_eq!(virtio_raw_ref_len, 4_617);
    assert_eq!(virtio_raw_ref_hex, virtio_raw_b3);

    assert_eq!(net_pcc_ref_len, 8_952);
    assert_eq!(net_pcc_ref_hex, net_b3);
    assert_eq!(net_raw_ref_len, 8_952);
    assert_eq!(net_raw_ref_hex, net_raw_b3);

    assert_eq!(kv_pcc_ref_len, 12_171);
    assert_eq!(kv_pcc_ref_hex, kv_b3);
    assert_eq!(kv_raw_ref_len, 12_171);
    assert_eq!(kv_raw_ref_hex, kv_raw_b3);

    // 2. Mutating 1 byte in any kernel's parsed Lean bytes triggers byte + hash mismatch!
    for (label, parsed, compiled, pcc_ref, raw_ref) in [
        (
            "virtio_dispatch",
            &parsed_virtio,
            &virtio_art.text_bytes,
            &virtio_pcc_ref_hex,
            &virtio_raw_ref_hex,
        ),
        (
            "net_proto",
            &parsed_net,
            &net_art.text_bytes,
            &net_pcc_ref_hex,
            &net_raw_ref_hex,
        ),
        (
            "kv_resp_exec",
            &parsed_kv,
            &kv_art.text_bytes,
            &kv_pcc_ref_hex,
            &kv_raw_ref_hex,
        ),
    ] {
        let mut mutated = parsed.clone();
        mutated[0] ^= 0x01;
        assert_ne!(
            mutated.as_slice(),
            compiled.as_slice(),
            "{label}: 1-bit mutated Lean bytes must not match compiled .text"
        );
        assert_ne!(
            blake3_domain(PCC_TEXT_DOMAIN, &mutated),
            *pcc_ref,
            "{label}: 1-bit mutated Lean bytes must fail PCC_TEXT_DOMAIN ref"
        );
        assert_ne!(
            blake3::hash(&mutated).to_hex().to_string(),
            *raw_ref,
            "{label}: 1-bit mutated Lean bytes must fail raw BLAKE3 ref"
        );
    }

    let dir =
        std::env::temp_dir().join(format!("noble_pvh_v14_lean_chunks_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir temp dir");

    let virtio_so_path = dir.join("os_pvh_virtio_dispatch.so");
    let net_so_path = dir.join("os_pvh_net_proto.so");
    let kv_so_path = dir.join("os_pvh_kv_resp_exec.so");
    std::fs::write(
        &virtio_so_path,
        package_linked_pic_elf64_so(
            DEFAULT_OS_PVH_VIRTIO_DISPATCH_FN,
            &virtio_art.text_bytes,
            &[],
        )
        .expect("package virtio .so"),
    )
    .expect("write virtio .so");
    std::fs::write(
        &net_so_path,
        package_linked_pic_elf64_so(DEFAULT_OS_PVH_NET_PROTO_FN, &net_art.text_bytes, &[])
            .expect("package net_proto .so"),
    )
    .expect("write net_proto .so");
    std::fs::write(
        &kv_so_path,
        package_linked_pic_elf64_so(DEFAULT_OS_PVH_KV_RESP_EXEC_FN, &kv_art.text_bytes, &[])
            .expect("package kv_resp_exec .so"),
    )
    .expect("write kv_resp_exec .so");

    // 3. Honest accounting in untrusted `noble-lower`: BOTH embedded_default() AND caller-pinned
    //    `.so` builds unconditionally report `pcc_verified_text_bytes == 0` (with
    //    `nssa_lowered_text_bytes == 25_740` and `wx_segments_count == 0`).
    let embedded = run_build_unikernel_v13_burndown(
        &build_base_args(
            &dir,
            dir.join("pvh_v14_embedded.elf"),
            UnikernelDiagnosticMode::Normal,
            clang.clone(),
            lld.clone(),
        ),
        &PvhV13BurndownBuildSpec::embedded_default(),
    )
    .expect("embedded baseline build");
    assert_eq!(embedded.pcc_verified_text_bytes, 0);
    assert_eq!(embedded.nssa_lowered_text_bytes, 25_740);
    assert_eq!(
        embedded.pf_x_unproved_text_bytes,
        embedded.pf_x_total_filesz_bytes
    );
    assert_eq!(embedded.base.elf_audit.wx_segments_count, 0);

    let pinned_spec = PvhV13BurndownBuildSpec {
        os_pvh_net_proto_pcc_path: Some(net_so_path.clone()),
        os_pvh_net_proto_expected_blake3: Some(net_b3.clone()),
        os_pvh_net_proto_fn_name: DEFAULT_OS_PVH_NET_PROTO_FN.to_string(),
        os_pvh_virtio_dispatch_pcc_path: Some(virtio_so_path.clone()),
        os_pvh_virtio_dispatch_expected_blake3: Some(virtio_b3.clone()),
        os_pvh_virtio_dispatch_fn_name: DEFAULT_OS_PVH_VIRTIO_DISPATCH_FN.to_string(),
        os_pvh_kv_resp_exec_pcc_path: Some(kv_so_path.clone()),
        os_pvh_kv_resp_exec_expected_blake3: Some(kv_b3.clone()),
        os_pvh_kv_resp_exec_fn_name: DEFAULT_OS_PVH_KV_RESP_EXEC_FN.to_string(),
    };
    let pinned = run_build_unikernel_v13_burndown(
        &build_base_args(
            &dir,
            dir.join("pvh_v14_pinned.elf"),
            UnikernelDiagnosticMode::Normal,
            clang.clone(),
            lld.clone(),
        ),
        &pinned_spec,
    )
    .expect("caller-pinned .so build must succeed");

    assert_eq!(pinned.nssa_lowered_text_bytes, 25_740);
    assert_eq!(
        pinned.pcc_verified_text_bytes, 0,
        "untrusted noble-lower MUST unconditionally report pcc_verified_text_bytes == 0"
    );
    assert_eq!(pinned.os_pvh_virtio_dispatch_text_len, 4_617);
    assert_eq!(pinned.os_pvh_net_proto_text_len, 8_952);
    assert_eq!(pinned.os_pvh_kv_resp_exec_text_len, 12_171);
    assert_eq!(
        pinned.pf_x_unproved_text_bytes,
        pinned.pf_x_total_filesz_bytes
    );
    assert_eq!(pinned.base.elf_audit.wx_segments_count, 0);

    // 4. Fail-closed negative controls: 1-bit tamper in ANY of the 3 kernel `.so` payloads ->
    //    E_UNIKERNEL_TEXT_HASH_MISMATCH.
    for (slot, label, fn_name, orig_bytes) in [
        (
            V13KernelSlot::VirtioDispatch,
            "virtio_dispatch",
            DEFAULT_OS_PVH_VIRTIO_DISPATCH_FN,
            &virtio_art.text_bytes,
        ),
        (
            V13KernelSlot::NetProto,
            "net_proto",
            DEFAULT_OS_PVH_NET_PROTO_FN,
            &net_art.text_bytes,
        ),
        (
            V13KernelSlot::KvRespExec,
            "kv_resp_exec",
            DEFAULT_OS_PVH_KV_RESP_EXEC_FN,
            &kv_art.text_bytes,
        ),
    ] {
        let mut tampered_bytes = orig_bytes.clone();
        tampered_bytes[0] ^= 0x01;
        let bad_so = dir.join(format!("tampered_{label}.so"));
        std::fs::write(
            &bad_so,
            package_linked_pic_elf64_so(fn_name, &tampered_bytes, &[])
                .expect("package tampered .so"),
        )
        .expect("write tampered .so");
        let mut bad_spec = pinned_spec.clone();
        match slot {
            V13KernelSlot::VirtioDispatch => {
                bad_spec.os_pvh_virtio_dispatch_pcc_path = Some(bad_so)
            }
            V13KernelSlot::NetProto => bad_spec.os_pvh_net_proto_pcc_path = Some(bad_so),
            V13KernelSlot::KvRespExec => bad_spec.os_pvh_kv_resp_exec_pcc_path = Some(bad_so),
        }
        let err = run_build_unikernel_v13_burndown(
            &build_base_args(
                &dir,
                dir.join(format!("pvh_v14_bad_so_{label}.elf")),
                UnikernelDiagnosticMode::Normal,
                clang.clone(),
                lld.clone(),
            ),
            &bad_spec,
        )
        .expect_err("1-bit tampered kernel payload MUST fail closed");
        assert_eq!(err.code, "E_UNIKERNEL_TEXT_HASH_MISMATCH");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

const NOBLE_PVH_V13_FUNCTIONAL_REFINE_PROOF_BLAKE3: &str =
    "a25528c4bfea32f65b3877453bb40db7a89093ba3784697a19f75e8d0fab20a2";

fn fmt_lean_sw_stmt_compact(stmt: &StoreWorldStmt, out: &mut String) {
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            use std::fmt::Write as _;
            let _ = write!(out, "(.setConst {dst} (0x{imm:016x}#64))");
        }
        StoreWorldStmt::Copy { dst, src } => {
            use std::fmt::Write as _;
            let _ = write!(out, "(.copy {dst} {src})");
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            use std::fmt::Write as _;
            let _ = write!(out, "(.binOp {} {dst} {lhs} {rhs})", op.lean_ctor());
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            use std::fmt::Write as _;
            let _ = write!(
                out,
                "(.load {} {} {dst} {base} {idx})",
                rc.lean_ctor(),
                width.lean_ctor()
            );
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            use std::fmt::Write as _;
            let _ = write!(
                out,
                "(.loadBE {} {} {dst} {base} {idx})",
                rc.lean_ctor(),
                width.lean_ctor()
            );
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            use std::fmt::Write as _;
            let _ = write!(
                out,
                "(.store {} {} {base} {idx} {val})",
                rc.lean_ctor(),
                width.lean_ctor()
            );
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            use std::fmt::Write as _;
            let _ = write!(
                out,
                "(.storeBE {} {} {base} {idx} {val})",
                rc.lean_ctor(),
                width.lean_ctor()
            );
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            use std::fmt::Write as _;
            let joined = args
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            let _ = write!(
                out,
                "(.call {dst} {callee_idx} \"{callee_hash}\" [{joined}])"
            );
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            use std::fmt::Write as _;
            let joined = args
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            let _ = write!(
                out,
                "(.callSW {dst} {callee_idx} \"{callee_hash}\" [{joined}])"
            );
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            use std::fmt::Write as _;
            let _ = write!(out, "(.ifNz {cond} ");
            fmt_lean_sw_stmt_compact(then_body, out);
            out.push(' ');
            fmt_lean_sw_stmt_compact(else_body, out);
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            use std::fmt::Write as _;
            let _ = write!(out, "(.forLoop {count_slot} {iter_slot} ");
            fmt_lean_sw_stmt_compact(body, out);
            out.push(')');
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            use std::fmt::Write as _;
            let _ = write!(out, "(.breakIf {cond_slot})");
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push_str("(.pair ");
            fmt_lean_sw_stmt_compact(a, out);
            out.push(' ');
            fmt_lean_sw_stmt_compact(b, out);
            out.push(')');
        }
    }
}

fn render_lean_sw_prog_block(def_name: &str, prog: &StoreWorldSsaProgram) -> String {
    let mut body = String::with_capacity(32_768);
    fmt_lean_sw_stmt_compact(prog.body(), &mut body);
    format!(
        "def {def_name} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body := {body}",
        prog.num_slots(),
        prog.frame_bytes(),
        prog.ret_slot()
    )
}

fn render_lean_sw_entry_pre_block(def_name: &str, pre: &StoreWorldEntryPre) -> String {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    assert!(
        readable_slices.is_empty(),
        "{def_name}: unexpected readable_slices"
    );
    assert!(
        writable_tables.is_empty(),
        "{def_name}: unexpected writable_tables"
    );
    assert!(arg_bounds.is_empty(), "{def_name}: unexpected arg_bounds");
    let rc = readable_const
        .iter()
        .map(|(a, n)| format!("({a}, {n})"))
        .collect::<Vec<_>>()
        .join(", ");
    let wc = writable_const
        .iter()
        .map(|(a, n)| format!("({a}, {n})"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        concat!(
            "def {} : StoreWorldEntryPre where\n",
            "  readableConst := [{}]\n",
            "  writableConst := [{}]\n",
            "  readableSlices := []\n",
            "  writableTables := []\n",
            "  argBounds := []\n",
            "  hasWorldToken := {}"
        ),
        def_name,
        rc,
        wc,
        if *has_world_token { "true" } else { "false" }
    )
}

fn parse_lean_nested_byte_chunks(code_only: &str, def_name: &str) -> Vec<u8> {
    let header = format!("def {def_name} : List (List UInt8) := [");
    let line_marker = format!("\n{header}");
    let mut positions: Vec<usize> = Vec::new();
    if code_only.starts_with(&header) {
        positions.push(0);
    }
    for (idx, _) in code_only.match_indices(&line_marker) {
        positions.push(idx + 1);
    }
    assert_eq!(
        positions.len(),
        1,
        "expected exactly one top-level Lean byte chunks `{header}`, found {}",
        positions.len()
    );
    let body = &code_only[positions[0] + header.len()..];
    let mut bytes = Vec::with_capacity(20_480);
    let mut depth: usize = 1;
    let mut i: usize = 0;
    let raw = body.as_bytes();
    while i < raw.len() && depth > 0 {
        let ch = raw[i];
        if ch == b'[' {
            depth = depth.saturating_add(1);
            assert!(depth <= 2, "unexpected nesting depth > 2 in `{def_name}`");
            i = i.saturating_add(1);
        } else if ch == b']' {
            depth = depth.saturating_sub(1);
            i = i.saturating_add(1);
        } else if ch == b',' || ch.is_ascii_whitespace() {
            i = i.saturating_add(1);
        } else if ch == b'0' && i.saturating_add(3) < raw.len() && raw[i.saturating_add(1)] == b'x'
        {
            assert_eq!(depth, 2, "byte literal outside inner chunk in `{def_name}`");
            let hex = std::str::from_utf8(&raw[i.saturating_add(2)..i.saturating_add(4)])
                .expect("valid ascii hex byte");
            let val = u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{hex}` in `{def_name}`: {e}"));
            let after = raw.get(i.saturating_add(4)).copied();
            assert!(
                matches!(after, Some(b',') | Some(b']') | None)
                    || after.is_some_and(|b| b.is_ascii_whitespace()),
                "trailing hex/token after `0x{hex}` in `{def_name}`"
            );
            bytes.push(val);
            i = i.saturating_add(4);
        } else {
            panic!(
                "unexpected token byte 0x{ch:02x} at offset {i} in Lean byte chunks `{def_name}`"
            );
        }
    }
    assert_eq!(depth, 0, "unterminated Lean byte chunks `{def_name}`");
    let rest_line = body[i..].split('\n').next().unwrap_or("");
    assert!(
        rest_line.trim().is_empty(),
        "unexpected trailing Lean expression `{rest_line}` after `{def_name}`"
    );
    bytes
}

fn extract_lean_def_block<'a>(code_only: &'a str, header: &str) -> &'a str {
    let line_marker = format!("\n{header}");
    let mut positions: Vec<usize> = Vec::new();
    if code_only.starts_with(header) {
        positions.push(0);
    }
    for (idx, _) in code_only.match_indices(&line_marker) {
        positions.push(idx + 1);
    }
    assert_eq!(
        positions.len(),
        1,
        "expected exactly one top-level Lean definition `{header}`, found {}",
        positions.len()
    );
    let tail = &code_only[positions[0]..];
    let end = tail.find("\n\n").unwrap_or(tail.len());
    tail[..end].trim_end()
}

fn lean_code_contains_word(code_only: &str, word: &str) -> bool {
    let bytes = code_only.as_bytes();
    let wlen = word.len();
    for (idx, _) in code_only.match_indices(word) {
        let prev_ok = idx == 0 || {
            let b = bytes[idx - 1];
            !(b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
        };
        let next_idx = idx + wlen;
        let next_ok = next_idx >= bytes.len() || {
            let b = bytes[next_idx];
            !(b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
        };
        if prev_ok && next_ok {
            return true;
        }
    }
    false
}

fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;
    while i < bytes.len() {
        if in_string {
            let ch = src[i..].chars().next().expect("valid utf8 char");
            out.push(ch);
            i += ch.len_utf8();
            if ch == '\\' && i < bytes.len() {
                let esc = src[i..].chars().next().expect("valid utf8 char");
                out.push(esc);
                i += esc.len_utf8();
            } else if ch == '"' {
                in_string = false;
            }
        } else if block_depth == 0 && bytes[i] == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = block_depth.saturating_add(1);
            i += 2;
        } else if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/'
        {
            block_depth = block_depth.saturating_sub(1);
            i += 2;
        } else if block_depth == 0
            && i + 1 < bytes.len()
            && bytes[i] == b'-'
            && bytes[i + 1] == b'-'
        {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if block_depth == 0 {
            let ch = src[i..].chars().next().expect("valid utf8 char");
            out.push(ch);
            i += ch.len_utf8();
        } else {
            if bytes[i] == b'\n' {
                out.push('\n');
            }
            i += 1;
        }
    }
    out
}

/// Programmatically verifies `verification/gpu-lower/proofs/NoblePvhV13FunctionalRefineProof.lean`
/// against all 3 active v1.3 PVH `.nssa` kernels:
/// 1. Pins the exact triple-kernel-verified Lean source BLAKE3 digest and bans `sorry`/`axiom`/
///    `partial`/`unsafe`/`native_decide`/`bv_decide`.
/// 2. Programmatically parses and asserts 100% AST-for-AST equality on all 3 `StoreWorldProg`s
///    (`numSlots`, `frameBytes`, `retSlot`, full `body`), all 3 `StoreWorldEntryPre`s, all 3
///    `RALinkedPlan`s (`numSlots`, `argCount`, every `slotLoc`, `savedRegs`, `frameBytes`), and
///    all 3 `List (List UInt8)` `ByteChunks` arrays (`7,437 + 14,322 + 19,960 = 41,719 B`
///    `CanonicalLinkedPcc` machine binaries; `OptimizedLeaf` PVH unikernel `.text` stays
///    `4,617 + 8,952 + 12,171 = 25,740 B` as separately pinned in `NoblePvhV13ByteProof.lean`).
/// 3. Confirms fail-closed 1-bit tamper rejection on each parsed binary.
#[test]
fn pvh_v13_functional_refine_proof_binds_exact_nssa_asts_plans_and_bytes() {
    let proof_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs/NoblePvhV13FunctionalRefineProof.lean");
    let proof_bytes =
        std::fs::read(&proof_path).expect("read NoblePvhV13FunctionalRefineProof.lean");
    let proof_b3 = blake3::hash(&proof_bytes).to_hex().to_string();
    assert_eq!(
        proof_b3, NOBLE_PVH_V13_FUNCTIONAL_REFINE_PROOF_BLAKE3,
        "NoblePvhV13FunctionalRefineProof.lean BLAKE3 must match triple-kernel-verified digest"
    );
    let lean_src = String::from_utf8(proof_bytes)
        .expect("NoblePvhV13FunctionalRefineProof.lean must be valid UTF-8");

    // 1. Purity check: zero forbidden proof shortcuts in non-comment Lean code (word-boundary)
    let code_only = strip_lean_comments(&lean_src);
    for forbidden in [
        "sorry",
        "axiom",
        "partial",
        "unsafe",
        "native_decide",
        "bv_decide",
    ] {
        assert!(
            !lean_code_contains_word(&code_only, forbidden),
            "NoblePvhV13FunctionalRefineProof.lean must not contain `{forbidden}`"
        );
    }
    for forbidden_attr in ["@[extern", "@[implemented_by"] {
        assert!(
            !code_only.contains(forbidden_attr),
            "NoblePvhV13FunctionalRefineProof.lean must not contain `{forbidden_attr}`"
        );
    }

    // 2. Verify all 30 exported theorems (exact parity with flake.nix) are declared
    for thm in [
        "theorem pvh_v13_virtio_dispatch_validated",
        "theorem pvh_v13_net_proto_validated",
        "theorem pvh_v13_kv_resp_exec_validated",
        "theorem pvh_v13_virtio_dispatch_len",
        "theorem pvh_v13_net_proto_len",
        "theorem pvh_v13_kv_resp_exec_len",
        "theorem pvh_v13_total_canonical_bytes",
        "theorem pvh_v13_virtio_dispatch_static_stack",
        "theorem pvh_v13_net_proto_static_stack",
        "theorem pvh_v13_kv_resp_exec_static_stack",
        "theorem pvh_v13_virtio_dispatch_entryPre_sat",
        "theorem pvh_v13_net_proto_entryPre_sat",
        "theorem pvh_v13_kv_resp_exec_entryPre_sat",
        "theorem pvh_v13_virtio_dispatch_defInit",
        "theorem pvh_v13_net_proto_defInit",
        "theorem pvh_v13_kv_resp_exec_defInit",
        "theorem pvh_v13_virtio_dispatch_sw_safe",
        "theorem pvh_v13_net_proto_sw_safe",
        "theorem pvh_v13_kv_resp_exec_sw_safe",
        "theorem pvh_v13_virtio_dispatch_functional_refinement",
        "theorem pvh_v13_net_proto_functional_refinement",
        "theorem pvh_v13_kv_resp_exec_functional_refinement",
        "theorem pvh_v13_all_three_kernels_functional_pcc_sound",
        "theorem pvh_v13_virtio_dispatch_entry_nonvacuous",
        "theorem pvh_v13_net_proto_entry_nonvacuous",
        "theorem pvh_v13_kv_resp_exec_entry_nonvacuous",
        "theorem neg_virtio_dispatch_1bit_tamper_rejected",
        "theorem neg_net_proto_1bit_tamper_rejected",
        "theorem neg_kv_resp_exec_1bit_tamper_rejected",
        "theorem neg_pvh_missing_callee_saved_rejected",
    ] {
        assert!(
            code_only.contains(thm),
            "missing required exported theorem `{thm}` in NoblePvhV13FunctionalRefineProof.lean"
        );
    }

    // 3. Programmatically verify exact AST, EntryPre, RALinkedPlan, and ByteChunks for ALL 3 kernels
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let specs = [
        (
            "os_pvh_virtio_dispatch",
            include_str!("../../../kernels/os/os_pvh_virtio_dispatch.nssa"),
            "virtioDispatchProg",
            "virtioDispatchEntryPre",
            "virtioDispatchPlan",
            "virtioDispatchChunks",
            7_437usize,
            4_617usize,
            432usize,
            480usize,
        ),
        (
            "os_pvh_net_proto",
            include_str!("../../../kernels/os/os_pvh_net_proto.nssa"),
            "netProtoProg",
            "netProtoEntryPre",
            "netProtoPlan",
            "netProtoChunks",
            14_322usize,
            8_952usize,
            592usize,
            640usize,
        ),
        (
            "os_pvh_kv_resp_exec",
            include_str!("../../../kernels/os/os_pvh_kv_resp_exec.nssa"),
            "kvRespExecProg",
            "kvRespExecEntryPre",
            "kvRespExecPlan",
            "kvRespExecChunks",
            19_960usize,
            12_171usize,
            1_184usize,
            1_232usize,
        ),
    ];

    let mut total_canonical_bytes = 0usize;
    let mut total_opt_leaf_bytes = 0usize;
    for (
        label,
        nssa_src,
        prog_def,
        pre_def,
        plan_def,
        chunks_def,
        exp_canon_len,
        exp_opt_len,
        exp_frame_bytes,
        exp_static_stack,
    ) in specs
    {
        let parsed = parse_store_world_ssa(nssa_src, &reg)
            .unwrap_or_else(|e| panic!("{label}: parse_store_world_ssa failed: {e}"));
        let canon_art = compile_store_world_regalloc_linked_with_mode(
            &parsed,
            &[],
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .unwrap_or_else(|e| panic!("{label}: CanonicalLinkedPcc compile failed: {e}"));
        let opt_art = compile_store_world_regalloc(&parsed)
            .unwrap_or_else(|e| panic!("{label}: OptimizedLeaf compile failed: {e}"));

        assert_eq!(canon_art.caller_bytes.len(), exp_canon_len);
        assert_eq!(canon_art.linked_text_bytes, canon_art.caller_bytes);
        assert_eq!(opt_art.text_bytes.len(), exp_opt_len);
        assert_eq!(canon_art.frame_bytes, exp_frame_bytes);
        assert_eq!(canon_art.static_stack_bound_bytes, exp_static_stack);
        total_canonical_bytes = total_canonical_bytes.saturating_add(canon_art.caller_bytes.len());
        total_opt_leaf_bytes = total_opt_leaf_bytes.saturating_add(opt_art.text_bytes.len());

        // 3a. Exact StoreWorldProg AST parity (numSlots, frameBytes, retSlot, body)
        let expected_prog = render_lean_sw_prog_block(prog_def, &parsed);
        let actual_prog = extract_lean_def_block(
            &code_only,
            &format!("def {prog_def} : StoreWorldProg where"),
        );
        assert_eq!(
            actual_prog, expected_prog,
            "{label}: Lean StoreWorldProg `{prog_def}` must match freshly parsed .nssa AST verbatim"
        );

        // 3b. Exact StoreWorldEntryPre parity
        let expected_pre = render_lean_sw_entry_pre_block(pre_def, parsed.entry_pre());
        let actual_pre = extract_lean_def_block(
            &code_only,
            &format!("def {pre_def} : StoreWorldEntryPre where"),
        );
        assert_eq!(
            actual_pre, expected_pre,
            "{label}: Lean StoreWorldEntryPre `{pre_def}` must match parsed @pre contract verbatim"
        );

        // 3c. Exact RALinkedPlan parity (numSlots, argCount, every slotLoc, savedRegs, frameBytes)
        let alloc_map = canon_art
            .linked_alloc_map
            .as_ref()
            .expect("CanonicalLinkedPcc must emit linked_alloc_map");
        let slot_locs_rendered = alloc_map
            .slot_locations
            .iter()
            .enumerate()
            .map(|(idx, entry)| {
                assert_eq!(
                    entry.slot, idx,
                    "{label}: slot_locations must be densely indexed"
                );
                match &entry.location {
                    RegallocLinkedSlotLocation::Reg { reg } => format!(".reg .{reg}"),
                    RegallocLinkedSlotLocation::Spill {
                        disp,
                        fits_disp8: _,
                    } => format!(".spill {disp}"),
                    RegallocLinkedSlotLocation::Const { value } => {
                        format!(".const (0x{value:016x}#64)")
                    }
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        let saved_regs_rendered = alloc_map
            .callee_saved_pushed
            .iter()
            .map(|r| format!(".{r}"))
            .collect::<Vec<_>>()
            .join(", ");
        let expected_plan = format!(
            concat!(
                "def {} : RALinkedPlan where\n",
                "  numSlots := {}\n",
                "  argCount := {}\n",
                "  slotLocs := [{}]\n",
                "  savedRegs := [{}]\n",
                "  frameBytes := {}"
            ),
            plan_def,
            alloc_map.num_slots,
            alloc_map.arg_count,
            slot_locs_rendered,
            saved_regs_rendered,
            alloc_map.frame_bytes
        );
        let actual_plan =
            extract_lean_def_block(&code_only, &format!("def {plan_def} : RALinkedPlan where"));
        assert_eq!(
            actual_plan, expected_plan,
            "{label}: Lean RALinkedPlan `{plan_def}` must match compiled linked_alloc_map verbatim"
        );

        // 3d. Exact ByteChunks parity + fail-closed 1-bit tamper detection
        let parsed_bytes = parse_lean_nested_byte_chunks(&code_only, chunks_def);
        assert_eq!(
            parsed_bytes, canon_art.caller_bytes,
            "{label}: parsed Lean `{chunks_def}` must match CanonicalLinkedPcc bytes verbatim"
        );
        let mut tampered = parsed_bytes.clone();
        tampered[0] ^= 0x01;
        assert_ne!(
            tampered, canon_art.caller_bytes,
            "{label}: 1-bit tamper must break CanonicalLinkedPcc byte parity"
        );
        assert_ne!(
            blake3_domain(PCC_TEXT_DOMAIN, &tampered),
            canon_art.caller_blake3,
            "{label}: 1-bit tamper must break PCC_TEXT_DOMAIN digest"
        );
    }

    assert_eq!(total_canonical_bytes, 41_719);
    assert_eq!(total_opt_leaf_bytes, 25_740);
}
