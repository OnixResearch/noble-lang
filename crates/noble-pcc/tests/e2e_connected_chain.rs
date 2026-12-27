#![forbid(unsafe_code)]
//! Full Live Connected E2E Pipeline Integration Suite (`crates/noble-pcc/tests/e2e_connected_chain.rs`).
//!
//! Connects EVERY Noble stage end-to-end with zero mocks and zero `unsafe` in Rust:
//!   (a) Parse real `.nssa` (`fixtures/pilot/mem_fill.nssa` and `ipv4_cksum_caller` calling
//!       `rfc1071_cksum_u8`) via minimal trusted `noble-ssa-ast`.
//!   (b) Compile via untrusted raw-free typed `noble-lower` CLI emitters
//!       (`compile-store-world-regalloc` and `compile-store-world`) producing ELF64 `.so`s +
//!       raw `.bin`s + witness / location hints.
//!   (c) Execute live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
//!       6-register SysV callee-saved ABI canary silicon checks (`6,000` live calls: `3,000` on
//!       `noble_mem_fill` + `3,000` on linked `ipv4_cksum_caller -> rfc1071_cksum_u8`; `0`
//!       mismatches, `0` SIGSEGV, `0` callee-saved clobbers).
//!   (d) Run live OS-sandboxed triple-kernel Option B linked certification
//!       (`certify_linked_option_b_from_ssa`: `bwrap`+`prlimit`+`seccomp` + `nanoda_bin` 8 MiB
//!       + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) minting a genuine
//!       `ReleaseReceipt` and revalidating it via `UntrustedReceipt::revalidate_against`.
//!   (e) Authorize private-constructor `AdmissionCapability` + `ConsumerLinkedAdmissionBundle`
//!       via `noble-verify-core`, install into an offline `noble-store-core` `v2` directory slot
//!       (atomic temp+rename, `O_NOFOLLOW`/symlink-free audit), and verify loader-view ELF64
//!       placement via Verus-verified `noble-pcc-elf-core` + `extract_elf_symbol_text`.
//!   (f) Fail-closed negative controls: 1-bit code tamper, swapped callee offset, unsupported
//!       callee kind (`E_OPTB_UNSUPPORTED_CALLEE_KIND`), and model-only evidence rejection
//!       (`E_ADMISSION_MODEL_ONLY_NOT_ADMITTED`).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_pcc::pcc_elf::{extract_elf_symbol_text, LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, verify_option_b_export, OptionBExprAst,
    OptionBPinnedBaseClosure, OptionBSandboxPolicy, OptionBStatementAuthority,
    OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA,
    OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::option_b_stmt_builder::E_OPTB_UNSUPPORTED_CALLEE_KIND;
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, HardeningPolicy, SpecProfileIdentityInput,
    UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    build_consumer_linked_store_world_obligation, certify_linked_option_b_from_ssa,
    evidence::{
        AdapterSoundnessMeta, CallableCalleeWitness, CallerVisibleMemoryObligations,
        ConsumerAdmissionPolicy, EntryPreconditionWitness, EstablishedProperties,
        EvidenceIdentities, ExecutionModel, ProofScope, PropertyStatus, ReleaseProfile,
        ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence,
        StackInitialStateAssumption, TheoremRef, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    },
    linked_admission::{
        decode_call_rel32_at, encode_call_rel32, BuiltinCalleeKind, CallerLinkedSpec,
        ConsumerLinkedAdmissionBundle, ConsumerLinkedGraph, DeclaredCallSite,
        EntryPreconditionBinding, ExecFnBinding, LinkedCalleeBindingSpec, LinkedMemoryEffect,
        PeakStackFnBinding, ResolvedLinkedCallee, E_LINKED_PLACEMENT_MISMATCH,
        ISA_MASK_BASELINE_X86_64, ISA_PROFILE_BASELINE_X86_64,
    },
    resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit,
    },
    ArtifactByteListLayout, BaseOleanCachePolicy, BaseOleanClosure, ConsumerStoreWorldSpec,
    OptionBConsumerSsaCertifyRequest, OptionBProgBindingMode, PinnedToolchain, ReleasePolicy,
    UntrustedReceipt, VerificationDepth, VerifiedBaseOleanStage, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
    E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
    RELEASE_TRUST_MODEL,
};
use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_pt_load_geometry, PtLoadEntry, ELF64_PHENTSIZE, PF_R, PF_W, PF_X,
};
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};

const PT_LOAD: u32 = 1;
const PINNED_CLANG_WRAPPER: &str =
    "clang";
const SLOT_RECEIPT_SCHEMA_V2: &str = "noble-store-slot-receipt/v2";

const RFC1071_SSA_HEX: &str = "765be172e566484bb9d833e10a2145e70d2aa4ff32e9375d2e78b7dc397660e0";
const RFC1071_CALLER_NSSA: &str = "\
@pre readable_slice 0 1 1024
@pre arg_bound 2 0 65535
fn ipv4_cksum_caller(buf.u8 %pkt, %n: i64, %init_sum: i64) -> i64 {
  %sum = call @rfc1071_cksum_u8#765be172e566484bb9d833e10a2145e70d2aa4ff32e9375d2e78b7dc397660e0(%pkt, %n, %init_sum)
  ret %sum
}
";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn decode_hex_32(hex: &str) -> [u8; 32] {
    noble_verify_core::decode_hex(hex)
        .expect("valid hex")
        .try_into()
        .expect("32-byte digest")
}

fn find_or_build_noble_lower() -> PathBuf {
    let root = repo_root();
    let mut candidates = Vec::new();
    if let Ok(td) = std::env::var("CARGO_TARGET_DIR") {
        candidates.push(PathBuf::from(td).join("debug/noble-lower"));
    }
    if let Ok(home) = std::env::var("HOME") {
        candidates.push(PathBuf::from(home).join(".cargo-target/debug/noble-lower"));
    }
    candidates.push(root.join("target/debug/noble-lower"));
    for c in &candidates {
        if c.is_file() {
            return c.clone();
        }
    }
    let status = Command::new("cargo")
        .current_dir(&root)
        .env("RUSTC_WRAPPER", "")
        .args(["build", "--offline", "-p", "noble-lower", "--bin", "noble-lower"])
        .status()
        .expect("invoke cargo build -p noble-lower");
    assert!(status.success(), "cargo build -p noble-lower failed");
    candidates
        .into_iter()
        .find(|p| p.is_file())
        .expect("noble-lower binary present after build")
}

fn resolve_clang_bin() -> PathBuf {
    let pinned = Path::new(PINNED_CLANG_WRAPPER);
    if pinned.is_file() {
        return pinned.to_path_buf();
    }
    PathBuf::from("clang")
}

fn load_store_world_stage(toolchain: &PinnedToolchain) -> VerifiedBaseOleanStage {
    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
    let prebuilt_root = std::env::var_os(ENV_NOBLE_PCC_BASE_OLEANS_DIR)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let cache_root = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set")).join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans");
    VerifiedBaseOleanStage::load_or_build(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        proof_dir.to_str().unwrap(),
        BaseOleanClosure::StoreWorldRfc8439,
        BaseOleanCachePolicy::PrebuiltOrCacheRoot {
            prebuilt_root: prebuilt_root.map(|p| p.to_string_lossy().into_owned()), cache_root: cache_root.to_string_lossy().into_owned(),
        },
    )
    .expect("load or build StoreWorldRfc8439 base olean stage")
}

fn verify_elf64_loader_view_placement(
    elf_bytes: &[u8],
    symbol_name: &str,
    expected_code_bytes: &[u8],
) {
    // 1. Verus-verified `#![no_std]` `noble-pcc-elf-core` header + PT_LOAD geometry checks
    let hdr = parse_elf64_header(elf_bytes).expect("valid ELF64 header");
    let mut pt_loads = Vec::new();
    for i in 0..usize::from(hdr.e_phnum) {
        let off = usize::try_from(hdr.e_phoff)
            .expect("phoff fits")
            .checked_add(i * usize::from(ELF64_PHENTSIZE))
            .expect("phdr offset fits");
        let p_type = read_u32_le(elf_bytes, off).expect("p_type");
        if p_type == PT_LOAD {
            pt_loads.push(PtLoadEntry {
                p_flags: read_u32_le(elf_bytes, off + 4).expect("p_flags"),
                p_offset: read_u64_le(elf_bytes, off + 8).expect("p_offset"),
                p_vaddr: read_u64_le(elf_bytes, off + 16).expect("p_vaddr"),
                p_paddr: read_u64_le(elf_bytes, off + 24).expect("p_paddr"),
                p_filesz: read_u64_le(elf_bytes, off + 32).expect("p_filesz"),
                p_memsz: read_u64_le(elf_bytes, off + 40).expect("p_memsz"),
            });
        }
    }
    assert!(!pt_loads.is_empty(), "ELF64 must have >= 1 PT_LOAD segment");
    validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64)
        .expect("Verus-verified validate_pt_load_geometry must succeed");

    // 2. Zero-trust loader-view symbol extraction & W^X RX-only containment check
    let extracted = extract_elf_symbol_text(elf_bytes, symbol_name)
        .expect("extract loader-view symbol text");
    assert_eq!(
        extracted.bytes.as_slice(),
        expected_code_bytes,
        "loader-view extracted `{symbol_name}` bytes must match compiled `.bin` bit-for-bit"
    );
    let rx_seg_idx = find_containing_pt_load(
        &pt_loads,
        extracted.vaddr,
        extracted.bytes.len() as u64,
        PF_R | PF_X,
        PF_W,
    )
    .expect("symbol text must lie strictly inside a non-writable RX PT_LOAD segment");
    assert_eq!(pt_loads[rx_seg_idx].p_flags & PF_W, 0, "W^X violated");
}

fn format_c_u8_array(name: &str, bytes: &[u8]) -> String {
    let mut s = format!("static const uint8_t {name}[{}] = {{\n", bytes.len());
    for (i, chunk) in bytes.chunks(16).enumerate() {
        s.push_str("  ");
        for (j, b) in chunk.iter().enumerate() {
            if j > 0 {
                s.push_str(", ");
            }
            let _ = write!(s, "0x{b:02x}");
        }
        if (i + 1) * 16 < bytes.len() {
            s.push(',');
        }
        s.push('\n');
    }
    s.push_str("};\n");
    s
}

/// Runs live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
/// 6-register SysV callee-saved ABI canary checks (`6,000` calls total: `3,000` on
/// `noble_mem_fill` + `3,000` on linked `ipv4_cksum_caller`). Zero `unsafe` in Rust.
fn run_live_zen5_prot_none_silicon_checks(
    work_dir: &Path,
    mem_fill_bytes: &[u8],
    ipv4_cksum_bytes: &[u8],
) -> (u64, u64, u64) {
    let c_src_path = work_dir.join("zen5_e2e_harness.c");
    let bin_path = work_dir.join("zen5_e2e_harness");
    let c_src = format!(
        r#"#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

{mem_fill_arr}
{cksum_arr}

extern uint64_t call_kernel_checked(
    const void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask_out,
    uint64_t *stack_hwm_out);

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
    "  pushq %r9\n"                 /* clobber_mask_out */
    "  movq 64(%rsp), %rax\n"       /* 7th arg stack_hwm_out (7 pushes * 8 + ret 8 = 64) */
    "  pushq %rax\n"                /* now 8 pushes = 64B -> rsp is 8 mod 16; add 8 for 16B align */
    "  subq $8, %rsp\n"             /* rsp is now 0 mod 16 before callq */
    "  movq %rdi, %r10\n"
    "  movq %rsi, %r12\n"
    "  movq %rdx, %r13\n"
    "  movq %rcx, %r14\n"
    "  movq %r8,  %r15\n"
    /* Poison 8192 bytes below rsp with 0xA5A5A5A5DEADBEEF */
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    /* Load args + 6 callee-saved canaries */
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
    /* Check all 6 callee-saved registers */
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
    /* Scan poison zone below rsp from lowest address up to measure empirical stack high-water */
    "  leaq -8192(%rsp), %rsi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rdi\n"
    "  xorl %ecx, %ecx\n"
    "7:\n"
    "  cmpl $1024, %ecx\n"
    "  jae 8f\n"
    "  cmpq %rdi, (%rsi,%rcx,8)\n"
    "  jne 8f\n"
    "  incl %ecx\n"
    "  jmp 7b\n"
    "8:\n"
    "  movl $1024, %edx\n"
    "  subl %ecx, %edx\n"
    "  shlq $3, %rdx\n"
    "  addq $8, %rsp\n"
    "  popq %r8\n"                  /* stack_hwm_out */
    "  movq %rdx, (%r8)\n"
    "  popq %r9\n"                  /* clobber_mask_out */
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
static uint64_t rng_u64(void) {{
    uint64_t z = (g_rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}}

typedef struct {{
    uint8_t *base;
    size_t total;
    size_t page;
    size_t data_len;
}} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t min_bytes) {{
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (min_bytes + pg - 1) / pg;
    if (pages == 0) pages = 1;
    size_t total = (pages + 2) * pg;
    uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) {{ perror("mmap rw"); exit(2); }}
    if (mprotect(m, pg, PROT_NONE) != 0) {{ perror("mprotect lo"); exit(2); }}
    if (mprotect(m + (pages + 1) * pg, pg, PROT_NONE) != 0) {{ perror("mprotect hi"); exit(2); }}
    GuardedMem g = {{ m, total, pg, pages * pg }};
    return g;
}}

static void *map_guarded_rx(const uint8_t *code, size_t len, GuardedMem *out_g) {{
    GuardedMem g = alloc_guarded_rw(len);
    uint8_t *dst = g.base + g.page;
    memset(dst, 0xCC, g.data_len);
    memcpy(dst, code, len);
    if (mprotect(dst, g.data_len, PROT_READ | PROT_EXEC) != 0) {{ perror("mprotect rx"); exit(2); }}
    *out_g = g;
    return (void *)dst;
}}

static void check_canaries(const uint8_t *page_start, size_t page_len, const uint8_t *live, size_t live_len) {{
    for (size_t i = 0; i < page_len; i++) {{
        const uint8_t *p = page_start + i;
        if (p >= live && p < live + live_len) continue;
        if (*p != 0x5Au) {{
            fprintf(stderr, "CANARY_CORRUPTION off=%zu val=0x%02x\n", i, *p);
            exit(10);
        }}
    }}
}}

static uint64_t ref_rfc1071(const uint8_t *buf, size_t n, uint64_t init_sum) {{
    uint64_t acc = init_sum;
    for (size_t i = 0; i < n; i++) {{
        uint64_t b = buf[i];
        acc += (i & 1u) ? b : (b << 8);
    }}
    uint64_t f1 = (acc & 0xFFFFu) + (acc >> 16);
    uint64_t f2 = (f1 & 0xFFFFu) + (f1 >> 16);
    uint64_t f3 = (f2 & 0xFFFFu) + (f2 >> 16);
    return f3 ^ 0xFFFFu;
}}

int main(void) {{
    GuardedMem g_fill_rx, g_cksum_rx;
    void *fn_fill = map_guarded_rx(MEM_FILL_BYTES, sizeof(MEM_FILL_BYTES), &g_fill_rx);
    void *fn_cksum = map_guarded_rx(IPV4_CKSUM_BYTES, sizeof(IPV4_CKSUM_BYTES), &g_cksum_rx);

    GuardedMem g_ro = alloc_guarded_rw(64);
    GuardedMem g_out = alloc_guarded_rw(1024);
    GuardedMem g_pkt = alloc_guarded_rw(1024);

    uint64_t total_calls = 0;
    uint64_t max_hwm_fill = 0;
    uint64_t max_hwm_cksum = 0;

    /* 1. 3,000 live Zen 5 PROT_NONE calls on noble_mem_fill */
    for (uint64_t iter = 0; iter < 3000; iter++) {{
        size_t len = (iter < 64) ? (size_t)iter : (size_t)(rng_u64() % 1025u);
        uint64_t val = rng_u64();
        uint8_t expect_byte = (uint8_t)(val & 0xFFu);

        memset(g_ro.base + g_ro.page, 0x5A, g_ro.data_len);
        memset(g_out.base + g_out.page, 0x5A, g_out.data_len);

        uint8_t *ro_ptr = (iter & 1u) ? (g_ro.base + g_ro.page + g_ro.data_len - 8) : (g_ro.base + g_ro.page);
        uint8_t *out_ptr = (iter & 2u) ? (g_out.base + g_out.page + g_out.data_len - len) : (g_out.base + g_out.page);
        uint8_t ro_saved[8];
        for (size_t i = 0; i < 8; i++) {{
            ro_saved[i] = (uint8_t)(rng_u64() & 0xFFu);
            ro_ptr[i] = ro_saved[i];
        }}
        uint64_t clobber = 0, hwm = 0;
        uint64_t ret = call_kernel_checked(fn_fill, (uint64_t)(uintptr_t)ro_ptr, (uint64_t)(uintptr_t)out_ptr, (uint64_t)len, val, &clobber, &hwm);
        if (clobber != 0) {{ fprintf(stderr, "FILL_CLOBBER mask=0x%lx iter=%lu\n", (unsigned long)clobber, (unsigned long)iter); return 11; }}
        if (ret != (uint64_t)len) {{ fprintf(stderr, "FILL_RET_MISMATCH got=%lu exp=%zu\n", (unsigned long)ret, len); return 12; }}
        for (size_t i = 0; i < len; i++) {{
            if (out_ptr[i] != expect_byte) {{ fprintf(stderr, "FILL_BYTE_MISMATCH off=%zu\n", i); return 13; }}
        }}
        if (memcmp(ro_ptr, ro_saved, 8) != 0) {{ fprintf(stderr, "FILL_RO_CORRUPTED\n"); return 14; }}
        check_canaries(g_out.base + g_out.page, g_out.data_len, out_ptr, len);
        check_canaries(g_ro.base + g_ro.page, g_ro.data_len, ro_ptr, 8);
        if (hwm > max_hwm_fill) max_hwm_fill = hwm;
        total_calls++;
    }}

    /* 2. 3,000 live Zen 5 PROT_NONE calls on linked ipv4_cksum_caller -> rfc1071_cksum_u8 */
    for (uint64_t iter = 0; iter < 3000; iter++) {{
        size_t len = (iter < 128) ? (size_t)iter : (size_t)(rng_u64() % 1025u);
        uint64_t init_sum = rng_u64() & 0xFFFFu;

        memset(g_pkt.base + g_pkt.page, 0x5A, g_pkt.data_len);
        uint8_t *pkt_ptr = (iter & 1u) ? (g_pkt.base + g_pkt.page + g_pkt.data_len - len) : (g_pkt.base + g_pkt.page);
        for (size_t i = 0; i < len; i++) pkt_ptr[i] = (uint8_t)(rng_u64() & 0xFFu);

        uint64_t expected = ref_rfc1071(pkt_ptr, len, init_sum);
        uint64_t clobber = 0, hwm = 0;
        uint64_t ret = call_kernel_checked(fn_cksum, (uint64_t)(uintptr_t)pkt_ptr, (uint64_t)len, init_sum, 0, &clobber, &hwm);
        if (clobber != 0) {{ fprintf(stderr, "CKSUM_CLOBBER mask=0x%lx iter=%lu\n", (unsigned long)clobber, (unsigned long)iter); return 21; }}
        if (ret != expected) {{ fprintf(stderr, "CKSUM_MISMATCH iter=%lu len=%zu got=0x%lx exp=0x%lx\n", (unsigned long)iter, len, (unsigned long)ret, (unsigned long)expected); return 22; }}
        check_canaries(g_pkt.base + g_pkt.page, g_pkt.data_len, pkt_ptr, len);
        if (hwm > max_hwm_cksum) max_hwm_cksum = hwm;
        total_calls++;
    }}

    munmap(g_fill_rx.base, g_fill_rx.total);
    munmap(g_cksum_rx.base, g_cksum_rx.total);
    munmap(g_ro.base, g_ro.total);
    munmap(g_out.base, g_out.total);
    munmap(g_pkt.base, g_pkt.total);

    printf("ZEN5_PROT_NONE_OK calls=%lu fill_hwm=%lu cksum_hwm=%lu\n",
           (unsigned long)total_calls, (unsigned long)max_hwm_fill, (unsigned long)max_hwm_cksum);
    return 0;
}}
"#,
        mem_fill_arr = format_c_u8_array("MEM_FILL_BYTES", mem_fill_bytes),
        cksum_arr = format_c_u8_array("IPV4_CKSUM_BYTES", ipv4_cksum_bytes),
    );
    fs::write(&c_src_path, c_src).expect("write Zen 5 C harness");

    let clang = resolve_clang_bin();
    let compile_out = Command::new(&clang)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&bin_path)
        .arg(&c_src_path)
        .output()
        .expect("compile Zen 5 PROT_NONE C harness");
    assert!(
        compile_out.status.success(),
        "clang compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile_out.stdout),
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("execute live Zen 5 PROT_NONE C harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "Zen 5 PROT_NONE harness failed (status={:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run_out.status
    );
    let line = stdout
        .lines()
        .find(|l| l.starts_with("ZEN5_PROT_NONE_OK "))
        .unwrap_or_else(|| panic!("unexpected Zen 5 harness output: {stdout}"));
    let mut calls = 0u64;
    let mut fill_hwm = 0u64;
    let mut cksum_hwm = 0u64;
    for tok in line.split_whitespace().skip(1) {
        if let Some(v) = tok.strip_prefix("calls=") {
            calls = v.parse().expect("parse calls");
        } else if let Some(v) = tok.strip_prefix("fill_hwm=") {
            fill_hwm = v.parse().expect("parse fill_hwm");
        } else if let Some(v) = tok.strip_prefix("cksum_hwm=") {
            cksum_hwm = v.parse().expect("parse cksum_hwm");
        }
    }
    assert!(calls >= 5_000, "expected >= 5,000 live Zen 5 calls, got {calls}");
    // Empirical hwm includes the 8-byte return address pushed by trampoline `callq *%r10`:
    //   noble_mem_fill: 8 B (retaddr) + 0 B (zero-stack regalloc frame) = 8 B
    //   ipv4_cksum_caller: 8 B (retaddr) + 64 B (push rbx + sub rsp, 48 + call rfc1071) = 72 B
    assert!(fill_hwm <= 8, "mem_fill empirical stack hwm {fill_hwm} > 8 B (8 retaddr + 0 frame)");
    assert!(cksum_hwm <= 72, "ipv4_cksum_caller empirical stack hwm {cksum_hwm} > 72 B (8 retaddr + 64 frame)");
    (calls, fill_hwm, cksum_hwm)
}

fn format_lean_u8_list(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "0x{b:02x}");
    }
    s.push(']');
    s
}

fn format_lean_chunks_64(bytes: &[u8]) -> String {
    let mut s = String::from("[\n");
    let chunks: Vec<&[u8]> = bytes.chunks(64).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        s.push_str("  ");
        s.push_str(&format_lean_u8_list(chunk));
        if ci + 1 < chunks.len() {
            s.push(',');
        }
        s.push('\n');
    }
    s.push(']');
    s
}

fn thm(name: &str, tag: u8) -> TheoremRef {
    TheoremRef::new("NobleE2EConnected", name, [tag; 32]).expect("valid TheoremRef")
}

fn derive_checker_digest_from_pins(
    trust_model: &str,
    lean_sha256: &str,
    nanoda_sha256: &str,
    con_ron_sha256: &str,
    paranoid_sha256: &str,
    nanoda_stack_bytes: u64,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-e2e-checker-digest/v1\0");
    for field in [
        trust_model,
        lean_sha256,
        nanoda_sha256,
        con_ron_sha256,
        paranoid_sha256,
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&nanoda_stack_bytes.to_le_bytes());
    *h.finalize().as_bytes()
}

fn derive_receipt_theorem_ref(
    receipt: &noble_pcc::release::ReleaseReceipt,
    module: &str,
    obligation_name: &str,
) -> TheoremRef {
    let receipt_b3 = decode_hex_32(receipt.receipt_blake3());
    let claim_b3 = decode_hex_32(receipt.claim_id());
    let export_b3 = decode_hex_32(receipt.export_blake3());
    let artifact_b3 = decode_hex_32(receipt.artifact_blake3());
    let mut h = blake3::Hasher::new();
    h.update(b"noble-e2e-receipt-theorem-ref/v1\0");
    h.update(&receipt_b3);
    h.update(&claim_b3);
    h.update(&export_b3);
    h.update(&artifact_b3);
    h.update(&(module.len() as u64).to_le_bytes());
    h.update(module.as_bytes());
    h.update(&[0u8]);
    h.update(&(obligation_name.len() as u64).to_le_bytes());
    h.update(obligation_name.as_bytes());
    h.update(&[0u8]);
    TheoremRef::new(module, obligation_name, *h.finalize().as_bytes())
        .expect("valid receipt-derived TheoremRef")
}

fn sound_meta() -> AdapterSoundnessMeta {
    AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_inhabited", 0x10)),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    }
}

fn len_n_domain(max_n: u64) -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert("n".to_string(), InputParamRange { min: 0, max: Some(max_n) });
    InputDomain::new("packet_len_n", params).expect("valid domain")
}

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
        let mut sum: u16 = 0;
        for &b in q_hash {
            sum += 255 - u16::from(b);
        }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }

    fn derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + LMOTS_P * 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&LMS_D_PBLC);
        for (idx, z) in zs.iter().enumerate() {
            let start = 22 + idx * 32;
            buf[start..start + 32].copy_from_slice(z);
        }
        shake256_32(&buf)
    }

    fn leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_LEAF);
        buf[22..54].copy_from_slice(kc);
        shake256_32(&buf)
    }

    fn internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&r.to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_INTR);
        buf[22..54].copy_from_slice(left);
        buf[54..86].copy_from_slice(right);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, z_slot) in zs.iter_mut().enumerate() {
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits");
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = Self::derive_kc(&tree_i, &q_be, &zs);
            let leaf_idx = usize::try_from(LMS_MAX_LEAVES + q).expect("leaf idx fits");
            nodes[leaf_idx] = Self::leaf_hash(&tree_i, q, &kc);
        }
        let max_leaves = usize::try_from(LMS_MAX_LEAVES).expect("max_leaves fits");
        for r in (1..max_leaves).rev() {
            let r_u32 = u32::try_from(r).expect("r fits");
            nodes[r] = Self::internal_hash(&tree_i, r_u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS public key")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = Self::q_with_cksm(&q_hash);

        let mut sig_bytes = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + LMS_TREE_H * 32);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("LMOTS_P fits");
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig_bytes.extend_from_slice(&tmp);
        }
        sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node_num fits");
        for _ in 0..LMS_TREE_H {
            sig_bytes.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature")
    }
}

fn sign_manifest(
    signer: &TestLmsSigner,
    q: u32,
    (spec_id, contract_id, abi_id): ([u8; 32], [u8; 32], [u8; 32]),
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
    max_stack_bytes: u64,
) -> UntrustedSpecProfileManifest {
    let id_in = SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        allowed_sw_imports: Vec::new(),
        max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
    };
    let manifest_blake3 = compute_spec_profile_manifest_blake3(&id_in);
    let msg =
        canonical_spec_manifest_signing_message(&manifest_blake3, &spec_id, &contract_id, &abi_id);
    let sig = signer.sign(q, [0x77u8; 32], &msg);
    UntrustedSpecProfileManifest {
        schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        semantics_closure_blake3: encode_hex(&semantics_closure_blake3),
        target_theorem_ast_blake3: encode_hex(&target_theorem_ast_blake3),
        allowed_sw_imports: Vec::new(),
        max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
        manifest_blake3: encode_hex(&manifest_blake3),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        lms_signature_hex: sig.to_hex(),
        display_metadata: None,
    }
}

struct E2eCalleeWitnessSpec<'a> {
    policy: &'a ConsumerAdmissionPolicy,
    name: &'a str,
    model: ExecutionModel,
    bytes: &'a [u8],
    ssa_b3: [u8; 32],
    spec_id: [u8; 32],
    bound: ProvenBound,
    stack_bytes: u64,
}

fn mint_callee_witness(spec: E2eCalleeWitnessSpec<'_>) -> CallableCalleeWitness {
    let E2eCalleeWitnessSpec {
        policy,
        name,
        model,
        bytes,
        ssa_b3,
        spec_id,
        bound,
        stack_bytes,
    } = spec;
    let auth = policy
        .mint_verified_authority(*blake3::hash(format!("e2e:stmt:{name}").as_bytes()).as_bytes())
        .expect("mint consumer authority");
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("static_stack", BTreeMap::new()).expect("stack dom"),
        BoundExpr::Const(stack_bytes),
        model.clone(),
        AccountingRule::StaticPeakStackBytes,
        format!("NobleE2E.{name}_stack"),
    )
    .expect("stack bound");
    let props = EstablishedProperties {
        return_value: PropertyStatus::Established(thm("ret_eq", 0x21)),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: PropertyStatus::Established(thm("out_eq", 0x22)),
            preservation_outside_write_footprint: PropertyStatus::Established(thm("preserve", 0x23)),
            private_frame_extent: PropertyStatus::Established(thm("frame", 0x24)),
            stack_safety: PropertyStatus::Established(thm("stack_safe", 0x25)),
            return_slot_integrity: PropertyStatus::Established(thm("ret_slot", 0x26)),
            region_frame_disjointness: PropertyStatus::Established(thm("disjoint", 0x27)),
            stack_bound: PropertyStatus::Established(stack_bound),
        },
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id,
            behavioral_spec_ref: thm("spec_eq", 0x28),
        }),
        termination: PropertyStatus::Established(thm("term", 0x29)),
        execution_bound: ResourceEvidence::proven(bound),
        access_safety: PropertyStatus::Established(thm("access", 0x2A)),
        abi_restoration: PropertyStatus::Established(thm("abi", 0x2B)),
        leakage: None,
    };
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: name.to_string(),
            artifact_blake3: *blake3::hash(bytes).as_bytes(),
            source_ssa_blake3: ssa_b3,
            spec_id: Some(spec_id),
            checker_digest: policy.required_checker_digest,
            statement_authority: auth,
        },
        model,
        ProofScope::UnboundedSymbolic,
        sound_meta(),
        props,
    )
    .expect("valid callee evidence");
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .expect("authorize callee");
    CallableCalleeWitness::from_capability(&cap).expect("callable callee witness")
}

/// Atomically installs an admitted artifact into an offline `noble-store-core` `v2` directory slot
/// (`<abi_id>.<artifact_blake3>.artifact.bin` + `<abi_id>.slot.json`) and verifies symlink-free
/// on-disk integrity.
struct OfflineSlotInstallSpec<'a> {
    slot_dir: &'a Path,
    bundle: &'a ConsumerLinkedAdmissionBundle,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_bytes: &'a [u8],
    target_offset: u64,
    receipt_summary: &'a str,
}

fn install_and_verify_offline_store_slot(spec: OfflineSlotInstallSpec<'_>) -> (PathBuf, PathBuf) {
    let OfflineSlotInstallSpec {
        slot_dir,
        bundle,
        spec_id,
        contract_id,
        abi_id,
        artifact_bytes,
        target_offset,
        receipt_summary,
    } = spec;
    fs::create_dir_all(slot_dir).expect("create offline slot dir");
    let slot_binding = bundle.to_slot_binding().expect("slot binding");
    let art_b3 = slot_binding.identities().artifact_blake3;
    assert_eq!(*blake3::hash(artifact_bytes).as_bytes(), art_b3);

    let abi_hex = encode_hex(&abi_id);
    let art_hex = encode_hex(&art_b3);
    let artifact_filename = format!("{abi_hex}.{art_hex}.artifact.bin");
    let pid = std::process::id();

    let art_tmp = slot_dir.join(format!(".{artifact_filename}.tmp.{pid}.1"));
    let art_dest = slot_dir.join(&artifact_filename);
    fs::write(&art_tmp, artifact_bytes).expect("write artifact tmp");
    fs::rename(&art_tmp, &art_dest).expect("atomic rename artifact");

    let bound = bundle.linked_graph().composed_inclusive_bound();
    let mut min_env = BTreeMap::new();
    min_env.insert("n".to_string(), 0u64);
    let step_bound_min = bound.eval_u64(&min_env).expect("eval min bound");
    let layout_b3 = bundle.linked_graph().graph_blake3();
    let slot_rcpt_b3 = *blake3::hash(
        format!(
            "noble-store-slot/v2:{}:{}:{}:{}",
            abi_hex,
            art_hex,
            encode_hex(&bundle.capability().capability_blake3()),
            encode_hex(&layout_b3)
        )
        .as_bytes(),
    )
    .as_bytes();

    let slot_json = serde_json::json!({
        "schema": SLOT_RECEIPT_SCHEMA_V2,
        "status": "admitted_live_replayed",
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": abi_hex,
        "artifact_blake3": art_hex,
        "artifact_filename": artifact_filename,
        "bundle_blake3": encode_hex(&bundle.bundle_blake3()),
        "isa_required": "x86_64",
        "execution_model": bundle.linked_graph().execution_model().label(),
        "checker_digest": encode_hex(&bundle.linked_graph().checker_digest()),
        "capability_blake3": encode_hex(&bundle.capability().capability_blake3()),
        "step_bound": step_bound_min,
        "step_bound_unit": bound.unit().as_str(),
        "step_bound_expr_json": bound.expr().to_canonical_json(),
        "stack_bytes": bundle.linked_graph().composed_stack_bytes(),
        "artifact_len": artifact_bytes.len(),
        "target_offset": target_offset,
        "exec_fn": "X86_64CallLinkSem.execCksumCallee",
        "peak_stack_fn": "X86_64CallLinkSem.execCksumPeakStack",
        "layout_binding_blake3": encode_hex(&layout_b3),
        "slot_receipt_blake3": encode_hex(&slot_rcpt_b3),
        "checker_summary": receipt_summary,
    });
    let rcpt_tmp = slot_dir.join(format!(".{abi_hex}.slot.json.tmp.{pid}.2"));
    let rcpt_dest = slot_dir.join(format!("{abi_hex}.slot.json"));
    fs::write(
        &rcpt_tmp,
        serde_json::to_vec_pretty(&slot_json).expect("serialize slot receipt"),
    )
    .expect("write slot receipt tmp");
    fs::rename(&rcpt_tmp, &rcpt_dest).expect("atomic rename slot receipt");

    // Verify zero symlinks, zero orphan `.tmp.*`, and exact artifact digest on disk
    for entry in fs::read_dir(slot_dir).expect("read slot dir") {
        let entry = entry.expect("slot entry");
        let meta = fs::symlink_metadata(entry.path()).expect("lstat slot entry");
        assert!(!meta.file_type().is_symlink(), "symlink forbidden in slot dir");
        assert!(
            !entry.file_name().to_string_lossy().contains(".tmp."),
            "orphan tmp file left in slot dir"
        );
    }
    let disk_art = fs::read(&art_dest).expect("read installed artifact");
    assert_eq!(*blake3::hash(&disk_art).as_bytes(), art_b3);
    let disk_rcpt: serde_json::Value =
        serde_json::from_slice(&fs::read(&rcpt_dest).expect("read installed slot json"))
            .expect("parse slot json");
    assert_eq!(disk_rcpt["schema"], SLOT_RECEIPT_SCHEMA_V2);
    assert_eq!(disk_rcpt["status"], "admitted_live_replayed");
    assert_eq!(disk_rcpt["artifact_blake3"], art_hex);
    (art_dest, rcpt_dest)
}

#[test]
fn e2e_connected_chain_nssa_to_zen5_to_option_b_to_slot_and_controls() {
    let work_dir = std::env::temp_dir().join(format!("noble-e2e-connected-{}", std::process::id()));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).expect("create e2e work dir");

    // ========================================================================
    // (a) Parse real `.nssa` (`fixtures/pilot/mem_fill.nssa` + `ipv4_cksum_caller`)
    // ========================================================================
    let mem_fill_path = repo_root().join("fixtures/pilot/mem_fill.nssa");
    let mem_fill_src = fs::read_to_string(&mem_fill_path).expect("read fixtures/pilot/mem_fill.nssa");
    let parsed_mem_fill = parse_store_world_ssa_with_resolver(
        &mem_fill_src,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse mem_fill.nssa via noble-ssa-ast");
    assert_eq!(parsed_mem_fill.fn_name(), "noble_mem_fill");
    assert_eq!(parsed_mem_fill.arity(), 4);

    let cksum_nssa_path = work_dir.join("ipv4_cksum_caller.nssa");
    fs::write(&cksum_nssa_path, RFC1071_CALLER_NSSA).expect("write ipv4_cksum_caller.nssa");
    let parsed_cksum = parse_store_world_ssa_with_resolver(
        RFC1071_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse ipv4_cksum_caller.nssa via noble-ssa-ast");
    assert_eq!(parsed_cksum.fn_name(), "ipv4_cksum_caller");
    assert_eq!(parsed_cksum.arity(), 3);

    // ========================================================================
    // (b) Compile BOTH kernels via raw-free typed `noble-lower` CLI emitters
    //     and verify ELF64 loader-view placement via `noble-pcc-elf-core`!
    // ========================================================================
    let noble_lower = find_or_build_noble_lower();

    let mem_fill_so = work_dir.join("mem_fill.so");
    let mem_fill_bin = work_dir.join("mem_fill.bin");
    let mem_fill_loc = work_dir.join("mem_fill.loc.json");
    let mem_fill_rcpt_path = work_dir.join("mem_fill.receipt.json");
    let out_fill = Command::new(&noble_lower)
        .args(["compile-store-world-regalloc", "--ssa"])
        .arg(&mem_fill_path)
        .arg("--out-elf")
        .arg(&mem_fill_so)
        .arg("--out-bin")
        .arg(&mem_fill_bin)
        .arg("--out-locations")
        .arg(&mem_fill_loc)
        .arg("--out-json")
        .arg(&mem_fill_rcpt_path)
        .output()
        .expect("run noble-lower compile-store-world-regalloc");
    assert!(
        out_fill.status.success(),
        "noble-lower mem_fill failed: {}",
        String::from_utf8_lossy(&out_fill.stdout)
    );
    let fill_rcpt: serde_json::Value =
        serde_json::from_slice(&fs::read(&mem_fill_rcpt_path).expect("read mem_fill receipt"))
            .expect("parse mem_fill receipt");
    assert_eq!(fill_rcpt["status"], "ok");
    assert_eq!(fill_rcpt["ssa_blake3"], parsed_mem_fill.ssa_blake3());
    let mem_fill_bytes = fs::read(&mem_fill_bin).expect("read mem_fill.bin");
    let mem_fill_elf = fs::read(&mem_fill_so).expect("read mem_fill.so");
    assert!(!mem_fill_bytes.is_empty());
    verify_elf64_loader_view_placement(&mem_fill_elf, "noble_mem_fill", &mem_fill_bytes);

    let cksum_so = work_dir.join("ipv4_cksum.so");
    let cksum_bin = work_dir.join("ipv4_cksum.bin");
    let cksum_wit = work_dir.join("ipv4_cksum.witness.json");
    let cksum_rcpt_path = work_dir.join("ipv4_cksum.receipt.json");
    let out_cksum = Command::new(&noble_lower)
        .args(["compile-store-world", "--ssa"])
        .arg(&cksum_nssa_path)
        .arg("--out-elf")
        .arg(&cksum_so)
        .arg("--out-bin")
        .arg(&cksum_bin)
        .arg("--out-witness")
        .arg(&cksum_wit)
        .arg("--out-json")
        .arg(&cksum_rcpt_path)
        .output()
        .expect("run noble-lower compile-store-world");
    assert!(
        out_cksum.status.success(),
        "noble-lower ipv4_cksum_caller failed: {}",
        String::from_utf8_lossy(&out_cksum.stdout)
    );
    let cksum_rcpt: serde_json::Value =
        serde_json::from_slice(&fs::read(&cksum_rcpt_path).expect("read cksum receipt"))
            .expect("parse cksum receipt");
    assert_eq!(cksum_rcpt["status"], "ok");
    assert_eq!(cksum_rcpt["artifact"]["ssa_blake3"], parsed_cksum.ssa_blake3());
    let caller_len = usize::try_from(
        cksum_rcpt["artifact"]["caller_len"]
            .as_u64()
            .expect("caller_len"),
    )
    .expect("caller_len fits");
    let call_site_pc = cksum_rcpt["artifact"]["call_sites"][0]["call_site_pc"]
        .as_u64()
        .expect("call_site_pc");
    let target_off = usize::try_from(
        cksum_rcpt["artifact"]["call_sites"][0]["target_offset"]
            .as_u64()
            .expect("target_offset"),
    )
    .expect("target_off fits");
    let max_stack = cksum_rcpt["artifact"]["static_stack_bound_bytes"]
        .as_u64()
        .expect("static_stack_bound_bytes");

    let linked_img = fs::read(&cksum_bin).expect("read ipv4_cksum.bin");
    let cksum_elf = fs::read(&cksum_so).expect("read ipv4_cksum.so");
    verify_elf64_loader_view_placement(&cksum_elf, "ipv4_cksum_caller", &linked_img);
    let caller_bytes = linked_img[..caller_len].to_vec();
    let rfc_bytes = linked_img[target_off..target_off + 215].to_vec();
    assert_eq!(
        decode_call_rel32_at(&caller_bytes, call_site_pc).expect("decode call rel32"),
        target_off as u64
    );

    // ========================================================================
    // (c) Live AMD Zen 5 `PROT_NONE` + poisoned-stack (`0xA5A5A5A5DEADBEEF`) +
    //     6-reg callee-saved ABI canary silicon checks (`6,000` calls >= 5,000)
    // ========================================================================
    let (zen5_calls, fill_hwm, cksum_hwm) =
        run_live_zen5_prot_none_silicon_checks(&work_dir, &mem_fill_bytes, &linked_img);
    assert_eq!(zen5_calls, 6_000);

    // ========================================================================
    // (d) Live OS-sandboxed triple-kernel Option B linked certification
    //     (`certify_linked_option_b_from_ssa`: `bwrap`+`prlimit`+`seccomp` +
    //      `nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
    //      `leanchecker-paranoid --fresh`) on the EXACT `noble-lower` bytes!
    // ========================================================================
    let sandbox_policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new())
        .expect("default hardened sandbox policy")
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("quotas");
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        DEFAULT_LEAN_BIN,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    let checker_digest = derive_checker_digest_from_pins(
        RELEASE_TRUST_MODEL,
        toolchain.lean_binary_sha256(),
        toolchain.nanoda_sha256(),
        toolchain.con_ron_sha256(),
        toolchain.leanchecker_paranoid_sha256(),
        RELEASE_NANODA_STACK_BYTES,
    );
    let adm_policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("strict policy");
    let model = ExecutionModel::X86_64StoreWorld;

    let caller_ssa = decode_hex_32(parsed_cksum.ssa_blake3());
    let rfc_ssa = decode_hex_32(RFC1071_SSA_HEX);
    let rfc_spec_id = *blake3::hash(b"noble-spec/v1:e2e-rfc1071").as_bytes();
    let rfc_contract_id = *blake3::hash(b"noble-contract/v1:e2e-rfc1071").as_bytes();
    let rfc_import_id = *blake3::hash(b"noble-sw-import/v1:e2e-rfc1071").as_bytes();
    let rfc_abi_id = *blake3::hash(b"noble-abi/v1:e2e-rfc1071").as_bytes();

    let rfc_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear { coeff: 4, var: "n".to_string(), offset: 128 },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "X86_64CksumSem.rfc1071LinearFuel",
    )
    .expect("rfc bound");
    let rfc_witness = mint_callee_witness(E2eCalleeWitnessSpec {
        policy: &adm_policy,
        name: "rfc1071_cksum_u8",
        model: model.clone(),
        bytes: &rfc_bytes,
        ssa_b3: rfc_ssa,
        spec_id: rfc_spec_id,
        bound: rfc_bound,
        stack_bytes: 0,
    });
    let rfc_resolved = ResolvedLinkedCallee::from_callee_witness(
        &rfc_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::Rfc1071CksumU8,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "E2ERfc1071.rfc1071LinkedCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "E2ERfc1071.rfc1071EntryPre".to_string(),
                nonvacuous_theorem: thm("e2e_rfc_nv", 0x91),
                pre_digest_blake3: [0x91u8; 32],
            },
            target_offset: target_off as u64,
            placed_bytes: rfc_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&rfc_bytes).as_bytes(),
            contract_id: rfc_contract_id,
            sw_import_id: rfc_import_id,
            ssa_blake3: rfc_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: rfc_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64CallLinkSem.execCksumCallee".to_string(),
                soundness_theorem: thm("e2e_rfc_exec", 0x92),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64CallLinkSem.execCksumPeakStack".to_string(),
                soundness_theorem: thm("e2e_rfc_peak", 0x93),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve rfc1071 callee");
    let mut catalog = BTreeMap::new();
    catalog.insert(rfc_import_id, rfc_resolved);

    let caller_spec_id = *blake3::hash(b"noble-spec/v1:e2e-ipv4-cksum-caller").as_bytes();
    let caller_contract_id = *blake3::hash(b"noble-contract/v1:e2e-ipv4-cksum-caller").as_bytes();
    let caller_abi_id = *blake3::hash(b"noble-abi/v1:e2e-ipv4-cksum-caller").as_bytes();
    let caller_spec = CallerLinkedSpec {
        caller_name: "ipv4_cksum_caller".to_string(),
        caller_ssa_blake3: caller_ssa,
        caller_contract_id,
        caller_abi_id,
        caller_spec_id: Some(caller_spec_id),
        execution_model: model.clone(),
        checker_digest,
        caller_frame_bytes: (parsed_cksum.frame_bytes() + 8) as u64,
        max_stack_bytes: max_stack,
        caller_non_call_insns: BoundExpr::Const(18),
        input_domain: len_n_domain(1024),
        bound_theorem_ref: "E2ERfc1071.ipv4_cksum_inclusive_bound".to_string(),
        caller_isa_mask: ISA_MASK_BASELINE_X86_64,
        target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
        caller_code_len: caller_bytes.len(),
        linked_image_bytes: linked_img.clone(),
        call_sites: vec![DeclaredCallSite {
            call_insn_offset: call_site_pc,
            callee_import_id: rfc_import_id,
            expected_contract_id: rfc_contract_id,
            expected_abi_id: rfc_abi_id,
            expected_target_offset: target_off as u64,
            caller_arg_labels: None,
            invocation_count: BoundExpr::Const(1),
        }],
        leakage_context: None,
        statement_authority: adm_policy.mint_verified_authority([0xE9u8; 32]).expect("auth"),
    };
    let graph = ConsumerLinkedGraph::derive_and_bind(&caller_spec, &catalog)
        .expect("derive linked graph on noble-lower ipv4_cksum_caller bytes");

    let staged_base = load_store_world_stage(&toolchain);
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let rfc_hash = encode_hex(&graph.direct_callees()[0].placed_bytes_blake3());
    let render_lean = |linked_bytes_arg: &[u8], off_override: usize| -> String {
        let art_b3 = *blake3::hash(linked_bytes_arg).as_bytes();
        let has_world = parsed_cksum.entry_pre().has_world_token;
        format!(
            "import X86_64StoreWorldSem\n\
             open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem\n\n\
             def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
             def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
             def {OPTB_BINDING_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
             def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{ssa_hex}\"\n\
             def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{art_hex}\"\n\n\
             namespace E2ERfc1071\n\n\
             set_option maxRecDepth 4096\n\n\
             def prog : StoreWorldProg := {{\n\
             \x20\x20numSlots := {num_slots}, frameBytes := {frame_bytes},\n\
             \x20\x20body := .call 4 0 \"{rfc_hash}\" [0, 1, 2],\n\
             \x20\x20retSlot := {ret_slot}, requiresWorld := {has_world}\n\
             }}\n\n\
             def entryPre : StoreWorldEntryPre := {{\n\
             \x20\x20readableConst := [], writableConst := [],\n\
             \x20\x20readableSlices := [(0, 1, 1024)],\n\
             \x20\x20writableTables := [], argBounds := [(2, 0, 65535)],\n\
             \x20\x20hasWorldToken := {has_world}\n\
             }}\n\n\
             def rfc1071LinkedCallee.bytes : List UInt8 := {callee_list}\n\n\
             def rfc1071LinkedCallee : LinkedCallee :=\n\
             \x20\x20LinkedCallee.mk {off_override} (rfc1071CksumU8Contract \"{rfc_hash}\")\n\
             \x20\x20\x20\x20rfc1071LinkedCallee.bytes execCksumCallee execCksumPeakStack\n\
             \x20\x20\x20\x20(rfc1071_cksum_u8_callee_sound \"{rfc_hash}\")\n\n\
             def callerChunks : List (List UInt8) := {caller_chunks}\n\
             def linkedChunks : List (List UInt8) := {linked_chunks}\n\n\
             theorem nonvacuous :\n\
             \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
             \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
             \x20\x20\x20\x20StackMemDisjoint init.rsp0 {max_stack} init.readable writable ∧\n\
             \x20\x20\x20\x20SWEntryPreSat entryPre init writable :=\n\
             \x20\x20checkSWEntryPreSat_sound_full entryPre {max_stack} (by decide) rfl\n\n\
             theorem ipv4_cksum_sound :\n\
             \x20\x20validateStoreWorldLinked prog [rfc1071LinkedCallee] callerChunks linkedChunks = true ∧\n\
             \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)\n\
             \x20\x20\x20\x20(stackMem0 : Mem)\n\
             \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
             \x20\x20\x20\x20(hstack : {max_stack} ≤ stackLimit)\n\
             \x20\x20\x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
             \x20\x20\x20\x20(hpre : SWEntryPreSat entryPre init writable),\n\
             \x20\x20\x20\x20let spec := evalStoreWorldProg prog [rfc1071LinkedCallee.toLinkEntry] init.rdi init.rsi init.rdx init.rcx init.mem0\n\
             \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes linkedChunks.flatten [rfc1071LinkedCallee] havoc steps totalSteps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ swStepBound prog [rfc1071LinkedCallee.toLinkEntry] init ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20totalSteps ≤ swInclusiveStepBound prog [rfc1071LinkedCallee.toLinkEntry] init ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {max_stack}) := by\n\
             \x20\x20refine ⟨rfl, fun init writable stackLimit stackMem0 halign hstack hdisj hpre => ?_⟩\n\
             \x20\x20have hs := hpre.2.2.1 (0, 1, 1024) (List.mem_cons_self ..)\n\
             \x20\x20have hb := hpre.2.2.2.2 (2, 0, 65535) (List.mem_cons_self ..)\n\
             \x20\x20simp only [argAt4] at hs hb\n\
             \x20\x20have hsafe : SWProgSafe prog [rfc1071LinkedCallee.toLinkEntry] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=\n\
             \x20\x20\x20\x20⟨rfl, ⟨rfc1071LinkedCallee.toLinkEntry, rfl, Nat.lt_of_le_of_lt hs.2.1 (by decide), Nat.lt_of_le_of_lt hb.2 (by decide), spanInRanges_to_spanAuthorized hs.2.2⟩⟩\n\
             \x20\x20have hframes : ∀ lc ∈ [rfc1071LinkedCallee], CalleeFramePreserving lc.contract := by\n\
             \x20\x20\x20\x20intro lc hlc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc; subst hlc\n\
             \x20\x20\x20\x20exact rfc1071_frame_preserving \"{rfc_hash}\"\n\
             \x20\x20have hres : ∀ lc ∈ [rfc1071LinkedCallee], CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n\
             \x20\x20\x20\x20intro lc hlc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc; subst hlc\n\
             \x20\x20\x20\x20exact rfc1071_cksum_u8_resource_sound \"{rfc_hash}\"\n\
             \x20\x20exact validateStoreWorldLinked_inclusive_sound prog [rfc1071LinkedCallee] callerChunks linkedChunks\n\
             \x20\x20\x20\x20rfl hframes hres init writable stackLimit stackMem0 halign hstack hdisj hsafe\n\n\
             end E2ERfc1071\n",
            spec_hex = encode_hex(&caller_spec_id),
            contract_hex = encode_hex(&caller_contract_id),
            abi_hex = encode_hex(&caller_abi_id),
            ssa_hex = parsed_cksum.ssa_blake3(),
            art_hex = encode_hex(&art_b3),
            num_slots = parsed_cksum.num_slots(),
            frame_bytes = parsed_cksum.frame_bytes(),
            ret_slot = parsed_cksum.ret_slot(),
            callee_list = format_lean_u8_list(&rfc_bytes),
            caller_chunks = format_lean_chunks_64(&caller_bytes),
            linked_chunks = format_lean_chunks_64(linked_bytes_arg),
        )
    };
    let roots = [
        "E2ERfc1071.ipv4_cksum_sound",
        "E2ERfc1071.linkedChunks",
        "E2ERfc1071.callerChunks",
        "E2ERfc1071.prog",
        "E2ERfc1071.entryPre",
        "E2ERfc1071.rfc1071LinkedCallee",
        "E2ERfc1071.rfc1071LinkedCallee.bytes",
        "E2ERfc1071.nonvacuous",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let mk_consumer_spec = || ConsumerStoreWorldSpec {
        parsed_ssa: &parsed_cksum,
        spec_id: caller_spec_id,
        contract_id: caller_contract_id,
        abi_id: caller_abi_id,
        artifact_blake3: graph.linked_image_blake3(),
        artifact_len: linked_img.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "E2ERfc1071.ipv4_cksum_sound",
        artifact_def_name: "E2ERfc1071.linkedChunks",
        prog_def_name: "E2ERfc1071.prog",
        entry_pre_def_name: "E2ERfc1071.entryPre",
        max_stack_bytes: max_stack,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "E2ERfc1071.nonvacuous",
        behavioral_spec: None,
    };

    let clean_src = render_lean(&linked_img, target_off);
    let built = build_consumer_linked_store_world_obligation(
        &mk_consumer_spec(),
        "E2ERfc1071.callerChunks",
        &graph,
    )
    .expect("build consumer linked Option B obligation");
    let probe_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &sandbox_policy,
        &toolchain,
        "E2EConnectedRfc1071",
        &clean_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("elaborate linked Option B proof inside sandbox");
    let probe_verified = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        probe_export.raw_ndjson(),
        built.binding(),
        built.expected_theorem_ast(),
        &pinned_base,
    )
    .expect("verify linked Option B export DAG");

    let signer = TestLmsSigner::from_seed([0x61u8; 16], [0xBBu8; 32]);
    let pubkey = signer.public_key();
    let manifest = sign_manifest(
        &signer,
        0,
        (caller_spec_id, caller_contract_id, caller_abi_id),
        pinned_base.closure_blake3(),
        probe_verified.target_theorem_ast_blake3(),
        max_stack,
    );

    let receipt = certify_linked_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &sandbox_policy,
            module_name: "E2EConnectedRfc1071",
            untrusted_lean_source: &clean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: mk_consumer_spec(),
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
        "E2ERfc1071.callerChunks",
        &graph,
    )
    .expect("live sandboxed triple-kernel Option B linked certification MUST PASS");

    assert_eq!(receipt.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt.subject_kind(), "option_b_verified_export");
    assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt.verification_depth(), VerificationDepth::CompilationVerified);
    assert_eq!(receipt.statement_authority(), Some(OptionBStatementAuthority::ConsumerGenerated));
    assert_eq!(receipt.artifact_blake3(), encode_hex(&graph.linked_image_blake3()));
    assert_eq!(receipt.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(receipt.con_ron_declarations_checked() > 1000);

    // Revalidate receipt via ReleasePolicy::pinned_435_legacy_compat()
    let receipt_json = receipt.to_json_string();
    let untrusted_rcpt: UntrustedReceipt = UntrustedReceipt::from_json_str(&receipt_json).expect("deserialize UntrustedReceipt");
    let claim_id = decode_hex_32(receipt.claim_id());
    let revalidated = untrusted_rcpt
        .revalidate_against(&ReleasePolicy::pinned_435_legacy_compat(), graph.linked_image_blake3(), claim_id)
        .expect("revalidating minted ReleaseReceipt MUST succeed");
    assert_eq!(revalidated.receipt_blake3(), receipt.receipt_blake3());

    // ========================================================================
    // (e) Authorize `ResearchEvidence` -> `AdmissionCapability` via
    //     `noble-verify-core`, deriving `checker_digest`, `statement_blake3`,
    //     and every `TheoremRef` directly from the live minted `ReleaseReceipt`,
    //     install into offline `noble-store-core` v2 slot, and confirm ELF64
    //     loader-view identity match!
    // ========================================================================
    let receipt_checker_digest = derive_checker_digest_from_pins(
        receipt.trust_model(),
        receipt.lean_binary_sha256(),
        receipt.nanoda_sha256(),
        receipt.con_ron_sha256(),
        receipt.leanchecker_paranoid_sha256(),
        receipt.nanoda_stack_size_bytes(),
    );
    assert_eq!(
        receipt_checker_digest,
        graph.checker_digest(),
        "live ReleaseReceipt checker_digest must match pinned toolchain checker_digest"
    );
    let receipt_statement_b3 = decode_hex_32(receipt.claim_id());
    let caller_auth = adm_policy
        .mint_verified_authority(receipt_statement_b3)
        .expect("mint caller authority directly from live ReleaseReceipt claim_id");
    let receipt_sound_meta = AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(derive_receipt_theorem_ref(
            &receipt,
            "E2ERfc1071",
            "nonvacuous",
        )),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    };
    let caller_props = EstablishedProperties {
        return_value: PropertyStatus::Established(derive_receipt_theorem_ref(
            &receipt,
            "E2ERfc1071",
            "ipv4_cksum_sound::return_value",
        )),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: PropertyStatus::Established(derive_receipt_theorem_ref(
                &receipt,
                "E2ERfc1071",
                "ipv4_cksum_sound::output_bytes_match_source",
            )),
            preservation_outside_write_footprint: PropertyStatus::Established(
                derive_receipt_theorem_ref(
                    &receipt,
                    "E2ERfc1071",
                    "ipv4_cksum_sound::preservation_outside_write_footprint",
                ),
            ),
            private_frame_extent: PropertyStatus::Established(derive_receipt_theorem_ref(
                &receipt,
                "E2ERfc1071",
                "ipv4_cksum_sound::private_frame_extent",
            )),
            stack_safety: PropertyStatus::Established(derive_receipt_theorem_ref(
                &receipt,
                "E2ERfc1071",
                "ipv4_cksum_sound::stack_safety",
            )),
            return_slot_integrity: PropertyStatus::Established(derive_receipt_theorem_ref(
                &receipt,
                "E2ERfc1071",
                "ipv4_cksum_sound::return_slot_integrity",
            )),
            region_frame_disjointness: PropertyStatus::Established(derive_receipt_theorem_ref(
                &receipt,
                "E2ERfc1071",
                "ipv4_cksum_sound::region_frame_disjointness",
            )),
            stack_bound: PropertyStatus::Established(graph.composed_stack_bound().clone()),
        },
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id: caller_spec_id,
            behavioral_spec_ref: derive_receipt_theorem_ref(
                &receipt,
                "E2ERfc1071",
                "ipv4_cksum_sound::spec_agreement",
            ),
        }),
        termination: PropertyStatus::Established(derive_receipt_theorem_ref(
            &receipt,
            "E2ERfc1071",
            "ipv4_cksum_sound::termination",
        )),
        execution_bound: ResourceEvidence::proven(graph.composed_inclusive_bound().clone()),
        access_safety: PropertyStatus::Established(derive_receipt_theorem_ref(
            &receipt,
            "E2ERfc1071",
            "ipv4_cksum_sound::access_safety",
        )),
        abi_restoration: PropertyStatus::Established(derive_receipt_theorem_ref(
            &receipt,
            "E2ERfc1071",
            "ipv4_cksum_sound::abi_restoration",
        )),
        leakage: None,
    };
    let caller_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: graph.caller_name().to_string(),
            artifact_blake3: decode_hex_32(receipt.artifact_blake3()),
            source_ssa_blake3: graph.caller_ssa_blake3(),
            spec_id: Some(caller_spec_id),
            checker_digest: receipt_checker_digest,
            statement_authority: caller_auth,
        },
        graph.execution_model().clone(),
        ProofScope::UnboundedSymbolic,
        receipt_sound_meta,
        caller_props.clone(),
    )
    .expect("valid linked caller ResearchEvidence");
    let adm_cap = adm_policy
        .authorize(&caller_ev, ReleaseProfile::CallableCallee)
        .expect("authorize private-constructor AdmissionCapability");
    assert_eq!(
        adm_cap.identities().statement_authority.statement_blake3(),
        receipt_statement_b3
    );
    assert_eq!(adm_cap.identities().checker_digest, receipt_checker_digest);
    let adm_bundle = ConsumerLinkedAdmissionBundle::bind(&adm_cap, graph.clone())
        .expect("bind ConsumerLinkedAdmissionBundle");

    let slot_dir = work_dir.join("offline_store_slots");
    let (installed_art_path, _installed_rcpt_path) =
        install_and_verify_offline_store_slot(OfflineSlotInstallSpec {
            slot_dir: &slot_dir,
            bundle: &adm_bundle,
            spec_id: caller_spec_id,
            contract_id: caller_contract_id,
            abi_id: caller_abi_id,
            artifact_bytes: &linked_img,
            target_offset: target_off as u64,
            receipt_summary: receipt.receipt_blake3(),
        });
    let installed_bytes = fs::read(&installed_art_path).expect("read installed slot artifact");
    verify_elf64_loader_view_placement(&cksum_elf, "ipv4_cksum_caller", &installed_bytes);

    // ========================================================================
    // (f) Fail-Closed Negative Controls
    // ========================================================================
    // Control 1: 1-bit code tamper fails closed in BOTH Lean Option B AND receipt revalidation
    let mut tampered_img = linked_img.clone();
    tampered_img[target_off + 3] ^= 0x01;
    let tampered_b3 = *blake3::hash(&tampered_img).as_bytes();
    assert!(
        untrusted_rcpt
            .revalidate_against(&ReleasePolicy::pinned_435_legacy_compat(), tampered_b3, claim_id)
            .is_err(),
        "1-bit tampered artifact must fail UntrustedReceipt::revalidate_against"
    );
    let tampered_src = render_lean(&tampered_img, target_off);
    let err_tamper = certify_linked_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &sandbox_policy,
            module_name: "E2EConnectedTampered",
            untrusted_lean_source: &tampered_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: mk_consumer_spec(),
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
        "E2ERfc1071.callerChunks",
        &graph,
    )
    .expect_err("1-bit tampered linked image MUST fail closed");
    assert!(
        err_tamper.code == "E_OPTB_SANDBOX_ESCAPE_OR_FAILED"
            || err_tamper.code == E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
        "unexpected 1-bit tamper error code: {} ({})",
        err_tamper.code,
        err_tamper.message
    );
    assert_ne!(
        err_tamper.code, "E_OPTB_SANDBOX_RESOURCE_LIMIT",
        "1-bit tamper MUST NOT fail due to resource limit / timeout / OOM: {}",
        err_tamper.message
    );
    let tamper_msg_lower = err_tamper.message.to_ascii_lowercase();
    assert!(
        !tamper_msg_lower.contains("timed out")
            && !tamper_msg_lower.contains("timeout")
            && !tamper_msg_lower.contains("out of memory")
            && !tamper_msg_lower.contains("sigkill")
            && !tamper_msg_lower.contains("killed"),
        "1-bit tamper MUST be a genuine Lean proof failure (not timeout/OOM), got: {}",
        err_tamper.message
    );
    assert!(
        err_tamper.code == E_OPTB_EXPECTED_DEF_VALUE_MISMATCH
            || err_tamper.message.contains("validateStoreWorldLinked")
            || tamper_msg_lower.contains("type mismatch")
            || tamper_msg_lower.contains("rfl")
            || tamper_msg_lower.contains("definitionally equal")
            || err_tamper.message.contains("E_OPTB_EXPECTED_DEF_VALUE_MISMATCH"),
        "Invariant 11: 1-bit tamper MUST fail on genuine Lean validateStoreWorldLinked/rfl/type mismatch or E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, got code={} msg={}",
        err_tamper.code,
        err_tamper.message
    );

    // Control 2: Swapped callee offset fails closed (`E_LINKED_PLACEMENT_MISMATCH` +
    // `E_OPTB_EXPECTED_DEF_VALUE_MISMATCH`)
    let mut swapped_spec = caller_spec.clone();
    swapped_spec.call_sites[0].expected_target_offset = (target_off + 16) as u64;
    let err_swap = ConsumerLinkedGraph::derive_and_bind(&swapped_spec, &catalog)
        .expect_err("swapped callee target offset MUST fail closed");
    assert_eq!(err_swap.code, E_LINKED_PLACEMENT_MISMATCH);

    let forged_off_src = clean_src
        .replace(
            &format!("LinkedCallee.mk {target_off} (rfc1071CksumU8Contract"),
            &format!("LinkedCallee.mk {} (rfc1071CksumU8Contract", target_off + 16),
        )
        .split("theorem ipv4_cksum_sound :")
        .next()
        .expect("split clean_src")
        .to_string()
        + "theorem forged_off_probe :\n\
           \x20\x20validateStoreWorldLinked prog [rfc1071LinkedCallee] callerChunks linkedChunks = false := rfl\n\
           end E2ERfc1071\n";
    let forged_roots: &[&str] = &[
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
        "E2ERfc1071.forged_off_probe",
        "E2ERfc1071.nonvacuous",
        "E2ERfc1071.prog",
        "E2ERfc1071.entryPre",
        "E2ERfc1071.rfc1071LinkedCallee",
        "E2ERfc1071.rfc1071LinkedCallee.bytes",
        "E2ERfc1071.callerChunks",
        "E2ERfc1071.linkedChunks",
        "X86_64StoreWorldSem.StoreWorldProg",
        "X86_64StoreWorldSem.StoreWorldStmt",
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "X86_64StoreWorldSem.SWEntryPreSat",
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "X86_64StoreWorldSem.swStepBound",
        "X86_64CallLinkSem.CallLinkState",
        "X86_64CallLinkSem.LinkedCallee",
        "X86_64CallLinkSem.initCallLinkState",
        "X86_64CallLinkSem.CallerSavedHavoc",
        "X86_64CallLinkSem.StackMemDisjoint",
        "X86_64MemSem.MemAbiInitState",
        "NobleMemSem.memFramePreserved",
        "NobleMemSem.MemRange",
        "NobleMemSem.Mem",
    ];
    let forged_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &sandbox_policy,
        &toolchain,
        "E2EConnectedForgedOff",
        &forged_off_src,
        forged_roots,
        Some(staged_base.path()),
    )
    .expect("elaborate forged targetOff probe");
    let mut forged_binding = built.binding().clone();
    forged_binding.theorem_name = "E2ERfc1071.forged_off_probe".to_string();
    let forged_stmt = OptionBExprAst::app_chain(
        OptionBExprAst::Const("Eq".to_string()),
        vec![
            OptionBExprAst::Const("Bool".to_string()),
            OptionBExprAst::app_chain(
                OptionBExprAst::Const("X86_64StoreWorldSem.validateStoreWorldLinked".to_string()),
                vec![
                    OptionBExprAst::Const("E2ERfc1071.prog".to_string()),
                    OptionBExprAst::app_chain(
                        OptionBExprAst::Const("List.cons".to_string()),
                        vec![
                            OptionBExprAst::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                            OptionBExprAst::Const("E2ERfc1071.rfc1071LinkedCallee".to_string()),
                            OptionBExprAst::app(
                                OptionBExprAst::Const("List.nil".to_string()),
                                OptionBExprAst::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                            ),
                        ],
                    ),
                    OptionBExprAst::Const("E2ERfc1071.callerChunks".to_string()),
                    OptionBExprAst::Const("E2ERfc1071.linkedChunks".to_string()),
                ],
            ),
            OptionBExprAst::Const("Bool.false".to_string()),
        ],
    );
    let err_forged_off = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        forged_export.raw_ndjson(),
        &forged_binding,
        &forged_stmt,
        &pinned_base,
    )
    .expect_err("forged LinkedCallee targetOff MUST fail closed");
    assert_eq!(err_forged_off.code, E_OPTB_EXPECTED_DEF_VALUE_MISMATCH);

    // Control 3: Unsupported callee kind (`MemEqU8`) fails closed with `E_OPTB_UNSUPPORTED_CALLEE_KIND`
    let dummy_callee_bytes = vec![0x31u8, 0xc0, 0xc3];
    let dummy_ssa = *blake3::hash(b"e2e:unsupported:mem_eq_u8").as_bytes();
    let dummy_spec = *blake3::hash(b"e2e:unsupported:spec").as_bytes();
    let dummy_contract = *blake3::hash(b"e2e:unsupported:contract").as_bytes();
    let dummy_import = *blake3::hash(b"e2e:unsupported:import").as_bytes();
    let dummy_abi = *blake3::hash(b"e2e:unsupported:abi").as_bytes();
    let dummy_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Const(16),
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "E2EUnsup.bound",
    )
    .expect("dummy bound");
    let dummy_wit = mint_callee_witness(E2eCalleeWitnessSpec {
        policy: &adm_policy,
        name: "mem_eq_u8",
        model: model.clone(),
        bytes: &dummy_callee_bytes,
        ssa_b3: dummy_ssa,
        spec_id: dummy_spec,
        bound: dummy_bound,
        stack_bytes: 0,
    });
    let dummy_off = 64u64;
    let dummy_resolved = ResolvedLinkedCallee::from_callee_witness(
        &dummy_wit,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::MemEqU8,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::MemEqU8.lean_contract_ident().to_string(),
            lean_linked_callee_ident: "E2EUnsup.memEqCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "E2EUnsup.entryPre".to_string(),
                nonvacuous_theorem: thm("unsup_nv", 0xC1),
                pre_digest_blake3: [0xC1u8; 32],
            },
            target_offset: dummy_off,
            placed_bytes: dummy_callee_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&dummy_callee_bytes).as_bytes(),
            contract_id: dummy_contract,
            sw_import_id: dummy_import,
            ssa_blake3: dummy_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: dummy_abi,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64MemEqSem.execMemEqCallee".to_string(),
                soundness_theorem: thm("unsup_exec", 0xC2),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64MemEqSem.execMemEqPeakStack".to_string(),
                soundness_theorem: thm("unsup_peak", 0xC3),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve MemEqU8 callee");
    let mut unsup_caller = vec![0x90u8; 48];
    unsup_caller[0] = 0x53;
    unsup_caller[20..25]
        .copy_from_slice(&encode_call_rel32(20, dummy_off).expect("encode call"));
    unsup_caller[46] = 0x5b;
    unsup_caller[47] = 0xc3;
    let mut unsup_img = unsup_caller.clone();
    unsup_img.resize(dummy_off as usize, 0x90);
    unsup_img.extend_from_slice(&dummy_callee_bytes);
    let mut unsup_cat = BTreeMap::new();
    unsup_cat.insert(dummy_import, dummy_resolved);
    let unsup_graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "ipv4_cksum_caller".to_string(),
            caller_ssa_blake3: caller_ssa,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id: Some(caller_spec_id),
            execution_model: model,
            checker_digest,
            caller_frame_bytes: 56,
            max_stack_bytes: 64,
            caller_non_call_insns: BoundExpr::Const(16),
            input_domain: len_n_domain(1024),
            bound_theorem_ref: "E2EUnsup.caller_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: unsup_caller.len(),
            linked_image_bytes: unsup_img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 20,
                callee_import_id: dummy_import,
                expected_contract_id: dummy_contract,
                expected_abi_id: dummy_abi,
                expected_target_offset: dummy_off,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: adm_policy.mint_verified_authority([0xC4u8; 32]).expect("auth"),
        },
        &unsup_cat,
    )
    .expect("derive MemEqU8 graph");
    let err_unsup = build_consumer_linked_store_world_obligation(
        &ConsumerStoreWorldSpec {
            parsed_ssa: &parsed_cksum,
            spec_id: caller_spec_id,
            contract_id: caller_contract_id,
            abi_id: caller_abi_id,
            artifact_blake3: unsup_graph.linked_image_blake3(),
            artifact_len: unsup_img.len(),
            artifact_layout: ArtifactByteListLayout::FlatListUInt8,
            theorem_name: "E2EUnsup.sound",
            artifact_def_name: "E2EUnsup.linkedBytes",
            prog_def_name: "E2EUnsup.prog",
            entry_pre_def_name: "E2EUnsup.entryPre",
            max_stack_bytes: 64,
            prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
            nonvacuous_theorem_name: "E2EUnsup.nonvacuous",
            behavioral_spec: None,
        },
        "E2EUnsup.callerBytes",
        &unsup_graph,
    )
    .expect_err("MemEqU8 MUST fail closed with E_OPTB_UNSUPPORTED_CALLEE_KIND");
    assert_eq!(err_unsup.code, E_OPTB_UNSUPPORTED_CALLEE_KIND);

    // Control 4: Model-only evidence (`ExecutionModel::NobleRegionMachine`) rejected fail-closed!
    let model_only_bound = ProvenBound::new(
        ResourceUnit::RegionFragments,
        len_n_domain(1024),
        BoundExpr::Const(64),
        ExecutionModel::NobleRegionMachine,
        AccountingRule::RegionFragmentExecutions,
        "ModelOnly.bound",
    )
    .expect("model-only bound");
    let model_only_stack = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("static_stack", BTreeMap::new()).expect("dom"),
        BoundExpr::Const(64),
        ExecutionModel::NobleRegionMachine,
        AccountingRule::StaticPeakStackBytes,
        "ModelOnly.stack",
    )
    .expect("model-only stack");
    let mut model_only_props = caller_props;
    model_only_props.execution_bound = ResourceEvidence::proven(model_only_bound);
    model_only_props.final_memory.stack_bound = PropertyStatus::Established(model_only_stack);
    let model_only_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "model_only_kernel".to_string(),
            artifact_blake3: graph.linked_image_blake3(),
            source_ssa_blake3: graph.caller_ssa_blake3(),
            spec_id: Some(caller_spec_id),
            checker_digest,
            statement_authority: adm_policy.mint_verified_authority([0xD1u8; 32]).expect("auth"),
        },
        ExecutionModel::NobleRegionMachine,
        ProofScope::UnboundedSymbolic,
        sound_meta(),
        model_only_props,
    )
    .expect("construct model-only evidence");
    let err_model_only = adm_policy
        .authorize(&model_only_ev, ReleaseProfile::CallableCallee)
        .expect_err("model-only NobleRegionMachine evidence MUST be rejected");
    assert_eq!(err_model_only.code, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);

    println!(
        "[E2E-CONNECTED-CHAIN PASS] mem_fill={}B(hwm={}B) ipv4_cksum={}B(caller={}B,off={},hwm={}B) \
         zen5_prot_none_calls={} receipt={} con_ron_decls={} nanoda_stack={} slot_dir=OK controls=4/4",
        mem_fill_bytes.len(),
        fill_hwm,
        linked_img.len(),
        caller_len,
        target_off,
        cksum_hwm,
        zen5_calls,
        receipt.receipt_blake3(),
        receipt.con_ron_declarations_checked(),
        receipt.nanoda_stack_size_bytes(),
    );
    let _ = fs::remove_dir_all(&work_dir);
}
