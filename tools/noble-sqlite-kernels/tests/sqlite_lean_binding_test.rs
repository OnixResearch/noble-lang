#![forbid(unsafe_code)]
//! Rust-to-Lean Exact Byte Binding, `.nssa` Parse/Compile/Eval Suite, and Live AMD Zen 5
//! `PROT_NONE` + `0xA5A5A5A5DEADBEEF` Poisoned-Stack Silicon Fuzzing + Benchmark Suite
//! for `noble-sqlite-kernels` and `verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_sqlite_kernels::{
    emit_all_sql_kernels, emit_sql_btree_bsearch_x86, emit_sql_filter_sum_avx512,
    emit_sql_varint_batch_x86, emit_sql_wal_checksum_x86, parse_sqlite_nssa_file,
    ref_btree_bsearch_i64, ref_btree_bsearch_u64, ref_filter_sum_i64, ref_varint_decode_batch,
    ref_varint_decode_one, ref_varint_encode, ref_wal_checksum_bytes, ref_wal_checksum_words,
    SQLITE_NSSA_KERNEL_PATHS,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const FUZZ_CASES_PER_KERNEL: usize = 2_500;

/// System V AMD64 ABI trampoline checking all 6 callee-saved GPRs, `%rsp`, and 511 qwords
/// (`4088` bytes) of `0xA5A5A5A5DEADBEEF` poisoned stack below the call return slot.
const TRAMPOLINE_ASM: &str = r#"
.text
.globl call_sql5_abi_checked
.type call_sql5_abi_checked, @function
call_sql5_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lsql_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lsql_poison_fill

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r11
    movq 0(%r11), %r10
    movq 8(%r11), %rdi
    movq 16(%r11), %rsi
    movq 24(%r11), %rdx
    movq 32(%r11), %rcx
    movq 40(%r11), %r8
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je 1f
    orq $1, %rcx
1:  movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je 2f
    orq $2, %rcx
2:  movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je 3f
    orq $4, %rcx
3:  movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je 4f
    orq $8, %rcx
4:  movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je 5f
    orq $16, %rcx
5:  movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je 6f
    orq $32, %rcx
6:  cmpq 8(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:
    movabsq $0xA5A5A5A5DEADBEEF, %rdx
    leaq -4096(%rsp), %r11
    movq $511, %rbx
.Lsql_poison_check:
    cmpq %rdx, (%r11)
    je 8f
    orq $256, %rcx
8:
    addq $8, %r11
    decq %rbx
    jnz .Lsql_poison_check

    movq 0(%rsp), %r11
    movq %rcx, 48(%r11)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_sql5_abi_checked, .-call_sql5_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C11 guarded silicon harness executing all 4 raw-dog x86-64/AVX-512 SQLite kernels under
/// `PROT_NONE` guard pages + `PROT_READ` inputs + `0xA5A5A5A5DEADBEEF` poisoned stacks,
/// checking every result against an exact C11 reference oracle and measuring Zen 5 throughput.
const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t a4;
    uint64_t clobber;
} SqlCallArgs;

extern uint64_t call_sql5_abi_checked(SqlCallArgs *args);

static uint64_t rng_state = 0x517cc1b727220a95ULL;
static uint64_t splitmix64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void *load_exec_bin(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    size_t sz = (size_t)n;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = ((sz + page - 1) / page) * page;
    void *p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap exec"); exit(2); }
    if (fread(p, 1, sz, f) != sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    *out_len = sz;
    return p;
}

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t min_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((min_bytes + page - 1) / page) * page;
    if (payload_sz < page) payload_sz = page;
    size_t total_sz = payload_sz + 2 * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap guard"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.total_sz);
}

static void guard_set_ro(GuardBuf g) {
    if (mprotect(g.payload, g.payload_sz, PROT_READ) != 0) { perror("mprotect RO"); exit(2); }
}

static void guard_set_rw(GuardBuf g) {
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
}

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a;
    int64_t y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

static size_t ref_varint_encode_c(uint64_t v, uint8_t out[9]) {
    if (v <= 0x7FULL) { out[0] = (uint8_t)v; return 1; }
    if (v >= (1ULL << 56)) {
        out[8] = (uint8_t)(v & 0xFFULL);
        v >>= 8;
        for (int i = 7; i >= 0; --i) {
            out[i] = (uint8_t)((v & 0x7FULL) | 0x80ULL);
            v >>= 7;
        }
        return 9;
    }
    uint8_t tmp[9];
    size_t n = 0;
    tmp[n++] = (uint8_t)(v & 0x7FULL);
    v >>= 7;
    while (v > 0) {
        tmp[n++] = (uint8_t)((v & 0x7FULL) | 0x80ULL);
        v >>= 7;
    }
    for (size_t i = 0; i < n; ++i) out[i] = tmp[n - 1 - i];
    return n;
}

static uint64_t ref_varint_batch_c(const uint8_t *src, size_t src_len, uint64_t *dst, size_t max_vals) {
    uint64_t count = 0;
    size_t off = 0;
    while (count < max_vals && off < src_len) {
        uint64_t val = 0;
        int ok = 0;
        for (size_t k = 0; k < 8; ++k) {
            if (off + k >= src_len) { ok = 0; goto stop_decode; }
            uint8_t b = src[off + k];
            val = (val << 7) | (uint64_t)(b & 0x7FU);
            if ((b & 0x80U) == 0) {
                dst[count++] = val;
                off += k + 1;
                ok = 1;
                break;
            }
        }
        if (!ok) {
            if (off + 8 >= src_len) goto stop_decode;
            val = (val << 8) | (uint64_t)src[off + 8];
            dst[count++] = val;
            off += 9;
        }
    }
stop_decode:
    return count;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "usage: %s <filter.bin> <bsearch.bin> <varint.bin> <wal.bin> <cases_per_kernel>\n", argv[0]);
        return 2;
    }
    size_t sz0, sz1, sz2, sz3;
    void *fn_filter  = load_exec_bin(argv[1], &sz0);
    void *fn_bsearch = load_exec_bin(argv[2], &sz1);
    void *fn_varint  = load_exec_bin(argv[3], &sz2);
    void *fn_wal     = load_exec_bin(argv[4], &sz3);
    size_t cases = (size_t)strtoull(argv[5], NULL, 10);

    GuardBuf g_in  = guard_alloc(65536);
    GuardBuf g_out = guard_alloc(65536);

    uint64_t total_calls = 0;

    /* 0. Negative control: verify ABI trampoline catches a deliberate callee-saved `%rbx` clobber. */
    {
        size_t page = (size_t)sysconf(_SC_PAGESIZE);
        uint8_t *bad_fn = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (bad_fn == MAP_FAILED) { perror("mmap neg"); return 2; }
        /* `inc %rbx; ret` = 48 FF C3 C3 */
        bad_fn[0] = 0x48; bad_fn[1] = 0xFF; bad_fn[2] = 0xC3; bad_fn[3] = 0xC3;
        if (mprotect(bad_fn, page, PROT_READ | PROT_EXEC) != 0) { perror("mprotect neg"); return 2; }
        SqlCallArgs neg = { bad_fn, 0, 0, 0, 0, 0, 0 };
        (void)call_sql5_abi_checked(&neg);
        munmap(bad_fn, page);
        if (neg.clobber != 1ULL) {
            fprintf(stderr, "FAIL negative control: expected clobber=1, got=0x%" PRIx64 "\n", neg.clobber);
            return 9;
        }
    }

    /* 1. Fuzz sql_filter_sum_avx512 */
    for (size_t c = 0; c < cases; ++c) {
        size_t len = (c < 80) ? c : (size_t)(splitmix64() % 520);
        size_t bytes = len * sizeof(int64_t);
        guard_set_rw(g_in);
        int flush_right = (c & 1) != 0;
        int64_t *in_ptr = (int64_t *)(flush_right ? (g_in.payload + g_in.payload_sz - bytes) : g_in.payload);
        for (size_t i = 0; i < len; ++i) {
            uint64_t r = splitmix64();
            if ((c % 17) == 0) in_ptr[i] = (int64_t)r;
            else if ((c % 17) == 1) in_ptr[i] = (i & 1) ? INT64_MIN : INT64_MAX;
            else in_ptr[i] = (int64_t)(r % 2001ULL) - 1000LL;
        }
        guard_set_ro(g_in);

        int64_t lo, hi;
        if ((c % 13) == 0) { lo = 500; hi = -500; } /* empty range */
        else if ((c % 13) == 1) { lo = INT64_MIN; hi = INT64_MAX; }
        else if ((c % 13) == 2) { lo = 0; hi = 0; }
        else {
            int64_t a = (int64_t)(splitmix64() % 2001ULL) - 1000LL;
            int64_t b = (int64_t)(splitmix64() % 2001ULL) - 1000LL;
            lo = a < b ? a : b;
            hi = a < b ? b : a;
        }

        int64_t *out_ptr = (int64_t *)(flush_right ? (g_out.payload + g_out.payload_sz - 16) : g_out.payload);
        out_ptr[0] = -77;
        out_ptr[1] = -88;

        SqlCallArgs args = { fn_filter, (uint64_t)(uintptr_t)in_ptr, (uint64_t)len, (uint64_t)lo, (uint64_t)hi, (uint64_t)(uintptr_t)out_ptr, 0 };
        uint64_t ret = call_sql5_abi_checked(&args);
        total_calls++;
        if (args.clobber != 0) {
            fprintf(stderr, "FAIL filter clobber=0x%" PRIx64 " case=%zu\n", args.clobber, c);
            return 10;
        }

        uint64_t exp_cnt = 0;
        uint64_t exp_sum = 0;
        if (lo <= hi) {
            for (size_t i = 0; i < len; ++i) {
                int64_t x = in_ptr[i];
                if (lo <= x && x <= hi) {
                    exp_cnt++;
                    exp_sum += (uint64_t)x;
                }
            }
        }
        if (ret != exp_cnt || (uint64_t)out_ptr[0] != exp_cnt || (uint64_t)out_ptr[1] != exp_sum) {
            fprintf(stderr, "FAIL filter case=%zu len=%zu lo=%" PRId64 " hi=%" PRId64 " got=(%" PRIu64 ",%" PRId64 ",%" PRId64 ") exp=(%" PRIu64 ",%" PRId64 ")\n",
                c, len, lo, hi, ret, out_ptr[0], out_ptr[1], exp_cnt, (int64_t)exp_sum);
            return 11;
        }
    }

    /* 2. Fuzz sql_btree_bsearch_x86 */
    for (size_t c = 0; c < cases; ++c) {
        size_t len = (c < 64) ? c : (size_t)(splitmix64() % 512);
        size_t bytes = len * sizeof(int64_t);
        guard_set_rw(g_in);
        int flush_right = (c & 1) != 0;
        int64_t *keys = (int64_t *)(flush_right ? (g_in.payload + g_in.payload_sz - bytes) : g_in.payload);
        for (size_t i = 0; i < len; ++i) {
            if ((c % 11) == 0) keys[i] = (int64_t)(splitmix64() % 16ULL) - 8LL; /* heavy duplicates */
            else if ((c % 11) == 1) keys[i] = (int64_t)splitmix64();
            else keys[i] = (int64_t)(splitmix64() % 4096ULL) - 2048LL;
        }
        if (len > 1) qsort(keys, len, sizeof(int64_t), cmp_i64);
        guard_set_ro(g_in);

        int64_t target;
        if (len > 0 && (c % 3) == 0) target = keys[splitmix64() % len];
        else if ((c % 7) == 0) target = INT64_MIN;
        else if ((c % 7) == 1) target = INT64_MAX;
        else target = (int64_t)(splitmix64() % 4200ULL) - 2100LL;

        SqlCallArgs args = { fn_bsearch, (uint64_t)(uintptr_t)keys, (uint64_t)len, (uint64_t)target, 0, 0, 0 };
        int64_t ret = (int64_t)call_sql5_abi_checked(&args);
        total_calls++;
        if (args.clobber != 0) {
            fprintf(stderr, "FAIL bsearch clobber=0x%" PRIx64 " case=%zu\n", args.clobber, c);
            return 20;
        }

        size_t lo = 0, hi = len;
        while (lo < hi) {
            size_t mid = lo + ((hi - lo) >> 1);
            if (keys[mid] < target) lo = mid + 1;
            else hi = mid;
        }
        int64_t exp = (lo < len && keys[lo] == target) ? (int64_t)lo : ~((int64_t)lo);
        if (ret != exp) {
            fprintf(stderr, "FAIL bsearch case=%zu len=%zu target=%" PRId64 " got=%" PRId64 " exp=%" PRId64 "\n",
                c, len, target, ret, exp);
            return 21;
        }
    }

    /* 3. Fuzz sql_varint_batch_x86 */
    uint64_t exp_vals[1024];
    for (size_t c = 0; c < cases; ++c) {
        size_t n_src_vals = (c < 32) ? c : (size_t)(splitmix64() % 128);
        uint8_t tmp_enc[2048];
        size_t enc_len = 0;
        for (size_t i = 0; i < n_src_vals; ++i) {
            uint64_t v;
            uint64_t kind = splitmix64() % 10;
            if (kind < 4) v = splitmix64() & 0x7FULL;
            else if (kind < 6) v = 128ULL + (splitmix64() & 0x3FFFULL);
            else if (kind == 6) v = 0;
            else if (kind == 7) v = 127;
            else if (kind == 8) v = UINT64_MAX;
            else v = splitmix64();
            uint8_t eb[9];
            size_t el = ref_varint_encode_c(v, eb);
            memcpy(tmp_enc + enc_len, eb, el);
            enc_len += el;
        }
        /* Inject truncated trailing varints on every 4th case! */
        if ((c % 4) == 3 && enc_len > 0) {
            size_t cut = 1 + (size_t)(splitmix64() % 8);
            if (cut < enc_len) enc_len -= cut;
            else {
                /* Build explicit truncated 1..8-byte continuation sequence */
                size_t tlen = 1 + (size_t)(splitmix64() % 8);
                for (size_t i = 0; i < tlen; ++i) tmp_enc[i] = 0x80U | (uint8_t)(splitmix64() & 0x7FU);
                enc_len = tlen;
            }
        }
        size_t max_vals = (c % 5 == 0 && n_src_vals > 2) ? (n_src_vals / 2) : (n_src_vals + 4);
        if (max_vals > 1024) max_vals = 1024;

        guard_set_rw(g_in);
        int flush_right = (c & 1) != 0;
        uint8_t *src_ptr = flush_right ? (g_in.payload + g_in.payload_sz - enc_len) : g_in.payload;
        if (enc_len > 0) memcpy(src_ptr, tmp_enc, enc_len);
        guard_set_ro(g_in);

        size_t dst_bytes = max_vals * sizeof(uint64_t);
        uint64_t *dst_ptr = (uint64_t *)(flush_right ? (g_out.payload + g_out.payload_sz - dst_bytes) : g_out.payload);
        for (size_t i = 0; i < max_vals; ++i) dst_ptr[i] = 0xDEADBEEFCAFEBABEULL;

        SqlCallArgs args = { fn_varint, (uint64_t)(uintptr_t)src_ptr, (uint64_t)enc_len, (uint64_t)(uintptr_t)dst_ptr, (uint64_t)max_vals, 0, 0 };
        uint64_t ret = call_sql5_abi_checked(&args);
        total_calls++;
        if (args.clobber != 0) {
            fprintf(stderr, "FAIL varint clobber=0x%" PRIx64 " case=%zu\n", args.clobber, c);
            return 30;
        }

        uint64_t exp_cnt = ref_varint_batch_c(src_ptr, enc_len, exp_vals, max_vals);
        if (ret != exp_cnt) {
            fprintf(stderr, "FAIL varint count case=%zu got=%" PRIu64 " exp=%" PRIu64 "\n", c, ret, exp_cnt);
            return 31;
        }
        for (uint64_t i = 0; i < exp_cnt; ++i) {
            if (dst_ptr[i] != exp_vals[i]) {
                fprintf(stderr, "FAIL varint val case=%zu idx=%" PRIu64 " got=0x%" PRIx64 " exp=0x%" PRIx64 "\n",
                    c, i, dst_ptr[i], exp_vals[i]);
                return 32;
            }
        }
        /* Ensure zero partial writes past ret! */
        for (size_t i = (size_t)exp_cnt; i < max_vals; ++i) {
            if (dst_ptr[i] != 0xDEADBEEFCAFEBABEULL) {
                fprintf(stderr, "FAIL varint partial write case=%zu idx=%zu\n", c, i);
                return 33;
            }
        }
    }

    /* 4. Fuzz sql_wal_checksum_x86 */
    for (size_t c = 0; c < cases; ++c) {
        size_t pairs = (c < 40) ? c : (size_t)(splitmix64() % 260);
        size_t bytes = pairs * 8;
        guard_set_rw(g_in);
        int flush_right = (c & 1) != 0;
        uint32_t *words = (uint32_t *)(flush_right ? (g_in.payload + g_in.payload_sz - bytes) : g_in.payload);
        for (size_t i = 0; i < pairs * 2; ++i) words[i] = (uint32_t)splitmix64();
        guard_set_ro(g_in);

        uint32_t s0_in = (uint32_t)splitmix64();
        uint32_t s1_in = (uint32_t)splitmix64();
        uint32_t *out_s = (uint32_t *)(flush_right ? (g_out.payload + g_out.payload_sz - 8) : g_out.payload);
        out_s[0] = 0xBAD00001U;
        out_s[1] = 0xBAD00002U;

        /* Deliberately dirty upper 32 bits of s0_in / s1_in to verify zero-extension hygiene! */
        uint64_t dirty_s0 = ((uint64_t)0xDEADCAFEULL << 32) | s0_in;
        uint64_t dirty_s1 = ((uint64_t)0xBEEFBABEULL << 32) | s1_in;

        SqlCallArgs args = { fn_wal, (uint64_t)(uintptr_t)words, (uint64_t)pairs, dirty_s0, dirty_s1, (uint64_t)(uintptr_t)out_s, 0 };
        uint64_t ret = call_sql5_abi_checked(&args);
        total_calls++;
        if (args.clobber != 0) {
            fprintf(stderr, "FAIL wal clobber=0x%" PRIx64 " case=%zu\n", args.clobber, c);
            return 40;
        }

        uint32_t s0 = s0_in, s1 = s1_in;
        for (size_t i = 0; i < pairs; ++i) {
            s0 += words[2 * i] + s1;
            s1 += words[2 * i + 1] + s0;
        }
        uint64_t exp_ret = ((uint64_t)s1 << 32) | (uint64_t)s0;
        if (ret != exp_ret || out_s[0] != s0 || out_s[1] != s1) {
            fprintf(stderr, "FAIL wal case=%zu pairs=%zu got=(0x%" PRIx32 ",0x%" PRIx32 ") exp=(0x%" PRIx32 ",0x%" PRIx32 ")\n",
                c, pairs, out_s[0], out_s[1], s0, s1);
            return 41;
        }
    }

    guard_free(g_in);
    guard_free(g_out);

    /* =========================================================================
     * Raw Zen 5 Throughput Microbenchmarks (direct native function pointers)
     * ========================================================================= */
    typedef uint64_t (*filter_fn_t)(const int64_t *, uint64_t, int64_t, int64_t, int64_t *);
    typedef int64_t  (*bsearch_fn_t)(const int64_t *, uint64_t, int64_t);
    typedef uint64_t (*varint_fn_t)(const uint8_t *, uint64_t, uint64_t *, uint64_t);
    typedef uint64_t (*wal_fn_t)(const uint32_t *, uint64_t, uint32_t, uint32_t, uint32_t *);

    filter_fn_t  f_filter  = (filter_fn_t)fn_filter;
    bsearch_fn_t f_bsearch = (bsearch_fn_t)fn_bsearch;
    varint_fn_t  f_varint  = (varint_fn_t)fn_varint;
    wal_fn_t     f_wal     = (wal_fn_t)fn_wal;

    /* Bench 1: sql_filter_sum_avx512 (L2 256 KiB = 32768 i64s, and L3/DRAM 8 MiB = 1M i64s) */
    const size_t n_l2 = 32768;
    int64_t *col_l2 = aligned_alloc(64, n_l2 * sizeof(int64_t));
    for (size_t i = 0; i < n_l2; ++i) col_l2[i] = (int64_t)(splitmix64() % 10000ULL);
    int64_t out_cs[2] = {0, 0};
    volatile uint64_t sink = 0;
    for (int w = 0; w < 64; ++w) sink += f_filter(col_l2, n_l2, 2000, 7000, out_cs);
    const int iters_l2 = 8192;
    uint64_t t0 = now_ns();
    for (int it = 0; it < iters_l2; ++it) sink += f_filter(col_l2, n_l2, 2000, 7000, out_cs);
    uint64_t dt_l2 = now_ns() - t0;
    double gbps_l2 = ((double)n_l2 * 8.0 * (double)iters_l2) / (double)dt_l2;

    const size_t n_big = 1048576;
    int64_t *col_big = aligned_alloc(64, n_big * sizeof(int64_t));
    for (size_t i = 0; i < n_big; ++i) col_big[i] = (int64_t)(splitmix64() % 10000ULL);
    for (int w = 0; w < 8; ++w) sink += f_filter(col_big, n_big, 2000, 7000, out_cs);
    const int iters_big = 256;
    t0 = now_ns();
    for (int it = 0; it < iters_big; ++it) sink += f_filter(col_big, n_big, 2000, 7000, out_cs);
    uint64_t dt_big = now_ns() - t0;
    double gbps_big = ((double)n_big * 8.0 * (double)iters_big) / (double)dt_big;

    /* Bench 2: sql_btree_bsearch_x86 (4096 sorted keys, 200k random lookups) */
    const size_t b_len = 4096;
    int64_t *b_keys = aligned_alloc(64, b_len * sizeof(int64_t));
    for (size_t i = 0; i < b_len; ++i) b_keys[i] = (int64_t)(i * 3);
    int64_t b_queries[1024];
    for (size_t i = 0; i < 1024; ++i) b_queries[i] = (int64_t)(splitmix64() % (b_len * 3 + 10));
    const int b_iters = 200000;
    t0 = now_ns();
    for (int it = 0; it < b_iters; ++it) sink += (uint64_t)f_bsearch(b_keys, b_len, b_queries[it & 1023]);
    uint64_t dt_bsearch = now_ns() - t0;
    double ns_bsearch = (double)dt_bsearch / (double)b_iters;

    /* Bench 3: sql_varint_batch_x86 (32K realistic SQLite record varints: 85% 1B, 10% 2B, 5% 4-9B) */
    const size_t v_cnt = 32768;
    uint8_t *v_buf = aligned_alloc(64, v_cnt * 9);
    uint64_t *v_dst = aligned_alloc(64, v_cnt * sizeof(uint64_t));
    size_t v_bytes = 0;
    for (size_t i = 0; i < v_cnt; ++i) {
        uint64_t r = splitmix64() % 100;
        uint64_t val = (r < 85) ? (splitmix64() & 0x7FULL)
                     : (r < 95) ? (128ULL + (splitmix64() & 0x3FFFULL))
                     : splitmix64();
        uint8_t eb[9];
        size_t el = ref_varint_encode_c(val, eb);
        memcpy(v_buf + v_bytes, eb, el);
        v_bytes += el;
    }
    const int v_iters = 4096;
    t0 = now_ns();
    for (int it = 0; it < v_iters; ++it) sink += f_varint(v_buf, v_bytes, v_dst, v_cnt);
    uint64_t dt_varint = now_ns() - t0;
    double ns_per_varint = (double)dt_varint / ((double)v_cnt * (double)v_iters);
    double gbps_varint_out = ((double)v_cnt * 8.0 * (double)v_iters) / (double)dt_varint;

    /* Bench 4: sql_wal_checksum_x86 (64 KiB = 8192 u32 pairs) */
    const size_t wal_pairs = 8192;
    uint32_t *wal_data = aligned_alloc(64, wal_pairs * 8);
    for (size_t i = 0; i < wal_pairs * 2; ++i) wal_data[i] = (uint32_t)splitmix64();
    uint32_t wal_out[2] = {0, 0};
    const int w_iters = 8192;
    t0 = now_ns();
    for (int it = 0; it < w_iters; ++it) sink += f_wal(wal_data, wal_pairs, 0, 0, wal_out);
    uint64_t dt_wal = now_ns() - t0;
    double gbps_wal = ((double)wal_pairs * 8.0 * (double)w_iters) / (double)dt_wal;

    printf("ZEN5_PROT_NONE_PASS total_calls=%" PRIu64 " mismatches=0 clobbers=0 sigsegv=0\n", total_calls);
    printf("ZEN5_BENCH sql_filter_sum_avx512_L2_256KiB=%.2f_GB/s sql_filter_sum_avx512_8MiB=%.2f_GB/s\n", gbps_l2, gbps_big);
    printf("ZEN5_BENCH sql_btree_bsearch_x86_4096k=%.2f_ns/op\n", ns_bsearch);
    printf("ZEN5_BENCH sql_varint_batch_x86=%.2f_ns/val_out=%.2f_GB/s\n", ns_per_varint, gbps_varint_out);
    printf("ZEN5_BENCH sql_wal_checksum_x86_64KiB=%.2f_GB/s sink=%" PRIu64 "\n", gbps_wal, sink);

    free(col_l2);
    free(col_big);
    free(b_keys);
    free(v_buf);
    free(v_dst);
    free(wal_data);
    return 0;
}
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn host_has_avx512f() -> bool {
    std::fs::read_to_string("/proc/cpuinfo")
        .map(|s| s.contains("avx512f"))
        .unwrap_or(false)
}

fn parse_lean_byte_segments(lean_src: &str, prefix: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut seg_idx = 0usize;
    loop {
        let needle = format!("def {prefix}_seg{seg_idx} : List UInt8 := [");
        let Some(pos) = lean_src.find(&needle) else {
            break;
        };
        let rest = &lean_src[pos + needle.len()..];
        let end = rest
            .find(']')
            .unwrap_or_else(|| panic!("unterminated byte list for `{prefix}_seg{seg_idx}`"));
        let body = &rest[..end];
        for tok in body.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            let b = if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                u8::from_str_radix(hex, 16).expect("valid hex byte")
            } else {
                tok.parse::<u8>().expect("valid decimal byte")
            };
            out.push(b);
        }
        seg_idx += 1;
    }
    assert!(
        seg_idx > 0,
        "found zero segments for `{prefix}_seg0` in NobleSqliteCoreByteProof.lean"
    );
    out
}

fn strip_lean_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth += 1;
            i += 2;
            continue;
        }
        if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            block_depth -= 1;
            i += 2;
            continue;
        }
        if block_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if block_depth == 0 {
            out.push(bytes[i] as char);
        }
        i += 1;
    }
    out
}

fn mem_write_slice(mem: &mut BTreeMap<u64, u8>, base: u64, data: &[u8]) {
    for (i, &b) in data.iter().enumerate() {
        mem.insert(base + i as u64, b);
    }
}

fn mem_read_u64(mem: &BTreeMap<u64, u8>, addr: u64) -> u64 {
    let mut b = [0u8; 8];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
    }
    u64::from_le_bytes(b)
}

fn mem_read_u32(mem: &BTreeMap<u64, u8>, addr: u64) -> u32 {
    let mut b = [0u8; 4];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
    }
    u32::from_le_bytes(b)
}

#[test]
fn all_four_nssa_kernels_parse_eval_and_compile_via_noble_lower() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut compiled_sizes = BTreeMap::new();

    for rel in SQLITE_NSSA_KERNEL_PATHS {
        let path = root.join(rel);
        let prog = parse_sqlite_nssa_file(&path)
            .unwrap_or_else(|e| panic!("failed to parse `{rel}`: {e}"));
        let src = std::fs::read_to_string(&path).expect("read nssa");
        let fast = compile_store_world_ssa_fast(&src, &reg)
            .unwrap_or_else(|e| panic!("fast compile `{rel}` failed: {e}"));
        let ra = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("regalloc compile `{rel}` failed: {e}"));
        assert!(fast.text_len > 0, "`{rel}` fast text empty");
        assert!(!ra.text_bytes.is_empty(), "`{rel}` regalloc text empty");
        compiled_sizes.insert(prog.fn_name().to_string(), (fast.text_len, ra.text_bytes.len()));
    }
    assert_eq!(compiled_sizes.len(), 4);

    const IN_BASE: u64 = 0x10000;
    const OUT_BASE: u64 = 0x40000;

    // Reference evaluation check for `sql_varint_decode.nssa`.
    let varint_prog = parse_store_world_ssa(
        &std::fs::read_to_string(root.join(SQLITE_NSSA_KERNEL_PATHS[0])).unwrap(),
        &reg,
    )
    .unwrap();
    for val in [0u64, 1, 127, 128, 16_383, 16_384, (1u64 << 56) - 1, u64::MAX] {
        let enc = ref_varint_encode(val);
        let mut mem = BTreeMap::new();
        mem_write_slice(&mut mem, IN_BASE, &enc);
        mem_write_slice(&mut mem, OUT_BASE, &[0u8; 16]);
        let rc = eval_store_world_ssa(&varint_prog, [IN_BASE, OUT_BASE, enc.len() as u64, 0], &mut mem)
            .expect("eval sql_varint_decode");
        assert_eq!(rc, enc.len() as u64);
        assert_eq!(mem_read_u64(&mem, OUT_BASE), val);
        assert_eq!(mem_read_u64(&mem, OUT_BASE + 8), enc.len() as u64);
        assert_eq!(ref_varint_decode_one(&enc), Some((val, enc.len())));
        // Truncated input must fail closed with -1 and zero output.
        if enc.len() > 1 {
            let mut mem_t = BTreeMap::new();
            let trunc = &enc[..enc.len() - 1];
            mem_write_slice(&mut mem_t, IN_BASE, trunc);
            mem_write_slice(&mut mem_t, OUT_BASE, &[0xAAu8; 16]);
            let rc_t = eval_store_world_ssa(
                &varint_prog,
                [IN_BASE, OUT_BASE, trunc.len() as u64, 0],
                &mut mem_t,
            )
            .expect("eval truncated sql_varint_decode");
            assert_eq!(rc_t as i64, -1);
            assert_eq!(mem_read_u64(&mem_t, OUT_BASE), 0);
            assert_eq!(mem_read_u64(&mem_t, OUT_BASE + 8), 0);
        }
    }

    // Reference evaluation check for `sql_btree_search.nssa`.
    let btree_prog = parse_store_world_ssa(
        &std::fs::read_to_string(root.join(SQLITE_NSSA_KERNEL_PATHS[1])).unwrap(),
        &reg,
    )
    .unwrap();
    let keys_u64 = [10u64, 20, 20, 40, 100, 999, u64::MAX - 1];
    let mut keys_bytes = Vec::new();
    for k in keys_u64 {
        keys_bytes.extend_from_slice(&k.to_le_bytes());
    }
    for target in [0u64, 10, 15, 20, 40, 50, 999, u64::MAX] {
        let mut mem = BTreeMap::new();
        mem_write_slice(&mut mem, IN_BASE, &keys_bytes);
        mem_write_slice(&mut mem, OUT_BASE, &[0u8; 16]);
        let rc = eval_store_world_ssa(
            &btree_prog,
            [IN_BASE, OUT_BASE, keys_u64.len() as u64, target],
            &mut mem,
        )
        .expect("eval sql_btree_search");
        let (exp_idx, exp_found, exp_rc) = ref_btree_bsearch_u64(&keys_u64, target);
        assert_eq!(rc as i64, exp_rc);
        assert_eq!(mem_read_u64(&mem, OUT_BASE), exp_idx);
        assert_eq!(mem_read_u64(&mem, OUT_BASE + 8), u64::from(exp_found));
    }

    // Reference evaluation check for `sql_wal_checksum.nssa` (both LE and BE).
    let wal_prog = parse_store_world_ssa(
        &std::fs::read_to_string(root.join(SQLITE_NSSA_KERNEL_PATHS[2])).unwrap(),
        &reg,
    )
    .unwrap();
    let frame_words = [0x1122_3344u32, 0x5566_7788, 0xDEAD_BEEF, 0xCAFE_BABE, 1, 2];
    let mut frame_bytes = Vec::new();
    for w in frame_words {
        frame_bytes.extend_from_slice(&w.to_le_bytes());
    }
    for big_endian in [false, true] {
        let mut st = [0u8; 16];
        st[0..4].copy_from_slice(&7u32.to_le_bytes());
        st[4..8].copy_from_slice(&13u32.to_le_bytes());
        let mut mem = BTreeMap::new();
        mem_write_slice(&mut mem, IN_BASE, &frame_bytes);
        mem_write_slice(&mut mem, OUT_BASE, &st);
        let rc = eval_store_world_ssa(
            &wal_prog,
            [IN_BASE, OUT_BASE, 3u64, u64::from(big_endian)],
            &mut mem,
        )
        .expect("eval sql_wal_checksum");
        let (es0, es1) = ref_wal_checksum_bytes(&frame_bytes, 7, 13, big_endian);
        let exp_packed = (u64::from(es1) << 32) | u64::from(es0);
        assert_eq!(rc, exp_packed);
        assert_eq!(mem_read_u32(&mem, OUT_BASE), es0);
        assert_eq!(mem_read_u32(&mem, OUT_BASE + 4), es1);
    }

    // Reference evaluation check for `sql_filter_agg.nssa`.
    let filt_prog = parse_store_world_ssa(
        &std::fs::read_to_string(root.join(SQLITE_NSSA_KERNEL_PATHS[3])).unwrap(),
        &reg,
    )
    .unwrap();
    let col = [-100i64, -5, 0, 7, 42, 100, 1000];
    let mut col_bytes = Vec::new();
    for x in col {
        col_bytes.extend_from_slice(&x.to_le_bytes());
    }
    let mut params = [0u8; 32];
    params[0..8].copy_from_slice(&(-5i64).to_le_bytes());
    params[8..16].copy_from_slice(&100i64.to_le_bytes());
    let mut mem = BTreeMap::new();
    mem_write_slice(&mut mem, IN_BASE, &col_bytes);
    mem_write_slice(&mut mem, OUT_BASE, &params);
    let rc = eval_store_world_ssa(&filt_prog, [IN_BASE, OUT_BASE, col.len() as u64, 0], &mut mem)
        .expect("eval sql_filter_agg");
    let (exp_cnt, exp_sum) = ref_filter_sum_i64(&col, -5, 100);
    assert_eq!(rc, exp_cnt);
    assert_eq!(mem_read_u64(&mem, OUT_BASE + 16), exp_cnt);
    assert_eq!(mem_read_u64(&mem, OUT_BASE + 24) as i64, exp_sum);

    // Sanity check remaining reference helpers.
    assert_eq!(ref_btree_bsearch_i64(&[-10, 0, 10], 0), 1);
    assert_eq!(ref_varint_decode_batch(&[0x00, 0x81, 0x00], 4), vec![0, 128]);
    assert_eq!(ref_wal_checksum_words(&[1, 2], 0, 0), (1, 3));
}

#[test]
fn live_zen5_prot_none_poisoned_stack_fuzz_and_throughput() {
    if !host_has_avx512f() {
        eprintln!("SKIP: host CPU lacks AVX-512F");
        return;
    }
    let k_filter = emit_sql_filter_sum_avx512().expect("emit filter");
    let k_bsearch = emit_sql_btree_bsearch_x86().expect("emit bsearch");
    let k_varint = emit_sql_varint_batch_x86().expect("emit varint");
    let k_wal = emit_sql_wal_checksum_x86().expect("emit wal");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble_sqlite_zen5_fuzz_{}_{}",
        std::process::id(),
        seq
    ));
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");

    let p_filter = tmp_dir.join("filter.bin");
    let p_bsearch = tmp_dir.join("bsearch.bin");
    let p_varint = tmp_dir.join("varint.bin");
    let p_wal = tmp_dir.join("wal.bin");
    let p_c = tmp_dir.join("harness.c");
    let p_s = tmp_dir.join("trampoline.S");
    let p_exe = tmp_dir.join("harness");

    std::fs::write(&p_filter, &k_filter.text_bytes).expect("write filter.bin");
    std::fs::write(&p_bsearch, &k_bsearch.text_bytes).expect("write bsearch.bin");
    std::fs::write(&p_varint, &k_varint.text_bytes).expect("write varint.bin");
    std::fs::write(&p_wal, &k_wal.text_bytes).expect("write wal.bin");
    std::fs::write(&p_c, HARNESS_C).expect("write harness.c");
    std::fs::write(&p_s, TRAMPOLINE_ASM).expect("write trampoline.S");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&p_c)
        .arg(&p_s)
        .args(["-o"])
        .arg(&p_exe)
        .output()
        .expect("spawn C compiler");
    assert!(
        build.status.success(),
        "C11 harness build failed ({cc}): {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&p_exe)
        .arg(&p_filter)
        .arg(&p_bsearch)
        .arg(&p_varint)
        .arg(&p_wal)
        .arg(FUZZ_CASES_PER_KERNEL.to_string())
        .output()
        .expect("run Zen 5 harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    let _ = std::fs::remove_dir_all(&tmp_dir);

    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE harness failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status
    );
    assert!(
        stdout.contains(&format!(
            "ZEN5_PROT_NONE_PASS total_calls={} mismatches=0 clobbers=0 sigsegv=0",
            FUZZ_CASES_PER_KERNEL * 4
        )),
        "missing pass sentinel in harness stdout:\n{stdout}"
    );
    eprintln!("{stdout}");
}

#[test]
fn emitted_bytes_match_lean_proof_verbatim_with_zero_forbidden_axioms() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean");
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));

    let code_only = strip_lean_comments(&lean_src);
    for forbidden in ["sorry", "admit", "native_decide", "bv_decide", "\naxiom "] {
        assert!(
            !code_only.contains(forbidden),
            "NobleSqliteCoreByteProof.lean code MUST NOT contain `{forbidden}`"
        );
    }

    let [k_filter, k_bsearch, k_varint, k_wal] =
        emit_all_sql_kernels().expect("emit all 4 SQLite kernels");

    let lean_filter = parse_lean_byte_segments(&lean_src, "sqlFilterSumAvx512Bytes");
    let lean_bsearch = parse_lean_byte_segments(&lean_src, "sqlBtreeBsearchX86Bytes");
    let lean_varint = parse_lean_byte_segments(&lean_src, "sqlVarintBatchX86Bytes");
    let lean_wal = parse_lean_byte_segments(&lean_src, "sqlWalChecksumX86Bytes");

    assert_eq!(lean_filter, k_filter.text_bytes, "sql_filter_sum_avx512 byte mismatch vs Lean");
    assert_eq!(lean_bsearch, k_bsearch.text_bytes, "sql_btree_bsearch_x86 byte mismatch vs Lean");
    assert_eq!(lean_varint, k_varint.text_bytes, "sql_varint_batch_x86 byte mismatch vs Lean");
    assert_eq!(lean_wal, k_wal.text_bytes, "sql_wal_checksum_x86 byte mismatch vs Lean");
}
