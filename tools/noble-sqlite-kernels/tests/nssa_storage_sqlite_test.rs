#![forbid(unsafe_code)]
//! Live Compilation, AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` Poisoned-Stack Silicon Execution,
//! `wasm32` Parity, and Official `sqlite3` 3.53.3 Interop Suite for 100% Pure `.nssa` SQLite Storage:
//! - `kernels/sqlite/sql_pager_btree.nssa` (`sql_pager_btree_exec`)
//! - `kernels/sqlite/sql_wal_engine.nssa` (`sql_wal_engine_exec`)
//!
//! ZERO Rust B-tree / pager / WAL / SQL logic lives here: this test ONLY compiles the `.nssa`
//! files via `noble-lower`, executes the emitted x86-64 / `wasm32` machine code directly, and
//! cross-checks the emitted `.db` and `.db-wal` files against official `sqlite3`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, validate_wasm_module_bytes, WasmEmitOptions,
    WasmImportPolicy,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PAGER_NSSA_REL: &str = "kernels/sqlite/sql_pager_btree.nssa";
const WAL_NSSA_REL: &str = "kernels/sqlite/sql_wal_engine.nssa";

/// System V AMD64 ABI trampoline for StoreWorld 4-arg `.nssa` functions:
/// - Poisons 16 KiB of stack below `%rsp` with `0xA5A5A5A5DEADBEEF` before EVERY call
///   (Invariant #17: verifies compiled `.nssa` code never relies on zero-initialized stack slots).
/// - Seeds all 6 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) with distinct non-zero canaries
///   and verifies all 6 GPRs + `%rsp` are preserved bit-for-bit upon return.
const TRAMPOLINE_ASM: &str = r#"
.text
.p2align 4
.globl call_nssa4_abi_checked
.type call_nssa4_abi_checked, @function
call_nssa4_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)

    /* Poison 16 KiB below %rsp with 0xA5A5A5A5DEADBEEF before call. */
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -16384(%rsp), %r11
    movq $2048, %rbx
.Lnssa_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lnssa_poison_fill

    /* Distinct callee-saved GPR canaries. */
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
    movq 0(%rsp), %r11
    movq %rcx, 40(%r11)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_nssa4_abi_checked, .-call_nssa4_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C11 guarded silicon harness executing ONLY the compiled `.nssa` x86-64 machine code
/// (`sql_pager_btree_exec` and `sql_wal_engine_exec`) on `PROT_NONE`-flanked `RX` pages
/// and `PROT_NONE`-flanked `RW` data arenas, dumping emitted `.db` and `.db-wal` files
/// for independent verification by official `sqlite3`.
const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define DB_ARENA_BYTES  524288U
#define WAL_ARENA_BYTES 262144U
#define IO_ARENA_BYTES  4096U
#define PAGE_SIZE       4096U
#define WAL_FRAME_SIZE  4120U
#define NUM_INSERT_ROWS 5000

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t clobber;
} NssaCallArgs;

extern int64_t call_nssa4_abi_checked(NssaCallArgs *args);

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t exact_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((exact_bytes + page - 1) / page) * page;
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

static GuardBuf load_exec_guarded(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    size_t sz = (size_t)n;
    GuardBuf g = guard_alloc(sz);
    if (fread(g.payload, 1, sz, f) != sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    *out_len = sz;
    return g;
}

static uint64_t g_total_calls = 0;

static int64_t invoke_nssa(void *fn, uint8_t *b0, uint8_t *b1, int64_t op, int64_t arg) {
    NssaCallArgs a;
    a.fn = fn;
    a.a0 = (uint64_t)(uintptr_t)b0;
    a.a1 = (uint64_t)(uintptr_t)b1;
    a.a2 = (uint64_t)op;
    a.a3 = (uint64_t)arg;
    a.clobber = 0;
    int64_t rc = call_nssa4_abi_checked(&a);
    g_total_calls++;
    if (a.clobber != 0) {
        fprintf(stderr, "ABI CLOBBER detected: mask=0x%" PRIx64 " on op=%" PRId64 "\n", a.clobber, op);
        exit(3);
    }
    return rc;
}

static void put_i64_le(uint8_t *p, int64_t v) {
    memcpy(p, &v, 8);
}

static int64_t get_i64_le(const uint8_t *p) {
    int64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

static uint32_t get_u32_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static void write_file_bytes(const char *path, const uint8_t *buf, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) { perror(path); exit(2); }
    if (fwrite(buf, 1, len, f) != len) { perror("fwrite"); exit(2); }
    fclose(f);
}

/* Deterministic test data generators (pure test vectors, zero DB logic). */
static int64_t rowid_for_step(int k) {
    /* Bijective permutation of 0..4999 using coprime multiplier 1999 (gcd(1999, 5000) == 1),
       shifted by -500 so rowids span [-500 .. +4499], exercising negative 9-byte varints,
       1-byte varints, 2-byte varints, and shuffled interior/leaf B-tree splits! */
    int perm = (int)(((int64_t)k * 1999 + 777) % NUM_INSERT_ROWS);
    return (int64_t)perm - 500;
}

static int64_t initial_val_for_rowid(int64_t rowid) {
    return rowid * 37 - 12345;
}

int main(int argc, char **argv) {
    if (argc != 8) {
        fprintf(stderr, "usage: %s <pager.bin> <wal.bin> <out_btree.db> <out_wal_rec.db> <out_native_wal.db> <out_seq5k.db> <out_freelist.db>\n", argv[0]);
        return 2;
    }
    size_t sz_pager = 0, sz_wal = 0;
    GuardBuf g_pager_code = load_exec_guarded(argv[1], &sz_pager);
    GuardBuf g_wal_code   = load_exec_guarded(argv[2], &sz_wal);
    void *fn_pager = g_pager_code.payload;
    void *fn_wal   = g_wal_code.payload;

    /* 0. Negative control: prove ABI trampoline catches a deliberate %rbx clobber. */
    {
        GuardBuf g_bad = guard_alloc(64);
        /* inc %rbx; ret = 48 FF C3 C3 */
        g_bad.payload[0] = 0x48;
        g_bad.payload[1] = 0xFF;
        g_bad.payload[2] = 0xC3;
        g_bad.payload[3] = 0xC3;
        if (mprotect(g_bad.payload, g_bad.payload_sz, PROT_READ | PROT_EXEC) != 0) {
            perror("mprotect neg");
            return 2;
        }
        NssaCallArgs neg = { g_bad.payload, 0, 0, 0, 0, 0 };
        (void)call_nssa4_abi_checked(&neg);
        guard_free(g_bad);
        if (neg.clobber != 1ULL) {
            fprintf(stderr, "negative control failed: expected clobber=1, got %" PRIu64 "\n", neg.clobber);
            return 4;
        }
    }

    GuardBuf g_db   = guard_alloc(DB_ARENA_BYTES);
    GuardBuf g_db2  = guard_alloc(DB_ARENA_BYTES);
    GuardBuf g_io   = guard_alloc(IO_ARENA_BYTES);
    GuardBuf g_wal  = guard_alloc(WAL_ARENA_BYTES);
    GuardBuf g_wal2 = guard_alloc(WAL_ARENA_BYTES);

    /* =========================================================================
       PHASE 1: 5,000-row Multi-Page B-Tree Pager Execution (100% in .nssa)
       ========================================================================= */
    int64_t rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 1, 0);
    if (rc != 0) { fprintf(stderr, "OP_INIT_DB failed: %" PRId64 "\n", rc); return 10; }

    rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 7, 0);
    if (rc != 0) { fprintf(stderr, "OP_VALIDATE_DB after init failed: %" PRId64 "\n", rc); return 11; }

    /* Insert 5,000 shuffled rows (including negative rowids). */
    for (int k = 0; k < NUM_INSERT_ROWS; k++) {
        int64_t rid = rowid_for_step(k);
        int64_t val = initial_val_for_rowid(rid);
        put_i64_le(g_io.payload + 0, rid);
        put_i64_le(g_io.payload + 8, val);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0);
        if (rc != 1) {
            fprintf(stderr, "OP_INSERT_ROW failed at step %d (rid=%" PRId64 "): rc=%" PRId64 "\n", k, rid, rc);
            return 12;
        }
    }

    /* Duplicate rowid rejection (-2). */
    for (int d = 0; d < 10; d++) {
        int64_t dup_rid = rowid_for_step(d * 400);
        put_i64_le(g_io.payload + 0, dup_rid);
        put_i64_le(g_io.payload + 8, 999999);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0);
        if (rc != -2) {
            fprintf(stderr, "duplicate rowid not rejected: rid=%" PRId64 " rc=%" PRId64 "\n", dup_rid, rc);
            return 13;
        }
    }

    uint32_t page_count = get_u32_be(g_db.payload + 28);
    uint8_t root_type = g_db.payload[4096];
    if (root_type != 0x05 || page_count < 25) {
        fprintf(stderr, "expected multi-page 0x05 root (>=25 pages), got type=0x%02x pages=%u\n",
                root_type, page_count);
        return 14;
    }

    /* Point lookups: 500 hits + 50 misses. */
    for (int i = 0; i < 500; i++) {
        int64_t rid = (int64_t)(i * 9) - 500;
        put_i64_le(g_io.payload + 0, rid);
        put_i64_le(g_io.payload + 8, 0);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 3, 0);
        int64_t got = get_i64_le(g_io.payload + 8);
        int64_t exp = initial_val_for_rowid(rid);
        if (rc != 1 || got != exp) {
            fprintf(stderr, "OP_POINT_LOOKUP hit mismatch rid=%" PRId64 ": rc=%" PRId64 " got=%" PRId64 " exp=%" PRId64 "\n",
                    rid, rc, got, exp);
            return 15;
        }
    }
    for (int i = 0; i < 50; i++) {
        int64_t miss_rid = (i < 25) ? (-501 - i) : (4500 + i);
        put_i64_le(g_io.payload + 0, miss_rid);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 3, 0);
        if (rc != 0) {
            fprintf(stderr, "OP_POINT_LOOKUP miss mismatch rid=%" PRId64 ": rc=%" PRId64 "\n", miss_rid, rc);
            return 16;
        }
    }

    /* Updates: update 200 existing rows + 10 absent rows. */
    for (int i = 0; i < 200; i++) {
        int64_t rid = -400 + i * 20;
        int64_t new_val = rid * 101 + 77777;
        put_i64_le(g_io.payload + 0, rid);
        put_i64_le(g_io.payload + 8, new_val);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 5, 0);
        if (rc != 1) {
            fprintf(stderr, "OP_UPDATE_ROW failed rid=%" PRId64 ": rc=%" PRId64 "\n", rid, rc);
            return 17;
        }
        /* Verify updated value immediately via OP_POINT_LOOKUP. */
        put_i64_le(g_io.payload + 0, rid);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 3, 0);
        if (rc != 1 || get_i64_le(g_io.payload + 8) != new_val) {
            fprintf(stderr, "OP_UPDATE_ROW readback mismatch rid=%" PRId64 "\n", rid);
            return 18;
        }
    }
    for (int i = 0; i < 10; i++) {
        put_i64_le(g_io.payload + 0, 90000 + i);
        put_i64_le(g_io.payload + 8, 42);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 5, 0);
        if (rc != 0) { fprintf(stderr, "OP_UPDATE_ROW absent failed: %" PRId64 "\n", rc); return 19; }
    }

    /* Deletes: delete 150 existing rows + 10 absent rows. */
    for (int i = 0; i < 150; i++) {
        int64_t rid = -490 + i * 31;
        put_i64_le(g_io.payload + 0, rid);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 6, 0);
        if (rc != 1) {
            fprintf(stderr, "OP_DELETE_ROW failed rid=%" PRId64 ": rc=%" PRId64 "\n", rid, rc);
            return 20;
        }
        /* Verify deleted row is gone. */
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 3, 0);
        if (rc != 0) {
            fprintf(stderr, "deleted rid=%" PRId64 " still found!\n", rid);
            return 21;
        }
    }
    for (int i = 0; i < 10; i++) {
        put_i64_le(g_io.payload + 0, 95000 + i);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 6, 0);
        if (rc != 0) { fprintf(stderr, "OP_DELETE_ROW absent failed: %" PRId64 "\n", rc); return 22; }
    }

    /* Full structural validation via OP_VALIDATE_DB. */
    rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 7, 0);
    if (rc != 0) { fprintf(stderr, "OP_VALIDATE_DB failed after 5k ops: %" PRId64 "\n", rc); return 23; }

    /* Range scan aggregates over 3 distinct windows for official sqlite3 parity cross-check. */
    const int64_t ranges[3][2] = {
        { -1000000000LL, 1000000000LL },
        { -20000LL, 50000LL },
        { 10000LL, 250000LL }
    };
    for (int r = 0; r < 3; r++) {
        put_i64_le(g_io.payload + 0, ranges[r][0]);
        put_i64_le(g_io.payload + 8, ranges[r][1]);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 4, 0);
        int64_t cnt = get_i64_le(g_io.payload + 16);
        int64_t sum = get_i64_le(g_io.payload + 24);
        int64_t mn  = get_i64_le(g_io.payload + 32);
        int64_t mx  = get_i64_le(g_io.payload + 40);
        if (rc != cnt || cnt <= 0) {
            fprintf(stderr, "OP_RANGE_SCAN_AGG invalid rc=%" PRId64 " cnt=%" PRId64 "\n", rc, cnt);
            return 24;
        }
        printf("BTREE_AGG[%d] lo=%" PRId64 " hi=%" PRId64 " count=%" PRId64 " sum=%" PRId64 " min=%" PRId64 " max=%" PRId64 "\n",
               r, ranges[r][0], ranges[r][1], cnt, sum, mn, mx);
    }

    /* Dump exact page_count * 4096 bytes produced by .nssa x86-64 machine code! */
    page_count = get_u32_be(g_db.payload + 28);
    write_file_bytes(argv[3], g_db.payload, (size_t)page_count * PAGE_SIZE);
    printf("BTREE_5K_META pages=%u root_type=0x%02x bytes=%zu\n",
           page_count, (unsigned)g_db.payload[4096], (size_t)page_count * PAGE_SIZE);

    /* 1-bit .db corruption negative controls on copies of g_db -> OP_VALIDATE_DB MUST fail closed! */
    {
        /* -10: magic flip */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[3] ^= 0x01;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -10) { fprintf(stderr, "expected -10 on magic flip, got %" PRId64 "\n", rc); return 25; }

        /* -11: page size flip */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[17] ^= 0x01;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -11) { fprintf(stderr, "expected -11 on pagesize flip, got %" PRId64 "\n", rc); return 26; }

        /* -12: page count flip */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[31] = 1;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -12) { fprintf(stderr, "expected -12 on pagecount flip, got %" PRId64 "\n", rc); return 27; }

        /* -13: Page 1 type flip */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[100] ^= 0x01;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -13) { fprintf(stderr, "expected -13 on page1 flip, got %" PRId64 "\n", rc); return 28; }

        /* -14: Page 2 type flip */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[4096] = 0x0A;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -14) { fprintf(stderr, "expected -14 on page2 type flip, got %" PRId64 "\n", rc); return 29; }

        /* -15: Page 2 rightmost child page out of bounds */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[4107] = 127;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -15) { fprintf(stderr, "expected -15 on bad child page, got %" PRId64 "\n", rc); return 30; }

        /* -16: Swap first two interior cell pointers on Page 2 to break interior key order */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        {
            uint8_t s0 = g_db2.payload[4096 + 12], s1 = g_db2.payload[4096 + 13];
            g_db2.payload[4096 + 12] = g_db2.payload[4096 + 14];
            g_db2.payload[4096 + 13] = g_db2.payload[4096 + 15];
            g_db2.payload[4096 + 14] = s0;
            g_db2.payload[4096 + 15] = s1;
            rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
            if (rc != -16) { fprintf(stderr, "expected -16 on unsorted interior keys, got %" PRId64 "\n", rc); return 30; }
        }

        /* -17: Corrupt first cell pointer on Page 3 to 0 */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[8192 + 8] = 0;
        g_db2.payload[8192 + 9] = 0;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -17) { fprintf(stderr, "expected -17 on bad cell ptr, got %" PRId64 "\n", rc); return 31; }

        /* -18: Swap first two cell pointers on Page 3 to violate sorted rowids */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        uint8_t t0 = g_db2.payload[8192 + 8], t1 = g_db2.payload[8192 + 9];
        g_db2.payload[8192 + 8] = g_db2.payload[8192 + 10];
        g_db2.payload[8192 + 9] = g_db2.payload[8192 + 11];
        g_db2.payload[8192 + 10] = t0;
        g_db2.payload[8192 + 11] = t1;
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 7, 0);
        if (rc != -18) { fprintf(stderr, "expected -18 on unsorted rowids, got %" PRId64 "\n", rc); return 32; }

        /* Adversarial PROT_NONE OOB negative controls on Page 127 (offset 516096, right before guard page): */
        /* A. OP_RANGE_SCAN_AGG with corrupted Page 127: ccstart=0xFFFF, ccnt=5000 -> -17, 0 SIGSEGV! */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[28] = 0; g_db2.payload[29] = 0; g_db2.payload[30] = 0; g_db2.payload[31] = 127;
        g_db2.payload[4104] = 0; g_db2.payload[4105] = 0; g_db2.payload[4106] = 0; g_db2.payload[4107] = 127; /* rightmost = 127 */
        {
            size_t p127 = 126U * PAGE_SIZE;
            g_db2.payload[p127 + 0] = 0x0D;
            g_db2.payload[p127 + 3] = 0x13; g_db2.payload[p127 + 4] = 0x88; /* ccnt = 5000 */
            g_db2.payload[p127 + 5] = 0xFF; g_db2.payload[p127 + 6] = 0xFF; /* ccstart = 65535 */
            put_i64_le(g_io.payload + 0, -1000000LL);
            put_i64_le(g_io.payload + 8, 1000000LL);
            rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 4, 0);
            if (rc != -17) { fprintf(stderr, "OOB agg Page127 ccstart=0xFFFF expected -17, got %" PRId64 "\n", rc); return 33; }

            /* B. OP_RANGE_SCAN_AGG with Page 127 ccnt=1, ccstart=4080, c_rel=0xFFFF -> -17, 0 SIGSEGV! */
            g_db2.payload[p127 + 3] = 0x00; g_db2.payload[p127 + 4] = 0x01; /* ccnt = 1 */
            g_db2.payload[p127 + 5] = 0x0F; g_db2.payload[p127 + 6] = 0xF0; /* ccstart = 4080 */
            g_db2.payload[p127 + 8] = 0xFF; g_db2.payload[p127 + 9] = 0xFF; /* c_rel = 65535 -> would be OOB! */
            rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 4, 0);
            if (rc != -17) { fprintf(stderr, "OOB agg Page127 c_rel=0xFFFF expected -17, got %" PRId64 "\n", rc); return 34; }
        }

        /* C. OP_POINT_LOOKUP & OP_RANGE_SCAN_AGG with Page 2 interior cell ptr = 0xFFFF -> -15, 0 SIGSEGV! */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        g_db2.payload[4096 + 12] = 0xFF; g_db2.payload[4096 + 13] = 0xFF;
        put_i64_le(g_io.payload + 0, -500);
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 3, 0);
        if (rc != -15) { fprintf(stderr, "OOB lookup interior ptr=0xFFFF expected -15, got %" PRId64 "\n", rc); return 35; }
        rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 4, 0);
        if (rc != -15) { fprintf(stderr, "OOB agg interior ptr=0xFFFF expected -15, got %" PRId64 "\n", rc); return 36; }

        /* D. OP_DELETE_ROW with corrupted sibling cell payload varint (0x7FFF > 4096) -> -17, 0 OOB! */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        if (invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 1, 0) != 0) return 37;
        put_i64_le(g_io.payload + 0, 1); put_i64_le(g_io.payload + 8, 10);
        if (invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 2, 0) != 1) return 37;
        put_i64_le(g_io.payload + 0, 2); put_i64_le(g_io.payload + 8, 20);
        if (invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 2, 0) != 1) return 37;
        {
            uint16_t ptr1 = ((uint16_t)g_db2.payload[4096 + 10] << 8) | (uint16_t)g_db2.payload[4096 + 11];
            /* Overwrite cell 1 payload_size varint with 0xFF 0x7F (16383 > 4096). */
            g_db2.payload[4096 + ptr1] = 0xFF;
            g_db2.payload[4096 + ptr1 + 1] = 0x7F;
            put_i64_le(g_io.payload + 0, 1);
            rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 6, 0);
            if (rc != -17) { fprintf(stderr, "OOB delete corrupt sibling varint expected -17, got %" PRId64 "\n", rc); return 38; }
        }

        /* E. OP_DELETE_ROW emptying a child leaf with corrupted freelist trunk = 200 (>127) -> -17, 0 OOB! */
        memcpy(g_db2.payload, g_db.payload, DB_ARENA_BYTES);
        if (invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 1, 0) != 0) return 39;
        for (int64_t k = 1; k <= 300; k++) {
            put_i64_le(g_io.payload + 0, k);
            put_i64_le(g_io.payload + 8, k * 10);
            if (invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 2, 0) != 1) return 39;
        }
        /* Poison hdr[32..36) freelist_trunk = 200 (would be OOB past 524288 if unchecked!). */
        g_db2.payload[32] = 0; g_db2.payload[33] = 0; g_db2.payload[34] = 0; g_db2.payload[35] = 200;
        {
            int caught_fl_err = 0;
            for (int64_t k = 1; k <= 200; k++) {
                put_i64_le(g_io.payload + 0, k);
                rc = invoke_nssa(fn_pager, g_db2.payload, g_io.payload, 6, 0);
                if (rc == -17) { caught_fl_err = 1; break; }
                if (rc != 1) { fprintf(stderr, "unexpected rc=%" PRId64 " in freelist tamper test\n", rc); return 39; }
            }
            if (!caught_fl_err) { fprintf(stderr, "expected -17 on corrupted freelist_trunk=200\n"); return 39; }
        }
    }

    /* =========================================================================
       PHASE 2: Crash-Safe WAL Engine Execution (100% in .nssa)
       ========================================================================= */
    memset(g_db.payload, 0, DB_ARENA_BYTES);
    rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 1, 0);
    if (rc != 0) return 40;

    rc = invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 1, 1); /* WAL_INIT(ckpt=1) */
    if (rc != 0) { fprintf(stderr, "WAL_INIT failed: %" PRId64 "\n", rc); return 41; }

    /* Tx1: insert 300 rows (forces multi-page 0x05 + 0x0D split!), then commit all pages to WAL! */
    for (int k = 1; k <= 300; k++) {
        put_i64_le(g_io.payload + 0, (int64_t)k);
        put_i64_le(g_io.payload + 8, (int64_t)k * 100);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0);
        if (rc != 1) return 42;
    }
    uint32_t tx1_pages = get_u32_be(g_db.payload + 28);
    if (tx1_pages < 4) { fprintf(stderr, "expected Tx1 multi-page >=4, got %u\n", tx1_pages); return 43; }

    /* Record Tx1 expected aggregate via OP_RANGE_SCAN_AGG. */
    put_i64_le(g_io.payload + 0, -1000000000LL);
    put_i64_le(g_io.payload + 8, 1000000000LL);
    rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 4, 0);
    int64_t tx1_cnt = get_i64_le(g_io.payload + 16);
    int64_t tx1_sum = get_i64_le(g_io.payload + 24);
    int64_t tx1_min = get_i64_le(g_io.payload + 32);
    int64_t tx1_max = get_i64_le(g_io.payload + 40);
    if (rc != 300 || tx1_cnt != 300) return 44;

    /* Append all Tx1 pages to WAL; last frame carries commit_db_pages = tx1_pages. */
    for (uint32_t p = 1; p <= tx1_pages; p++) {
        int64_t commit_sz = (p == tx1_pages) ? (int64_t)tx1_pages : 0;
        int64_t arg = (int64_t)p | (commit_sz << 32);
        rc = invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 2, arg);
        if (rc != (int64_t)p) {
            fprintf(stderr, "WAL_APPEND_FRAME Tx1 p=%u failed: %" PRId64 "\n", p, rc);
            return 45;
        }
    }

    /* Tx2 (UNCOMMITTED / SIMULATED CRASH): insert 50 rows & append pages with commit_sz = 0. */
    for (int k = 10001; k <= 10050; k++) {
        put_i64_le(g_io.payload + 0, (int64_t)k);
        put_i64_le(g_io.payload + 8, (int64_t)k * 999);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0);
        if (rc != 1) return 46;
    }
    uint32_t tx2_pages = get_u32_be(g_db.payload + 28);
    for (uint32_t p = 1; p <= tx2_pages; p++) {
        int64_t arg = (int64_t)p; /* db_size_if_commit == 0 (UNCOMMITTED!) */
        rc = invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 2, arg);
        if (rc != (int64_t)(tx1_pages + p)) {
            fprintf(stderr, "WAL_APPEND_FRAME Tx2 p=%u failed: %" PRId64 "\n", p, rc);
            return 47;
        }
    }

    /* WAL_VERIFY must report EXACTLY tx1_pages committed frames (ignoring uncommitted Tx2). */
    rc = invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 4, 0);
    if (rc != (int64_t)tx1_pages) {
        fprintf(stderr, "WAL_VERIFY expected %" PRIu32 ", got %" PRId64 "\n", tx1_pages, rc);
        return 48;
    }

    /* WAL 1-bit tamper negative controls (must reject fail-closed with ZERO %db mutation). */
    {
        memset(g_db2.payload, 0xCC, DB_ARENA_BYTES);

        /* Header magic flip -> -20 */
        memcpy(g_wal2.payload, g_wal.payload, WAL_ARENA_BYTES);
        g_wal2.payload[0] ^= 0x01;
        rc = invoke_nssa(fn_wal, g_db2.payload, g_wal2.payload, 3, 0);
        if (rc != -20 || g_db2.payload[0] != 0xCC) { fprintf(stderr, "WAL magic flip expected -20, got %" PRId64 "\n", rc); return 49; }

        /* Header format flip -> -21 */
        memcpy(g_wal2.payload, g_wal.payload, WAL_ARENA_BYTES);
        g_wal2.payload[7] ^= 0x01;
        rc = invoke_nssa(fn_wal, g_db2.payload, g_wal2.payload, 3, 0);
        if (rc != -21 || g_db2.payload[0] != 0xCC) { fprintf(stderr, "WAL fmt flip expected -21, got %" PRId64 "\n", rc); return 50; }

        /* Header checksum flip -> -22 */
        memcpy(g_wal2.payload, g_wal.payload, WAL_ARENA_BYTES);
        g_wal2.payload[25] ^= 0x01;
        rc = invoke_nssa(fn_wal, g_db2.payload, g_wal2.payload, 3, 0);
        if (rc != -22 || g_db2.payload[0] != 0xCC) { fprintf(stderr, "WAL hdr cksum flip expected -22, got %" PRId64 "\n", rc); return 51; }

        /* Frame 0 invalid page_no (0 while salts non-zero) -> -23 */
        memcpy(g_wal2.payload, g_wal.payload, WAL_ARENA_BYTES);
        g_wal2.payload[32 + 3] = 0;
        rc = invoke_nssa(fn_wal, g_db2.payload, g_wal2.payload, 3, 0);
        if (rc != -23 || g_db2.payload[0] != 0xCC) { fprintf(stderr, "WAL frame pg=0 expected -23, got %" PRId64 "\n", rc); return 51; }

        /* Frame 0 salt1 flip -> -24 */
        memcpy(g_wal2.payload, g_wal.payload, WAL_ARENA_BYTES);
        g_wal2.payload[32 + 8] ^= 0x01;
        rc = invoke_nssa(fn_wal, g_db2.payload, g_wal2.payload, 3, 0);
        if (rc != -24 || g_db2.payload[0] != 0xCC) { fprintf(stderr, "WAL salt flip expected -24, got %" PRId64 "\n", rc); return 52; }

        /* Frame 1 payload 1-bit flip -> -25 */
        memcpy(g_wal2.payload, g_wal.payload, WAL_ARENA_BYTES);
        g_wal2.payload[32 + WAL_FRAME_SIZE + 24 + 100] ^= 0x80;
        rc = invoke_nssa(fn_wal, g_db2.payload, g_wal2.payload, 3, 0);
        if (rc != -25 || g_db2.payload[0] != 0xCC) { fprintf(stderr, "WAL frame payload flip expected -25, got %" PRId64 "\n", rc); return 53; }
    }

    /* Real crash recovery: wipe %db completely and checkpoint from %wal! */
    memset(g_db.payload, 0, DB_ARENA_BYTES);
    rc = invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 3, 0);
    if (rc != (int64_t)tx1_pages) {
        fprintf(stderr, "WAL_RECOVER_AND_CHECKPOINT failed: expected %u, got %" PRId64 "\n", tx1_pages, rc);
        return 54;
    }

    /* Validate recovered DB via OP_VALIDATE_DB, verify Tx1 present & Tx2 discarded! */
    rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 7, 0);
    if (rc != 0) { fprintf(stderr, "recovered DB failed OP_VALIDATE_DB: %" PRId64 "\n", rc); return 55; }

    put_i64_le(g_io.payload + 0, -1000000000LL);
    put_i64_le(g_io.payload + 8, 1000000000LL);
    rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 4, 0);
    if (rc != tx1_cnt || get_i64_le(g_io.payload + 24) != tx1_sum ||
        get_i64_le(g_io.payload + 32) != tx1_min || get_i64_le(g_io.payload + 40) != tx1_max) {
        fprintf(stderr, "recovered DB aggregate mismatch!\n");
        return 56;
    }
    for (int k = 10001; k <= 10050; k++) {
        put_i64_le(g_io.payload + 0, (int64_t)k);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 3, 0);
        if (rc != 0) { fprintf(stderr, "uncommitted Tx2 row %d survived crash recovery!\n", k); return 57; }
    }

    write_file_bytes(argv[4], g_db.payload, (size_t)tx1_pages * PAGE_SIZE);
    printf("WAL_RECOVER_META tx1_pages=%u tx1_count=%" PRId64 " tx1_sum=%" PRId64 " tx1_min=%" PRId64 " tx1_max=%" PRId64 "\n",
           tx1_pages, tx1_cnt, tx1_sum, tx1_min, tx1_max);

    /* Bonus: emit a native SQLite3 WAL-mode DB + .db-wal pair for official sqlite3 native WAL replay! */
    {
        memset(g_db.payload, 0, DB_ARENA_BYTES);
        rc = invoke_nssa(fn_pager, g_db.payload, g_io.payload, 1, 0);
        if (rc != 0) return 58;
        /* Set WAL journal mode bytes [18]=2, [19]=2 so sqlite3 reads accompanying -wal file. */
        g_db.payload[18] = 2;
        g_db.payload[19] = 2;
        put_i64_le(g_io.payload + 0, 1);
        put_i64_le(g_io.payload + 8, 111);
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0) != 1) return 59;
        write_file_bytes(argv[5], g_db.payload, 2 * PAGE_SIZE);

        /* Now update id=1 -> val=999 and insert id=2 -> val=222, log Page 2 into fresh WAL! */
        if (invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 1, 7) != 0) return 60;
        put_i64_le(g_io.payload + 0, 1);
        put_i64_le(g_io.payload + 8, 999);
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 5, 0) != 1) return 61;
        put_i64_le(g_io.payload + 0, 2);
        put_i64_le(g_io.payload + 8, 222);
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0) != 1) return 62;
        int64_t f_arg = 2LL | (2LL << 32); /* page 2, commit db_size=2 */
        if (invoke_nssa(fn_wal, g_db.payload, g_wal.payload, 2, f_arg) != 1) return 63;

        /* Write exact 32 + 4120 bytes to "<out_native_wal.db>-wal". */
        char wal_path[1024];
        snprintf(wal_path, sizeof(wal_path), "%s-wal", argv[5]);
        write_file_bytes(wal_path, g_wal.payload, 32U + WAL_FRAME_SIZE);
    }

    /* =========================================================================
       PHASE 3: Sequential 5,000-row ascending inserts (rightmost-child splits)
       ========================================================================= */
    {
        memset(g_db.payload, 0, DB_ARENA_BYTES);
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 1, 0) != 0) return 64;
        for (int64_t k = 1; k <= NUM_INSERT_ROWS; k++) {
            put_i64_le(g_io.payload + 0, k);
            put_i64_le(g_io.payload + 8, k * 7 - 1000);
            if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0) != 1) {
                fprintf(stderr, "seq insert failed at k=%" PRId64 "\n", k);
                return 65;
            }
        }
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 7, 0) != 0) return 66;
        uint32_t seq_pages = get_u32_be(g_db.payload + 28);
        if (g_db.payload[4096] != 0x05 || seq_pages < 35) {
            fprintf(stderr, "expected seq 5k >= 35 pages & 0x05 root, got %u\n", seq_pages);
            return 67;
        }
        write_file_bytes(argv[6], g_db.payload, (size_t)seq_pages * PAGE_SIZE);
        printf("BTREE_SEQ5K_META pages=%u root_type=0x%02x\n", seq_pages, (unsigned)g_db.payload[4096]);
    }

    /* =========================================================================
       PHASE 4: Full empty-leaf delete -> freelist unlink + root collapse
       ========================================================================= */
    {
        memset(g_db.payload, 0, DB_ARENA_BYTES);
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 1, 0) != 0) return 68;
        for (int64_t k = 1; k <= 300; k++) {
            put_i64_le(g_io.payload + 0, k);
            put_i64_le(g_io.payload + 8, k * 10);
            if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 2, 0) != 1) return 69;
        }
        /* Delete rows 1..=200 (emptying left leaf completely -> triggers freelist unlink & root collapse!). */
        for (int64_t k = 1; k <= 200; k++) {
            put_i64_le(g_io.payload + 0, k);
            if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 6, 0) != 1) {
                fprintf(stderr, "freelist delete failed at k=%" PRId64 "\n", k);
                return 70;
            }
        }
        if (invoke_nssa(fn_pager, g_db.payload, g_io.payload, 7, 0) != 0) return 71;
        uint32_t fl_pages = get_u32_be(g_db.payload + 28);
        uint32_t fl_cnt = get_u32_be(g_db.payload + 36);
        if (fl_cnt < 2) {
            fprintf(stderr, "expected freelist_count >= 2 after root collapse, got %u\n", fl_cnt);
            return 72;
        }
        write_file_bytes(argv[7], g_db.payload, (size_t)fl_pages * PAGE_SIZE);
        printf("BTREE_FREELIST_META pages=%u freelist_pages=%u root_type=0x%02x\n",
               fl_pages, fl_cnt, (unsigned)g_db.payload[4096]);
    }

    printf("ZEN5_NSSA_STORAGE_PASS total_calls=%" PRIu64 " pager_x86_bytes=%zu wal_x86_bytes=%zu clobbers=0 sigsegv=0\n",
           g_total_calls, sz_pager, sz_wal);

    guard_free(g_wal2);
    guard_free(g_wal);
    guard_free(g_io);
    guard_free(g_db2);
    guard_free(g_db);
    guard_free(g_wal_code);
    guard_free(g_pager_code);
    return 0;
}
"#;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

fn find_tool(env_key: &str, fallbacks: &[&str]) -> Option<String> {
    if let Ok(val) = std::env::var(env_key) {
        if !val.trim().is_empty() && Path::new(val.trim()).exists() {
            return Some(val.trim().to_string());
        }
    }
    for cand in fallbacks {
        if let Ok(out) = Command::new(cand).arg("--version").output() {
            if out.status.success() {
                return Some((*cand).to_string());
            }
        }
    }
    None
}

fn make_tmp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble_nssa_sql_storage_{tag}_{}_{seq}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_sqlite3_query(sqlite3_bin: &str, db_path: &Path, sql: &str) -> String {
    let out = Command::new(sqlite3_bin)
        .arg(db_path)
        .arg(sql)
        .output()
        .unwrap_or_else(|e| panic!("failed to spawn `{sqlite3_bin}`: {e}"));
    assert!(
        out.status.success(),
        "sqlite3 failed (status={:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn parse_kv_i64(line: &str, key: &str) -> i64 {
    let prefix = format!("{key}=");
    for tok in line.split_whitespace() {
        if let Some(rest) = tok.strip_prefix(&prefix) {
            return rest
                .parse::<i64>()
                .unwrap_or_else(|e| panic!("failed to parse `{key}` in `{line}`: {e}"));
        }
    }
    panic!("missing `{key}=` in line `{line}`");
}

#[test]
fn live_zen5_prot_none_nssa_btree_and_wal_with_official_sqlite3_parity() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let pager_src =
        std::fs::read_to_string(root.join(PAGER_NSSA_REL)).expect("read sql_pager_btree.nssa");
    let wal_src =
        std::fs::read_to_string(root.join(WAL_NSSA_REL)).expect("read sql_wal_engine.nssa");

    let pager_fast = compile_store_world_ssa_fast(&pager_src, &reg)
        .expect("compile sql_pager_btree.nssa to x86-64");
    let wal_fast = compile_store_world_ssa_fast(&wal_src, &reg)
        .expect("compile sql_wal_engine.nssa to x86-64");

    assert!(pager_fast.text_len > 0, "pager x86-64 text empty");
    assert!(wal_fast.text_len > 0, "wal x86-64 text empty");
    assert!(
        pager_fast.frame_bytes < 16_384 && wal_fast.frame_bytes < 16_384,
        "stack frame must fit inside 16 KiB poisoned stack window (pager={}, wal={})",
        pager_fast.frame_bytes,
        wal_fast.frame_bytes
    );

    let tmp_dir = make_tmp_dir("zen5");
    let p_pager_bin = tmp_dir.join("sql_pager_btree.bin");
    let p_wal_bin = tmp_dir.join("sql_wal_engine.bin");
    let p_c = tmp_dir.join("harness.c");
    let p_s = tmp_dir.join("trampoline.S");
    let p_exe = tmp_dir.join("harness");
    let p_btree_db = tmp_dir.join("btree_5k.db");
    let p_wal_rec_db = tmp_dir.join("wal_recovered.db");
    let p_native_wal_db = tmp_dir.join("native_wal.db");
    let p_seq5k_db = tmp_dir.join("btree_seq5k.db");
    let p_freelist_db = tmp_dir.join("btree_freelist.db");

    std::fs::write(&p_pager_bin, &pager_fast.text_bytes).expect("write pager.bin");
    std::fs::write(&p_wal_bin, &wal_fast.text_bytes).expect("write wal.bin");
    std::fs::write(&p_c, HARNESS_C).expect("write harness.c");
    std::fs::write(&p_s, TRAMPOLINE_ASM).expect("write trampoline.S");

    let cc = find_tool("NOBLE_CLANG", &["clang", "cc", "gcc"])
        .expect("C compiler required (set NOBLE_CLANG or install clang/cc)");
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
        .arg(&p_pager_bin)
        .arg(&p_wal_bin)
        .arg(&p_btree_db)
        .arg(&p_wal_rec_db)
        .arg(&p_native_wal_db)
        .arg(&p_seq5k_db)
        .arg(&p_freelist_db)
        .output()
        .expect("run Zen 5 PROT_NONE storage harness");
    let stdout = String::from_utf8_lossy(&run.stdout).to_string();
    let stderr = String::from_utf8_lossy(&run.stderr).to_string();
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE storage harness failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status
    );
    assert!(
        stdout.contains("ZEN5_NSSA_STORAGE_PASS") && stdout.contains("clobbers=0 sigsegv=0"),
        "missing pass sentinel in stdout:\n{stdout}"
    );
    let total_calls_line = stdout
        .lines()
        .find(|l| l.starts_with("ZEN5_NSSA_STORAGE_PASS"))
        .expect("pass line");
    let total_calls = parse_kv_i64(total_calls_line, "total_calls");
    assert!(
        total_calls >= 5_000,
        "expected >= 5,000 live Zen 5 PROT_NONE calls, got {total_calls}"
    );

    // Cross-check ALL emitted `.db` and `.db-wal` files with official `sqlite3`!
    let sqlite3_bin = find_tool("NOBLE_SQLITE3_BIN", &["sqlite3"])
        .expect("official sqlite3 CLI required (set NOBLE_SQLITE3_BIN or install sqlite3)");

    // 1. 5,000-row multi-page B-tree `.db`: PRAGMA integrity_check == ok + exact SELECT parity!
    let ic_5k = run_sqlite3_query(&sqlite3_bin, &p_btree_db, "PRAGMA integrity_check;");
    assert_eq!(
        ic_5k, "ok",
        "official sqlite3 PRAGMA integrity_check failed on .nssa 5k B-tree DB: {ic_5k}"
    );

    let total_rows_sql = run_sqlite3_query(&sqlite3_bin, &p_btree_db, "SELECT COUNT(*) FROM items;");
    assert_eq!(
        total_rows_sql, "4850",
        "expected 5000 - 150 = 4850 rows in items table"
    );

    for r in 0..3 {
        let prefix = format!("BTREE_AGG[{r}]");
        let line = stdout
            .lines()
            .find(|l| l.starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing {prefix} in harness stdout"));
        let lo = parse_kv_i64(line, "lo");
        let hi = parse_kv_i64(line, "hi");
        let nssa_cnt = parse_kv_i64(line, "count");
        let nssa_sum = parse_kv_i64(line, "sum");
        let nssa_min = parse_kv_i64(line, "min");
        let nssa_max = parse_kv_i64(line, "max");

        let sql = format!(
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN {lo} AND {hi};"
        );
        let got_sql = run_sqlite3_query(&sqlite3_bin, &p_btree_db, &sql);
        let expected_sql = format!("{nssa_cnt}|{nssa_sum}|{nssa_min}|{nssa_max}");
        assert_eq!(
            got_sql, expected_sql,
            "official sqlite3 aggregate mismatch on range [{lo}, {hi}]"
        );
    }

    // Spot-check updated & negative rowids directly in official sqlite3!
    let neg_row = run_sqlite3_query(
        &sqlite3_bin,
        &p_btree_db,
        "SELECT id, val FROM items WHERE id = -500;",
    );
    assert_eq!(neg_row, format!("-500|{}", -500i64 * 37 - 12345));
    let upd_row = run_sqlite3_query(
        &sqlite3_bin,
        &p_btree_db,
        "SELECT id, val FROM items WHERE id = -400;",
    );
    assert_eq!(upd_row, format!("-400|{}", -400i64 * 101 + 77777));

    // 2. Crash-recovered WAL `.db`: PRAGMA integrity_check == ok, Tx1 present, Tx2 discarded!
    let ic_wal = run_sqlite3_query(&sqlite3_bin, &p_wal_rec_db, "PRAGMA integrity_check;");
    assert_eq!(
        ic_wal, "ok",
        "official sqlite3 PRAGMA integrity_check failed on .nssa WAL-recovered DB: {ic_wal}"
    );
    let wal_meta = stdout
        .lines()
        .find(|l| l.starts_with("WAL_RECOVER_META"))
        .expect("WAL_RECOVER_META line");
    let tx1_cnt = parse_kv_i64(wal_meta, "tx1_count");
    let tx1_sum = parse_kv_i64(wal_meta, "tx1_sum");
    let tx1_min = parse_kv_i64(wal_meta, "tx1_min");
    let tx1_max = parse_kv_i64(wal_meta, "tx1_max");
    let wal_sql = run_sqlite3_query(
        &sqlite3_bin,
        &p_wal_rec_db,
        "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
    );
    assert_eq!(
        wal_sql,
        format!("{tx1_cnt}|{tx1_sum}|{tx1_min}|{tx1_max}"),
        "official sqlite3 mismatch on WAL-recovered DB"
    );
    let tx2_check = run_sqlite3_query(
        &sqlite3_bin,
        &p_wal_rec_db,
        "SELECT COUNT(*) FROM items WHERE id >= 10001;",
    );
    assert_eq!(tx2_check, "0", "uncommitted Tx2 rows must not be present");

    // 3. Official sqlite3 natively replaying our `.nssa`-emitted `.db-wal` file!
    let native_ic_and_rows = run_sqlite3_query(
        &sqlite3_bin,
        &p_native_wal_db,
        "PRAGMA integrity_check; SELECT id, val FROM items ORDER BY id;",
    );
    assert_eq!(
        native_ic_and_rows, "ok\n1|999\n2|222",
        "official sqlite3 native replay of .nssa-generated .db-wal failed"
    );

    // 4. Sequential 5,000-row ascending B-tree `.db`: PRAGMA integrity_check == ok + exact sum!
    let seq_ic = run_sqlite3_query(
        &sqlite3_bin,
        &p_seq5k_db,
        "PRAGMA integrity_check; SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
    );
    let exp_seq_sum: i64 = (1i64..=5000).map(|k| k * 7 - 1000).sum();
    assert_eq!(
        seq_ic,
        format!("ok\n5000|{exp_seq_sum}|-993|34000"),
        "official sqlite3 check on sequential 5k B-tree failed"
    );

    // 5. Full empty-leaf delete -> freelist unlink + root collapse `.db`: PRAGMA integrity_check == ok!
    let fl_ic = run_sqlite3_query(
        &sqlite3_bin,
        &p_freelist_db,
        "PRAGMA integrity_check; SELECT COUNT(*), SUM(val), MIN(id), MAX(id) FROM items;",
    );
    let exp_fl_sum: i64 = (201i64..=300).map(|k| k * 10).sum();
    assert_eq!(
        fl_ic,
        format!("ok\n100|{exp_fl_sum}|201|300"),
        "official sqlite3 check on freelist-collapsed B-tree failed"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
    eprintln!(
        "{stdout}\nOFFICIAL_SQLITE3_PARITY_PASS pager_frame_bytes={} wal_frame_bytes={}",
        pager_fast.frame_bytes, wal_fast.frame_bytes
    );
}

#[test]
fn wasm32_lowering_validation_and_live_bun_parity() {
    let root = repo_root();
    let pager_src =
        std::fs::read_to_string(root.join(PAGER_NSSA_REL)).expect("read sql_pager_btree.nssa");
    let wal_src =
        std::fs::read_to_string(root.join(WAL_NSSA_REL)).expect("read sql_wal_engine.nssa");

    let opts = WasmEmitOptions::defined_memory(16, Some(32)).expect("wasm opts");
    let pager_wasm =
        lower_store_world_source_to_wasm(&pager_src, &opts).expect("lower pager to wasm32");
    let wal_wasm = lower_store_world_source_to_wasm(&wal_src, &opts).expect("lower wal to wasm32");

    assert!(!pager_wasm.wasm_bytes.is_empty());
    assert!(!wal_wasm.wasm_bytes.is_empty());
    validate_wasm_module_bytes(&pager_wasm.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("internal validate pager wasm");
    validate_wasm_module_bytes(&wal_wasm.wasm_bytes, &WasmImportPolicy::deny_all())
        .expect("internal validate wal wasm");

    eprintln!(
        "WASM32_EMIT_PASS pager_wasm_bytes={} wal_wasm_bytes={}",
        pager_wasm.wasm_bytes.len(),
        wal_wasm.wasm_bytes.len()
    );

    if let Some(bun_bin) = find_tool("BUN_BIN", &["bun"]) {
        let tmp_dir = make_tmp_dir("wasm");
        let p_pager = tmp_dir.join("pager.wasm");
        let p_wal = tmp_dir.join("wal.wasm");
        std::fs::write(&p_pager, &pager_wasm.wasm_bytes).expect("write pager.wasm");
        std::fs::write(&p_wal, &wal_wasm.wasm_bytes).expect("write wal.wasm");

        let script = r#"
import { readFileSync } from "fs";
const pBytes = readFileSync(process.argv[1]);
const wBytes = readFileSync(process.argv[2]);
if (!WebAssembly.validate(pBytes)) throw new Error("pager WebAssembly.validate failed");
if (!WebAssembly.validate(wBytes)) throw new Error("wal WebAssembly.validate failed");

const pInst = new WebAssembly.Instance(new WebAssembly.Module(pBytes));
const wInst = new WebAssembly.Instance(new WebAssembly.Module(wBytes));
const pExec = pInst.exports.sql_pager_btree_exec;
const pMem = new DataView(pInst.exports.memory.buffer);
const pU8 = new Uint8Array(pInst.exports.memory.buffer);
const wExec = wInst.exports.sql_wal_engine_exec;
const wU8 = new Uint8Array(wInst.exports.memory.buffer);

const DB = 0n;
const IO = 524288n;
if (pExec(DB, IO, 1n, 0n) !== 0n) throw new Error("wasm OP_INIT_DB failed");
for (let i = 1n; i <= 10n; i++) {
  pMem.setBigInt64(Number(IO), i, true);
  pMem.setBigInt64(Number(IO) + 8, i * 10n, true);
  if (pExec(DB, IO, 2n, 0n) !== 1n) throw new Error("wasm OP_INSERT_ROW failed");
}
pMem.setBigInt64(Number(IO), 7n, true);
if (pExec(DB, IO, 3n, 0n) !== 1n || pMem.getBigInt64(Number(IO) + 8, true) !== 70n) {
  throw new Error("wasm OP_POINT_LOOKUP failed");
}
pMem.setBigInt64(Number(IO), 30n, true);
pMem.setBigInt64(Number(IO) + 8, 80n, true);
if (pExec(DB, IO, 4n, 0n) !== 6n || pMem.getBigInt64(Number(IO) + 24, true) !== 330n) {
  throw new Error("wasm OP_RANGE_SCAN_AGG failed");
}
if (pExec(DB, IO, 7n, 0n) !== 0n) throw new Error("wasm OP_VALIDATE_DB failed");

// Exercise WAL wasm module on copied 2-page DB.
wU8.set(pU8.subarray(0, 8192), 0);
const WAL = 524288n;
if (wExec(0n, WAL, 1n, 1n) !== 0n) throw new Error("wasm WAL_INIT failed");
if (wExec(0n, WAL, 2n, 1n) !== 1n) throw new Error("wasm WAL_APPEND p1 failed");
if (wExec(0n, WAL, 2n, 2n | (2n << 32n)) !== 2n) throw new Error("wasm WAL_APPEND p2 failed");
if (wExec(0n, WAL, 4n, 0n) !== 2n) throw new Error("wasm WAL_VERIFY failed");
wU8.fill(0, 0, 8192);
if (wExec(0n, WAL, 3n, 0n) !== 2n) throw new Error("wasm WAL_RECOVER failed");
console.log("BUN_WASM32_PARITY_PASS");
"#;
        let out = Command::new(&bun_bin)
            .args(["-e", script])
            .arg(&p_pager)
            .arg(&p_wal)
            .output()
            .expect("run bun wasm32 check");
        let _ = std::fs::remove_dir_all(&tmp_dir);
        assert!(
            out.status.success(),
            "Bun wasm32 validation/parity failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("BUN_WASM32_PARITY_PASS"),
            "missing BUN_WASM32_PARITY_PASS"
        );
    }
}

fn mem_write_u64(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64) {
    for (i, &b) in val.to_le_bytes().iter().enumerate() {
        mem.insert(addr + i as u64, b);
    }
}

fn mem_read_u64(mem: &BTreeMap<u64, u8>, addr: u64) -> u64 {
    let mut b = [0u8; 8];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
    }
    u64::from_le_bytes(b)
}

#[test]
fn eval_store_world_ssa_reference_parity() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let pager_src =
        std::fs::read_to_string(root.join(PAGER_NSSA_REL)).expect("read sql_pager_btree.nssa");
    let wal_src =
        std::fs::read_to_string(root.join(WAL_NSSA_REL)).expect("read sql_wal_engine.nssa");

    let pager_prog = parse_store_world_ssa(&pager_src, &reg).expect("parse pager");
    let wal_prog = parse_store_world_ssa(&wal_src, &reg).expect("parse wal");

    const DB_BASE: u64 = 0x10_0000;
    const IO_BASE: u64 = 0x20_0000;
    const WAL_BASE: u64 = 0x30_0000;

    let mut mem = BTreeMap::new();
    // OP_INIT_DB
    let rc = eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 1, 0], &mut mem)
        .expect("eval init");
    assert_eq!(rc, 0);

    // Insert (-5, 500), (1, 100), (200, -20)
    for (rid, val) in [(-5i64, 500i64), (1, 100), (200, -20)] {
        mem_write_u64(&mut mem, IO_BASE, rid as u64);
        mem_write_u64(&mut mem, IO_BASE + 8, val as u64);
        let ins = eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 2, 0], &mut mem)
            .expect("eval insert");
        assert_eq!(ins, 1);
    }
    // Duplicate rejected with -2
    mem_write_u64(&mut mem, IO_BASE, 1);
    mem_write_u64(&mut mem, IO_BASE + 8, 999);
    let dup = eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 2, 0], &mut mem)
        .expect("eval dup");
    assert_eq!(dup as i64, -2);

    // Point lookup (-5 -> 500)
    mem_write_u64(&mut mem, IO_BASE, (-5i64) as u64);
    let hit = eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 3, 0], &mut mem)
        .expect("eval lookup");
    assert_eq!(hit, 1);
    assert_eq!(mem_read_u64(&mem, IO_BASE + 8) as i64, 500);

    // Update (1 -> 150) & Delete (200)
    mem_write_u64(&mut mem, IO_BASE, 1);
    mem_write_u64(&mut mem, IO_BASE + 8, 150);
    assert_eq!(
        eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 5, 0], &mut mem).expect("eval upd"),
        1
    );
    mem_write_u64(&mut mem, IO_BASE, 200);
    assert_eq!(
        eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 6, 0], &mut mem).expect("eval del"),
        1
    );

    // Range scan [-1000, 1000]: (-5, 500) and (1, 150) -> count=2, sum=650, min=150, max=500
    mem_write_u64(&mut mem, IO_BASE, (-1000i64) as u64);
    mem_write_u64(&mut mem, IO_BASE + 8, 1000);
    assert_eq!(
        eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 4, 0], &mut mem).expect("eval agg"),
        2
    );
    assert_eq!(mem_read_u64(&mem, IO_BASE + 16), 2);
    assert_eq!(mem_read_u64(&mem, IO_BASE + 24) as i64, 650);
    assert_eq!(mem_read_u64(&mem, IO_BASE + 32) as i64, 150);
    assert_eq!(mem_read_u64(&mem, IO_BASE + 40) as i64, 500);

    // OP_VALIDATE_DB == 0
    assert_eq!(
        eval_store_world_ssa(&pager_prog, [DB_BASE, IO_BASE, 7, 0], &mut mem).expect("eval val"),
        0
    );

    // WAL_INIT + WAL_APPEND_FRAME (pages 1 & 2 committed) + WAL_VERIFY == 2
    assert_eq!(
        eval_store_world_ssa(&wal_prog, [DB_BASE, WAL_BASE, 1, 1], &mut mem).expect("eval winit"),
        0
    );
    assert_eq!(
        eval_store_world_ssa(&wal_prog, [DB_BASE, WAL_BASE, 2, 1], &mut mem).expect("eval wapp1"),
        1
    );
    assert_eq!(
        eval_store_world_ssa(&wal_prog, [DB_BASE, WAL_BASE, 2, 2 | (2u64 << 32)], &mut mem)
            .expect("eval wapp2"),
        2
    );
    assert_eq!(
        eval_store_world_ssa(&wal_prog, [DB_BASE, WAL_BASE, 4, 0], &mut mem).expect("eval wver"),
        2
    );
}
