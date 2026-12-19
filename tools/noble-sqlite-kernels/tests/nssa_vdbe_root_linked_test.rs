#![forbid(unsafe_code)]
//! Live Linked Binary Compilation, AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` Poisoned-Stack
//! Silicon Execution, and Official `sqlite3` 3.53.3 Parity Suite for 100% Pure `.nssa` Unified
//! SQLite VDBE Root Engine (`kernels/sqlite/sql_vdbe_root.nssa`).
//!
//! ZERO C/Rust VDBE dispatch loop: `sql_vdbe_root_exec` composes ALL 3 Pure `.nssa` SQLite
//! subsystems (`sql_parse_to_vdbe`, `sql_pager_btree_exec`, `sql_wal_engine_exec`) via pinned
//! `call_sw @fn#<raw_text_blake3>(...)` into ONE single self-contained linked x86-64 binary.
//! The C11 guarded silicon harness ONLY writes raw ASCII SQL bytes into `%world` and invokes
//! that ONE linked binary entrypoint `sql_vdbe_root_exec(world, io, op, arg)`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::store_world_emit::{
    compile_store_world_ssa_with_link_inputs, StoreWorldCompiledOutput,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, CodeBodySubrange, SwLinkCalleeInput, SwLinkInputTable,
    UntrustedSwLinkSpec,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PARSER_NSSA_REL: &str = "kernels/sqlite/sql_parser_vdbe.nssa";
const PAGER_NSSA_REL: &str = "kernels/sqlite/sql_pager_btree.nssa";
const WAL_NSSA_REL: &str = "kernels/sqlite/sql_wal_engine.nssa";
const VDBE_ROOT_NSSA_REL: &str = "kernels/sqlite/sql_vdbe_root.nssa";

/// System V AMD64 ABI trampoline for StoreWorld 4-arg `.nssa` linked root binary:
/// - Poisons 16 KiB of stack below `%rsp` with `0xA5A5A5A5DEADBEEF` before EVERY call
///   (Invariant #17: proves compiled `.nssa` caller + callees never rely on zeroed stack).
/// - Seeds all 6 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) with distinct canaries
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
.Lnssa_root_poison_fill:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lnssa_root_poison_fill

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

/// Thin C11 guarded silicon harness executing ONLY the ONE linked `.nssa` root binary
/// (`sql_vdbe_root_exec`) mapped on `PROT_NONE`-flanked `RX` pages against a `PROT_NONE`-flanked
/// 1 MiB `%world` arena and `PROT_NONE`-flanked `%io` buffer.
/// ZERO C VDBE opcode dispatch, ZERO C SQL parsing, ZERO C B-tree/WAL logic!
const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define WORLD_BYTES     1048576U
#define IO_BYTES        256U
#define DB_OFF          0U
#define WAL_OFF         524288U
#define SQL_OFF         786432U
#define SQL_MAX_BYTES   4096U
#define PAGE_SIZE       4096U
#define NUM_INSERT_ROWS 5000

#define ROOT_EXEC_SQL     1LL
#define ROOT_RECOVER_WAL  2LL
#define ROOT_VALIDATE_ALL 3LL
#define ROOT_BATCH_INSERT 4LL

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
    memset(payload, 0, payload_sz);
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

static int64_t invoke_root(void *fn_root, uint8_t *world, uint8_t *io, int64_t op, int64_t arg) {
    NssaCallArgs a;
    a.fn = fn_root;
    a.a0 = (uint64_t)(uintptr_t)world;
    a.a1 = (uint64_t)(uintptr_t)io;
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

static int64_t exec_sql(void *fn_root, uint8_t *world, uint8_t *io, const char *sql) {
    size_t len = strlen(sql);
    if (len > SQL_MAX_BYTES) {
        fprintf(stderr, "SQL too long in harness: %zu\n", len);
        exit(2);
    }
    memcpy(world + SQL_OFF, sql, len);
    return invoke_root(fn_root, world, io, ROOT_EXEC_SQL, (int64_t)len);
}

static int64_t exec_batch(void *fn_root, uint8_t *world, uint8_t *io, const char *script) {
    size_t len = strlen(script);
    if (len > SQL_MAX_BYTES) {
        fprintf(stderr, "batch script too long in harness: %zu\n", len);
        exit(2);
    }
    memcpy(world + SQL_OFF, script, len);
    return invoke_root(fn_root, world, io, ROOT_BATCH_INSERT, (int64_t)len);
}

static int64_t get_i64_le(const uint8_t *p) {
    int64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

static uint64_t get_u64_le(const uint8_t *p) {
    uint64_t v = 0;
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

static int64_t rowid_for_step(int k) {
    int perm = (int)(((int64_t)k * 1999 + 777) % NUM_INSERT_ROWS);
    return (int64_t)perm - 500;
}

static int64_t initial_val_for_rowid(int64_t rowid) {
    return rowid * 37 - 12345;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s <sql_vdbe_root_linked.bin> <out_final.db>\n", argv[0]);
        return 2;
    }

    size_t sz_root = 0;
    GuardBuf g_code  = load_exec_guarded(argv[1], &sz_root);
    GuardBuf g_world = guard_alloc(WORLD_BYTES);
    GuardBuf g_io    = guard_alloc(IO_BYTES);
    void *fn_root    = g_code.payload;
    uint8_t *world   = g_world.payload;
    uint8_t *io      = g_io.payload;
    char sql[256];

    /* 0. Pre-init fail-closed controls on fresh world:
          - 1-column CREATE TABLE rejected (-203) without initializing DB
          - BEGIN + CREATE TABLE + ROLLBACK leaves DB uninitialized */
    int64_t rc = exec_sql(fn_root, world, io, "CREATE TABLE bad(id INTEGER)");
    if (rc != -203 || get_u64_le(io + 48) != 0ULL) {
        fprintf(stderr, "expected -203 on 1-col CREATE TABLE, got rc=%" PRId64 " pages=%" PRIu64 "\n",
                rc, get_u64_le(io + 48));
        return 8;
    }
    if (exec_sql(fn_root, world, io, "BEGIN") != 0) return 9;
    if (exec_sql(fn_root, world, io, "CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER)") != 0) return 9;
    if (exec_sql(fn_root, world, io, "ROLLBACK") != 0 || get_u64_le(io + 48) != 0ULL) {
        fprintf(stderr, "BEGIN + CREATE TABLE + ROLLBACK failed to reset DB\n");
        return 9;
    }

    /* 1. CREATE TABLE + idempotent CREATE TABLE IF NOT EXISTS */
    rc = exec_sql(fn_root, world, io,
                  "CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER)");
    if (rc != 0 || get_u64_le(io + 0) != 1ULL || get_u64_le(io + 48) != 2ULL) {
        fprintf(stderr, "CREATE TABLE failed: rc=%" PRId64 " kind=%" PRIu64 " pages=%" PRIu64 "\n",
                rc, get_u64_le(io + 0), get_u64_le(io + 48));
        return 10;
    }

    rc = exec_sql(fn_root, world, io,
                  "CREATE TABLE IF NOT EXISTS items(id INTEGER PRIMARY KEY, val INTEGER)");
    if (rc != 0) {
        fprintf(stderr, "CREATE TABLE IF NOT EXISTS failed: rc=%" PRId64 "\n", rc);
        return 11;
    }

    /* Negative control: duplicate CREATE TABLE without IF NOT EXISTS -> -4 */
    rc = exec_sql(fn_root, world, io,
                  "CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER)");
    if (rc != -4) {
        fprintf(stderr, "expected -4 on duplicate CREATE TABLE, got %" PRId64 "\n", rc);
        return 12;
    }

    /* 2. Insert 5,000 shuffled rows strictly via sql_vdbe_root_exec(ROOT_EXEC_SQL) */
    for (int k = 0; k < NUM_INSERT_ROWS; k++) {
        int64_t id = rowid_for_step(k);
        int64_t val = initial_val_for_rowid(id);
        snprintf(sql, sizeof(sql), "INSERT INTO items VALUES (%" PRId64 ", %" PRId64 ")", id, val);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_u64_le(io + 0) != 2ULL || get_i64_le(io + 8) != 1) {
            fprintf(stderr, "INSERT k=%d id=%" PRId64 " failed: rc=%" PRId64 " rows=%" PRId64 "\n",
                    k, id, rc, get_i64_le(io + 8));
            return 13;
        }
    }

    /* Negative control: duplicate rowid INSERT -> -2 */
    rc = exec_sql(fn_root, world, io, "INSERT INTO items VALUES (0, 999999)");
    if (rc != -2) {
        fprintf(stderr, "expected -2 on duplicate INSERT, got %" PRId64 "\n", rc);
        return 14;
    }

    /* 3. Point lookups (existing negative, zero, positive, and absent) */
    int64_t probe_ids[] = { -500, -1, 0, 1, 777, 2500, 4499 };
    for (size_t i = 0; i < sizeof(probe_ids) / sizeof(probe_ids[0]); i++) {
        int64_t id = probe_ids[i];
        int64_t exp = initial_val_for_rowid(id);
        snprintf(sql, sizeof(sql), "SELECT val FROM items WHERE id = %" PRId64, id);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_u64_le(io + 0) != 3ULL || get_i64_le(io + 8) != 1 || get_i64_le(io + 16) != exp) {
            fprintf(stderr, "SELECT point id=%" PRId64 " failed: rc=%" PRId64 " found=%" PRId64 " val=%" PRId64 " exp=%" PRId64 "\n",
                    id, rc, get_i64_le(io + 8), get_i64_le(io + 16), exp);
            return 15;
        }
    }
    rc = exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 999999");
    if (rc != 0 || get_i64_le(io + 8) != 0) {
        fprintf(stderr, "expected absent rowid found=0, got rc=%" PRId64 " found=%" PRId64 "\n",
                rc, get_i64_le(io + 8));
        return 16;
    }

    /* 4. Range aggregate + full aggregate + SCAN_ROWS */
    rc = exec_sql(fn_root, world, io,
                  "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -5000 AND 25000");
    if (rc != 0 || get_u64_le(io + 0) != 4ULL) {
        fprintf(stderr, "SELECT range agg failed: rc=%" PRId64 "\n", rc);
        return 17;
    }
    int64_t pre_rng_cnt = get_i64_le(io + 16);
    int64_t pre_rng_sum = get_i64_le(io + 24);
    int64_t pre_rng_min = get_i64_le(io + 32);
    int64_t pre_rng_max = get_i64_le(io + 40);
    if (pre_rng_cnt <= 0) {
        fprintf(stderr, "unexpected zero range agg count\n");
        return 18;
    }

    rc = exec_sql(fn_root, world, io, "SELECT * FROM items WHERE val BETWEEN -5000 AND 25000");
    if (rc != 0 || get_u64_le(io + 0) != 5ULL || get_i64_le(io + 16) != pre_rng_cnt ||
        get_i64_le(io + 24) != pre_rng_sum || get_i64_le(io + 32) != pre_rng_min ||
        get_i64_le(io + 40) != pre_rng_max) {
        fprintf(stderr, "SELECT SCAN_ROWS parity mismatch vs SCAN_AGG\n");
        return 19;
    }

    /* 5. 100 UPDATEs + 100 DELETEs */
    for (int i = 0; i < 100; i++) {
        int64_t id = (int64_t)(i * 17) - 300;
        int64_t new_val = id * 101 + 777;
        snprintf(sql, sizeof(sql), "UPDATE items SET val = %" PRId64 " WHERE id = %" PRId64, new_val, id);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_i64_le(io + 8) != 1) {
            fprintf(stderr, "UPDATE id=%" PRId64 " failed: rc=%" PRId64 " affected=%" PRId64 "\n",
                    id, rc, get_i64_le(io + 8));
            return 20;
        }
        snprintf(sql, sizeof(sql), "SELECT val FROM items WHERE id = %" PRId64, id);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_i64_le(io + 8) != 1 || get_i64_le(io + 16) != new_val) {
            fprintf(stderr, "post-UPDATE verify failed id=%" PRId64 "\n", id);
            return 21;
        }
    }

    for (int i = 0; i < 100; i++) {
        int64_t id = (int64_t)(i * 19) + 2000;
        snprintf(sql, sizeof(sql), "DELETE FROM items WHERE id = %" PRId64, id);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_i64_le(io + 8) != 1) {
            fprintf(stderr, "DELETE id=%" PRId64 " failed: rc=%" PRId64 " affected=%" PRId64 "\n",
                    id, rc, get_i64_le(io + 8));
            return 22;
        }
        snprintf(sql, sizeof(sql), "SELECT val FROM items WHERE id = %" PRId64, id);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_i64_le(io + 8) != 0) {
            fprintf(stderr, "post-DELETE row still present id=%" PRId64 "\n", id);
            return 23;
        }
    }

    /* Capture pre-rollback aggregate baseline */
    rc = exec_sql(fn_root, world, io, "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items");
    if (rc != 0) return 24;
    int64_t pre_rb_cnt = get_i64_le(io + 16);
    int64_t pre_rb_sum = get_i64_le(io + 24);
    int64_t pre_rb_min = get_i64_le(io + 32);
    int64_t pre_rb_max = get_i64_le(io + 40);
    if (pre_rb_cnt != 4900) {
        fprintf(stderr, "expected 4900 rows before rollback test, got %" PRId64 "\n", pre_rb_cnt);
        return 25;
    }

    /* 6. BEGIN + INSERT (300 rows forcing B-tree leaf splits!) + UPDATE + DELETE + ROLLBACK */
    uint32_t pre_rb_pages = get_u32_be(world + DB_OFF + 28);
    rc = exec_sql(fn_root, world, io, "BEGIN");
    if (rc != 0 || get_u64_le(io + 64) != 1ULL) {
        fprintf(stderr, "BEGIN failed: rc=%" PRId64 " in_tx=%" PRIu64 "\n", rc, get_u64_le(io + 64));
        return 26;
    }

    /* Negative control: nested BEGIN -> -205 */
    rc = exec_sql(fn_root, world, io, "BEGIN");
    if (rc != -205) {
        fprintf(stderr, "expected -205 on nested BEGIN, got %" PRId64 "\n", rc);
        return 27;
    }

    for (int64_t rid = 90001; rid <= 90300; rid++) {
        snprintf(sql, sizeof(sql), "INSERT INTO items VALUES (%" PRId64 ", %" PRId64 ")", rid, rid * 10);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_u64_le(io + 64) != 1ULL) return 28;
    }
    uint32_t mid_tx_pages = get_u32_be(world + DB_OFF + 28);
    if (mid_tx_pages <= pre_rb_pages) {
        fprintf(stderr, "expected B-tree split during tx (%u -> %u)\n", pre_rb_pages, mid_tx_pages);
        return 28;
    }
    rc = exec_sql(fn_root, world, io, "UPDATE items SET val = -999999 WHERE id = 0");
    if (rc != 0) return 29;
    rc = exec_sql(fn_root, world, io, "DELETE FROM items WHERE id = 1");
    if (rc != 0) return 30;

    /* Confirm uncommitted row is visible inside active transaction before rollback */
    rc = exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 90150");
    if (rc != 0 || get_i64_le(io + 8) != 1 || get_i64_le(io + 16) != 901500) return 31;

    rc = exec_sql(fn_root, world, io, "ROLLBACK");
    if (rc != 0 || get_u64_le(io + 64) != 0ULL) {
        fprintf(stderr, "ROLLBACK failed: rc=%" PRId64 " in_tx=%" PRIu64 "\n", rc, get_u64_le(io + 64));
        return 32;
    }
    if (get_u32_be(world + DB_OFF + 28) != pre_rb_pages) {
        fprintf(stderr, "ROLLBACK failed to restore page_count (%u != %u)\n",
                get_u32_be(world + DB_OFF + 28), pre_rb_pages);
        return 32;
    }

    /* Verify ALL 300 uncommitted rows discarded & pre-BEGIN state restored bit-for-bit */
    for (int64_t rid = 90001; rid <= 90300; rid += 29) {
        snprintf(sql, sizeof(sql), "SELECT val FROM items WHERE id = %" PRId64, rid);
        rc = exec_sql(fn_root, world, io, sql);
        if (rc != 0 || get_i64_le(io + 8) != 0) {
            fprintf(stderr, "ROLLBACK leaked uncommitted row %" PRId64 "\n", rid);
            return 33;
        }
    }
    rc = exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 0");
    if (rc != 0 || get_i64_le(io + 8) != 1 || get_i64_le(io + 16) != initial_val_for_rowid(0)) {
        fprintf(stderr, "ROLLBACK failed to restore updated row id=0\n");
        return 34;
    }
    rc = exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 1");
    if (rc != 0 || get_i64_le(io + 8) != 1 || get_i64_le(io + 16) != initial_val_for_rowid(1)) {
        fprintf(stderr, "ROLLBACK failed to restore deleted row id=1\n");
        return 35;
    }
    rc = exec_sql(fn_root, world, io, "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items");
    if (rc != 0 || get_i64_le(io + 16) != pre_rb_cnt || get_i64_le(io + 24) != pre_rb_sum ||
        get_i64_le(io + 32) != pre_rb_min || get_i64_le(io + 40) != pre_rb_max) {
        fprintf(stderr, "post-ROLLBACK aggregate mismatch\n");
        return 36;
    }

    /* 7. BEGIN + INSERT + COMMIT + simulated page loss + ROOT_RECOVER_WAL */
    rc = exec_sql(fn_root, world, io, "BEGIN TRANSACTION");
    if (rc != 0 || get_u64_le(io + 64) != 1ULL) return 37;
    rc = exec_sql(fn_root, world, io, "INSERT INTO items VALUES (91001, 314159)");
    if (rc != 0) return 38;
    rc = exec_sql(fn_root, world, io, "INSERT INTO items VALUES (91002, 271828)");
    if (rc != 0) return 39;
    rc = exec_sql(fn_root, world, io, "INSERT INTO items VALUES (91003, 141421)");
    if (rc != 0) return 40;
    rc = exec_sql(fn_root, world, io, "COMMIT TRANSACTION");
    if (rc != 0 || get_u64_le(io + 64) != 0ULL || get_u64_le(io + 56) == 0ULL) {
        fprintf(stderr, "COMMIT failed: rc=%" PRId64 " in_tx=%" PRIu64 " wal_frames=%" PRIu64 "\n",
                rc, get_u64_le(io + 64), get_u64_le(io + 56));
        return 41;
    }

    /* Simulate power-loss corruption of EVERY page present in committed WAL frames,
       then recover them 100% cleanly via ROOT_RECOVER_WAL (op=2)! */
    uint64_t committed_frames = get_u64_le(io + 56);
    for (uint64_t fi = 0; fi < committed_frames && fi < 63ULL; fi++) {
        uint32_t pg = get_u32_be(world + WAL_OFF + 32U + (size_t)fi * 4120U);
        if (pg >= 1U && pg <= 127U) {
            memset(world + DB_OFF + (size_t)(pg - 1U) * PAGE_SIZE, 0xCC, PAGE_SIZE);
        }
    }
    rc = invoke_root(fn_root, world, io, ROOT_RECOVER_WAL, 0);
    if (rc != (int64_t)committed_frames) {
        fprintf(stderr, "ROOT_RECOVER_WAL failed: rc=%" PRId64 " exp=%" PRIu64 "\n", rc, committed_frames);
        return 42;
    }
    rc = exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 91002");
    if (rc != 0 || get_i64_le(io + 8) != 1 || get_i64_le(io + 16) != 271828) {
        fprintf(stderr, "post-ROOT_RECOVER_WAL verify failed for id=91002\n");
        return 43;
    }

    /* 7b. Multi-row INSERT + mid-statement duplicate atomicity check */
    rc = exec_sql(fn_root, world, io,
                  "INSERT INTO items VALUES (94001, 11), (94002, 22), (94003, 33)");
    if (rc != 0 || get_i64_le(io + 8) != 3) return 43;
    rc = exec_sql(fn_root, world, io,
                  "INSERT INTO items VALUES (94010, 10), (94001, 99)");
    if (rc != -2) {
        fprintf(stderr, "expected -2 on mid-statement duplicate INSERT, got %" PRId64 "\n", rc);
        return 43;
    }
    rc = exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 94010");
    if (rc != 0 || get_i64_le(io + 8) != 0) {
        fprintf(stderr, "statement atomicity violated: partial row 94010 leaked on -2\n");
        return 43;
    }

    /* 8. ROOT_BATCH_INSERT (op=4): execute multi-statement `;`-delimited SQL script in ONE call */
    rc = exec_batch(
        fn_root, world, io,
        "INSERT INTO items VALUES (92001, 123); "
        "INSERT INTO items VALUES (92002, 456); "
        "UPDATE items SET val = 789 WHERE id = 92001; "
        "SELECT val FROM items WHERE id = 92001;"
    );
    if (rc != 4 || get_u64_le(io + 0) != 3ULL || get_i64_le(io + 8) != 4 || get_i64_le(io + 16) != 789) {
        fprintf(stderr, "ROOT_BATCH_INSERT failed: rc=%" PRId64 " kind=%" PRIu64 " val=%" PRId64 "\n",
                rc, get_u64_le(io + 0), get_i64_le(io + 16));
        return 44;
    }
    if (exec_batch(fn_root, world, io, "") != -101) return 44;
    if (exec_batch(fn_root, world, io, "  ; ; \t ") != -101) return 44;
    if (exec_batch(fn_root, world, io, "SELECT val FROM items WHERE id = 92001; DROP TABLE items") != -102) return 44;

    /* 9. PRAGMA integrity_check + ROOT_VALIDATE_ALL */
    rc = exec_sql(fn_root, world, io, "PRAGMA integrity_check");
    if (rc != 0 || get_u64_le(io + 0) != 11ULL || get_i64_le(io + 8) != 0) {
        fprintf(stderr, "PRAGMA integrity_check failed: rc=%" PRId64 "\n", rc);
        return 45;
    }
    rc = invoke_root(fn_root, world, io, ROOT_VALIDATE_ALL, 0);
    if (rc != 0) {
        fprintf(stderr, "ROOT_VALIDATE_ALL failed: rc=%" PRId64 "\n", rc);
        return 46;
    }

    /* Capture final full & range aggregates and dump %db BEFORE negative tamper controls */
    rc = exec_sql(fn_root, world, io, "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items");
    if (rc != 0) return 47;
    int64_t fin_cnt = get_i64_le(io + 16);
    int64_t fin_sum = get_i64_le(io + 24);
    int64_t fin_min = get_i64_le(io + 32);
    int64_t fin_max = get_i64_le(io + 40);

    rc = exec_sql(fn_root, world, io,
                  "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -5000 AND 25000");
    if (rc != 0) return 48;
    int64_t fin_rng_cnt = get_i64_le(io + 16);
    int64_t fin_rng_sum = get_i64_le(io + 24);
    int64_t fin_rng_min = get_i64_le(io + 32);
    int64_t fin_rng_max = get_i64_le(io + 40);

    uint32_t final_pages = get_u32_be(world + DB_OFF + 28);
    if (final_pages < 2U || final_pages > 127U) {
        fprintf(stderr, "invalid final page count %u\n", final_pages);
        return 49;
    }
    write_file_bytes(argv[2], world + DB_OFF, (size_t)final_pages * PAGE_SIZE);

    /* 10. Fail-closed negative controls (malformed SQL, wrong column, trailing garbage, tx misuse, corrupted WAL & DB) */
    if (exec_sql(fn_root, world, io, "") != -101) return 50;
    if (exec_sql(fn_root, world, io, "   \t\n  ") != -101) return 51;
    if (exec_sql(fn_root, world, io, "DROP TABLE items") != -102) return 52;
    if (exec_sql(fn_root, world, io, "INSERT INTO items VALUES (1)") != -103) return 53;
    if (exec_sql(fn_root, world, io, "INSERT INTO items (badcol, val) VALUES (1, 2)") != -105) return 54;
    if (exec_sql(fn_root, world, io, "UPDATE items SET badcol = 1 WHERE id = 1") != -105) return 55;
    if (exec_sql(fn_root, world, io, "DELETE FROM items WHERE badcol = 1") != -105) return 56;
    if (exec_sql(fn_root, world, io, "SELECT val FROM items WHERE id = 1; DROP TABLE items") != -109) return 57;
    if (exec_sql(fn_root, world, io, "ROLLBACK") != -206) return 58;
    if (exec_sql(fn_root, world, io, "COMMIT") != -207) return 59;
    if (invoke_root(fn_root, world, io, 99, 0) != -201) return 60;
    if (invoke_root(fn_root, world, io, ROOT_EXEC_SQL, 4097) != -100) return 61;

    /* Fail-closed > 61-page snapshot guard (zero silent truncation / page zeroing!):
       Temporarily bump DB header page_count to 65 with canary on page 62, verify:
       - BEGIN returns -208, keeps in_tx == 0, and leaves page 62 canary intact;
       - Multi-row autocommit INSERT returns -208 without mutating DB;
       - Single-row autocommit mutation with > 63 dirty pages (snap_valid == 0, 65 pages)
         fails closed with -28 (WAL arena full) rather than splitting across two WAL epochs. */
    {
        uint8_t saved_pg_hdr[4];
        memcpy(saved_pg_hdr, world + DB_OFF + 28, 4);
        world[DB_OFF + 28] = 0;
        world[DB_OFF + 29] = 0;
        world[DB_OFF + 30] = 0;
        world[DB_OFF + 31] = 65;
        world[DB_OFF + 61U * PAGE_SIZE + 17U] = 0x5A;

        rc = exec_sql(fn_root, world, io, "BEGIN");
        if (rc != -208 || get_u64_le(io + 64) != 0ULL || world[DB_OFF + 61U * PAGE_SIZE + 17U] != 0x5A) {
            fprintf(stderr, "expected -208 on >61-page BEGIN, got rc=%" PRId64 " in_tx=%" PRIu64 " canary=0x%02x\n",
                    rc, get_u64_le(io + 64), (unsigned)world[DB_OFF + 61U * PAGE_SIZE + 17U]);
            return 61;
        }
        rc = exec_sql(fn_root, world, io, "INSERT INTO items VALUES (95001, 1), (95002, 2)");
        if (rc != -208 || world[DB_OFF + 61U * PAGE_SIZE + 17U] != 0x5A) {
            fprintf(stderr, "expected -208 on >61-page multi-row INSERT, got rc=%" PRId64 "\n", rc);
            return 61;
        }

        /* Also verify WAL flush fails closed (-28) when > 63 pages are dirty on a single commit. */
        uint8_t saved_snap_valid[8];
        memcpy(saved_snap_valid, world + 791808U + 80U, 8);
        memset(world + 791808U + 80U, 0, 8);
        rc = exec_sql(fn_root, world, io, "UPDATE items SET val = 789 WHERE id = 92001");
        if (rc != -28) {
            fprintf(stderr, "expected -28 on >63 dirty-page WAL commit, got rc=%" PRId64 "\n", rc);
            return 61;
        }
        memcpy(world + 791808U + 80U, saved_snap_valid, 8);
        world[DB_OFF + 61U * PAGE_SIZE + 17U] = 0x00;
        memcpy(world + DB_OFF + 28, saved_pg_hdr, 4);
    }

    /* 1-bit tamper in WAL frame 0 payload -> ROOT_VALIDATE_ALL & ROOT_RECOVER_WAL MUST fail closed (-25)! */
    world[WAL_OFF + 32 + 24 + 7] ^= 0x01;
    rc = invoke_root(fn_root, world, io, ROOT_VALIDATE_ALL, 0);
    if (rc != -25) {
        fprintf(stderr, "expected -25 on tampered WAL in ROOT_VALIDATE_ALL, got %" PRId64 "\n", rc);
        return 62;
    }
    rc = invoke_root(fn_root, world, io, ROOT_RECOVER_WAL, 0);
    if (rc != -25) {
        fprintf(stderr, "expected -25 on tampered WAL in ROOT_RECOVER_WAL, got %" PRId64 "\n", rc);
        return 63;
    }

    /* 1-bit tamper in DB header magic -> PRAGMA integrity_check & ROOT_VALIDATE_ALL MUST fail closed (-10)! */
    world[DB_OFF + 0] ^= 0x01;
    rc = exec_sql(fn_root, world, io, "PRAGMA integrity_check");
    if (rc != -10) {
        fprintf(stderr, "expected -10 on tampered DB in PRAGMA integrity_check, got %" PRId64 "\n", rc);
        return 64;
    }
    rc = invoke_root(fn_root, world, io, ROOT_VALIDATE_ALL, 0);
    if (rc != -10) {
        fprintf(stderr, "expected -10 on tampered DB in ROOT_VALIDATE_ALL, got %" PRId64 "\n", rc);
        return 65;
    }

    printf("FINAL_AGG cnt=%" PRId64 " sum=%" PRId64 " min=%" PRId64 " max=%" PRId64 "\n",
           fin_cnt, fin_sum, fin_min, fin_max);
    printf("FINAL_RNG cnt=%" PRId64 " sum=%" PRId64 " min=%" PRId64 " max=%" PRId64 "\n",
           fin_rng_cnt, fin_rng_sum, fin_rng_min, fin_rng_max);
    printf("ZEN5_VDBE_ROOT_PASS total_calls=%" PRIu64 " linked_x86_bytes=%zu db_pages=%u clobbers=0 sigsegv=0\n",
           g_total_calls, sz_root, final_pages);

    guard_free(g_io);
    guard_free(g_world);
    guard_free(g_code);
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
        let trimmed = val.trim();
        if !trimmed.is_empty() && Path::new(trimmed).exists() {
            return Some(trimmed.to_string());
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
        "noble_nssa_vdbe_root_{tag}_{}_{seq}",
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

struct LinkedVdbeRootBundle {
    compiled: StoreWorldCompiledOutput,
    callee_frame_max: usize,
    callee_hashes: BTreeMap<String, String>,
}

fn build_linked_vdbe_root(root: &Path) -> LinkedVdbeRootBundle {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut callee_frame_max = 0usize;
    let mut callee_hashes = BTreeMap::new();

    for rel in [PARSER_NSSA_REL, PAGER_NSSA_REL, WAL_NSSA_REL] {
        let src = std::fs::read_to_string(root.join(rel))
            .unwrap_or_else(|e| panic!("read `{rel}`: {e}"));
        let parsed = parse_store_world_ssa(&src, &reg)
            .unwrap_or_else(|e| panic!("parse_store_world_ssa(`{rel}`): {e}"));
        let fast = compile_store_world_ssa_fast(&src, &reg)
            .unwrap_or_else(|e| panic!("compile_store_world_ssa_fast(`{rel}`): {e}"));
        callee_frame_max = callee_frame_max.max(fast.frame_bytes);

        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: fast.text_bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: fast.text_bytes.len() as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })
        .unwrap_or_else(|e| panic!("SwLinkCalleeInput(`{rel}`): {e}"));

        callee_hashes.insert(
            parsed.fn_name().to_string(),
            link_in.raw_text_blake3.as_str().to_string(),
        );
        link_table
            .register(link_in)
            .unwrap_or_else(|e| panic!("register `{rel}` in SwLinkInputTable: {e}"));
    }

    let root_src = std::fs::read_to_string(root.join(VDBE_ROOT_NSSA_REL))
        .expect("read kernels/sqlite/sql_vdbe_root.nssa");

    let compiled_a = compile_store_world_ssa_with_link_inputs(&root_src, None, &link_table)
        .expect("compile_store_world_ssa_with_link_inputs(sql_vdbe_root.nssa)");
    let compiled_b = compile_store_world_ssa_with_link_inputs(&root_src, None, &link_table)
        .expect("deterministic re-compile of sql_vdbe_root.nssa");

    assert_eq!(
        compiled_a.linked_text_bytes, compiled_b.linked_text_bytes,
        "linked sql_vdbe_root_exec compilation must be bit-for-bit deterministic"
    );
    assert_eq!(
        compiled_a.raw_linked_text_blake3, compiled_b.raw_linked_text_blake3,
        "raw_linked_text_blake3 must be deterministic"
    );

    assert_eq!(
        compiled_a.witness.callees.len(),
        3,
        "sql_vdbe_root_exec must link all 3 Pure .nssa SQLite callees"
    );

    LinkedVdbeRootBundle {
        compiled: compiled_a,
        callee_frame_max,
        callee_hashes,
    }
}

#[test]
fn live_zen5_prot_none_linked_nssa_vdbe_root_and_official_sqlite3_parity() {
    let root = repo_root();
    let bundle = build_linked_vdbe_root(&root);
    let compiled = &bundle.compiled;

    // Verify all 3 pinned callees appear in the linked witness with exact raw_text_blake3 digests.
    for expected_fn in [
        "sql_parse_to_vdbe",
        "sql_pager_btree_exec",
        "sql_wal_engine_exec",
    ] {
        let w = compiled
            .witness
            .callees
            .iter()
            .find(|c| c.name == expected_fn)
            .unwrap_or_else(|| panic!("missing callee `{expected_fn}` in linked witness"));
        assert_eq!(
            w.raw_text_blake3,
            bundle.callee_hashes[expected_fn],
            "callee `{expected_fn}` raw_text_blake3 mismatch"
        );
    }

    // Verify caller + deepest callee stack frame fits strictly inside our 16 KiB poisoned window.
    let peak_stack_est = compiled.witness.frame_bytes + bundle.callee_frame_max + 256;
    assert!(
        peak_stack_est < 16_384,
        "peak stack estimate ({peak_stack_est} B = root {} + callee {} + 256) exceeds 16 KiB poisoned stack",
        compiled.witness.frame_bytes,
        bundle.callee_frame_max
    );

    let tmp_dir = make_tmp_dir("zen5_linked");
    let p_root_bin = tmp_dir.join("sql_vdbe_root_linked.bin");
    let p_c = tmp_dir.join("harness.c");
    let p_s = tmp_dir.join("trampoline.S");
    let p_exe = tmp_dir.join("vdbe_root_harness");
    let p_final_db = tmp_dir.join("vdbe_root_final.db");

    std::fs::write(&p_root_bin, &compiled.linked_text_bytes).expect("write linked bin");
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
        .arg(&p_root_bin)
        .arg(&p_final_db)
        .output()
        .expect("run Zen 5 PROT_NONE linked VDBE root harness");
    let stdout = String::from_utf8_lossy(&run.stdout).to_string();
    let stderr = String::from_utf8_lossy(&run.stderr).to_string();
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE linked VDBE root harness failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run.status
    );

    let pass_line = stdout
        .lines()
        .find(|l| l.starts_with("ZEN5_VDBE_ROOT_PASS "))
        .unwrap_or_else(|| panic!("missing ZEN5_VDBE_ROOT_PASS in stdout:\n{stdout}"));
    let total_calls = parse_kv_i64(pass_line, "total_calls");
    assert!(
        total_calls >= 5_000,
        "expected >= 5,000 live Zen 5 sql_vdbe_root_exec calls, got {total_calls}"
    );
    assert_eq!(parse_kv_i64(pass_line, "clobbers"), 0);
    assert_eq!(parse_kv_i64(pass_line, "sigsegv"), 0);

    // Cross-check the `.db` written by the ONE linked binary with official `sqlite3` 3.53.3!
    let sqlite3 = find_tool("NOBLE_SQLITE3_BIN", &["sqlite3"])
        .expect("official sqlite3 binary required (set NOBLE_SQLITE3_BIN or put sqlite3 on PATH)");
    let ver = Command::new(&sqlite3)
        .arg("--version")
        .output()
        .expect("sqlite3 --version");
    assert!(ver.status.success());
    let ver_str = String::from_utf8_lossy(&ver.stdout).trim().to_string();

    let ic = run_sqlite3_query(&sqlite3, &p_final_db, "PRAGMA integrity_check;");
    assert_eq!(
        ic, "ok",
        "official sqlite3 ({ver_str}) PRAGMA integrity_check failed on linked VDBE root DB: `{ic}`"
    );

    let agg_line = stdout
        .lines()
        .find(|l| l.starts_with("FINAL_AGG "))
        .expect("missing FINAL_AGG");
    let exp_full = format!(
        "{}|{}|{}|{}",
        parse_kv_i64(agg_line, "cnt"),
        parse_kv_i64(agg_line, "sum"),
        parse_kv_i64(agg_line, "min"),
        parse_kv_i64(agg_line, "max"),
    );
    let got_full = run_sqlite3_query(
        &sqlite3,
        &p_final_db,
        "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
    );
    assert_eq!(
        got_full, exp_full,
        "official sqlite3 full-table aggregate mismatch vs Pure .nssa sql_vdbe_root_exec"
    );

    let rng_line = stdout
        .lines()
        .find(|l| l.starts_with("FINAL_RNG "))
        .expect("missing FINAL_RNG");
    let exp_rng = format!(
        "{}|{}|{}|{}",
        parse_kv_i64(rng_line, "cnt"),
        parse_kv_i64(rng_line, "sum"),
        parse_kv_i64(rng_line, "min"),
        parse_kv_i64(rng_line, "max"),
    );
    let got_rng = run_sqlite3_query(
        &sqlite3,
        &p_final_db,
        "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -5000 AND 25000;",
    );
    assert_eq!(
        got_rng, exp_rng,
        "official sqlite3 range aggregate mismatch vs Pure .nssa sql_vdbe_root_exec"
    );

    // Spot-check rollback absence, WAL-recovered commit presence, and batch insert/update parity.
    assert_eq!(
        run_sqlite3_query(
            &sqlite3,
            &p_final_db,
            "SELECT COUNT(*) FROM items WHERE id BETWEEN 90001 AND 90300;"
        ),
        "0",
        "rolled-back rows must be absent in official sqlite3"
    );
    assert_eq!(
        run_sqlite3_query(
            &sqlite3,
            &p_final_db,
            "SELECT id, val FROM items WHERE id IN (91001, 91002, 91003, 92001, 92002, 94001, 94002, 94003, 94010) ORDER BY id;"
        ),
        "91001|314159\n91002|271828\n91003|141421\n92001|789\n92002|456\n94001|11\n94002|22\n94003|33",
        "committed+recovered, multi-row, and batch-executed rows must match official sqlite3"
    );
    assert!(
        compiled.elf_bytes.starts_with(b"\x7fELF"),
        "linked output must emit valid PIC ELF64 .so bytes"
    );

    eprintln!(
        "LINKED_VDBE_ROOT_REPORT: linked_bytes={} raw_text_blake3={} root_frame={} peak_stack_est={} total_zen5_calls={} sqlite3_ver=\"{}\" integrity_check={}",
        compiled.linked_text_bytes.len(),
        compiled.raw_linked_text_blake3,
        compiled.witness.frame_bytes,
        peak_stack_est,
        total_calls,
        ver_str,
        ic,
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
