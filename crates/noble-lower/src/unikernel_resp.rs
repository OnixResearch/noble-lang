//! GPU-HW-53B / GPU-HW-54B: Freestanding Zero-Alloc In-VM RESP2 Protocol Engine & KV Store.
//!
//! Exports freestanding C11 header (`UNIKERNEL_RESP_H`) and implementation (`UNIKERNEL_RESP_C`)
//! targeting `-ffreestanding -nostdlib -mno-red-zone` with zero libc, zero `malloc`, and
//! load-bearing consumption of Noble's `nanoda`-verified AVX-512BW `resp_index_lf_avx512`
//! offset array (`uint64_t g_lf_offsets[4096]`), with ZERO C byte-by-byte `\n` scanning!

/// Freestanding C11 integration header matching `unikernel_net.rs`'s `noble_tcp_rx_cb` ABI.
pub const UNIKERNEL_RESP_H: &str = r#"#ifndef NOBLE_UNIKERNEL_RESP_H
#define NOBLE_UNIKERNEL_RESP_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef int64_t (*noble_k1_scan_fn)(const uint8_t *input, int64_t *out_stats, int64_t n);

/* Load-bearing Noble AVX-512BW LF delimiter offset indexer ABI (GPU-HW-54):
 * Scans input[0..n) for 0x0A ('\n'), writing up to max_offsets ascending 0-based byte indices
 * into out_offsets[0..count) (8-byte stride matching NobleMemSem.bufStore).
 * Call-contract preconditions: 0 <= n < 2^62, 0 <= max_offsets < 2^59, non-wrapping spans,
 * and pairwise disjointness of input, out_offsets, and live %rsp stack guard.
 */
typedef int64_t (*noble_resp_index_fn)(
    const uint8_t *input,
    uint64_t *out_offsets,
    int64_t n,
    int64_t max_offsets);

/* Load-bearing Noble 64-bit FNV-1a key hasher ABI (X86_64Fnv1aSem.lean, 47B PIC):
 *   %rdi = input : readable span [input, input + n)
 *   %rsi = n     : 0 <= n < 2^62
 * Returns %rax : 64-bit FNV-1a hash (offset = 0xcbf29ce484222325, prime = 0x100000001b3).
 */
typedef uint64_t (*noble_fnv1a_hash_fn)(const uint8_t *input, int64_t n);

/* Load-bearing Noble AVX-512BW 64B/iter key equality ABI (X86_64MemEqSem.lean, 134B PIC):
 *   %rdi = a : readable span [a, a + n)
 *   %rsi = b : readable span [b, b + n)
 *   %rdx = n : 0 <= n < 2^62
 * Returns %rax = 1 iff ∀ i < n, a[i] == b[i], else 0. Pure read-only.
 */
typedef int64_t (*noble_bytes_eq_fn)(const uint8_t *a, const uint8_t *b, int64_t n);

/* Optional u64 counter provider callback (e.g. noble_net_get_cksum_calls for INFO telemetry). */
typedef uint64_t (*noble_u64_counter_fn)(void);

/* Load-bearing consumer-verified Noble SSA RESP2 command router ABI (NSSA-2B, 3,984 B StoreWorld
 * `kernels/nssa2/resp_cmd_router.nssa`, certified by `noble-pcc verify-store-world-pcc`):
 *   %rdi = req      : readable span [req, req + req_len), 0 <= req_len <= 4096
 *   %rsi = req_len
 *   %rdx = out_meta : writable 64 B packed big-endian metadata record (disjoint from req)
 *   %rcx = unused
 * Returns %rax = (cmd_tag << 8) | status
 *   status : 0 = OK, 1 = NEED_MORE, 2 = ERR
 *   cmd_tag: 1 = PING, 2 = GET, 3 = SET, 4 = DEL, 5 = INFO, 6 = SHUTDOWN
 */
typedef int64_t (*noble_resp_cmd_router_fn)(
    const uint8_t *req,
    uint64_t req_len,
    uint8_t *out_meta,
    uint64_t unused);

/* Load-bearing consumer-verified Noble SSA RESP2 reply-formatter ABI (`kernels/nssa2/resp_reply_format.nssa`):
 *   %rdi = out  : writable 64 B buffer ([0..32) wire output, [32..64) scratch)
 *   %rsi = cap  : caller available byte capacity (<= 32)
 *   %rdx = kind : 0=RAW_U64, 1=BULK_HDR, 2=INT_REPLY, 3=ARRAY_HDR, 4=OK, 5=PONG, 6=NIL
 *   %rcx = val  : u64 integer/length value for kinds 0..3
 * Returns %rax = wire length written (>= 0, <= cap) or -1 on error/overflow.
 */
typedef int64_t (*noble_resp_reply_fmt_fn)(
    uint8_t *out,
    int64_t cap,
    int64_t kind,
    uint64_t val);

/* Load-bearing consumer-verified Noble SSA PVH KV slab allocator & slot table ABI
 * (`kernels/nssa2/pvh_kv_slab.nssa`):
 *   %rdi = state : writable 4096 B slab/slot state buffer
 *   %rsi = io    : writable 64 B (8 x u64 LE) parameter/result block
 *   %rdx = op    : 0=INIT, 1=SLAB_ALLOC, 2=FIND, 3=UPSERT, 4=DEL, 5=COMPACT_STEP
 *   %rcx = arg   : op-specific argument (slab_cap, need_bytes, start_probe, or slot_idx)
 * Returns %rax = 0 (or 1 on COMPACT_STEP copy) on success, negative error code on fail-closed.
 */
typedef int64_t (*noble_pvh_kv_slab_fn)(
    uint8_t *state,
    uint8_t *io,
    int64_t op,
    int64_t arg);

typedef struct {
    uint64_t k1_calls;
    uint64_t k1_ctrl_bytes;
    uint64_t index_calls;
    uint64_t index_lf_found;
    uint64_t index_precond_rejects;
    uint64_t fnv1a_calls;
    uint64_t fnv1a_precond_rejects;
    uint64_t memeq_calls;
    uint64_t memeq_precond_rejects;
    uint64_t rx_bytes;
    uint64_t cmds_served;
    uint64_t live_keys;
    uint64_t k1_precond_rejects;
    uint64_t k1_fast_skips;
    uint64_t slab_compactions;
    uint64_t table_rehashes;
    uint64_t verified_cmd_router_calls;
    uint64_t verified_cmd_router_hits;
    uint64_t cmd_router_precond_rejects;
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
    uint64_t verified_reply_fmt_calls;
#endif
#ifdef NOBLE_VERIFIED_KV_SLAB
    uint64_t verified_kv_slab_calls;
#endif
} noble_resp_stats_t;

/* Initializes static zero-alloc KV store & binds Noble's load-bearing resp_index_lf_avx512
 * (plus optional K1 telemetry kernel for HW-53 compatibility). */
void noble_resp_engine_init(
    noble_resp_index_fn resp_index_fn,
    noble_k1_scan_fn k1_opt_fn,
    int is_verified_indexer);

/* Registers Noble's nanoda-proved FNV-1a key hasher & AVX-512BW key equality kernels. */
void noble_resp_register_kv_kernels(
    noble_fnv1a_hash_fn fnv1a_fn,
    noble_bytes_eq_fn bytes_eq_fn);

/* Registers optional checksum call counter callback so INFO reports live cksum_calls. */
void noble_resp_set_cksum_counter_fn(noble_u64_counter_fn fn);

/* Registers optional VirtIO TX call counter callbacks so INFO reports live
 * noble_verified_tx_reclaim_calls & noble_verified_tx_submit_calls (9-kernel mode). */
void noble_resp_set_tx_counter_fns(
    noble_u64_counter_fn tx_reclaim_fn,
    noble_u64_counter_fn tx_submit_fn);

/* Sets the active count of verified hot-path kernels reported in INFO telemetry (4, 6, 7 or 9). */
void noble_resp_set_verified_kernels_count(uint32_t count);

/* Registers Noble's consumer-verified RESP2 command router (7-kernel mode) together with the
 * total number of proved bytes in the hardware-RX `.text.noble_verified` pages (INFO telemetry).
 * Only effective when compiled with -DNOBLE_VERIFIED_CMD_ROUTER. */
void noble_resp_register_cmd_router(noble_resp_cmd_router_fn router_fn, uint64_t verified_rx_bytes);

#ifdef NOBLE_VERIFIED_REPLY_FORMAT
/* Registers Noble's verified RESP2 reply formatter (`kernels/nssa2/resp_reply_format.nssa`).
 * When compiled with -DNOBLE_VERIFIED_REPLY_FORMAT, C decimal/bulk/int/array/fixed formatters
 * are compiled out completely (zero C fallback). */
void noble_resp_register_reply_formatter(noble_resp_reply_fmt_fn fmt_fn);
#endif

#ifdef NOBLE_VERIFIED_KV_SLAB
/* Registers Noble's verified PVH KV slab allocator & slot table (`kernels/nssa2/pvh_kv_slab.nssa`).
 * When compiled with -DNOBLE_VERIFIED_KV_SLAB, the C open-addressing KV table, slab allocator,
 * compaction accounting, and tombstone rehash logic are compiled out completely (zero C fallback). */
void noble_resp_register_kv_slab(noble_pvh_kv_slab_fn slab_fn);
#endif

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
/* Registers StoreWorld `.nssa` `pvh_tcp_arp_tx` call-counter callback (pending Option-B PVH
 * bundle wiring in `unikernel.rs`) so INFO reports live `noble_nssa_tcp_arp_tx_calls` when
 * compiled with -DNOBLE_VERIFIED_TCP_ARP_TX. */
void noble_resp_set_tcp_arp_tx_counter_fn(noble_u64_counter_fn fn);
#endif

/* Sets the active VirtIO transport label reported in INFO telemetry. */
void noble_resp_set_transport(const char *transport_name);

/* Called by virtio-net TCP layer on every RX chunk for `conn_id` (0..7).
 * Drives EVERY RESP2 line/command boundary strictly from `resp_index_fn`'s offset array
 * (zero C byte-by-byte '\n' scanning!) and writes wire replies to `tx_buf`.
 */
size_t noble_resp_on_rx(
    uint32_t conn_id,
    const uint8_t *rx_buf,
    size_t rx_len,
    uint8_t *tx_buf,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown);

/* Called when a TCP connection closes so its partial-frame buffer is cleanly reset. */
void noble_resp_on_close(uint32_t conn_id);

/* Copies a snapshot of live engine telemetry into `out_stats`. */
void noble_resp_get_stats(noble_resp_stats_t *out_stats);

#ifdef NOBLE_OS_MODE
/* Lean-proved Pure Noble SSA 32-slot open-addressing KV store engine
 * (`.text.noble_verified` Slot 15, `kernels/os/os_kv_engine.nssa`). */
extern int64_t noble_os_kv_engine_verified_rx(
    uint8_t *tbl,
    uint8_t *io,
    int64_t op,
    int64_t arg);
#endif

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_UNIKERNEL_RESP_H */
"#;

/// Freestanding zero-alloc C11 RESP2 protocol engine + static open-addressed FNV-1a KV store
/// with semispace slab compaction and live `nanoda`-verified K1 structural-byte acceleration.
pub const UNIKERNEL_RESP_C: &str = r##"#include "unikernel_resp.h"

#if defined(__clang__)
#define NOBLE_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#elif defined(__GNUC__)
#define NOBLE_NO_BUILTIN __attribute__((optimize("no-tree-loop-distribute-patterns")))
#else
#define NOBLE_NO_BUILTIN
#endif

/* ============================================================================
 * Static Memory Budget (~2.8 MB in .bss, 0 bytes in ELF file, 0 malloc)
 * ============================================================================ */
#define NOBLE_RESP_MAX_CONNS      8u
#define NOBLE_RESP_CONN_RX_CAP    65536u
#define NOBLE_RESP_MAX_ARGS       128u
#define NOBLE_RESP_MAX_BULK_LEN   49152u

#define NOBLE_KV_SLOTS            4096u
#define NOBLE_KV_SLOT_MASK        (NOBLE_KV_SLOTS - 1u)
#define NOBLE_KV_SEMISPACE_BYTES  (1024u * 1024u) /* 2 x 1 MB = 2 MB static slab */

#define KV_SLOT_EMPTY             0u
#define KV_SLOT_LIVE              1u
#define KV_SLOT_TOMBSTONE         2u

#define NOBLE_K1_MAX_LEN          (1ULL << 62)
#define NOBLE_IDX_MAX_LEN         (1ULL << 62)
#define NOBLE_IDX_MAX_OFFSETS_CAP (1ULL << 59)
#define NOBLE_K1_STACK_GUARD      4096ULL
#define NOBLE_RESP_MAX_OFFSETS    4096u

typedef struct {
    uint8_t rx_buf[NOBLE_RESP_CONN_RX_CAP];
    size_t  rx_len;
    uint8_t deferred_parse;
    uint8_t pad[7];
} noble_resp_conn_t;

typedef struct {
    uint64_t hash;
    uint32_t key_off;
    uint32_t key_len;
    uint32_t val_off;
    uint32_t val_len;
    uint32_t val_cap;
    uint8_t  state;
    uint8_t  pad[3];
} noble_kv_slot_t;

typedef struct {
    const uint8_t *ptr;
    size_t         len;
} noble_resp_arg_t;

static noble_resp_conn_t  g_conns[NOBLE_RESP_MAX_CONNS];
#ifdef NOBLE_OS_MODE
#define OS_KV_OP_GET        1LL
#define OS_KV_OP_SET        2LL
#define OS_KV_OP_DEL        3LL
#define OS_KV_LONG_SLOTS    8u
#define OS_KV_LONG_MAX_KEY  64u
#define OS_KV_LONG_MAX_VAL  256u

typedef struct {
    uint8_t  used;
    uint8_t  _pad[3];
    uint32_t key_len;
    uint32_t val_len;
    uint32_t _pad2;
    uint64_t hash;
    uint8_t  key[OS_KV_LONG_MAX_KEY];
    uint8_t  val[OS_KV_LONG_MAX_VAL];
} os_kv_long_slot_t;

static uint8_t            g_os_kv_tbl[4096] __attribute__((aligned(64)));
static uint8_t            g_os_kv_val_buf[16];
static os_kv_long_slot_t  g_os_kv_long[OS_KV_LONG_SLOTS];
static uint32_t           g_os_kv_long_live;
static uint32_t           g_live_keys;
#elif defined(NOBLE_VERIFIED_KV_SLAB)
static uint8_t            g_kv_slab_state[4096] __attribute__((aligned(64)));
static uint8_t            g_kv_slabs[2][NOBLE_KV_SEMISPACE_BYTES];
static uint32_t           g_live_keys;
static noble_pvh_kv_slab_fn g_kv_slab_fn;
#else
static noble_kv_slot_t    g_kv_table[NOBLE_KV_SLOTS];
static noble_kv_slot_t    g_kv_rehash_tmp[NOBLE_KV_SLOTS];
static uint8_t            g_kv_slabs[2][NOBLE_KV_SEMISPACE_BYTES];
static uint8_t            g_active_space;
static uint32_t           g_slab_used;
static uint32_t           g_live_keys;
static uint32_t           g_tombstones;
#endif

static noble_resp_arg_t   g_parsed_args[NOBLE_RESP_MAX_ARGS];
static uint8_t            g_info_scratch[1024];

/* Dedicated static .bss output buffers strictly disjoint from conn->rx_buf and %rsp stack. */
static int64_t                  g_k1_out_stats[2];
static uint64_t                 g_lf_offsets[NOBLE_RESP_MAX_OFFSETS] __attribute__((aligned(64)));
static uint8_t                  g_cmd_router_meta[64] __attribute__((aligned(64)));
static noble_k1_scan_fn         g_k1_fn;
static noble_resp_index_fn      g_resp_index_fn;
static noble_fnv1a_hash_fn      g_fnv1a_fn;
static noble_bytes_eq_fn        g_bytes_eq_fn;
static noble_u64_counter_fn     g_cksum_counter_fn;
#ifdef NOBLE_VERIFIED_VIRTIO_TX
static noble_u64_counter_fn     g_tx_reclaim_counter_fn;
static noble_u64_counter_fn     g_tx_submit_counter_fn;
#endif
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
static noble_u64_counter_fn     g_tcp_arp_tx_counter_fn;
#endif
static noble_resp_cmd_router_fn g_cmd_router_fn;
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
static noble_resp_reply_fmt_fn  g_reply_fmt_fn;
static uint8_t                  g_reply_fmt_scratch[64] __attribute__((aligned(64)));
#endif
static uint64_t                 g_verified_rx_bytes;
static uint32_t                 g_verified_kernels_count;
static int                      g_is_verified_indexer;
static const char              *g_transport_name = "unknown";
static noble_resp_stats_t       g_stats;

/* ============================================================================
 * Freestanding Memory & String Primitives (zero libc dependencies)
 * ============================================================================ */
NOBLE_NO_BUILTIN
static void resp_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
    }
}

NOBLE_NO_BUILTIN
static void resp_memmove(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (d == s || n == 0u) {
        return;
    }
    if ((uintptr_t)d < (uintptr_t)s) {
        for (size_t i = 0; i < n; i++) {
            d[i] = s[i];
        }
    } else {
        for (size_t i = n; i > 0u; i--) {
            d[i - 1u] = s[i - 1u];
        }
    }
}

NOBLE_NO_BUILTIN
static void resp_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) {
        d[i] = val;
    }
}

#ifndef NOBLE_VERIFIED_KV_ONLY
NOBLE_NO_BUILTIN
static int resp_memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) {
            return (pa[i] < pb[i]) ? -1 : 1;
        }
    }
    return 0;
}
#endif

static size_t resp_cstr_len(const char *s) {
    size_t n = 0u;
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static uint8_t resp_ascii_upper(uint8_t c) {
    if (c >= (uint8_t)'a' && c <= (uint8_t)'z') {
        return (uint8_t)(c - (uint8_t)'a' + (uint8_t)'A');
    }
    return c;
}

static int resp_cmd_eq(const noble_resp_arg_t *arg, const char *upper_lit) {
    size_t lit_len = resp_cstr_len(upper_lit);
    if (arg->len != lit_len) {
        return 0;
    }
    for (size_t i = 0; i < lit_len; i++) {
        if (resp_ascii_upper(arg->ptr[i]) != (uint8_t)upper_lit[i]) {
            return 0;
        }
    }
    return 1;
}

#ifndef NOBLE_VERIFIED_REPLY_FORMAT
static size_t resp_u64_digits(uint64_t v) {
    size_t d = 1u;
    while (v >= 10ULL) {
        v /= 10ULL;
        d++;
    }
    return d;
}

static size_t resp_fmt_u64(uint8_t *dst, uint64_t v) {
    uint8_t rev[24];
    size_t n = 0u;
    if (v == 0ULL) {
        dst[0] = (uint8_t)'0';
        return 1u;
    }
    while (v > 0ULL) {
        rev[n++] = (uint8_t)((uint8_t)'0' + (uint8_t)(v % 10ULL));
        v /= 10ULL;
    }
    for (size_t i = 0; i < n; i++) {
        dst[i] = rev[n - 1u - i];
    }
    return n;
}
#endif

/* ============================================================================
 * Verified K1 Call-Contract Precondition Gate (All 5 Noble Preconditions)
 * ============================================================================ */
static int noble_ranges_overlap_u64(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
    if (a_lo == a_hi || b_lo == b_hi) {
        return 0;
    }
    return (a_lo < b_hi) && (b_lo < a_hi);
}

__attribute__((noinline))
static int noble_invoke_verified_k1(const uint8_t *buf, size_t len, int64_t *out_ctrl) {
    if (g_k1_fn == (noble_k1_scan_fn)0) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    uint64_t n = (uint64_t)len;
    /* Precondition 1: Exact u64 length scope n < 2^62 */
    if (n >= NOBLE_K1_MAX_LEN) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    /* Precondition 2: Output buffer footprint >= 8 bytes */
    const uint64_t out_bytes = (uint64_t)sizeof(g_k1_out_stats);
    if (out_bytes < 8ULL) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    /* Precondition 3: Non-wrapping 64-bit address spans (input, out_stats, live %rsp arena) */
    uint64_t live_rsp = 0ULL;
#if defined(__x86_64__)
    __asm__ volatile("mov %%rsp, %0" : "=r"(live_rsp));
#else
    volatile uint8_t stack_probe = 0u;
    live_rsp = (uint64_t)(uintptr_t)&stack_probe;
#endif
    if (live_rsp < NOBLE_K1_STACK_GUARD) {
        g_stats.k1_precond_rejects++;
        return 0;
    }
    uint64_t stack_lo = live_rsp - NOBLE_K1_STACK_GUARD;
    uint64_t stack_hi = live_rsp;

    uint64_t in_lo = (uint64_t)(uintptr_t)buf;
    uint64_t out_lo = (uint64_t)(uintptr_t)&g_k1_out_stats[0];
    uint64_t in_hi = 0ULL;
    uint64_t out_hi = 0ULL;
    if (__builtin_add_overflow(in_lo, n, &in_hi) ||
        __builtin_add_overflow(out_lo, out_bytes, &out_hi)) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    /* Precondition 4: Input/output buffer disjointness */
    if (noble_ranges_overlap_u64(in_lo, in_hi, out_lo, out_hi)) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    /* Precondition 5: Live callee stack arena [rsp - stack_guard, rsp) disjoint from both buffers */
    if (noble_ranges_overlap_u64(stack_lo, stack_hi, in_lo, in_hi) ||
        noble_ranges_overlap_u64(stack_lo, stack_hi, out_lo, out_hi)) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    g_k1_out_stats[0] = 0;
    g_k1_out_stats[1] = 0;
    int64_t ctrl = g_k1_fn(buf, &g_k1_out_stats[0], (int64_t)n);

    g_stats.k1_calls++;
    if (ctrl > 0) {
        g_stats.k1_ctrl_bytes += (uint64_t)ctrl;
    }
    if (out_ctrl != (int64_t *)0) {
        *out_ctrl = ctrl;
    }
    return 1;
}

__attribute__((noinline))
static int noble_invoke_verified_resp_index(
    const uint8_t *buf,
    size_t len,
    uint64_t *out_offsets,
    size_t max_offsets,
    size_t *out_count) {
    if (out_count != (size_t *)0) {
        *out_count = 0u;
    }
    if (g_resp_index_fn == (noble_resp_index_fn)0) {
        g_stats.index_precond_rejects++;
        return 0;
    }

    uint64_t n = (uint64_t)len;
    uint64_t cap = (uint64_t)max_offsets;
    /* Precondition 1: Exact u64 admissibility scopes: n < 2^62 and max_offsets < 2^59 */
    if (n >= NOBLE_IDX_MAX_LEN || cap >= NOBLE_IDX_MAX_OFFSETS_CAP) {
        g_stats.index_precond_rejects++;
        return 0;
    }

    /* Precondition 2: Output byte footprint = 8 * max_offsets without overflow */
    uint64_t out_bytes = cap * 8ULL;

    /* Precondition 3: Non-wrapping 64-bit address spans (input, out_offsets, live %rsp stack) */
    uint64_t live_rsp = 0ULL;
#if defined(__x86_64__)
    __asm__ volatile("mov %%rsp, %0" : "=r"(live_rsp));
#else
    volatile uint8_t stack_probe = 0u;
    live_rsp = (uint64_t)(uintptr_t)&stack_probe;
#endif
    if (live_rsp < NOBLE_K1_STACK_GUARD) {
        g_stats.index_precond_rejects++;
        return 0;
    }
    uint64_t stack_lo = live_rsp - NOBLE_K1_STACK_GUARD;
    uint64_t stack_hi = live_rsp;

    uint64_t in_lo = (uint64_t)(uintptr_t)buf;
    uint64_t out_lo = (uint64_t)(uintptr_t)out_offsets;
    uint64_t in_hi = 0ULL;
    uint64_t out_hi = 0ULL;
    if (__builtin_add_overflow(in_lo, n, &in_hi) ||
        __builtin_add_overflow(out_lo, out_bytes, &out_hi)) {
        g_stats.index_precond_rejects++;
        return 0;
    }

    /* Precondition 4: Input/output buffer disjointness */
    if (noble_ranges_overlap_u64(in_lo, in_hi, out_lo, out_hi)) {
        g_stats.index_precond_rejects++;
        return 0;
    }

    /* Precondition 5: Live callee stack arena [rsp - stack_guard, rsp) disjoint from both buffers */
    if (noble_ranges_overlap_u64(stack_lo, stack_hi, in_lo, in_hi) ||
        noble_ranges_overlap_u64(stack_lo, stack_hi, out_lo, out_hi)) {
        g_stats.index_precond_rejects++;
        return 0;
    }

    int64_t cnt = g_resp_index_fn(buf, out_offsets, (int64_t)n, (int64_t)cap);
    g_stats.index_calls++;
    if (cnt < 0) {
        return 0;
    }
    uint64_t ucnt = (uint64_t)cnt;
    if (ucnt > cap) {
        ucnt = cap;
    }
    g_stats.index_lf_found += ucnt;
    if (out_count != (size_t *)0) {
        *out_count = (size_t)ucnt;
    }
    return 1;
}

__attribute__((noinline))
static uint32_t noble_invoke_verified_cmd_router(const uint8_t *req, size_t req_len) {
    if (g_cmd_router_fn == (noble_resp_cmd_router_fn)0) {
        return 0u;
    }
    size_t probe_len = (req_len > 4096u) ? 4096u : req_len;
    uint64_t in_lo = (uint64_t)(uintptr_t)req;
    uint64_t out_lo = (uint64_t)(uintptr_t)&g_cmd_router_meta[0];
    uint64_t in_hi = 0ULL;
    uint64_t out_hi = 0ULL;
    if (__builtin_add_overflow(in_lo, (uint64_t)probe_len, &in_hi) ||
        __builtin_add_overflow(out_lo, 64ULL, &out_hi) ||
        noble_ranges_overlap_u64(in_lo, in_hi, out_lo, out_hi)) {
        g_stats.cmd_router_precond_rejects++;
        return 0u;
    }
    int64_t rc = g_cmd_router_fn(req, (uint64_t)probe_len, g_cmd_router_meta, 0ULL);
    g_stats.verified_cmd_router_calls++;
    uint64_t urc = (uint64_t)rc;
    uint32_t status = (uint32_t)(urc & 0xFFULL);
    uint32_t tag = (uint32_t)((urc >> 8) & 0xFFULL);
    if (status == 0u && tag >= 1u && tag <= 6u) {
        g_stats.verified_cmd_router_hits++;
        return tag;
    }
    return 0u;
}

/* ============================================================================
 * Static Zero-Alloc Open-Addressed FNV-1a KV Store + Semispace Slab GC
 * ============================================================================ */
__attribute__((noinline))
static uint64_t kv_fnv1a_64(const uint8_t *data, size_t len) {
    if (g_fnv1a_fn != (noble_fnv1a_hash_fn)0) {
        uint64_t n = (uint64_t)len;
        uint64_t in_lo = (uint64_t)(uintptr_t)data;
        uint64_t in_hi = 0ULL;
        if (n < NOBLE_K1_MAX_LEN && !__builtin_add_overflow(in_lo, n, &in_hi)) {
            uint64_t h = g_fnv1a_fn(data, (int64_t)n);
            g_stats.fnv1a_calls++;
            return h;
        }
        g_stats.fnv1a_precond_rejects++;
    }
#ifdef NOBLE_VERIFIED_KV_ONLY
    return 14695981039346656037ULL;
#else
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)data[i];
        h *= 1099511628211ULL;
    }
    return h;
#endif
}

__attribute__((noinline))
static int kv_key_eq(const uint8_t *a, const uint8_t *b, size_t len) {
    if (g_bytes_eq_fn != (noble_bytes_eq_fn)0) {
        uint64_t n = (uint64_t)len;
        uint64_t a_lo = (uint64_t)(uintptr_t)a;
        uint64_t b_lo = (uint64_t)(uintptr_t)b;
        uint64_t a_hi = 0ULL;
        uint64_t b_hi = 0ULL;
        if (n < NOBLE_K1_MAX_LEN &&
            !__builtin_add_overflow(a_lo, n, &a_hi) &&
            !__builtin_add_overflow(b_lo, n, &b_hi)) {
            int64_t eq = g_bytes_eq_fn(a, b, (int64_t)n);
            g_stats.memeq_calls++;
            return (eq != 0) ? 1 : 0;
        }
        g_stats.memeq_precond_rejects++;
    }
#ifdef NOBLE_VERIFIED_KV_ONLY
    return 0;
#else
    return resp_memcmp(a, b, len) == 0;
#endif
}

#ifdef NOBLE_OS_MODE
static void os_kv_pack16(const uint8_t *p, size_t n, uint64_t *w0, uint64_t *w1) {
    uint64_t a = 0ULL;
    uint64_t b = 0ULL;
    for (size_t i = 0u; i < n && i < 16u; i++) {
        if (i < 8u) {
            a |= (uint64_t)p[i] << (8u * i);
        } else {
            b |= (uint64_t)p[i] << (8u * (i - 8u));
        }
    }
    *w0 = a;
    *w1 = b;
}

static void os_kv_unpack16(uint64_t w0, uint64_t w1, uint8_t out[16]) {
    for (size_t i = 0u; i < 8u; i++) {
        out[i]      = (uint8_t)((w0 >> (8u * i)) & 0xFFu);
        out[i + 8u] = (uint8_t)((w1 >> (8u * i)) & 0xFFu);
    }
}

static void os_kv_sync_live_count(void) {
    uint64_t tbl_cnt = 0ULL;
    for (size_t i = 0u; i < 8u; i++) {
        tbl_cnt |= (uint64_t)g_os_kv_tbl[i] << (8u * i);
    }
    g_live_keys = (uint32_t)tbl_cnt + g_os_kv_long_live;
    g_stats.live_keys = (uint64_t)g_live_keys;
}

static int os_kv_long_del(const uint8_t *key, size_t key_len, uint64_t hash) {
    for (uint32_t i = 0u; i < OS_KV_LONG_SLOTS; i++) {
        if (g_os_kv_long[i].used && g_os_kv_long[i].hash == hash &&
            (size_t)g_os_kv_long[i].key_len == key_len &&
            kv_key_eq(g_os_kv_long[i].key, key, key_len)) {
            g_os_kv_long[i].used = 0u;
            if (g_os_kv_long_live > 0u) {
                g_os_kv_long_live--;
            }
            os_kv_sync_live_count();
            return 1;
        }
    }
    return 0;
}

static int kv_set(const uint8_t *key, size_t key_len, const uint8_t *val, size_t val_len) {
    uint64_t hash = kv_fnv1a_64(key, key_len);
    if (key_len >= 1u && key_len <= 16u && val_len <= 16u) {
        (void)os_kv_long_del(key, key_len, hash);
        uint64_t io[8];
        resp_memset(io, 0u, sizeof(io));
        io[0] = hash;
        io[1] = (uint64_t)key_len;
        os_kv_pack16(key, key_len, &io[2], &io[3]);
        io[4] = (uint64_t)val_len;
        os_kv_pack16(val, val_len, &io[5], &io[6]);
        int64_t rc = noble_os_kv_engine_verified_rx(g_os_kv_tbl, (uint8_t *)io, OS_KV_OP_SET, 0LL);
        os_kv_sync_live_count();
        return (rc == 0LL) ? 1 : 0;
    }
    if (key_len > OS_KV_LONG_MAX_KEY || val_len > OS_KV_LONG_MAX_VAL) {
        return 0;
    }
    if (key_len >= 1u && key_len <= 16u) {
        uint64_t dio[8];
        resp_memset(dio, 0u, sizeof(dio));
        dio[0] = hash;
        dio[1] = (uint64_t)key_len;
        os_kv_pack16(key, key_len, &dio[2], &dio[3]);
        (void)noble_os_kv_engine_verified_rx(g_os_kv_tbl, (uint8_t *)dio, OS_KV_OP_DEL, 0LL);
    }
    uint32_t free_idx = OS_KV_LONG_SLOTS;
    for (uint32_t i = 0u; i < OS_KV_LONG_SLOTS; i++) {
        if (g_os_kv_long[i].used && g_os_kv_long[i].hash == hash &&
            (size_t)g_os_kv_long[i].key_len == key_len &&
            kv_key_eq(g_os_kv_long[i].key, key, key_len)) {
            resp_memcpy(g_os_kv_long[i].val, val, val_len);
            g_os_kv_long[i].val_len = (uint32_t)val_len;
            os_kv_sync_live_count();
            return 1;
        }
        if (!g_os_kv_long[i].used && free_idx == OS_KV_LONG_SLOTS) {
            free_idx = i;
        }
    }
    if (free_idx == OS_KV_LONG_SLOTS) {
        return 0;
    }
    g_os_kv_long[free_idx].used = 1u;
    g_os_kv_long[free_idx].hash = hash;
    g_os_kv_long[free_idx].key_len = (uint32_t)key_len;
    g_os_kv_long[free_idx].val_len = (uint32_t)val_len;
    resp_memcpy(g_os_kv_long[free_idx].key, key, key_len);
    resp_memcpy(g_os_kv_long[free_idx].val, val, val_len);
    g_os_kv_long_live++;
    os_kv_sync_live_count();
    return 1;
}

static int kv_get(const uint8_t *key, size_t key_len, const uint8_t **out_val, size_t *out_len) {
    uint64_t hash = kv_fnv1a_64(key, key_len);
    if (key_len >= 1u && key_len <= 16u) {
        uint64_t io[8];
        resp_memset(io, 0u, sizeof(io));
        io[0] = hash;
        io[1] = (uint64_t)key_len;
        os_kv_pack16(key, key_len, &io[2], &io[3]);
        if (noble_os_kv_engine_verified_rx(g_os_kv_tbl, (uint8_t *)io, OS_KV_OP_GET, 0LL) == 0LL) {
            os_kv_unpack16(io[5], io[6], g_os_kv_val_buf);
            *out_val = g_os_kv_val_buf;
            *out_len = (size_t)io[4];
            return 1;
        }
    }
    for (uint32_t i = 0u; i < OS_KV_LONG_SLOTS; i++) {
        if (g_os_kv_long[i].used && g_os_kv_long[i].hash == hash &&
            (size_t)g_os_kv_long[i].key_len == key_len &&
            kv_key_eq(g_os_kv_long[i].key, key, key_len)) {
            *out_val = g_os_kv_long[i].val;
            *out_len = (size_t)g_os_kv_long[i].val_len;
            return 1;
        }
    }
    return 0;
}

static int kv_del(const uint8_t *key, size_t key_len) {
    uint64_t hash = kv_fnv1a_64(key, key_len);
    if (key_len >= 1u && key_len <= 16u) {
        uint64_t io[8];
        resp_memset(io, 0u, sizeof(io));
        io[0] = hash;
        io[1] = (uint64_t)key_len;
        os_kv_pack16(key, key_len, &io[2], &io[3]);
        if (noble_os_kv_engine_verified_rx(g_os_kv_tbl, (uint8_t *)io, OS_KV_OP_DEL, 0LL) == 0LL) {
            os_kv_sync_live_count();
            return 1;
        }
    }
    return os_kv_long_del(key, key_len, hash);
}
#elif defined(NOBLE_VERIFIED_KV_SLAB)
#define PVH_KV_OP_INIT         0LL
#define PVH_KV_OP_SLAB_ALLOC   1LL
#define PVH_KV_OP_FIND         2LL
#define PVH_KV_OP_UPSERT       3LL
#define PVH_KV_OP_DEL          4LL
#define PVH_KV_OP_COMPACT_STEP 5LL

static uint64_t kv_slab_rd_u64(const uint8_t *p) {
    uint64_t v = 0ULL;
    for (size_t i = 0u; i < 8u; i++) {
        v |= (uint64_t)p[i] << (8u * i);
    }
    return v;
}

static void kv_slab_sync_stats(void) {
    g_live_keys = (uint32_t)kv_slab_rd_u64(g_kv_slab_state + 8u);
    g_stats.live_keys = (uint64_t)g_live_keys;
    g_stats.slab_compactions = kv_slab_rd_u64(g_kv_slab_state + 32u);
}

static void kv_compact_semispace(void) {
    if (g_kv_slab_fn == (noble_pvh_kv_slab_fn)0) {
        return;
    }
    uint64_t io[8];
    for (int64_t s = 0LL; s < 64LL; s++) {
        resp_memset(io, 0u, sizeof(io));
        int64_t rc = g_kv_slab_fn(g_kv_slab_state, (uint8_t *)io, PVH_KV_OP_COMPACT_STEP, s);
        g_stats.verified_kv_slab_calls++;
        if (rc == 1LL) {
            uint32_t new_sp = (uint32_t)(io[6] & 1ULL);
            uint32_t old_sp = new_sp ^ 1u;
            resp_memcpy(g_kv_slabs[new_sp] + (size_t)io[1], g_kv_slabs[old_sp] + (size_t)io[0], (size_t)io[2]);
            resp_memcpy(g_kv_slabs[new_sp] + (size_t)io[4], g_kv_slabs[old_sp] + (size_t)io[3], (size_t)io[5]);
        }
    }
    kv_slab_sync_stats();
}

static int kv_set(const uint8_t *key, size_t key_len, const uint8_t *val, size_t val_len) {
    if (g_kv_slab_fn == (noble_pvh_kv_slab_fn)0) {
        return 0;
    }
    uint64_t hash = kv_fnv1a_64(key, key_len);
    uint64_t io[8];
    for (int attempt = 0; attempt < 2; attempt++) {
        resp_memset(io, 0u, sizeof(io));
        io[0] = hash;
        io[1] = (uint64_t)key_len;
        io[2] = (uint64_t)val_len;
        int64_t rc = g_kv_slab_fn(g_kv_slab_state, (uint8_t *)io, PVH_KV_OP_UPSERT, 0LL);
        g_stats.verified_kv_slab_calls++;
        if (rc == 0LL) {
            uint32_t sp = (uint32_t)(io[3] & 1ULL);
            if (io[4] == 0ULL) {
                resp_memcpy(g_kv_slabs[sp] + (size_t)io[1], key, key_len);
            }
            resp_memcpy(g_kv_slabs[sp] + (size_t)io[2], val, val_len);
            kv_slab_sync_stats();
            return 1;
        }
        if (rc == -2LL && attempt == 0) {
            kv_compact_semispace();
            continue;
        }
        return 0;
    }
    return 0;
}

static int kv_get(const uint8_t *key, size_t key_len, const uint8_t **out_val, size_t *out_len) {
    if (g_kv_slab_fn == (noble_pvh_kv_slab_fn)0) {
        return 0;
    }
    uint64_t hash = kv_fnv1a_64(key, key_len);
    uint64_t io[8];
    resp_memset(io, 0u, sizeof(io));
    io[0] = hash;
    io[1] = (uint64_t)key_len;
    int64_t rc = g_kv_slab_fn(g_kv_slab_state, (uint8_t *)io, PVH_KV_OP_FIND, 0LL);
    g_stats.verified_kv_slab_calls++;
    if (rc != 0LL) {
        return 0;
    }
    uint32_t sp = (uint32_t)(io[5] & 1ULL);
    if (!kv_key_eq(g_kv_slabs[sp] + (size_t)io[1], key, key_len)) {
        return 0;
    }
    *out_val = g_kv_slabs[sp] + (size_t)io[2];
    *out_len = (size_t)io[3];
    return 1;
}

static int kv_del(const uint8_t *key, size_t key_len) {
    if (g_kv_slab_fn == (noble_pvh_kv_slab_fn)0) {
        return 0;
    }
    uint64_t hash = kv_fnv1a_64(key, key_len);
    uint64_t io[8];
    resp_memset(io, 0u, sizeof(io));
    io[0] = hash;
    io[1] = (uint64_t)key_len;
    int64_t rc = g_kv_slab_fn(g_kv_slab_state, (uint8_t *)io, PVH_KV_OP_DEL, 0LL);
    g_stats.verified_kv_slab_calls++;
    if (rc != 0LL) {
        return 0;
    }
    kv_slab_sync_stats();
    return 1;
}
#else
static void kv_compact_semispace(void) {
    uint8_t next_space = (uint8_t)(g_active_space ^ 1u);
    uint8_t *dst = g_kv_slabs[next_space];
    const uint8_t *src = g_kv_slabs[g_active_space];
    uint32_t new_used = 0u;

    for (uint32_t i = 0u; i < NOBLE_KV_SLOTS; i++) {
        if (g_kv_table[i].state == KV_SLOT_LIVE) {
            uint32_t klen = g_kv_table[i].key_len;
            uint32_t vlen = g_kv_table[i].val_len;
            uint32_t new_koff = new_used;
            resp_memcpy(dst + new_koff, src + g_kv_table[i].key_off, (size_t)klen);
            new_used += klen;

            uint32_t new_voff = new_used;
            resp_memcpy(dst + new_voff, src + g_kv_table[i].val_off, (size_t)vlen);
            new_used += vlen;

            g_kv_table[i].key_off = new_koff;
            g_kv_table[i].val_off = new_voff;
            g_kv_table[i].val_cap = vlen;
        }
    }

    g_active_space = next_space;
    g_slab_used = new_used;
    g_stats.slab_compactions++;
}

static void kv_rehash_purge_tombstones(void) {
    resp_memset(g_kv_rehash_tmp, 0u, sizeof(g_kv_rehash_tmp));
    for (uint32_t i = 0u; i < NOBLE_KV_SLOTS; i++) {
        if (g_kv_table[i].state == KV_SLOT_LIVE) {
            uint32_t idx = (uint32_t)(g_kv_table[i].hash & (uint64_t)NOBLE_KV_SLOT_MASK);
            for (uint32_t p = 0u; p < NOBLE_KV_SLOTS; p++) {
                uint32_t slot = (idx + p) & NOBLE_KV_SLOT_MASK;
                if (g_kv_rehash_tmp[slot].state == KV_SLOT_EMPTY) {
                    g_kv_rehash_tmp[slot] = g_kv_table[i];
                    break;
                }
            }
        }
    }
    resp_memcpy(g_kv_table, g_kv_rehash_tmp, sizeof(g_kv_table));
    g_tombstones = 0u;
    g_stats.table_rehashes++;
}

static int kv_slab_alloc(uint32_t need, uint32_t *out_off) {
    if (need > NOBLE_KV_SEMISPACE_BYTES) {
        return 0;
    }
    if (need > NOBLE_KV_SEMISPACE_BYTES - g_slab_used) {
        kv_compact_semispace();
        if (need > NOBLE_KV_SEMISPACE_BYTES - g_slab_used) {
            return 0;
        }
    }
    *out_off = g_slab_used;
    g_slab_used += need;
    return 1;
}

static int kv_find_slot(const uint8_t *key, size_t key_len, uint64_t hash, uint32_t *out_slot) {
    const uint8_t *slab = g_kv_slabs[g_active_space];
    uint32_t start = (uint32_t)(hash & (uint64_t)NOBLE_KV_SLOT_MASK);
    for (uint32_t probe = 0u; probe < NOBLE_KV_SLOTS; probe++) {
        uint32_t idx = (start + probe) & NOBLE_KV_SLOT_MASK;
        uint8_t st = g_kv_table[idx].state;
        if (st == KV_SLOT_EMPTY) {
            return 0;
        }
        if (st == KV_SLOT_LIVE &&
            g_kv_table[idx].hash == hash &&
            (size_t)g_kv_table[idx].key_len == key_len &&
            kv_key_eq(slab + g_kv_table[idx].key_off, key, key_len)) {
            *out_slot = idx;
            return 1;
        }
    }
    return 0;
}

/* Returns 1 on success, 0 on OOM / table full. */
static int kv_set(const uint8_t *key, size_t key_len, const uint8_t *val, size_t val_len) {
    if (key_len > NOBLE_KV_SEMISPACE_BYTES || val_len > NOBLE_KV_SEMISPACE_BYTES) {
        return 0;
    }
    if ((uint64_t)key_len + (uint64_t)val_len > (uint64_t)NOBLE_KV_SEMISPACE_BYTES) {
        return 0;
    }

    if ((g_live_keys + g_tombstones) >= ((NOBLE_KV_SLOTS * 3u) / 4u) && g_tombstones > 0u) {
        kv_rehash_purge_tombstones();
    }

    uint64_t hash = kv_fnv1a_64(key, key_len);
    uint32_t start = (uint32_t)(hash & (uint64_t)NOBLE_KV_SLOT_MASK);
    uint32_t first_tomb = NOBLE_KV_SLOTS;
    uint32_t target_slot = NOBLE_KV_SLOTS;
    int found = 0;

    for (uint32_t probe = 0u; probe < NOBLE_KV_SLOTS; probe++) {
        uint32_t idx = (start + probe) & NOBLE_KV_SLOT_MASK;
        uint8_t st = g_kv_table[idx].state;
        if (st == KV_SLOT_EMPTY) {
            target_slot = (first_tomb != NOBLE_KV_SLOTS) ? first_tomb : idx;
            break;
        }
        if (st == KV_SLOT_TOMBSTONE) {
            if (first_tomb == NOBLE_KV_SLOTS) {
                first_tomb = idx;
            }
            continue;
        }
        if (g_kv_table[idx].hash == hash &&
            (size_t)g_kv_table[idx].key_len == key_len &&
            kv_key_eq(g_kv_slabs[g_active_space] + g_kv_table[idx].key_off, key, key_len)) {
            target_slot = idx;
            found = 1;
            break;
        }
    }

    if (found) {
        /* Fast path: overwrite in place if new value fits existing capacity. */
        if ((uint32_t)val_len <= g_kv_table[target_slot].val_cap) {
            resp_memcpy(g_kv_slabs[g_active_space] + g_kv_table[target_slot].val_off, val, val_len);
            g_kv_table[target_slot].val_len = (uint32_t)val_len;
            return 1;
        }
        /* Reclaim old value space during compaction if needed by zeroing old val_len first
         * (key stays live & valid in slab; compaction skips old value bytes cleanly). */
        uint32_t saved_val_off = g_kv_table[target_slot].val_off;
        uint32_t saved_val_len = g_kv_table[target_slot].val_len;
        uint32_t saved_val_cap = g_kv_table[target_slot].val_cap;
        g_kv_table[target_slot].val_len = 0u;
        g_kv_table[target_slot].val_cap = 0u;

        uint32_t new_voff = 0u;
        if (!kv_slab_alloc((uint32_t)val_len, &new_voff)) {
            /* Note: if compaction ran, old value was dropped only on OOM; restore safely only
             * if compaction did not run. Because val_len > available free space even after
             * full compaction, restore old metadata only when unchanged. */
            if (g_kv_table[target_slot].val_off == saved_val_off) {
                g_kv_table[target_slot].val_len = saved_val_len;
                g_kv_table[target_slot].val_cap = saved_val_cap;
            }
            return 0;
        }
        resp_memcpy(g_kv_slabs[g_active_space] + new_voff, val, val_len);
        g_kv_table[target_slot].val_off = new_voff;
        g_kv_table[target_slot].val_len = (uint32_t)val_len;
        g_kv_table[target_slot].val_cap = (uint32_t)val_len;
        return 1;
    }

    if (target_slot == NOBLE_KV_SLOTS) {
        if (first_tomb != NOBLE_KV_SLOTS) {
            target_slot = first_tomb;
        } else {
            return 0;
        }
    }
    /* Keep at least 1 empty slot so linear probing always terminates cleanly. */
    if (g_live_keys >= NOBLE_KV_SLOTS - 1u) {
        return 0;
    }

    uint32_t total_need = (uint32_t)key_len + (uint32_t)val_len;
    uint32_t base_off = 0u;
    if (!kv_slab_alloc(total_need, &base_off)) {
        return 0;
    }

    uint8_t *slab = g_kv_slabs[g_active_space];
    resp_memcpy(slab + base_off, key, key_len);
    resp_memcpy(slab + base_off + (uint32_t)key_len, val, val_len);

    if (g_kv_table[target_slot].state == KV_SLOT_TOMBSTONE && g_tombstones > 0u) {
        g_tombstones--;
    }
    g_kv_table[target_slot].hash = hash;
    g_kv_table[target_slot].key_off = base_off;
    g_kv_table[target_slot].key_len = (uint32_t)key_len;
    g_kv_table[target_slot].val_off = base_off + (uint32_t)key_len;
    g_kv_table[target_slot].val_len = (uint32_t)val_len;
    g_kv_table[target_slot].val_cap = (uint32_t)val_len;
    g_kv_table[target_slot].state = KV_SLOT_LIVE;

    g_live_keys++;
    g_stats.live_keys = (uint64_t)g_live_keys;
    return 1;
}

static int kv_get(const uint8_t *key, size_t key_len, const uint8_t **out_val, size_t *out_len) {
    uint64_t hash = kv_fnv1a_64(key, key_len);
    uint32_t slot = 0u;
    if (!kv_find_slot(key, key_len, hash, &slot)) {
        return 0;
    }
    *out_val = g_kv_slabs[g_active_space] + g_kv_table[slot].val_off;
    *out_len = (size_t)g_kv_table[slot].val_len;
    return 1;
}

static int kv_del(const uint8_t *key, size_t key_len) {
    uint64_t hash = kv_fnv1a_64(key, key_len);
    uint32_t slot = 0u;
    if (!kv_find_slot(key, key_len, hash, &slot)) {
        return 0;
    }
    g_kv_table[slot].state = KV_SLOT_TOMBSTONE;
    g_kv_table[slot].key_len = 0u;
    g_kv_table[slot].val_len = 0u;
    g_kv_table[slot].val_cap = 0u;
    if (g_live_keys > 0u) {
        g_live_keys--;
    }
    g_tombstones++;
    g_stats.live_keys = (uint64_t)g_live_keys;
    return 1;
}
#endif

/* ============================================================================
 * RESP2 Wire Writers (zero libc, strict bounds checking)
 * ============================================================================ */
typedef struct {
    uint8_t *buf;
    size_t   cap;
    size_t   len;
} resp_writer_t;

static int rw_write_raw(resp_writer_t *w, const void *src, size_t n) {
    if (n > w->cap - w->len) {
        return 0;
    }
    resp_memcpy(w->buf + w->len, src, n);
    w->len += n;
    return 1;
}

static int rw_write_cstr(resp_writer_t *w, const char *s) {
    return rw_write_raw(w, s, resp_cstr_len(s));
}

#ifdef NOBLE_VERIFIED_REPLY_FORMAT
#define RESP_FMT_KIND_RAW_U64    0LL
#define RESP_FMT_KIND_BULK_HDR   1LL
#define RESP_FMT_KIND_INT_REPLY  2LL
#define RESP_FMT_KIND_ARRAY_HDR  3LL
#define RESP_FMT_KIND_FIXED_OK   4LL
#define RESP_FMT_KIND_FIXED_PONG 5LL
#define RESP_FMT_KIND_FIXED_NIL  6LL

__attribute__((noinline))
static int rw_write_verified_fmt(resp_writer_t *w, int64_t kind, uint64_t val) {
    if (g_reply_fmt_fn == (noble_resp_reply_fmt_fn)0) {
        return 0;
    }
    size_t avail = w->cap - w->len;
    int64_t cap_arg = (avail > 32u) ? 32LL : (int64_t)avail;
    int64_t n = g_reply_fmt_fn(g_reply_fmt_scratch, cap_arg, kind, val);
    g_stats.verified_reply_fmt_calls++;
    if (n <= 0 || n > cap_arg) {
        return 0;
    }
    return rw_write_raw(w, g_reply_fmt_scratch, (size_t)n);
}

static int rw_write_u64(resp_writer_t *w, uint64_t v) {
    return rw_write_verified_fmt(w, RESP_FMT_KIND_RAW_U64, v);
}

__attribute__((noinline))
static int rw_write_bulk(resp_writer_t *w, const uint8_t *data, size_t len) {
    size_t saved = w->len;
    if (!rw_write_verified_fmt(w, RESP_FMT_KIND_BULK_HDR, (uint64_t)len) ||
        (len > 0u && !rw_write_raw(w, data, len)) ||
        !rw_write_raw(w, "\r\n", 2u)) {
        w->len = saved;
        return 0;
    }
    return 1;
}

static int rw_write_nil(resp_writer_t *w) {
    return rw_write_verified_fmt(w, RESP_FMT_KIND_FIXED_NIL, 0ULL);
}

static int rw_write_int(resp_writer_t *w, uint64_t v) {
    return rw_write_verified_fmt(w, RESP_FMT_KIND_INT_REPLY, v);
}

static int rw_write_array_hdr(resp_writer_t *w, uint64_t nkeys) {
    return rw_write_verified_fmt(w, RESP_FMT_KIND_ARRAY_HDR, nkeys);
}

static int rw_write_ok(resp_writer_t *w) {
    return rw_write_verified_fmt(w, RESP_FMT_KIND_FIXED_OK, 0ULL);
}

static int rw_write_pong(resp_writer_t *w) {
    return rw_write_verified_fmt(w, RESP_FMT_KIND_FIXED_PONG, 0ULL);
}
#else
static int rw_write_u64(resp_writer_t *w, uint64_t v) {
    uint8_t tmp[24];
    size_t n = resp_fmt_u64(tmp, v);
    return rw_write_raw(w, tmp, n);
}

static size_t resp_bulk_wire_len(size_t payload_len) {
    return 1u + resp_u64_digits((uint64_t)payload_len) + 2u + payload_len + 2u;
}

static int rw_write_bulk(resp_writer_t *w, const uint8_t *data, size_t len) {
    size_t needed = resp_bulk_wire_len(len);
    if (needed > w->cap - w->len) {
        return 0;
    }
    w->buf[w->len++] = (uint8_t)'$';
    w->len += resp_fmt_u64(w->buf + w->len, (uint64_t)len);
    w->buf[w->len++] = (uint8_t)'\r';
    w->buf[w->len++] = (uint8_t)'\n';
    if (len > 0u) {
        resp_memcpy(w->buf + w->len, data, len);
        w->len += len;
    }
    w->buf[w->len++] = (uint8_t)'\r';
    w->buf[w->len++] = (uint8_t)'\n';
    return 1;
}

static int rw_write_nil(resp_writer_t *w) {
    return rw_write_raw(w, "$-1\r\n", 5u);
}

static int rw_write_int(resp_writer_t *w, uint64_t v) {
    size_t needed = 1u + resp_u64_digits(v) + 2u;
    if (needed > w->cap - w->len) {
        return 0;
    }
    w->buf[w->len++] = (uint8_t)':';
    w->len += resp_fmt_u64(w->buf + w->len, v);
    w->buf[w->len++] = (uint8_t)'\r';
    w->buf[w->len++] = (uint8_t)'\n';
    return 1;
}
#endif

__attribute__((cold))
static size_t build_info_payload(uint8_t *out, size_t cap) {
    resp_writer_t w;
    w.buf = out;
    w.cap = cap;
    w.len = 0u;

    (void)rw_write_cstr(&w, "# Noble Unikernel\r\n");
    (void)rw_write_cstr(&w, "noble_unikernel:pvh_x86_64\r\n");
    if (g_is_verified_indexer) {
        (void)rw_write_cstr(&w, "verified_kernel:nanoda_avx512_resp_index_lf\r\n");
        (void)rw_write_cstr(&w, "transport:");
        (void)rw_write_cstr(&w, g_transport_name ? g_transport_name : "unknown");
        (void)rw_write_cstr(&w, "\r\nindex_calls:");
        (void)rw_write_u64(&w, g_stats.index_calls);
        (void)rw_write_cstr(&w, "\r\nindex_lf_found:");
        (void)rw_write_u64(&w, g_stats.index_lf_found);
        (void)rw_write_cstr(&w, "\r\nindex_precond_rejects:");
        (void)rw_write_u64(&w, g_stats.index_precond_rejects);
        if (g_fnv1a_fn != (noble_fnv1a_hash_fn)0) {
            (void)rw_write_cstr(&w, "\r\nfnv1a_calls:");
            (void)rw_write_u64(&w, g_stats.fnv1a_calls);
            (void)rw_write_cstr(&w, "\r\nfnv1a_precond_rejects:");
            (void)rw_write_u64(&w, g_stats.fnv1a_precond_rejects);
        }
        if (g_bytes_eq_fn != (noble_bytes_eq_fn)0) {
            (void)rw_write_cstr(&w, "\r\nmemeq_calls:");
            (void)rw_write_u64(&w, g_stats.memeq_calls);
            (void)rw_write_cstr(&w, "\r\nmemeq_precond_rejects:");
            (void)rw_write_u64(&w, g_stats.memeq_precond_rejects);
        }
        if (g_cksum_counter_fn != (noble_u64_counter_fn)0) {
            (void)rw_write_cstr(&w, "\r\ncksum_calls:");
            (void)rw_write_u64(&w, g_cksum_counter_fn());
        }
        if (g_fnv1a_fn != (noble_fnv1a_hash_fn)0 &&
            g_bytes_eq_fn != (noble_bytes_eq_fn)0 &&
            g_cksum_counter_fn != (noble_u64_counter_fn)0) {
            uint32_t vcount = (g_verified_kernels_count >= 4u) ? g_verified_kernels_count : 4u;
            (void)rw_write_cstr(&w, "\r\nverified_kernels_count:");
            (void)rw_write_u64(&w, (uint64_t)vcount);
            (void)rw_write_cstr(&w, "\r\nverified_kernels:resp_index_lf_avx512,fnv1a_hash_u8,bytes_eq_avx512,rfc1071_cksum_u8");
            if (vcount >= 6u) {
                (void)rw_write_cstr(&w, ",virtio_rx_consume_validate,virtio_rx_recycle_avail");
            }
#ifdef NOBLE_VERIFIED_VIRTIO_TX
            if (vcount >= 9u) {
                (void)rw_write_cstr(&w, ",virtio_tx_reclaim_used,virtio_tx_submit_avail");
            }
#endif
            if (vcount >= 7u) {
                (void)rw_write_cstr(&w, ",resp_cmd_router");
                (void)rw_write_cstr(&w, "\r\nnoble_verified_kernels:");
                (void)rw_write_u64(&w, (uint64_t)vcount);
            }
        }
        if (g_cmd_router_fn != (noble_resp_cmd_router_fn)0) {
            (void)rw_write_cstr(&w, "\r\nnoble_verified_cmd_router_calls:");
            (void)rw_write_u64(&w, g_stats.verified_cmd_router_calls);
        }
#ifdef NOBLE_VERIFIED_VIRTIO_TX
        if (g_tx_reclaim_counter_fn != (noble_u64_counter_fn)0) {
            (void)rw_write_cstr(&w, "\r\nnoble_verified_tx_reclaim_calls:");
            (void)rw_write_u64(&w, g_tx_reclaim_counter_fn());
        }
        if (g_tx_submit_counter_fn != (noble_u64_counter_fn)0) {
            (void)rw_write_cstr(&w, "\r\nnoble_verified_tx_submit_calls:");
            (void)rw_write_u64(&w, g_tx_submit_counter_fn());
        }
#endif
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
        if (g_tcp_arp_tx_counter_fn != (noble_u64_counter_fn)0) {
            (void)rw_write_cstr(&w, "\r\nnoble_nssa_tcp_arp_tx_calls:");
            (void)rw_write_u64(&w, g_tcp_arp_tx_counter_fn());
        }
#endif
        if (g_k1_fn != (noble_k1_scan_fn)0) {
            (void)rw_write_cstr(&w, "\r\nk1_calls:");
            (void)rw_write_u64(&w, g_stats.k1_calls);
            (void)rw_write_cstr(&w, "\r\nk1_ctrl_bytes:");
            (void)rw_write_u64(&w, g_stats.k1_ctrl_bytes);
        }
    } else {
        (void)rw_write_cstr(&w, "verified_kernel:nanoda_avx512_k1\r\n");
        (void)rw_write_cstr(&w, "transport:");
        (void)rw_write_cstr(&w, g_transport_name ? g_transport_name : "unknown");
        (void)rw_write_cstr(&w, "\r\nk1_calls:");
        (void)rw_write_u64(&w, g_stats.k1_calls);
        (void)rw_write_cstr(&w, "\r\nk1_ctrl_bytes:");
        (void)rw_write_u64(&w, g_stats.k1_ctrl_bytes);
        (void)rw_write_cstr(&w, "\r\nnoble_verified_k1_calls:");
        (void)rw_write_u64(&w, g_stats.k1_calls);
        (void)rw_write_cstr(&w, "\r\nnoble_verified_ctrl_bytes:");
        (void)rw_write_u64(&w, g_stats.k1_ctrl_bytes);
        (void)rw_write_cstr(&w, "\r\nk1_fast_skips:");
        (void)rw_write_u64(&w, g_stats.k1_fast_skips);
        (void)rw_write_cstr(&w, "\r\nk1_precond_rejects:");
        (void)rw_write_u64(&w, g_stats.k1_precond_rejects);
    }
    (void)rw_write_cstr(&w, "\r\nnoble_verified_rx_bytes:");
    (void)rw_write_u64(&w, (g_verified_rx_bytes > 0ULL) ? g_verified_rx_bytes : g_stats.rx_bytes);
    (void)rw_write_cstr(&w, "\r\ncmds_served:");
    (void)rw_write_u64(&w, g_stats.cmds_served);
    (void)rw_write_cstr(&w, "\r\nlive_keys:");
    (void)rw_write_u64(&w, g_stats.live_keys);
    (void)rw_write_cstr(&w, "\r\n");
    return w.len;
}

/* ============================================================================
 * Load-Bearing Offset-Array RESP2 Frame Parser (ZERO C '\n' Scanning!)
 * Every single line/command boundary comes strictly from Noble's g_lf_offsets[].
 * Returns: 1 = complete frame parsed, 0 = incomplete (need more bytes), -1 = protocol error
 * ============================================================================ */
typedef struct {
    const uint8_t *buf;
    size_t         len;
    size_t         base_off;
    size_t         lf_cnt;
    size_t         lf_idx;
    int            truncated;
} resp_lf_cursor_t;

static void resp_lf_cursor_init(resp_lf_cursor_t *c, const uint8_t *buf, size_t len) {
    c->buf = buf;
    c->len = len;
    c->base_off = 0u;
    c->lf_cnt = 0u;
    c->lf_idx = 0u;
    c->truncated = 0;
    if (len == 0u) {
        return;
    }
    size_t cnt = 0u;
    if (noble_invoke_verified_resp_index(buf, len, g_lf_offsets, NOBLE_RESP_MAX_OFFSETS, &cnt)) {
        c->lf_cnt = cnt;
        c->truncated = (cnt == NOBLE_RESP_MAX_OFFSETS);
    }
}

static int resp_lf_cursor_next(resp_lf_cursor_t *c, size_t min_pos, size_t *out_lf) {
    for (;;) {
        while (c->lf_idx < c->lf_cnt) {
            size_t abs_pos = c->base_off + (size_t)g_lf_offsets[c->lf_idx];
            c->lf_idx++;
            if (abs_pos >= min_pos && abs_pos < c->len) {
                *out_lf = abs_pos;
                return 1;
            }
        }
        if (!c->truncated) {
            return 0;
        }
        size_t next_base = min_pos;
        if (c->lf_cnt > 0u) {
            size_t after_last = c->base_off + (size_t)g_lf_offsets[c->lf_cnt - 1u] + 1u;
            if (after_last > next_base) {
                next_base = after_last;
            }
        }
        if (next_base >= c->len) {
            c->truncated = 0;
            return 0;
        }
        size_t cnt = 0u;
        if (!noble_invoke_verified_resp_index(
                c->buf + next_base,
                c->len - next_base,
                g_lf_offsets,
                NOBLE_RESP_MAX_OFFSETS,
                &cnt)) {
            c->truncated = 0;
            return 0;
        }
        c->base_off = next_base;
        c->lf_cnt = cnt;
        c->lf_idx = 0u;
        c->truncated = (cnt == NOBLE_RESP_MAX_OFFSETS);
        if (cnt == 0u) {
            return 0;
        }
    }
}

static int resp_parse_dec_u64(const uint8_t *buf, size_t start, size_t end, uint64_t *out_val) {
    if (start >= end) {
        return 0;
    }
    uint64_t v = 0ULL;
    for (size_t i = start; i < end; i++) {
        uint8_t c = buf[i];
        if (c < (uint8_t)'0' || c > (uint8_t)'9') {
            return 0;
        }
        uint64_t d = (uint64_t)(c - (uint8_t)'0');
        if (v > (UINT64_MAX - d) / 10ULL) {
            return 0;
        }
        v = v * 10ULL + d;
    }
    *out_val = v;
    return 1;
}

static int resp_parse_frame_indexed(
    resp_lf_cursor_t *lfc,
    size_t start_pos,
    size_t *out_consumed,
    uint32_t *out_argc) {
    const uint8_t *buf = lfc->buf;
    size_t len = lfc->len;
    if (start_pos >= len) {
        return 0;
    }

    if (buf[start_pos] == (uint8_t)'*') {
        size_t lf_pos = 0u;
        if (!resp_lf_cursor_next(lfc, start_pos + 1u, &lf_pos)) {
            if (len - start_pos >= 64u) {
                return -1;
            }
            return 0;
        }
        if (lf_pos < start_pos + 2u || buf[lf_pos - 1u] != (uint8_t)'\r') {
            return -1;
        }
        size_t cr = lf_pos - 1u;
        /* Handle null array *-1\r\n cleanly as empty no-op frame */
        if (cr == start_pos + 3u &&
            buf[start_pos + 1u] == (uint8_t)'-' &&
            buf[start_pos + 2u] == (uint8_t)'1') {
            *out_consumed = (lf_pos + 1u) - start_pos;
            *out_argc = 0u;
            return 1;
        }
        uint64_t argc64 = 0ULL;
        if (!resp_parse_dec_u64(buf, start_pos + 1u, cr, &argc64)) {
            return -1;
        }
        if (argc64 > (uint64_t)NOBLE_RESP_MAX_ARGS) {
            return -1;
        }
        uint32_t argc = (uint32_t)argc64;
        size_t pos = lf_pos + 1u;

        for (uint32_t i = 0u; i < argc; i++) {
            if (pos >= len) {
                return 0;
            }
            if (buf[pos] != (uint8_t)'$') {
                return -1;
            }
            size_t blf_pos = 0u;
            if (!resp_lf_cursor_next(lfc, pos + 1u, &blf_pos)) {
                if (len - pos >= 64u) {
                    return -1;
                }
                return 0;
            }
            if (blf_pos < pos + 2u || buf[blf_pos - 1u] != (uint8_t)'\r') {
                return -1;
            }
            size_t bcr = blf_pos - 1u;
            uint64_t blen64 = 0ULL;
            if (!resp_parse_dec_u64(buf, pos + 1u, bcr, &blen64)) {
                return -1;
            }
            if (blen64 > (uint64_t)NOBLE_RESP_MAX_BULK_LEN) {
                return -1;
            }
            size_t blen = (size_t)blen64;
            size_t data_start = blf_pos + 1u;
            if (data_start > len || blen + 2u > len - data_start) {
                return 0;
            }
            if (buf[data_start + blen] != (uint8_t)'\r' ||
                buf[data_start + blen + 1u] != (uint8_t)'\n') {
                return -1;
            }
            g_parsed_args[i].ptr = buf + data_start;
            g_parsed_args[i].len = blen;
            pos = data_start + blen + 2u;
        }

        *out_consumed = pos - start_pos;
        *out_argc = argc;
        return 1;
    }

    /* Inline command fallback (e.g., `PING\r\n` from nc / telnet), strictly driven by g_lf_offsets! */
    size_t lf = 0u;
    if (!resp_lf_cursor_next(lfc, start_pos, &lf)) {
        if (len - start_pos >= NOBLE_RESP_CONN_RX_CAP) {
            return -1;
        }
        return 0;
    }

    size_t line_end = lf;
    if (line_end > start_pos && buf[line_end - 1u] == (uint8_t)'\r') {
        line_end--;
    }

    uint32_t argc = 0u;
    size_t pos = start_pos;
    while (pos < line_end) {
        while (pos < line_end && (buf[pos] == (uint8_t)' ' || buf[pos] == (uint8_t)'\t')) {
            pos++;
        }
        if (pos >= line_end) {
            break;
        }
        size_t tok_start = pos;
        while (pos < line_end && buf[pos] != (uint8_t)' ' && buf[pos] != (uint8_t)'\t') {
            pos++;
        }
        if (argc >= NOBLE_RESP_MAX_ARGS) {
            return -1;
        }
        g_parsed_args[argc].ptr = buf + tok_start;
        g_parsed_args[argc].len = pos - tok_start;
        argc++;
    }

    *out_consumed = (lf + 1u) - start_pos;
    *out_argc = argc;
    return 1;
}

/* ============================================================================
 * Command Execution Dispatcher
 * Returns: 1 = executed & reply written, 0 = tx_buf insufficient (defer frame)
 * ============================================================================ */
static int resp_dispatch_cmd(
    uint32_t argc,
    uint32_t routed_cmd_tag,
    resp_writer_t *w,
    int *out_close,
    int *out_shutdown) {
    if (argc == 0u) {
        return 1;
    }

    const noble_resp_arg_t *cmd = &g_parsed_args[0];
    size_t saved_tx_len = w->len;

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 1u) {
#else
    if (routed_cmd_tag == 1u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "PING"))) {
#endif
        int ok = 0;
        if (argc == 1u) {
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
            ok = rw_write_pong(w);
#else
            ok = rw_write_raw(w, "+PONG\r\n", 7u);
#endif
        } else {
            ok = rw_write_bulk(w, g_parsed_args[1].ptr, g_parsed_args[1].len);
        }
        if (!ok) {
            w->len = saved_tx_len;
            return 0;
        }
        g_stats.cmds_served++;
        return 1;
    }

    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "ECHO")) {
        int ok = 0;
        if (argc == 2u) {
            ok = rw_write_bulk(w, g_parsed_args[1].ptr, g_parsed_args[1].len);
        } else {
            ok = rw_write_cstr(w, "-ERR wrong number of arguments for 'echo' command\r\n");
        }
        if (!ok) {
            w->len = saved_tx_len;
            return 0;
        }
        g_stats.cmds_served++;
        return 1;
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 3u) {
#else
    if (routed_cmd_tag == 3u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "SET"))) {
#endif
        if (argc < 3u) {
            if (!rw_write_cstr(w, "-ERR wrong number of arguments for 'set' command\r\n")) {
                w->len = saved_tx_len;
                return 0;
            }
            g_stats.cmds_served++;
            return 1;
        }
        /* Ensure reply fits BEFORE mutating KV store. */
        if (w->cap - w->len < 32u) {
            return 0;
        }
        if (kv_set(g_parsed_args[1].ptr, g_parsed_args[1].len,
                   g_parsed_args[2].ptr, g_parsed_args[2].len)) {
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
            if (!rw_write_ok(w)) {
                w->len = saved_tx_len;
                return 0;
            }
#else
            (void)rw_write_raw(w, "+OK\r\n", 5u);
#endif
        } else {
            (void)rw_write_cstr(w, "-ERR OOM kv slab full\r\n");
        }
        g_stats.cmds_served++;
        return 1;
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 2u) {
#else
    if (routed_cmd_tag == 2u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "GET"))) {
#endif
        if (argc != 2u) {
            if (!rw_write_cstr(w, "-ERR wrong number of arguments for 'get' command\r\n")) {
                w->len = saved_tx_len;
                return 0;
            }
            g_stats.cmds_served++;
            return 1;
        }
        const uint8_t *val = (const uint8_t *)0;
        size_t vlen = 0u;
        int ok = 0;
        if (kv_get(g_parsed_args[1].ptr, g_parsed_args[1].len, &val, &vlen)) {
            ok = rw_write_bulk(w, val, vlen);
        } else {
            ok = rw_write_nil(w);
        }
        if (!ok) {
            w->len = saved_tx_len;
            return 0;
        }
        g_stats.cmds_served++;
        return 1;
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 4u) {
#else
    if (routed_cmd_tag == 4u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "DEL"))) {
#endif
        if (argc < 2u) {
            if (!rw_write_cstr(w, "-ERR wrong number of arguments for 'del' command\r\n")) {
                w->len = saved_tx_len;
                return 0;
            }
            g_stats.cmds_served++;
            return 1;
        }
        if (w->cap - w->len < 32u) {
            return 0;
        }
        uint64_t deleted = 0ULL;
        for (uint32_t i = 1u; i < argc; i++) {
            if (kv_del(g_parsed_args[i].ptr, g_parsed_args[i].len)) {
                deleted++;
            }
        }
        (void)rw_write_int(w, deleted);
        g_stats.cmds_served++;
        return 1;
    }

    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "MGET")) {
        if (argc < 2u) {
            if (!rw_write_cstr(w, "-ERR wrong number of arguments for 'mget' command\r\n")) {
                w->len = saved_tx_len;
                return 0;
            }
            g_stats.cmds_served++;
            return 1;
        }
        uint64_t nkeys = (uint64_t)(argc - 1u);
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
        if (!rw_write_array_hdr(w, nkeys)) {
            return 0;
        }
#else
        size_t hdr_need = 1u + resp_u64_digits(nkeys) + 2u;
        if (hdr_need > w->cap - w->len) {
            return 0;
        }
        w->buf[w->len++] = (uint8_t)'*';
        w->len += resp_fmt_u64(w->buf + w->len, nkeys);
        w->buf[w->len++] = (uint8_t)'\r';
        w->buf[w->len++] = (uint8_t)'\n';
#endif

        for (uint32_t i = 1u; i < argc; i++) {
            const uint8_t *val = (const uint8_t *)0;
            size_t vlen = 0u;
            int ok = 0;
            if (kv_get(g_parsed_args[i].ptr, g_parsed_args[i].len, &val, &vlen)) {
                ok = rw_write_bulk(w, val, vlen);
            } else {
                ok = rw_write_nil(w);
            }
            if (!ok) {
                w->len = saved_tx_len;
                return 0;
            }
        }
        g_stats.cmds_served++;
        return 1;
    }

    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "DBSIZE")) {
        if (!rw_write_int(w, (uint64_t)g_live_keys)) {
            w->len = saved_tx_len;
            return 0;
        }
        g_stats.cmds_served++;
        return 1;
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 5u) {
#else
    if (routed_cmd_tag == 5u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "INFO"))) {
#endif
        g_stats.cmds_served++;
        size_t info_len = build_info_payload(g_info_scratch, sizeof(g_info_scratch));
        if (!rw_write_bulk(w, g_info_scratch, info_len)) {
            g_stats.cmds_served--;
            w->len = saved_tx_len;
            return 0;
        }
        return 1;
    }

    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "QUIT")) {
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
        if (!rw_write_ok(w)) {
#else
        if (!rw_write_raw(w, "+OK\r\n", 5u)) {
#endif
            w->len = saved_tx_len;
            return 0;
        }
        g_stats.cmds_served++;
        if (out_close != (int *)0) {
            *out_close = 1;
        }
        return 1;
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 6u) {
#else
    if (routed_cmd_tag == 6u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "SHUTDOWN"))) {
#endif
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
        if (!rw_write_ok(w)) {
#else
        if (!rw_write_raw(w, "+OK\r\n", 5u)) {
#endif
            w->len = saved_tx_len;
            return 0;
        }
        g_stats.cmds_served++;
        if (out_shutdown != (int *)0) {
            *out_shutdown = 1;
        }
        return 1;
    }

    if (!rw_write_cstr(w, "-ERR unknown command\r\n")) {
        w->len = saved_tx_len;
        return 0;
    }
    g_stats.cmds_served++;
    return 1;
}

/* ============================================================================
 * Public API Implementation
 * ============================================================================ */
void noble_resp_engine_init(
    noble_resp_index_fn resp_index_fn,
    noble_k1_scan_fn k1_opt_fn,
    int is_verified_indexer) {
    resp_memset(g_conns, 0u, sizeof(g_conns));
#ifdef NOBLE_OS_MODE
    resp_memset(g_os_kv_tbl, 0u, sizeof(g_os_kv_tbl));
    resp_memset(g_os_kv_long, 0u, sizeof(g_os_kv_long));
    g_os_kv_long_live = 0u;
    g_live_keys = 0u;
#elif defined(NOBLE_VERIFIED_KV_SLAB)
    resp_memset(g_kv_slab_state, 0u, sizeof(g_kv_slab_state));
    g_live_keys = 0u;
    g_kv_slab_fn = (noble_pvh_kv_slab_fn)0;
#else
    resp_memset(g_kv_table, 0u, sizeof(g_kv_table));
    g_active_space = 0u;
    g_slab_used = 0u;
    g_live_keys = 0u;
    g_tombstones = 0u;
#endif
    g_k1_out_stats[0] = 0;
    g_k1_out_stats[1] = 0;
    g_resp_index_fn = resp_index_fn;
    g_k1_fn = k1_opt_fn;
    g_fnv1a_fn = (noble_fnv1a_hash_fn)0;
    g_bytes_eq_fn = (noble_bytes_eq_fn)0;
    g_cksum_counter_fn = (noble_u64_counter_fn)0;
#ifdef NOBLE_VERIFIED_VIRTIO_TX
    g_tx_reclaim_counter_fn = (noble_u64_counter_fn)0;
    g_tx_submit_counter_fn = (noble_u64_counter_fn)0;
#endif
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
    g_tcp_arp_tx_counter_fn = (noble_u64_counter_fn)0;
#endif
    g_cmd_router_fn = (noble_resp_cmd_router_fn)0;
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
    g_reply_fmt_fn = (noble_resp_reply_fmt_fn)0;
#endif
    g_verified_rx_bytes = 0ULL;
    g_verified_kernels_count = 0u;
    g_is_verified_indexer = is_verified_indexer ? 1 : 0;
    resp_memset(&g_stats, 0u, sizeof(g_stats));
}

void noble_resp_register_kv_kernels(
    noble_fnv1a_hash_fn fnv1a_fn,
    noble_bytes_eq_fn bytes_eq_fn) {
    g_fnv1a_fn = fnv1a_fn;
    g_bytes_eq_fn = bytes_eq_fn;
}

void noble_resp_set_cksum_counter_fn(noble_u64_counter_fn fn) {
    g_cksum_counter_fn = fn;
}

void noble_resp_set_tx_counter_fns(
    noble_u64_counter_fn tx_reclaim_fn,
    noble_u64_counter_fn tx_submit_fn) {
#ifdef NOBLE_VERIFIED_VIRTIO_TX
    g_tx_reclaim_counter_fn = tx_reclaim_fn;
    g_tx_submit_counter_fn = tx_submit_fn;
#else
    (void)tx_reclaim_fn;
    (void)tx_submit_fn;
#endif
}

void noble_resp_set_verified_kernels_count(uint32_t count) {
    g_verified_kernels_count = count;
}

void noble_resp_register_cmd_router(noble_resp_cmd_router_fn router_fn, uint64_t verified_rx_bytes) {
    g_cmd_router_fn = router_fn;
    g_verified_rx_bytes = verified_rx_bytes;
}

#ifdef NOBLE_VERIFIED_REPLY_FORMAT
void noble_resp_register_reply_formatter(noble_resp_reply_fmt_fn fmt_fn) {
    g_reply_fmt_fn = fmt_fn;
}
#endif

#ifdef NOBLE_VERIFIED_KV_SLAB
void noble_resp_register_kv_slab(noble_pvh_kv_slab_fn slab_fn) {
    g_kv_slab_fn = slab_fn;
    if (g_kv_slab_fn != (noble_pvh_kv_slab_fn)0) {
        uint64_t io[8];
        resp_memset(io, 0u, sizeof(io));
        (void)g_kv_slab_fn(
            g_kv_slab_state,
            (uint8_t *)io,
            PVH_KV_OP_INIT,
            (int64_t)NOBLE_KV_SEMISPACE_BYTES);
        g_stats.verified_kv_slab_calls++;
        kv_slab_sync_stats();
    }
}
#endif

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
void noble_resp_set_tcp_arp_tx_counter_fn(noble_u64_counter_fn fn) {
    g_tcp_arp_tx_counter_fn = fn;
}
#endif

void noble_resp_set_transport(const char *transport_name) {
    g_transport_name = (transport_name != (const char *)0) ? transport_name : "unknown";
}

void noble_resp_on_close(uint32_t conn_id) {
    if (conn_id >= NOBLE_RESP_MAX_CONNS) {
        return;
    }
    g_conns[conn_id].rx_len = 0u;
    g_conns[conn_id].deferred_parse = 0u;
}

void noble_resp_get_stats(noble_resp_stats_t *out_stats) {
    if (out_stats != (noble_resp_stats_t *)0) {
        resp_memcpy(out_stats, &g_stats, sizeof(g_stats));
    }
}

size_t noble_resp_on_rx(
    uint32_t conn_id,
    const uint8_t *rx_buf,
    size_t rx_len,
    uint8_t *tx_buf,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown) {
    if (out_close != (int *)0) {
        *out_close = 0;
    }
    if (out_shutdown != (int *)0) {
        *out_shutdown = 0;
    }
    if (conn_id >= NOBLE_RESP_MAX_CONNS) {
        if (out_close != (int *)0) {
            *out_close = 1;
        }
        return 0u;
    }

    noble_resp_conn_t *conn = &g_conns[conn_id];
    resp_writer_t writer;
    writer.buf = tx_buf;
    writer.cap = tx_cap;
    writer.len = 0u;

    size_t rx_off = 0u;
    int close_req = 0;
    int shutdown_req = 0;

    while (rx_off < rx_len || (conn->deferred_parse != 0u && conn->rx_len > 0u)) {
        size_t space = NOBLE_RESP_CONN_RX_CAP - conn->rx_len;
        int k1_ran = 0;
        int64_t ctrl_stat = -1;

        if (rx_off < rx_len && rx_buf != (const uint8_t *)0) {
            if (space == 0u) {
                (void)rw_write_cstr(&writer, "-ERR frame too large\r\n");
                conn->rx_len = 0u;
                conn->deferred_parse = 0u;
                close_req = 1;
                break;
            }
            size_t take = rx_len - rx_off;
            if (take > space) {
                take = space;
            }
            size_t old_len = conn->rx_len;
            resp_memcpy(conn->rx_buf + old_len, rx_buf + rx_off, take);
            conn->rx_len = old_len + take;
            rx_off += take;
            g_stats.rx_bytes += (uint64_t)take;

            /* Optional K1 structural scanner telemetry (HW-53 compatibility mode). */
            if (g_k1_fn != (noble_k1_scan_fn)0) {
                k1_ran = noble_invoke_verified_k1(conn->rx_buf + old_len, take, &ctrl_stat);
            }
        }

        /* Verified fast-path skip (when optional K1 proved 0 structural/CRLF bytes in new chunk). */
        if (conn->deferred_parse == 0u && k1_ran && ctrl_stat == 0) {
            g_stats.k1_fast_skips++;
            if (conn->rx_len >= NOBLE_RESP_CONN_RX_CAP) {
                (void)rw_write_cstr(&writer, "-ERR frame too large\r\n");
                conn->rx_len = 0u;
                close_req = 1;
                break;
            }
            continue;
        }

        conn->deferred_parse = 0u;
        size_t cursor = 0u;
        int tx_full_pause = 0;

        /* Load-bearing Noble AVX-512BW LF delimiter indexer populates g_lf_offsets[] */
        resp_lf_cursor_t lfc;
        resp_lf_cursor_init(&lfc, conn->rx_buf, conn->rx_len);

        while (cursor < conn->rx_len) {
            size_t consumed = 0u;
            uint32_t argc = 0u;
            int pr = resp_parse_frame_indexed(&lfc, cursor, &consumed, &argc);
            if (pr == 0) {
                break; /* Incomplete frame: retain tail bytes in conn->rx_buf */
            }
            if (pr < 0) {
                (void)rw_write_cstr(&writer, "-ERR protocol error\r\n");
                cursor = conn->rx_len;
                close_req = 1;
                break;
            }

            uint32_t routed_cmd_tag = 0u;
#ifdef NOBLE_VERIFIED_CMD_ROUTER
            if (g_cmd_router_fn != (noble_resp_cmd_router_fn)0) {
                int is_array_frame = (conn->rx_buf[cursor] == (uint8_t)'*') ? 1 : 0;
                if (is_array_frame) {
                    routed_cmd_tag = noble_invoke_verified_cmd_router(conn->rx_buf + cursor, consumed);
                }
                /* Multi-arg PING, inline PING, and multi-key DEL still route strictly
                 * through the verified resp_cmd_router (ZERO C fallback for the 6 commands). */
                if (routed_cmd_tag == 0u && argc > 0u) {
                    const noble_resp_arg_t *c0 = &g_parsed_args[0];
                    if (c0->len == 4u && (argc == 2u || !is_array_frame)) {
                        uint8_t hdr14[14] = {
                            '*', '1', '\r', '\n', '$', '4', '\r', '\n',
                            c0->ptr[0], c0->ptr[1], c0->ptr[2], c0->ptr[3], '\r', '\n'
                        };
                        routed_cmd_tag = noble_invoke_verified_cmd_router(hdr14, 14u);
                    } else if (c0->len == 3u && argc > 2u) {
                        uint8_t hdr13[13] = {
                            '*', '2', '\r', '\n', '$', '3', '\r', '\n',
                            c0->ptr[0], c0->ptr[1], c0->ptr[2], '\r', '\n'
                        };
                        routed_cmd_tag = noble_invoke_verified_cmd_router(hdr13, 13u);
                    }
                }
            }
#else
            if (g_cmd_router_fn != (noble_resp_cmd_router_fn)0 &&
                conn->rx_buf[cursor] == (uint8_t)'*') {
                routed_cmd_tag = noble_invoke_verified_cmd_router(conn->rx_buf + cursor, consumed);
            }
#endif

            int c_close = 0;
            int c_shut = 0;
            if (!resp_dispatch_cmd(argc, routed_cmd_tag, &writer, &c_close, &c_shut)) {
                if (writer.len == 0u) {
                    /* Single reply exceeds entire tx_cap: fail closed cleanly */
                    (void)rw_write_cstr(&writer, "-ERR reply too large\r\n");
                    cursor += consumed;
                    close_req = 1;
                    break;
                }
                conn->deferred_parse = 1u;
                tx_full_pause = 1;
                break;
            }

            cursor += consumed;
            if (c_shut) {
                shutdown_req = 1;
                break;
            }
            if (c_close) {
                close_req = 1;
                break;
            }
        }

        if (cursor > 0u) {
            size_t rem = conn->rx_len - cursor;
            if (rem > 0u) {
                resp_memmove(conn->rx_buf, conn->rx_buf + cursor, rem);
            }
            conn->rx_len = rem;
        }

        if (close_req || shutdown_req || tx_full_pause) {
            break;
        }
    }

    if (close_req && out_close != (int *)0) {
        *out_close = 1;
    }
    if (shutdown_req && out_shutdown != (int *)0) {
        *out_shutdown = 1;
    }
    return writer.len;
}
"##;

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;

    fn find_clang() -> String {
        if let Ok(p) = std::env::var("NOBLE_CLANG_BIN") {
            if !p.is_empty() {
                return p;
            }
        }
        let pinned = "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
        if PathBuf::from(pinned).exists() {
            return pinned.to_string();
        }
        "clang".to_string()
    }

    fn temp_test_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "noble-unikernel-resp-test-{}-{}",
            tag,
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn resp_sources_are_freestanding_and_match_abi() {
        assert!(UNIKERNEL_RESP_H.contains("typedef int64_t (*noble_k1_scan_fn)"));
        assert!(UNIKERNEL_RESP_H.contains("typedef int64_t (*noble_resp_index_fn)"));
        assert!(UNIKERNEL_RESP_H.contains("void noble_resp_engine_init("));
        assert!(UNIKERNEL_RESP_H.contains("void noble_resp_set_transport(const char *transport_name);"));
        assert!(UNIKERNEL_RESP_H.contains("size_t noble_resp_on_rx("));
        assert!(UNIKERNEL_RESP_H.contains("void noble_resp_on_close(uint32_t conn_id);"));
        assert!(!UNIKERNEL_RESP_C.contains("resp_find_crlf"), "C byte-by-byte CRLF scanner must be completely removed");

        for forbidden in [
            "<stdlib.h>",
            "<stdio.h>",
            "<string.h>",
            "malloc(",
            "calloc(",
            "realloc(",
            "free(",
        ] {
            assert!(
                !UNIKERNEL_RESP_C.contains(forbidden),
                "freestanding C source must not contain `{forbidden}`"
            );
        }
    }

    #[test]
    fn resp_c_compiles_freestanding_zero_warnings_and_zero_undefs() {
        let dir = temp_test_dir("freestanding");
        let h_path = dir.join("unikernel_resp.h");
        let c_path = dir.join("unikernel_resp.c");
        let o_path = dir.join("unikernel_resp.o");

        fs::write(&h_path, UNIKERNEL_RESP_H).expect("write header");
        fs::write(&c_path, UNIKERNEL_RESP_C).expect("write source");

        let clang = find_clang();
        let out = Command::new(&clang)
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-std=c11",
                "-ffreestanding",
                "-nostdlib",
                "-fno-stack-protector",
                "-mno-red-zone",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O2",
                "-c",
                c_path.to_str().unwrap(),
                "-o",
                o_path.to_str().unwrap(),
            ])
            .output()
            .expect("spawn clang");
        assert!(
            out.status.success(),
            "clang freestanding compile failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            out.stderr.is_empty(),
            "expected zero warnings, got stderr:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );

        // Verify zero undefined external symbols (no implicit libc memcpy/memset/memmove calls!).
        let llvm_nm = "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/llvm-nm";
        let nm_bin = if PathBuf::from(llvm_nm).exists() {
            llvm_nm
        } else {
            "nm"
        };
        let nm_out = Command::new(nm_bin)
            .args(["-u", o_path.to_str().unwrap()])
            .output()
            .expect("spawn nm");
        assert!(nm_out.status.success(), "nm -u failed");
        let undefs = String::from_utf8_lossy(&nm_out.stdout);
        assert!(
            undefs.trim().is_empty(),
            "freestanding object must have ZERO undefined external symbols, found:\n{undefs}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn resp_c_host_unit_harness_passes_all_commands_trickle_pipeline_and_gc() {
        let dir = temp_test_dir("harness");
        let h_path = dir.join("unikernel_resp.h");
        let c_path = dir.join("unikernel_resp.c");
        let o_path = dir.join("unikernel_resp.o");
        let test_c = dir.join("test_resp.c");
        let test_bin = dir.join("test_resp");

        fs::write(&h_path, UNIKERNEL_RESP_H).expect("write header");
        fs::write(&c_path, UNIKERNEL_RESP_C).expect("write source");

        let harness = r#"
#include "unikernel_resp.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Exact resp_index_lf reference oracle: writes 0-based indices of '\n' (0x0A) into uint64_t out_offsets[] */
static int64_t mock_resp_index_lf(
    const uint8_t *input,
    uint64_t *out_offsets,
    int64_t n,
    int64_t max_offsets) {
    int64_t cnt = 0;
    for (int64_t i = 0; i < n; i++) {
        if (input[i] == (uint8_t)'\n' && cnt < max_offsets) {
            out_offsets[cnt++] = (uint64_t)i;
        }
    }
    return cnt;
}

static int64_t stub_resp_index_zero(
    const uint8_t *input,
    uint64_t *out_offsets,
    int64_t n,
    int64_t max_offsets) {
    (void)input; (void)out_offsets; (void)n; (void)max_offsets;
    return 0;
}

static uint64_t mock_fnv1a_hash_u8(const uint8_t *input, int64_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (int64_t i = 0; i < n; i++) {
        h ^= (uint64_t)input[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t mock_bytes_eq_avx512(const uint8_t *a, const uint8_t *b, int64_t n) {
    for (int64_t i = 0; i < n; i++) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static uint64_t mock_cksum_calls(void) {
    return 42ULL;
}

static uint8_t g_tx[262144];
static uint8_t g_rx[262144];

static size_t send_cstr(uint32_t cid, const char *s, int *out_close, int *out_shut) {
    return noble_resp_on_rx(cid, (const uint8_t *)s, strlen(s), g_tx, sizeof(g_tx), out_close, out_shut);
}

int main(void) {
    int cl = 0, sh = 0;
    size_t n = 0;

    /* 0. Load-bearing ablation check: stubbing the indexer to return 0 MUST break RESP parsing! */
    noble_resp_engine_init(stub_resp_index_zero, NULL, 1);
    noble_resp_set_transport("virtio_pci_modern_mmio");
    n = send_cstr(0, "*1\r\n$4\r\nPING\r\n", &cl, &sh);
    assert(n == 0);
    n = send_cstr(1, "PING\r\n", &cl, &sh);
    assert(n == 0);
    noble_resp_stats_t stub_st;
    noble_resp_get_stats(&stub_st);
    assert(stub_st.index_calls == 2);
    assert(stub_st.index_lf_found == 0);
    assert(stub_st.cmds_served == 0);

    /* Now bind real offset-array indexer + FNV-1a + AVX-512 bytes_eq + cksum counter */
    noble_resp_engine_init(mock_resp_index_lf, NULL, 1);
    noble_resp_register_kv_kernels(mock_fnv1a_hash_u8, mock_bytes_eq_avx512);
    noble_resp_set_cksum_counter_fn(mock_cksum_calls);
    noble_resp_set_transport("virtio_pci_modern_mmio");

    /* 1. PING, PING msg, inline PING, case-insensitive pInG */
    n = send_cstr(0, "*1\r\n$4\r\nPING\r\n", &cl, &sh);
    assert(n == 7 && memcmp(g_tx, "+PONG\r\n", 7) == 0 && cl == 0 && sh == 0);

    n = send_cstr(0, "*2\r\n$4\r\npInG\r\n$11\r\nhello noble\r\n", &cl, &sh);
    assert(n == 18 && memcmp(g_tx, "$11\r\nhello noble\r\n", 18) == 0);

    n = send_cstr(0, "PING\r\n", &cl, &sh);
    assert(n == 7 && memcmp(g_tx, "+PONG\r\n", 7) == 0);

    /* 2. ECHO with embedded NUL byte */
    const uint8_t echo_cmd[] = "*2\r\n$4\r\nECHO\r\n$11\r\nbinary\0data\r\n";
    n = noble_resp_on_rx(0, echo_cmd, sizeof(echo_cmd) - 1, g_tx, sizeof(g_tx), &cl, &sh);
    const uint8_t echo_exp[] = "$11\r\nbinary\0data\r\n";
    assert(n == sizeof(echo_exp) - 1 && memcmp(g_tx, echo_exp, n) == 0);

    /* 3. SET / GET / overwrite / missing / binary 4 KB value */
    n = send_cstr(0, "*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$3\r\nbar\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);

    n = send_cstr(0, "*2\r\n$3\r\nGET\r\n$3\r\nfoo\r\n", &cl, &sh);
    assert(n == 9 && memcmp(g_tx, "$3\r\nbar\r\n", 9) == 0);

    n = send_cstr(0, "*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$9\r\nbar_v2_ok\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);

    n = send_cstr(0, "*2\r\n$3\r\nGET\r\n$3\r\nfoo\r\n", &cl, &sh);
    assert(n == 15 && memcmp(g_tx, "$9\r\nbar_v2_ok\r\n", 15) == 0);

    n = send_cstr(0, "*2\r\n$3\r\nGET\r\n$7\r\nmissing\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "$-1\r\n", 5) == 0);

    /* 4 KB binary value containing 0x00, \r, \n, $, * */
    uint8_t bin4k[4096];
    for (size_t i = 0; i < 4096; i++) bin4k[i] = (uint8_t)(i & 0xFF);
    size_t off = (size_t)snprintf((char *)g_rx, sizeof(g_rx), "*3\r\n$3\r\nSET\r\n$5\r\nbin4k\r\n$4096\r\n");
    memcpy(g_rx + off, bin4k, 4096);
    off += 4096;
    g_rx[off++] = '\r';
    g_rx[off++] = '\n';
    n = noble_resp_on_rx(0, g_rx, off, g_tx, sizeof(g_tx), &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);

    n = send_cstr(0, "*2\r\n$3\r\nGET\r\n$5\r\nbin4k\r\n", &cl, &sh);
    assert(n == 7 + 4096 + 2);
    assert(memcmp(g_tx, "$4096\r\n", 7) == 0);
    assert(memcmp(g_tx + 7, bin4k, 4096) == 0);
    assert(g_tx[7 + 4096] == '\r' && g_tx[7 + 4096 + 1] == '\n');

    /* 4. MGET / DEL / DBSIZE / unknown */
    n = send_cstr(0, "*4\r\n$4\r\nMGET\r\n$3\r\nfoo\r\n$4\r\nnope\r\n$3\r\nfoo\r\n", &cl, &sh);
    const char *mget_exp = "*3\r\n$9\r\nbar_v2_ok\r\n$-1\r\n$9\r\nbar_v2_ok\r\n";
    assert(n == strlen(mget_exp) && memcmp(g_tx, mget_exp, n) == 0);

    n = send_cstr(0, "*1\r\n$6\r\nDBSIZE\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":2\r\n", 4) == 0);

    n = send_cstr(0, "*4\r\n$3\r\nDEL\r\n$3\r\nfoo\r\n$4\r\nnope\r\n$3\r\nfoo\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);

    n = send_cstr(0, "*1\r\n$6\r\nDBSIZE\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);

    n = send_cstr(0, "*1\r\n$7\r\nBOGUSOP\r\n", &cl, &sh);
    assert(n == 22 && memcmp(g_tx, "-ERR unknown command\r\n", 22) == 0);

    /* 5. 1-byte trickle framing + multi-conn isolation */
    const char *trickle = "*3\r\n$3\r\nSET\r\n$7\r\ntrickle\r\n$4\r\npass\r\n";
    size_t tlen = strlen(trickle);
    size_t got_total = 0;
    for (size_t i = 0; i < tlen; i++) {
        size_t r = noble_resp_on_rx(1, (const uint8_t *)&trickle[i], 1, g_tx + got_total, sizeof(g_tx) - got_total, &cl, &sh);
        got_total += r;
        if (i + 1 < tlen) {
            assert(got_total == 0);
        }
    }
    assert(got_total == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);

    n = send_cstr(0, "*2\r\n$3\r\nGET\r\n$7\r\ntrickle\r\n", &cl, &sh);
    assert(n == 10 && memcmp(g_tx, "$4\r\npass\r\n", 10) == 0);

    /* Partial frame on conn 2, reset via noble_resp_on_close, then valid PING on conn 2 */
    n = send_cstr(2, "*3\r\n$3\r\nSET\r\n$3\r\nabc", &cl, &sh);
    assert(n == 0);
    noble_resp_on_close(2);
    n = send_cstr(2, "*1\r\n$4\r\nPING\r\n", &cl, &sh);
    assert(n == 7 && memcmp(g_tx, "+PONG\r\n", 7) == 0);

    /* 6. 1,000 pipelined SET + 1,000 pipelined GET */
    size_t p_off = 0;
    for (int i = 0; i < 1000; i++) {
        char kbuf[32], vbuf[32];
        int kl = snprintf(kbuf, sizeof(kbuf), "pipe:%d", i);
        int vl = snprintf(vbuf, sizeof(vbuf), "val:%d", i);
        p_off += (size_t)snprintf((char *)g_rx + p_off, sizeof(g_rx) - p_off,
            "*3\r\n$3\r\nSET\r\n$%d\r\n%s\r\n$%d\r\n%s\r\n", kl, kbuf, vl, vbuf);
    }
    n = noble_resp_on_rx(3, g_rx, p_off, g_tx, sizeof(g_tx), &cl, &sh);
    assert(n == 5000);
    for (int i = 0; i < 1000; i++) {
        assert(memcmp(g_tx + (size_t)i * 5, "+OK\r\n", 5) == 0);
    }

    p_off = 0;
    for (int i = 0; i < 1000; i++) {
        char kbuf[32];
        int kl = snprintf(kbuf, sizeof(kbuf), "pipe:%d", i);
        p_off += (size_t)snprintf((char *)g_rx + p_off, sizeof(g_rx) - p_off,
            "*2\r\n$3\r\nGET\r\n$%d\r\n%s\r\n", kl, kbuf);
    }
    n = noble_resp_on_rx(3, g_rx, p_off, g_tx, sizeof(g_tx), &cl, &sh);
    size_t verify_off = 0;
    for (int i = 0; i < 1000; i++) {
        char exp[64];
        char vbuf[32];
        int vl = snprintf(vbuf, sizeof(vbuf), "val:%d", i);
        int el = snprintf(exp, sizeof(exp), "$%d\r\n%s\r\n", vl, vbuf);
        assert(verify_off + (size_t)el <= n);
        assert(memcmp(g_tx + verify_off, exp, (size_t)el) == 0);
        verify_off += (size_t)el;
    }
    assert(verify_off == n);

    /* 7. Slab semispace GC stress (> 1.6 MB of 4 KB overwrites with varying sizes) */
    for (int r = 0; r < 400; r++) {
        size_t vlen = (size_t)(3000 + (r % 1096));
        size_t o = (size_t)snprintf((char *)g_rx, sizeof(g_rx), "*3\r\n$3\r\nSET\r\n$7\r\ngc_test\r\n$%zu\r\n", vlen);
        memset(g_rx + o, (uint8_t)('A' + (r % 26)), vlen);
        o += vlen;
        g_rx[o++] = '\r';
        g_rx[o++] = '\n';
        n = noble_resp_on_rx(4, g_rx, o, g_tx, sizeof(g_tx), &cl, &sh);
        assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    }
    /* Verify earlier key survived compaction bit-exact */
    n = send_cstr(4, "*2\r\n$3\r\nGET\r\n$5\r\nbin4k\r\n", &cl, &sh);
    assert(n == 7 + 4096 + 2 && memcmp(g_tx + 7, bin4k, 4096) == 0);

    /* 8. Tombstone rehash stress (insert 2,200 keys -> delete all 2,200 -> insert 1 to trigger rehash) */
    for (int r = 0; r < 2200; r++) {
        char cmd[128];
        char kbuf[32];
        int kl = snprintf(kbuf, sizeof(kbuf), "tomb:%d", r);
        snprintf(cmd, sizeof(cmd), "*3\r\n$3\r\nSET\r\n$%d\r\n%s\r\n$1\r\nx\r\n", kl, kbuf);
        n = send_cstr(5, cmd, &cl, &sh);
        assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    }
    for (int r = 0; r < 2200; r++) {
        char cmd[128];
        char kbuf[32];
        int kl = snprintf(kbuf, sizeof(kbuf), "tomb:%d", r);
        snprintf(cmd, sizeof(cmd), "*2\r\n$3\r\nDEL\r\n$%d\r\n%s\r\n", kl, kbuf);
        n = send_cstr(5, cmd, &cl, &sh);
        assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);
    }
    /* At this point live_keys (~1003) + tombstones (2200) > 3072 -> next SET triggers rehash */
    n = send_cstr(5, "*3\r\n$3\r\nSET\r\n$11\r\nafterrehash\r\n$2\r\nok\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    n = send_cstr(5, "*2\r\n$3\r\nGET\r\n$11\r\nafterrehash\r\n", &cl, &sh);
    assert(n == 8 && memcmp(g_tx, "$2\r\nok\r\n", 8) == 0);

    /* 8b. Small tx_cap deferred pipelined drain test */
    const char *four_pings = "*1\r\n$4\r\nPING\r\n*1\r\n$4\r\nPING\r\n*1\r\n$4\r\nPING\r\n*1\r\n$4\r\nPING\r\n";
    uint8_t tiny_tx[16]; /* fits 2 x "+PONG\r\n" (14 bytes), defers remaining 2 */
    n = noble_resp_on_rx(6, (const uint8_t *)four_pings, strlen(four_pings), tiny_tx, sizeof(tiny_tx), &cl, &sh);
    assert(n == 14 && memcmp(tiny_tx, "+PONG\r\n+PONG\r\n", 14) == 0);
    n = noble_resp_on_rx(6, NULL, 0, tiny_tx, sizeof(tiny_tx), &cl, &sh);
    assert(n == 14 && memcmp(tiny_tx, "+PONG\r\n+PONG\r\n", 14) == 0);
    n = noble_resp_on_rx(6, NULL, 0, tiny_tx, sizeof(tiny_tx), &cl, &sh);
    assert(n == 0);

    /* 9. INFO telemetry verification */
    n = send_cstr(0, "*1\r\n$4\r\nINFO\r\n", &cl, &sh);
    assert(n > 32 && g_tx[0] == '$');
    g_tx[n] = '\0';
    assert(strstr((char *)g_tx, "noble_unikernel:pvh_x86_64") != NULL);
    assert(strstr((char *)g_tx, "verified_kernel:nanoda_avx512_resp_index_lf") != NULL);
    assert(strstr((char *)g_tx, "transport:virtio_pci_modern_mmio") != NULL);
    assert(strstr((char *)g_tx, "index_calls:") != NULL);
    assert(strstr((char *)g_tx, "index_lf_found:") != NULL);
    assert(strstr((char *)g_tx, "index_precond_rejects:0") != NULL);
    assert(strstr((char *)g_tx, "fnv1a_calls:") != NULL);
    assert(strstr((char *)g_tx, "memeq_calls:") != NULL);
    assert(strstr((char *)g_tx, "cksum_calls:42") != NULL);
    assert(strstr((char *)g_tx, "verified_kernels_count:4") != NULL);
    assert(strstr((char *)g_tx, "cmds_served:") != NULL);
    assert(strstr((char *)g_tx, "live_keys:") != NULL);

    /* 9b. HW-56 6-kernel mode INFO telemetry verification */
    noble_resp_set_verified_kernels_count(6u);
    n = send_cstr(0, "*1\r\n$4\r\nINFO\r\n", &cl, &sh);
    assert(n > 32 && g_tx[0] == '$');
    g_tx[n] = '\0';
    assert(strstr((char *)g_tx, "verified_kernels_count:6") != NULL);
    assert(strstr((char *)g_tx, "virtio_rx_consume_validate,virtio_rx_recycle_avail") != NULL);

    noble_resp_stats_t st;
    noble_resp_get_stats(&st);
    assert(st.index_calls > 100);
    assert(st.index_lf_found > 5000);
    assert(st.index_precond_rejects == 0);
    assert(st.fnv1a_calls > 1000);
    assert(st.fnv1a_precond_rejects == 0);
    assert(st.memeq_calls > 1000);
    assert(st.memeq_precond_rejects == 0);
    assert(st.slab_compactions > 0);
    assert(st.table_rehashes > 0);

    /* 10. QUIT and SHUTDOWN */
    n = send_cstr(6, "*1\r\n$4\r\nQUIT\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0 && cl == 1 && sh == 0);

    n = send_cstr(7, "*1\r\n$8\r\nSHUTDOWN\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0 && cl == 0 && sh == 1);

    printf("ALL_RESP_ENGINE_TESTS_PASSED index_calls=%llu index_lf=%llu compactions=%llu rehashes=%llu cmds=%llu live_keys=%llu\n",
        (unsigned long long)st.index_calls,
        (unsigned long long)st.index_lf_found,
        (unsigned long long)st.slab_compactions,
        (unsigned long long)st.table_rehashes,
        (unsigned long long)st.cmds_served,
        (unsigned long long)st.live_keys);
    return 0;
}
"#;
        fs::write(&test_c, harness).expect("write test_resp.c");

        let clang = find_clang();
        // Step 1: compile unikernel_resp.c strictly freestanding!
        let c1 = Command::new(&clang)
            .args([
                "-std=c11",
                "-ffreestanding",
                "-nostdlib",
                "-mno-red-zone",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O2",
                "-c",
                c_path.to_str().unwrap(),
                "-o",
                o_path.to_str().unwrap(),
            ])
            .output()
            .expect("compile freestanding obj");
        assert!(
            c1.status.success(),
            "freestanding compile failed: {}",
            String::from_utf8_lossy(&c1.stderr)
        );

        // Step 2: link with host test harness and execute!
        let c2 = Command::new(&clang)
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O2",
                "-I",
                dir.to_str().unwrap(),
                test_c.to_str().unwrap(),
                o_path.to_str().unwrap(),
                "-o",
                test_bin.to_str().unwrap(),
            ])
            .output()
            .expect("link host test");
        assert!(
            c2.status.success(),
            "host test link failed: {}",
            String::from_utf8_lossy(&c2.stderr)
        );

        let run = Command::new(&test_bin).output().expect("run test_resp");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success(),
            "test_resp failed (code {:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            run.status.code()
        );
        assert!(
            stdout.contains("ALL_RESP_ENGINE_TESTS_PASSED"),
            "unexpected stdout: {stdout}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    fn elf64_section_size_by_name(elf: &[u8], want_name: &str) -> u64 {
        assert!(elf.len() >= 64 && &elf[0..4] == b"\x7fELF");
        let e_shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
        let e_shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
        let e_shnum = u16::from_le_bytes(elf[60..62].try_into().unwrap()) as usize;
        let e_shstrndx = u16::from_le_bytes(elf[62..64].try_into().unwrap()) as usize;
        assert!(e_shentsize >= 64 && e_shstrndx < e_shnum);
        let shstr_hdr = e_shoff + e_shstrndx * e_shentsize;
        let shstr_off = u64::from_le_bytes(elf[shstr_hdr + 24..shstr_hdr + 32].try_into().unwrap()) as usize;
        let shstr_sz = u64::from_le_bytes(elf[shstr_hdr + 32..shstr_hdr + 40].try_into().unwrap()) as usize;
        let shstr = &elf[shstr_off..shstr_off + shstr_sz];

        let mut total = 0u64;
        for i in 0..e_shnum {
            let off = e_shoff + i * e_shentsize;
            let sh_name = u32::from_le_bytes(elf[off..off + 4].try_into().unwrap()) as usize;
            let sh_size = u64::from_le_bytes(elf[off + 32..off + 40].try_into().unwrap());
            if sh_name < shstr.len() {
                let end = shstr[sh_name..].iter().position(|&b| b == 0).unwrap_or(0);
                if let Ok(name) = std::str::from_utf8(&shstr[sh_name..sh_name + end]) {
                    if name == want_name || name.starts_with(&format!("{want_name}.")) {
                        total += sh_size;
                    }
                }
            }
        }
        total
    }

    #[test]
    fn resp_reply_format_nssa_equal_o2_reduction_and_zen5_parity() {
        use crate::store_world_emit::compile_store_world_ssa_to_linked_elf;
        use crate::store_world_regalloc::compile_store_world_regalloc;
        use crate::unikernel::UNIKERNEL_C_OPT_FLAG;
        use noble_ssa::nssa_call_ir::CalleeRegistry;
        use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
        use std::collections::BTreeMap;

        // 1. Parse & compile `kernels/nssa2/resp_reply_format.nssa` via StoreWorld regalloc & base emitters.
        let nssa_src = include_str!("../../../kernels/nssa2/resp_reply_format.nssa");
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(nssa_src, &reg).expect("parse resp_reply_format");
        let regalloc_art = compile_store_world_regalloc(&parsed)
            .expect("compile resp_reply_format.nssa (regalloc)");
        assert_eq!(regalloc_art.fn_name, "resp_reply_format");
        assert!(
            regalloc_art.text_bytes.len() <= 4096,
            "regalloc resp_reply_format.nssa ({} B) must fit in a single 4 KiB W^X RX page",
            regalloc_art.text_bytes.len()
        );
        let base_art = compile_store_world_ssa_to_linked_elf(nssa_src, None)
            .expect("compile resp_reply_format.nssa (base)");
        assert_eq!(base_art.fn_name, "resp_reply_format");

        // 2. Semantic evaluation across all 7 reply kinds + edge u64 values + fail-closed checks.
        let sem_cases: &[(u64, u64, u64, Option<&[u8]>)] = &[
            (32, 0, 0, Some(b"0")),
            (32, 0, 42, Some(b"42")),
            (32, 0, u64::MAX, Some(b"18446744073709551615")),
            (32, 1, 0, Some(b"$0\r\n")),
            (32, 1, 4096, Some(b"$4096\r\n")),
            (32, 2, 0, Some(b":0\r\n")),
            (32, 2, 123456789, Some(b":123456789\r\n")),
            (32, 3, 3, Some(b"*3\r\n")),
            (32, 4, 0, Some(b"+OK\r\n")),
            (32, 5, 0, Some(b"+PONG\r\n")),
            (32, 6, 0, Some(b"$-1\r\n")),
            (4, 4, 0, None),   // cap=4 < 5 for +OK\r\n
            (6, 5, 0, None),   // cap=6 < 7 for +PONG\r\n
            (3, 1, 9, None),   // cap=3 < 4 for $9\r\n
            (32, 7, 0, None),  // unsupported kind=7
        ];
        for &(cap, kind, val, expected) in sem_cases {
            let mut mem = BTreeMap::new();
            let out_addr = 0x20000u64;
            let got = eval_store_world_ssa(&parsed, [out_addr, cap, kind, val], &mut mem)
                .expect("eval resp_reply_format");
            match expected {
                Some(exp_bytes) => {
                    assert_eq!(got, exp_bytes.len() as u64, "kind={kind} val={val} len mismatch");
                    let actual: Vec<u8> = (0..exp_bytes.len())
                        .map(|i| mem.get(&(out_addr + i as u64)).copied().unwrap_or(0))
                        .collect();
                    assert_eq!(actual.as_slice(), exp_bytes, "kind={kind} val={val} bytes mismatch");
                }
                None => {
                    assert_eq!(got as i64, -1, "kind={kind} cap={cap} must fail closed (-1)");
                }
            }
        }

        // 3. Equal-`-O2` C `.text` byte comparison: baseline vs `-DNOBLE_VERIFIED_REPLY_FORMAT`.
        let dir = temp_test_dir("verified-reply-fmt-o2");
        let h_path = dir.join("unikernel_resp.h");
        let c_path = dir.join("unikernel_resp.c");
        let o_base = dir.join("unikernel_resp_base.o");
        let o_ver = dir.join("unikernel_resp_ver.o");
        fs::write(&h_path, UNIKERNEL_RESP_H).expect("write header");
        fs::write(&c_path, UNIKERNEL_RESP_C).expect("write source");

        let clang = find_clang();
        assert_eq!(UNIKERNEL_C_OPT_FLAG, "-O2", "equal-flag invariant requires -O2");

        let compile_obj = |out_o: &PathBuf, extra_defines: &[&str]| {
            let mut args: Vec<&str> = vec![
                "-std=c11",
                "-ffreestanding",
                "-nostdlib",
                "-fno-stack-protector",
                "-mno-red-zone",
                "-Wall",
                "-Wextra",
                "-Werror",
                UNIKERNEL_C_OPT_FLAG,
            ];
            args.extend_from_slice(extra_defines);
            args.extend_from_slice(&["-c", c_path.to_str().unwrap(), "-o", out_o.to_str().unwrap()]);
            let out = Command::new(&clang)
                .env("NIX_HARDENING_ENABLE", "")
                .args(&args)
                .output()
                .expect("spawn clang");
            assert!(
                out.status.success(),
                "clang freestanding compile {:?} failed:\n{}",
                extra_defines,
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                out.stderr.is_empty(),
                "expected zero warnings for {:?}, got:\n{}",
                extra_defines,
                String::from_utf8_lossy(&out.stderr)
            );
        };

        compile_obj(&o_base, &[]);
        compile_obj(&o_ver, &["-DNOBLE_VERIFIED_REPLY_FORMAT"]);

        let base_text = elf64_section_size_by_name(&fs::read(&o_base).expect("read base o"), ".text");
        let ver_text = elf64_section_size_by_name(&fs::read(&o_ver).expect("read ver o"), ".text");
        assert!(
            ver_text < base_text,
            "equal-O2 C .text MUST shrink with -DNOBLE_VERIFIED_REPLY_FORMAT: base={base_text} B, verified={ver_text} B"
        );
        eprintln!(
            "PVH_RESP_EQUAL_O2_TEXT_DELTA: baseline={base_text} B -> verified_reply_fmt={ver_text} B (delta=-{} B, nssa_rx={} B)",
            base_text - ver_text,
            regalloc_art.text_bytes.len()
        );

        // 4. Live Zen 5 PROT_NONE silicon parity (5,000+ calls) + zero-fallback stub ablation
        //    + end-to-end RESP2 engine driven by the real compiled `resp_reply_format.nssa` bytes!
        #[cfg(target_arch = "x86_64")]
        {
            let mut hex_bytes = String::new();
            for (i, b) in regalloc_art.text_bytes.iter().enumerate() {
                if i > 0 {
                    hex_bytes.push_str(", ");
                }
                hex_bytes.push_str(&format!("0x{b:02x}"));
            }
            let zen5_c = dir.join("test_zen5_reply_fmt.c");
            let zen5_bin = dir.join("test_zen5_reply_fmt");
            let harness = format!(
                r#"#define _GNU_SOURCE
#include "unikernel_resp.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static const uint8_t NOBLE_REPLY_FMT_CODE[] = {{ {hex_bytes} }};

static int64_t mock_resp_index_lf(const uint8_t *in, uint64_t *out, int64_t n, int64_t max_o) {{
    int64_t c = 0;
    for (int64_t i = 0; i < n; i++) {{
        if (in[i] == (uint8_t)'\n' && c < max_o) out[c++] = (uint64_t)i;
    }}
    return c;
}}
static uint64_t mock_fnv1a(const uint8_t *in, int64_t n) {{
    uint64_t h = 14695981039346656037ULL;
    for (int64_t i = 0; i < n; i++) {{ h ^= (uint64_t)in[i]; h *= 1099511628211ULL; }}
    return h;
}}
static int64_t mock_eq(const uint8_t *a, const uint8_t *b, int64_t n) {{
    return memcmp(a, b, (size_t)n) == 0 ? 1 : 0;
}}
static int64_t stub_reply_fail(uint8_t *out, int64_t cap, int64_t kind, uint64_t val) {{
    (void)out; (void)cap; (void)kind; (void)val;
    return -1;
}}

static uint8_t g_tx[65536];

static size_t send_cmd(uint32_t cid, const char *s, int *cl, int *sh) {{
    return noble_resp_on_rx(cid, (const uint8_t *)s, strlen(s), g_tx, sizeof(g_tx), cl, sh);
}}

int main(void) {{
    /* Map compiled `resp_reply_format.nssa` x86_64 code into W^X RX page flanked by PROT_NONE guards. */
    const size_t pg = 4096;
    uint8_t *code_region = (uint8_t *)mmap(NULL, pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(code_region != MAP_FAILED);
    uint8_t *code_pg = code_region + pg;
    assert(mprotect(code_pg, pg, PROT_READ | PROT_WRITE) == 0);
    memcpy(code_pg, NOBLE_REPLY_FMT_CODE, sizeof(NOBLE_REPLY_FMT_CODE));
    assert(mprotect(code_pg, pg, PROT_READ | PROT_EXEC) == 0);
    noble_resp_reply_fmt_fn live_fmt = (noble_resp_reply_fmt_fn)(void *)code_pg;

    /* Map 64-byte output buffer right before a PROT_NONE guard page to catch any 1-byte OOB store! */
    uint8_t *buf_region = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(buf_region != MAP_FAILED);
    assert(mprotect(buf_region, pg, PROT_READ | PROT_WRITE) == 0);
    uint8_t *out64 = buf_region + pg - 64;

    /* 1. 5,200 live AMD Zen 5 PROT_NONE parity checks across all 7 reply kinds + boundary u64s */
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    const uint64_t special_vals[] = {{
        0ULL, 1ULL, 9ULL, 10ULL, 99ULL, 100ULL, 999ULL, 1000ULL, 4096ULL,
        65535ULL, 4294967295ULL, 4294967296ULL, 9999999999999999999ULL,
        0x7fffffffffffffffULL, 0x8000000000000000ULL, 0xffffffffffffffffULL
    }};
    for (int iter = 0; iter < 5200; iter++) {{
        int64_t kind = iter % 8; /* includes invalid kind 7 as negative control */
        uint64_t val;
        if (iter < 128) {{
            val = special_vals[(iter / 8) % (int)(sizeof(special_vals) / sizeof(special_vals[0]))];
        }} else {{
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            val = rng * 2685821657736338717ULL;
        }}
        int64_t cap = (iter % 19 == 0) ? (int64_t)(iter % 7) : 32LL;
        memset(out64, 0xA5, 64);

        char ref[64];
        int ref_len = -1;
        if (kind == 0) ref_len = snprintf(ref, sizeof(ref), "%llu", (unsigned long long)val);
        else if (kind == 1) ref_len = snprintf(ref, sizeof(ref), "$%llu\r\n", (unsigned long long)val);
        else if (kind == 2) ref_len = snprintf(ref, sizeof(ref), ":%llu\r\n", (unsigned long long)val);
        else if (kind == 3) ref_len = snprintf(ref, sizeof(ref), "*%llu\r\n", (unsigned long long)val);
        else if (kind == 4) {{ memcpy(ref, "+OK\r\n", 5); ref_len = 5; }}
        else if (kind == 5) {{ memcpy(ref, "+PONG\r\n", 7); ref_len = 7; }}
        else if (kind == 6) {{ memcpy(ref, "$-1\r\n", 5); ref_len = 5; }}
        int64_t want_rc = (ref_len >= 0 && (int64_t)ref_len <= cap) ? (int64_t)ref_len : -1LL;

        int64_t got_rc = live_fmt(out64, cap, kind, val);
        assert(got_rc == want_rc);
        if (want_rc > 0) {{
            assert(memcmp(out64, ref, (size_t)want_rc) == 0);
        }}
    }}

    /* 2. Zero-fallback live stub ablation: stub returning -1 MUST break PING/SET/GET replies! */
    int cl = 0, sh = 0;
    noble_resp_engine_init(mock_resp_index_lf, NULL, 1);
    noble_resp_register_kv_kernels(mock_fnv1a, mock_eq);
    noble_resp_register_reply_formatter(stub_reply_fail);
    size_t n_stub = send_cmd(0, "*1\r\n$4\r\nPING\r\n", &cl, &sh);
    /* tx_buf reply failed -> single reply too large error + close_req=1 (zero +PONG fallback!) */
    assert(cl == 1);
    assert(n_stub == 22 && memcmp(g_tx, "-ERR reply too large\r\n", 22) == 0);

    /* 3. Live RESP2 engine E2E backed by compiled `resp_reply_format.nssa` x86_64 code! */
    noble_resp_engine_init(mock_resp_index_lf, NULL, 1);
    noble_resp_register_kv_kernels(mock_fnv1a, mock_eq);
    noble_resp_register_reply_formatter(live_fmt);
    noble_resp_set_transport("virtio_pci_modern_mmio");

    size_t n = send_cmd(0, "*1\r\n$4\r\nPING\r\n", &cl, &sh);
    assert(n == 7 && memcmp(g_tx, "+PONG\r\n", 7) == 0 && cl == 0 && sh == 0);
    n = send_cmd(0, "*3\r\n$3\r\nSET\r\n$5\r\nalpha\r\n$4\r\nbeta\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nGET\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 10 && memcmp(g_tx, "$4\r\nbeta\r\n", 10) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nGET\r\n$4\r\nmiss\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "$-1\r\n", 5) == 0);
    n = send_cmd(0, "*3\r\n$4\r\nMGET\r\n$5\r\nalpha\r\n$4\r\nmiss\r\n", &cl, &sh);
    assert(n == 19 && memcmp(g_tx, "*2\r\n$4\r\nbeta\r\n$-1\r\n", 19) == 0);
    n = send_cmd(0, "*1\r\n$6\r\nDBSIZE\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nDEL\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);
    n = send_cmd(0, "*1\r\n$4\r\nINFO\r\n", &cl, &sh);
    assert(n > 32 && g_tx[0] == '$');
    n = send_cmd(0, "*1\r\n$8\r\nSHUTDOWN\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0 && sh == 1);

    noble_resp_stats_t st;
    noble_resp_get_stats(&st);
    assert(st.verified_reply_fmt_calls >= 15);

    munmap(buf_region, pg * 2);
    munmap(code_region, pg * 3);
    printf("ZEN5_VERIFIED_REPLY_FMT_OK calls=5200 engine_fmt_calls=%llu\n",
           (unsigned long long)st.verified_reply_fmt_calls);
    return 0;
}}
"#
            );
            fs::write(&zen5_c, harness).expect("write zen5 harness");
            let link = Command::new(&clang)
                .args([
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    UNIKERNEL_C_OPT_FLAG,
                    "-DNOBLE_VERIFIED_REPLY_FORMAT",
                    "-I",
                    dir.to_str().unwrap(),
                    zen5_c.to_str().unwrap(),
                    o_ver.to_str().unwrap(),
                    "-o",
                    zen5_bin.to_str().unwrap(),
                ])
                .output()
                .expect("link zen5 harness");
            assert!(
                link.status.success(),
                "zen5 harness link failed:\n{}",
                String::from_utf8_lossy(&link.stderr)
            );
            let run = Command::new(&zen5_bin).output().expect("run zen5 harness");
            let stdout = String::from_utf8_lossy(&run.stdout);
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert!(
                run.status.success(),
                "zen5 harness failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
            );
            assert!(
                stdout.contains("ZEN5_VERIFIED_REPLY_FMT_OK"),
                "unexpected stdout: {stdout}"
            );
        }

        let _ = fs::remove_dir_all(&dir);
    }
}
