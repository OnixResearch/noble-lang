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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
/* Load-bearing consumer-verified Noble SSA RESP2 frame parser & command classifier ABI
 * (`kernels/os/os_resp_frame_parse.nssa`):
 *   %rdi = req : readable 4096 B slice
 *   %rsi = io  : writable 256 B (32 x u64 LE) parameter/result block
 *   %rdx = op  : 0=PARSE_DEC_U64, 1=CLASSIFY_CMD, 2=PARSE_INLINE_LINE
 *   %rcx = arg : op-specific bound
 * When compiled with -DNOBLE_VERIFIED_RESP_FRAME_PARSE, C decimal parsing (`resp_parse_dec_u64`),
 * ASCII uppercasing (`resp_ascii_upper`), `resp_cmd_eq`, and inline tokenization are compiled out
 * completely (zero C fallback).
 */
typedef int64_t (*noble_resp_frame_parse_fn)(
    const uint8_t *req,
    uint8_t *io,
    int64_t op,
    int64_t arg);
#endif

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
#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    uint64_t verified_resp_frame_parse_calls;
#endif
#ifdef NOBLE_USE_VERIFIED_V13_KERNELS
    uint64_t verified_kv_resp_exec_calls;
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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
/* Registers Noble's verified RESP2 frame parser & command classifier (`kernels/os/os_resp_frame_parse.nssa`).
 * When compiled with -DNOBLE_VERIFIED_RESP_FRAME_PARSE, C decimal parsing, ASCII uppercasing,
 * `resp_cmd_eq`, and inline tokenization are compiled out completely (zero C fallback). */
void noble_resp_register_frame_parser(noble_resp_frame_parse_fn parse_fn);
#endif

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
/* Registers StoreWorld `.nssa` `pvh_tcp_arp_tx` call-counter callback (pending Option-B PVH
 * bundle wiring in `unikernel.rs`) so INFO reports live `noble_nssa_tcp_arp_tx_calls` when
 * compiled with -DNOBLE_VERIFIED_TCP_ARP_TX. */
void noble_resp_set_tcp_arp_tx_counter_fn(noble_u64_counter_fn fn);
#endif

#ifdef NOBLE_USE_VERIFIED_V13_KERNELS
/* Noble v1.3.0 verified unified RESP2 parser + KV executor + wire serializer ABI
 * (`kernels/os/os_pvh_kv_resp_exec.nssa`):
 *   %rdi = state : writable 4096 B state + 32-slot KV table
 *   %rsi = io    : writable 4096 B IO frame ([0..64) meta, [64..2048) RX, [2048..4096) TX)
 *   %rdx = op    : 0=OP_INIT, 1=OP_EXEC_FRAME, 2=OP_GET_STATS
 *   %rcx = arg   : op-specific argument (verified_kernels_count for OP_INIT)
 */
typedef int64_t (*noble_pvh_kv_resp_exec_fn)(
    uint8_t *state,
    uint8_t *io,
    int64_t op,
    int64_t arg);
void noble_resp_register_kv_resp_exec(
    noble_pvh_kv_resp_exec_fn exec_fn,
    uint32_t verified_kernels_count,
    uint64_t verified_rx_bytes);
uint64_t noble_resp_get_kv_resp_exec_calls(void);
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

#ifdef NOBLE_USE_VERIFIED_V13_KERNELS

#if defined(__clang__)
#define NOBLE_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#elif defined(__GNUC__)
#define NOBLE_NO_BUILTIN __attribute__((optimize("no-tree-loop-distribute-patterns")))
#else
#define NOBLE_NO_BUILTIN
#endif

#define NOBLE_V13_MAX_CONNS     8u
#define NOBLE_V13_CONN_RX_CAP   1984u
#define NOBLE_V13_TX_MAX        2048u

static uint8_t g_v13_kv_state[4096] __attribute__((aligned(16)));
static uint8_t g_v13_kv_io[4096] __attribute__((aligned(16)));
static noble_pvh_kv_resp_exec_fn g_v13_kv_exec_fn = (noble_pvh_kv_resp_exec_fn)0;
static uint64_t g_v13_kv_exec_calls = 0ULL;
static struct {
    uint8_t rx_buf[NOBLE_V13_CONN_RX_CAP];
    size_t rx_len;
} g_v13_conns[NOBLE_V13_MAX_CONNS];

NOBLE_NO_BUILTIN
static void v13_resp_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; i++) {
        d[i] = val;
        __asm__ __volatile__("" ::: "memory");
    }
}

NOBLE_NO_BUILTIN
static void v13_resp_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; i++) {
        d[i] = s[i];
        __asm__ __volatile__("" ::: "memory");
    }
}

void noble_resp_engine_init(
    noble_resp_index_fn resp_index_fn,
    noble_k1_scan_fn k1_opt_fn,
    int is_verified_indexer) {
    (void)resp_index_fn;
    (void)k1_opt_fn;
    (void)is_verified_indexer;
    v13_resp_memset(g_v13_conns, 0u, sizeof(g_v13_conns));
    g_v13_kv_exec_fn = (noble_pvh_kv_resp_exec_fn)0;
    g_v13_kv_exec_calls = 0ULL;
}

void noble_resp_register_kv_resp_exec(
    noble_pvh_kv_resp_exec_fn exec_fn,
    uint32_t verified_kernels_count,
    uint64_t verified_rx_bytes) {
    g_v13_kv_exec_fn = exec_fn;
    if (exec_fn != (noble_pvh_kv_resp_exec_fn)0) {
        uint64_t *io64 = (uint64_t *)(void *)g_v13_kv_io;
        io64[0] = verified_rx_bytes;
        (void)exec_fn(g_v13_kv_state, g_v13_kv_io, 0, (int64_t)(uint64_t)verified_kernels_count);
        g_v13_kv_exec_calls++;
    }
}

uint64_t noble_resp_get_kv_resp_exec_calls(void) {
    return g_v13_kv_exec_calls;
}

void noble_resp_set_transport(const char *transport_name) {
    (void)transport_name;
}

void noble_resp_on_close(uint32_t conn_id) {
    if (conn_id < NOBLE_V13_MAX_CONNS) {
        g_v13_conns[conn_id].rx_len = 0u;
    }
}

void noble_resp_get_stats(noble_resp_stats_t *out_stats) {
    if (out_stats == (noble_resp_stats_t *)0) {
        return;
    }
    v13_resp_memset(out_stats, 0u, sizeof(*out_stats));
    out_stats->verified_kv_resp_exec_calls = g_v13_kv_exec_calls;
    if (g_v13_kv_exec_fn != (noble_pvh_kv_resp_exec_fn)0) {
        if (g_v13_kv_exec_fn(g_v13_kv_state, g_v13_kv_io, 2, 0) == 0) {
            const uint64_t *io64 = (const uint64_t *)(const void *)g_v13_kv_io;
            out_stats->live_keys = io64[0];
            out_stats->cmds_served = io64[1];
            out_stats->rx_bytes = io64[2];
        }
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
    if (conn_id >= NOBLE_V13_MAX_CONNS || g_v13_kv_exec_fn == (noble_pvh_kv_resp_exec_fn)0) {
        if (out_close != (int *)0) {
            *out_close = 1;
        }
        return 0u;
    }

    uint8_t *cbuf = g_v13_conns[conn_id].rx_buf;
    size_t *clen = &g_v13_conns[conn_id].rx_len;
    size_t tx_written = 0u;
    size_t rx_off = 0u;
    int close_req = 0;
    int shutdown_req = 0;
    int tx_full = 0;
    uint64_t *io64 = (uint64_t *)(void *)g_v13_kv_io;

    do {
        if (rx_off < rx_len) {
            if (rx_buf == (const uint8_t *)0) {
                close_req = 1;
                break;
            }
            size_t space = NOBLE_V13_CONN_RX_CAP - *clen;
            if (space == 0u) {
                *clen = 0u;
                close_req = 1;
                break;
            }
            size_t take = rx_len - rx_off;
            if (take > space) {
                take = space;
            }
            v13_resp_memcpy(cbuf + *clen, rx_buf + rx_off, take);
            *clen += take;
            rx_off += take;
        }

        while (*clen > 0u) {
            size_t avail_tx = (tx_buf != (uint8_t *)0 && tx_cap > tx_written)
                                  ? (tx_cap - tx_written)
                                  : 0u;
            if (avail_tx > NOBLE_V13_TX_MAX) {
                avail_tx = NOBLE_V13_TX_MAX;
            }
            size_t cur_len = *clen;
            v13_resp_memcpy(g_v13_kv_io + 64u, cbuf, cur_len);
            io64[0] = (uint64_t)cur_len;
            io64[1] = (uint64_t)avail_tx;
            int64_t rc = g_v13_kv_exec_fn(g_v13_kv_state, g_v13_kv_io, 1, 0);
            g_v13_kv_exec_calls++;

            if (rc == -28) {
                /* Insufficient TX space: leave *clen untouched (no silent reply drop). */
                tx_full = 1;
                break;
            }

            size_t consumed = (size_t)io64[2];
            size_t rep_len = (size_t)io64[3];
            uint64_t flags = io64[4];
            if (rep_len > avail_tx) {
                /* Defense-in-depth: never drop reply bytes or advance *clen on TX overflow. */
                tx_full = 1;
                break;
            }
            if (rep_len > 0u && tx_buf != (uint8_t *)0) {
                v13_resp_memcpy(tx_buf + tx_written, g_v13_kv_io + 2048u, rep_len);
                tx_written += rep_len;
            }
            if (consumed > 0u && consumed <= cur_len) {
                size_t rem = cur_len - consumed;
                if (rem > 0u) {
                    v13_resp_memcpy(cbuf, cbuf + consumed, rem);
                }
                *clen = rem;
            }
            close_req |= (int)(flags & 1ULL);
            shutdown_req |= (int)((flags >> 1) & 1ULL);
            if (rc <= 0 || (flags & 7ULL) != 0ULL) {
                break;
            }
        }
        if (close_req || shutdown_req || tx_full) {
            break;
        }
    } while (rx_off < rx_len);

    if (close_req && out_close != (int *)0) {
        *out_close = 1;
    }
    if (shutdown_req && out_shutdown != (int *)0) {
        *out_shutdown = 1;
    }
    return tx_written;
}

#else /* !NOBLE_USE_VERIFIED_V13_KERNELS */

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
#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
static noble_resp_frame_parse_fn g_frame_parse_fn;
static uint64_t                  g_frame_parse_io[32] __attribute__((aligned(64)));
static uint8_t                   g_frame_parse_req_scratch[4096] __attribute__((aligned(64)));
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

#ifndef NOBLE_VERIFIED_RESP_FRAME_PARSE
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
#endif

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

static inline int noble_check_disjoint_io_spans(
    const void *in_buf,
    uint64_t in_bytes,
    const void *out_buf,
    uint64_t out_bytes) {
    /* Non-wrapping 64-bit address spans (input, output, live %rsp stack guard) */
    uint64_t live_rsp = 0ULL;
#if defined(__x86_64__)
    __asm__ volatile("mov %%rsp, %0" : "=r"(live_rsp));
#else
    volatile uint8_t stack_probe = 0u;
    live_rsp = (uint64_t)(uintptr_t)&stack_probe;
#endif
    if (live_rsp < NOBLE_K1_STACK_GUARD) {
        return 0;
    }
    uint64_t stack_lo = live_rsp - NOBLE_K1_STACK_GUARD;
    uint64_t stack_hi = live_rsp;

    uint64_t in_lo = (uint64_t)(uintptr_t)in_buf;
    uint64_t out_lo = (uint64_t)(uintptr_t)out_buf;
    uint64_t in_hi = 0ULL;
    uint64_t out_hi = 0ULL;
    if (__builtin_add_overflow(in_lo, in_bytes, &in_hi) ||
        __builtin_add_overflow(out_lo, out_bytes, &out_hi)) {
        return 0;
    }
    if (noble_ranges_overlap_u64(in_lo, in_hi, out_lo, out_hi)) {
        return 0;
    }
    if (noble_ranges_overlap_u64(stack_lo, stack_hi, in_lo, in_hi) ||
        noble_ranges_overlap_u64(stack_lo, stack_hi, out_lo, out_hi)) {
        return 0;
    }
    return 1;
}

__attribute__((noinline))
static int noble_invoke_verified_k1(const uint8_t *buf, size_t len, int64_t *out_ctrl) {
    if (g_k1_fn == (noble_k1_scan_fn)0) {
        g_stats.k1_precond_rejects++;
        return 0;
    }

    uint64_t n = (uint64_t)len;
    const uint64_t out_bytes = (uint64_t)sizeof(g_k1_out_stats);
    /* Preconditions 1-5: n < 2^62, out >= 8B, non-wrapping & pairwise-disjoint spans */
    if (n >= NOBLE_K1_MAX_LEN || out_bytes < 8ULL ||
        !noble_check_disjoint_io_spans(buf, n, &g_k1_out_stats[0], out_bytes)) {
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
    /* Preconditions 1-5: n < 2^62, cap < 2^59, non-wrapping & pairwise-disjoint spans */
    if (n >= NOBLE_IDX_MAX_LEN || cap >= NOBLE_IDX_MAX_OFFSETS_CAP ||
        !noble_check_disjoint_io_spans(buf, n, out_offsets, cap * 8ULL)) {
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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
#define RESP_FP_OP_PARSE_DEC_U64    0LL
#define RESP_FP_OP_CLASSIFY_CMD     1LL
#define RESP_FP_OP_PARSE_INLINE     2LL

__attribute__((noinline))
static int resp_verified_parse_dec_u64(
    const uint8_t *buf,
    size_t start,
    size_t end,
    uint64_t max_val,
    uint64_t *out_val) {
    if (g_frame_parse_fn == (noble_resp_frame_parse_fn)0 || start >= end) {
        return 0;
    }
    size_t n = end - start;
    if (n > 20u) {
        return 0;
    }
    resp_memcpy(g_frame_parse_req_scratch, buf + start, n);
    g_frame_parse_io[0] = 0ULL;
    g_frame_parse_io[1] = (uint64_t)n;
    g_frame_parse_io[2] = 0ULL;
    int64_t rc = g_frame_parse_fn(
        g_frame_parse_req_scratch,
        (uint8_t *)g_frame_parse_io,
        RESP_FP_OP_PARSE_DEC_U64,
        (int64_t)max_val);
    g_stats.verified_resp_frame_parse_calls++;
    if (rc != 0LL) {
        return 0;
    }
    *out_val = g_frame_parse_io[2];
    return 1;
}

__attribute__((noinline))
static uint32_t resp_verified_classify_cmd(const noble_resp_arg_t *arg) {
    if (g_frame_parse_fn == (noble_resp_frame_parse_fn)0 || arg->len == 0u || arg->len > 8u) {
        return 0u;
    }
    resp_memcpy(g_frame_parse_req_scratch, arg->ptr, arg->len);
    g_frame_parse_io[0] = 0ULL;
    g_frame_parse_io[1] = (uint64_t)arg->len;
    int64_t tag = g_frame_parse_fn(
        g_frame_parse_req_scratch,
        (uint8_t *)g_frame_parse_io,
        RESP_FP_OP_CLASSIFY_CMD,
        0LL);
    g_stats.verified_resp_frame_parse_calls++;
    if (tag <= 0LL || tag > 10LL) {
        return 0u;
    }
    return (uint32_t)tag;
}
#else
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
#endif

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
#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
        if (!resp_verified_parse_dec_u64(
                buf, start_pos + 1u, cr, (uint64_t)NOBLE_RESP_MAX_ARGS, &argc64)) {
            return -1;
        }
#else
        if (!resp_parse_dec_u64(buf, start_pos + 1u, cr, &argc64)) {
            return -1;
        }
        if (argc64 > (uint64_t)NOBLE_RESP_MAX_ARGS) {
            return -1;
        }
#endif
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
#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
            if (!resp_verified_parse_dec_u64(
                    buf, pos + 1u, bcr, (uint64_t)NOBLE_RESP_MAX_BULK_LEN, &blen64)) {
                return -1;
            }
#else
            if (!resp_parse_dec_u64(buf, pos + 1u, bcr, &blen64)) {
                return -1;
            }
            if (blen64 > (uint64_t)NOBLE_RESP_MAX_BULK_LEN) {
                return -1;
            }
#endif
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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    if (g_frame_parse_fn == (noble_resp_frame_parse_fn)0) {
        return -1;
    }
    size_t line_span = line_end - start_pos;
    if (line_span > 256u) {
        return -1;
    }
    if (line_span > 0u) {
        resp_memcpy(g_frame_parse_req_scratch, buf + start_pos, line_span);
    }
    g_frame_parse_io[0] = 0ULL;
    g_frame_parse_io[1] = (uint64_t)line_span;
    g_frame_parse_io[2] = 0ULL;
    int64_t inl_rc = g_frame_parse_fn(
        g_frame_parse_req_scratch,
        (uint8_t *)g_frame_parse_io,
        RESP_FP_OP_PARSE_INLINE,
        12LL);
    g_stats.verified_resp_frame_parse_calls++;
    if (inl_rc != 0LL) {
        return -1;
    }
    uint32_t argc = (uint32_t)g_frame_parse_io[2];
    if (argc > 12u) {
        return -1;
    }
    for (uint32_t k = 0u; k < argc; k++) {
        size_t toff = (size_t)g_frame_parse_io[4u + (size_t)k * 2u];
        size_t tlen = (size_t)g_frame_parse_io[5u + (size_t)k * 2u];
        g_parsed_args[k].ptr = buf + start_pos + toff;
        g_parsed_args[k].len = tlen;
    }
#else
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
#endif

    *out_consumed = (lf + 1u) - start_pos;
    *out_argc = argc;
    return 1;
}

/* ============================================================================
 * Command Execution Dispatcher
 * Returns: 1 = executed & reply written, 0 = tx_buf insufficient (defer frame)
 * ============================================================================ */
static inline int resp_finish_cmd(resp_writer_t *w, size_t saved_tx_len, int ok) {
    if (!ok) {
        w->len = saved_tx_len;
        return 0;
    }
    g_stats.cmds_served++;
    return 1;
}

static inline int resp_write_ok_reply(resp_writer_t *w) {
#ifdef NOBLE_VERIFIED_REPLY_FORMAT
    return rw_write_ok(w);
#else
    return rw_write_raw(w, "+OK\r\n", 5u);
#endif
}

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
#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    uint32_t ext_cmd_tag = (routed_cmd_tag == 0u) ? resp_verified_classify_cmd(cmd) : 0u;
#endif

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
        return resp_finish_cmd(w, saved_tx_len, ok);
    }

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    if (ext_cmd_tag == 7u) {
#else
    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "ECHO")) {
#endif
        int ok = (argc == 2u)
            ? rw_write_bulk(w, g_parsed_args[1].ptr, g_parsed_args[1].len)
            : rw_write_cstr(w, "-ERR wrong number of arguments for 'echo' command\r\n");
        return resp_finish_cmd(w, saved_tx_len, ok);
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 3u) {
#else
    if (routed_cmd_tag == 3u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "SET"))) {
#endif
        if (argc < 3u) {
            return resp_finish_cmd(
                w, saved_tx_len, rw_write_cstr(w, "-ERR wrong number of arguments for 'set' command\r\n"));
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
            return resp_finish_cmd(
                w, saved_tx_len, rw_write_cstr(w, "-ERR wrong number of arguments for 'get' command\r\n"));
        }
        const uint8_t *val = (const uint8_t *)0;
        size_t vlen = 0u;
        int ok = kv_get(g_parsed_args[1].ptr, g_parsed_args[1].len, &val, &vlen)
            ? rw_write_bulk(w, val, vlen)
            : rw_write_nil(w);
        return resp_finish_cmd(w, saved_tx_len, ok);
    }

#ifdef NOBLE_VERIFIED_CMD_ROUTER
    if (routed_cmd_tag == 4u) {
#else
    if (routed_cmd_tag == 4u || (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "DEL"))) {
#endif
        if (argc < 2u) {
            return resp_finish_cmd(
                w, saved_tx_len, rw_write_cstr(w, "-ERR wrong number of arguments for 'del' command\r\n"));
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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    if (ext_cmd_tag == 8u) {
#else
    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "MGET")) {
#endif
        if (argc < 2u) {
            return resp_finish_cmd(
                w, saved_tx_len, rw_write_cstr(w, "-ERR wrong number of arguments for 'mget' command\r\n"));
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
            int ok = kv_get(g_parsed_args[i].ptr, g_parsed_args[i].len, &val, &vlen)
                ? rw_write_bulk(w, val, vlen)
                : rw_write_nil(w);
            if (!ok) {
                w->len = saved_tx_len;
                return 0;
            }
        }
        g_stats.cmds_served++;
        return 1;
    }

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    if (ext_cmd_tag == 9u) {
#else
    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "DBSIZE")) {
#endif
        return resp_finish_cmd(w, saved_tx_len, rw_write_int(w, (uint64_t)g_live_keys));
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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    if (ext_cmd_tag == 10u) {
#else
    if (routed_cmd_tag == 0u && resp_cmd_eq(cmd, "QUIT")) {
#endif
        if (!resp_finish_cmd(w, saved_tx_len, resp_write_ok_reply(w))) {
            return 0;
        }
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
        if (!resp_finish_cmd(w, saved_tx_len, resp_write_ok_reply(w))) {
            return 0;
        }
        if (out_shutdown != (int *)0) {
            *out_shutdown = 1;
        }
        return 1;
    }

    return resp_finish_cmd(w, saved_tx_len, rw_write_cstr(w, "-ERR unknown command\r\n"));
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
#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
    g_frame_parse_fn = (noble_resp_frame_parse_fn)0;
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

#ifdef NOBLE_VERIFIED_RESP_FRAME_PARSE
void noble_resp_register_frame_parser(noble_resp_frame_parse_fn parse_fn) {
    g_frame_parse_fn = parse_fn;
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
#endif /* NOBLE_USE_VERIFIED_V13_KERNELS */
"##;
