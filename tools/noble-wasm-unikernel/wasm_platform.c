/* =========================================================================
 * Noble Protocol-Agnostic Freestanding WASM32 Unikernel Platform
 *
 * Owns:
 *   - Freestanding zero-libc BLAKE3 boot integrity verification (fail-closed)
 *   - Virtual COM1 serial output (`env.host_serial_write`)
 *   - Virtual NIC frame exchange (`wasm_rx_eth_frame` / `env.host_tx_eth_frame`)
 *   - Full RFC 793 Ethernet / ARP / IPv4 / ICMP / TCP protocol stack (`unikernel_net.c`)
 *   - Pluggable guest app dispatch via `wasm_app.h`
 * ========================================================================= */

#include <stdint.h>
#include <stddef.h>
#include "unikernel_net.h"
#include "wasm_app.h"
#include "wasm_manifest_hash.h"

#if defined(__clang__)
#define PLAT_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#else
#define PLAT_NO_BUILTIN
#endif

/* =========================================================================
 * Host Imports (ONLY two imports in the entire WASM module)
 * ========================================================================= */

__attribute__((import_module("env"), import_name("host_serial_write")))
extern void host_serial_write(const uint8_t *ptr, uint32_t len);

__attribute__((import_module("env"), import_name("host_tx_eth_frame")))
extern void host_tx_eth_frame(const uint8_t *ptr, uint32_t len);

/* =========================================================================
 * Freestanding Memory Primitives (also satisfy any compiler-emitted calls)
 * ========================================================================= */

PLAT_NO_BUILTIN
void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; i++) {
        d[i] = s[i];
    }
    return dst;
}

PLAT_NO_BUILTIN
void *memmove(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (d == s || n == 0u) {
        return dst;
    }
    if ((uintptr_t)d < (uintptr_t)s) {
        for (size_t i = 0u; i < n; i++) {
            d[i] = s[i];
        }
    } else {
        for (size_t i = n; i > 0u; i--) {
            d[i - 1u] = s[i - 1u];
        }
    }
    return dst;
}

PLAT_NO_BUILTIN
void *memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    uint8_t v = (uint8_t)c;
    for (size_t i = 0u; i < n; i++) {
        d[i] = v;
    }
    return dst;
}

static size_t plat_strlen(const char *s) {
    size_t n = 0u;
    if (s == NULL) return 0u;
    while (s[n] != '\0') n++;
    return n;
}

/* =========================================================================
 * Weak Defaults for Optional App Hooks
 * ========================================================================= */

__attribute__((weak))
const uint8_t *noble_app_manifest_bytes(size_t *out_len) {
    static const uint8_t k_default_manifest[] = "noble-generic-app/v1";
    if (out_len != NULL) {
        *out_len = sizeof(k_default_manifest) - 1u;
    }
    return k_default_manifest;
}

__attribute__((weak))
void noble_app_get_extra_metrics(uint64_t *out_fast_skips, uint64_t *out_precond_rejects) {
    if (out_fast_skips != NULL) *out_fast_skips = 0ULL;
    if (out_precond_rejects != NULL) *out_precond_rejects = 0ULL;
}

/* =========================================================================
 * Virtual COM1 Serial Helpers
 * ========================================================================= */

void noble_platform_serial_puts(const char *s) {
    if (s == NULL) return;
    size_t n = plat_strlen(s);
    if (n > 0u) {
        host_serial_write((const uint8_t *)s, (uint32_t)n);
    }
}

static void serial_put_u64(uint64_t v) {
    uint8_t buf[24];
    uint8_t rev[24];
    size_t n = 0u;
    if (v == 0ULL) {
        buf[0] = (uint8_t)'0';
        host_serial_write(buf, 1u);
        return;
    }
    while (v > 0ULL && n < sizeof(rev)) {
        rev[n++] = (uint8_t)((uint8_t)'0' + (uint8_t)(v % 10ULL));
        v /= 10ULL;
    }
    for (size_t i = 0u; i < n; i++) {
        buf[i] = rev[n - 1u - i];
    }
    host_serial_write(buf, (uint32_t)n);
}

static void serial_put_hex_bytes(const uint8_t *bytes, size_t len) {
    static const char k_hex[] = "0123456789abcdef";
    uint8_t out[64];
    size_t pos = 0u;
    for (size_t i = 0u; i < len; i++) {
        out[pos++] = (uint8_t)k_hex[(bytes[i] >> 4) & 0xFu];
        out[pos++] = (uint8_t)k_hex[bytes[i] & 0xFu];
        if (pos == sizeof(out)) {
            host_serial_write(out, (uint32_t)pos);
            pos = 0u;
        }
    }
    if (pos > 0u) {
        host_serial_write(out, (uint32_t)pos);
    }
}

/* =========================================================================
 * Freestanding Zero-Libc BLAKE3 ("noble-pcc-text/v1\0" || manifest)
 * ========================================================================= */

static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static const uint8_t B3_MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

#define B3_CHUNK_START 1u
#define B3_CHUNK_END   2u
#define B3_PARENT      4u
#define B3_ROOT        8u

static inline uint32_t b3_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t b3_load_le32(const uint8_t *p) {
    return ((uint32_t)p[0]) |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static inline void b3_store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = b3_rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];
    s[b] = b3_rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my;
    s[d] = b3_rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];
    s[b] = b3_rotr32(s[b] ^ s[c], 7u);
}

static void b3_compress(
    const uint32_t cv[8],
    const uint32_t block_words[16],
    uint64_t counter,
    uint32_t block_len,
    uint32_t flags,
    uint32_t out[16]) {
    uint32_t s[16];
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8]  = B3_IV[0];
    s[9]  = B3_IV[1];
    s[10] = B3_IV[2];
    s[11] = B3_IV[3];
    s[12] = (uint32_t)(counter & 0xFFFFFFFFu);
    s[13] = (uint32_t)(counter >> 32);
    s[14] = block_len;
    s[15] = flags;

    uint32_t m[16];
    for (int i = 0; i < 16; i++) m[i] = block_words[i];

    for (int r = 0; r < 7; r++) {
        b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
        b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
        b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
        b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
        b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
        b3_g(s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(s, 2, 7,  8, 13, m[12], m[13]);
        b3_g(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {
            uint32_t perm[16];
            for (int i = 0; i < 16; i++) perm[i] = m[B3_MSG_PERM[i]];
            memcpy(m, perm, sizeof(m));
        }
    }
    for (int i = 0; i < 8; i++) {
        out[i] = s[i] ^ s[i + 8];
        out[i + 8] = s[i + 8] ^ cv[i];
    }
}

static void b3_chunk_cv(
    const uint8_t *chunk,
    size_t len,
    uint64_t chunk_counter,
    int is_root,
    uint32_t out_cv[8]) {
    uint32_t cv[8];
    memcpy(cv, B3_IV, sizeof(cv));
    uint32_t out16[16];
    if (len == 0u) {
        uint32_t words[16];
        memset(words, 0, sizeof(words));
        uint32_t flags = B3_CHUNK_START | B3_CHUNK_END | (is_root ? B3_ROOT : 0u);
        b3_compress(cv, words, chunk_counter, 0u, flags, out16);
        memcpy(out_cv, out16, 32u);
        return;
    }
    size_t off = 0u;
    while (off < len) {
        size_t blen = len - off;
        if (blen > 64u) blen = 64u;
        uint8_t blk[64];
        memset(blk, 0, 64u);
        memcpy(blk, chunk + off, blen);
        uint32_t words[16];
        for (int i = 0; i < 16; i++) words[i] = b3_load_le32(blk + 4 * i);
        uint32_t flags = 0u;
        if (off == 0u) flags |= B3_CHUNK_START;
        if (off + blen == len) {
            flags |= B3_CHUNK_END;
            if (is_root) flags |= B3_ROOT;
        }
        b3_compress(cv, words, chunk_counter, (uint32_t)blen, flags, out16);
        memcpy(cv, out16, 32u);
        off += blen;
    }
    memcpy(out_cv, cv, 32u);
}

static void noble_blake3_hash(const uint8_t *data, size_t len, uint8_t out32[32]) {
    if (len <= 1024u) {
        uint32_t cv[8];
        b3_chunk_cv(data, len, 0ULL, 1, cv);
        for (int i = 0; i < 8; i++) b3_store_le32(out32 + 4 * i, cv[i]);
        return;
    }
    uint32_t stack[16][8];
    size_t sp = 0u;
    size_t pos = 0u;
    uint64_t chunk_idx = 0ULL;
    while (pos < len) {
        size_t clen = len - pos;
        if (clen > 1024u) clen = 1024u;
        uint32_t cv[8];
        b3_chunk_cv(data + pos, clen, chunk_idx, 0, cv);
        pos += clen;
        chunk_idx++;
        uint64_t total_chunks = chunk_idx;
        if (pos < len) {
            while ((total_chunks & 1ULL) == 0ULL) {
                uint32_t parent_words[16];
                memcpy(parent_words, stack[sp - 1u], 32u);
                memcpy(parent_words + 8, cv, 32u);
                sp--;
                uint32_t out16[16];
                b3_compress(B3_IV, parent_words, 0ULL, 64u, B3_PARENT, out16);
                memcpy(cv, out16, 32u);
                total_chunks >>= 1;
            }
            memcpy(stack[sp++], cv, 32u);
        } else {
            while (sp > 1u) {
                uint32_t parent_words[16];
                memcpy(parent_words, stack[sp - 1u], 32u);
                memcpy(parent_words + 8, cv, 32u);
                sp--;
                uint32_t out16[16];
                b3_compress(B3_IV, parent_words, 0ULL, 64u, B3_PARENT, out16);
                memcpy(cv, out16, 32u);
            }
            uint32_t root_words[16];
            memcpy(root_words, stack[0], 32u);
            memcpy(root_words + 8, cv, 32u);
            uint32_t out16[16];
            b3_compress(B3_IV, root_words, 0ULL, 64u, B3_PARENT | B3_ROOT, out16);
            for (int i = 0; i < 8; i++) b3_store_le32(out32 + 4 * i, out16[i]);
            return;
        }
    }
}

static int b3_ct_equal(const uint8_t a[32], const uint8_t b[32]) {
    uint8_t diff = 0u;
    for (int i = 0; i < 32; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

/* =========================================================================
 * Platform State, Static Buffers & Exported Telemetry Struct
 * ========================================================================= */

#define WASM_RX_BUF_CAP        2048u
#define WASM_KERNEL_WASM_CAP   8192u
#define WASM_MANIFEST_BUF_CAP 10240u

typedef struct {
    uint64_t rx_frames;          /* offset 0  */
    uint64_t tx_frames;          /* offset 8  */
    uint64_t tcp_rx_bytes;       /* offset 16 */
    uint64_t tcp_tx_bytes;       /* offset 24 */
    uint64_t kernel_calls;       /* offset 32 (k1_calls) */
    uint64_t kernel_bytes;       /* offset 40 (k1_ctrl_bytes) */
    uint64_t ops_served;         /* offset 48 (cmds_served) */
    uint64_t state_items;        /* offset 56 (live_keys) */
    uint32_t boot_ok;            /* offset 64 */
    uint32_t tampered;           /* offset 68 */
    uint32_t stubbed;            /* offset 72 */
    uint32_t rx_bad_frames;      /* offset 76 */
    uint64_t fast_skips;         /* offset 80 */
    uint64_t precond_rejects;    /* offset 88 */
    uint32_t default_port;       /* offset 96 */
    uint32_t shutdown_requested; /* offset 100 */
} noble_wasm_stats_t;

static uint8_t  g_rx_eth_buf[WASM_RX_BUF_CAP] __attribute__((aligned(16)));
static uint8_t  g_kernel_wasm_buf[WASM_KERNEL_WASM_CAP];
static uint32_t g_kernel_wasm_len = 0u;
static uint8_t  g_hotswap_expected_b3[32];
static uint32_t g_hotswap_active = 0u;
static uint8_t  g_manifest_buf[WASM_MANIFEST_BUF_CAP];
static size_t   g_manifest_len = 0u;

static noble_net_state_t  g_net;
static noble_wasm_stats_t g_stats_export;
static int g_booted = 0;
static int g_last_stub_mode = 0;

static const uint8_t k_guest_mac[6] = {0x52u, 0x54u, 0x00u, 0x4eu, 0x4fu, 0x42u};

/* Assemble deterministic platform + app + live Noble-SSA compiled .wasm manifest in g_manifest_buf. */
static size_t assemble_manifest(void) {
    static const char k_hdr[] = "noble-wasm-platform/v2|";
    size_t pos = 0u;
    size_t hdr_len = sizeof(k_hdr) - 1u;
    memcpy(g_manifest_buf + pos, k_hdr, hdr_len);
    pos += hdr_len;

    const char *app_name = noble_app_name();
    size_t name_len = plat_strlen(app_name);
    if (name_len > 64u) name_len = 64u;
    memcpy(g_manifest_buf + pos, app_name, name_len);
    pos += name_len;

    g_manifest_buf[pos++] = (uint8_t)'|';
    uint16_t port = noble_app_default_port();
    g_manifest_buf[pos++] = (uint8_t)((port >> 8) & 0xFFu);
    g_manifest_buf[pos++] = (uint8_t)(port & 0xFFu);
    g_manifest_buf[pos++] = (uint8_t)'|';

    size_t app_mlen = 0u;
    const uint8_t *app_m = noble_app_manifest_bytes(&app_mlen);
    if (app_m != NULL && app_mlen > 0u) {
        size_t avail = WASM_MANIFEST_BUF_CAP - pos;
        if (app_mlen > avail) app_mlen = avail;
        memcpy(g_manifest_buf + pos, app_m, app_mlen);
        pos += app_mlen;
    }

    if (g_kernel_wasm_len > 0u) {
        static const char k_ktag[] = "|nssa_wasm:";
        size_t ktag_len = sizeof(k_ktag) - 1u;
        if (pos + ktag_len <= WASM_MANIFEST_BUF_CAP) {
            memcpy(g_manifest_buf + pos, k_ktag, ktag_len);
            pos += ktag_len;
        }
        size_t kcopy = (size_t)g_kernel_wasm_len;
        if (kcopy > WASM_MANIFEST_BUF_CAP - pos) {
            kcopy = WASM_MANIFEST_BUF_CAP - pos;
        }
        memcpy(g_manifest_buf + pos, g_kernel_wasm_buf, kcopy);
        pos += kcopy;
    }

    g_manifest_len = pos;
    return pos;
}

static void refresh_stats(void) {
    g_stats_export.rx_frames     = g_net.rx_frames;
    g_stats_export.tx_frames     = g_net.tx_frames;
    g_stats_export.tcp_rx_bytes  = g_net.tcp_rx_bytes;
    g_stats_export.tcp_tx_bytes  = g_net.tcp_tx_bytes;
    g_stats_export.rx_bad_frames = (uint32_t)g_net.rx_bad_frames;
    g_stats_export.default_port  = (uint32_t)noble_app_default_port();

    uint64_t kc = 0ULL, kb = 0ULL, ops = 0ULL, items = 0ULL;
    uint64_t fsk = 0ULL, pre = 0ULL;
    if (g_booted) {
        noble_app_get_metrics(&kc, &kb, &ops, &items);
        noble_app_get_extra_metrics(&fsk, &pre);
    }
    g_stats_export.kernel_calls    = kc;
    g_stats_export.kernel_bytes    = kb;
    g_stats_export.ops_served      = ops;
    g_stats_export.state_items     = items;
    g_stats_export.fast_skips      = fsk;
    g_stats_export.precond_rejects = pre;
}

static void wasm_emit_frame_cb(void *ctx, const uint8_t *frame, size_t len) {
    (void)ctx;
    if (frame != NULL && len > 0u) {
        host_tx_eth_frame(frame, (uint32_t)len);
    }
}

static size_t platform_tcp_rx_bridge(
    uint32_t conn_id,
    const uint8_t *rx_buf,
    size_t rx_len,
    uint8_t *tx_buf,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown) {
    return noble_app_on_rx(conn_id, rx_buf, rx_len, tx_buf, tx_cap, out_close, out_shutdown);
}

static void platform_tcp_close_bridge(uint32_t conn_id) {
    noble_app_on_close(conn_id);
}

/* =========================================================================
 * Exported WebAssembly Unikernel API
 * ========================================================================= */

__attribute__((export_name("wasm_get_rx_buf_ptr")))
uint32_t wasm_get_rx_buf_ptr(void) {
    return (uint32_t)(uintptr_t)&g_rx_eth_buf[0];
}

__attribute__((export_name("wasm_get_rx_buf_cap")))
uint32_t wasm_get_rx_buf_cap(void) {
    return (uint32_t)WASM_RX_BUF_CAP;
}

__attribute__((export_name("wasm_get_app_name_ptr")))
uint32_t wasm_get_app_name_ptr(void) {
    return (uint32_t)(uintptr_t)noble_app_name();
}

__attribute__((export_name("wasm_get_app_default_port")))
uint32_t wasm_get_app_default_port(void) {
    return (uint32_t)noble_app_default_port();
}

__attribute__((export_name("wasm_get_kernel_buf_ptr")))
uint32_t wasm_get_kernel_buf_ptr(void) {
    return (uint32_t)(uintptr_t)&g_kernel_wasm_buf[0];
}

__attribute__((export_name("wasm_get_kernel_buf_cap")))
uint32_t wasm_get_kernel_buf_cap(void) {
    return (uint32_t)WASM_KERNEL_WASM_CAP;
}

__attribute__((export_name("wasm_set_kernel_wasm_len")))
void wasm_set_kernel_wasm_len(uint32_t len) {
    if (len > WASM_KERNEL_WASM_CAP) {
        len = WASM_KERNEL_WASM_CAP;
    }
    g_kernel_wasm_len = len;
    g_manifest_len = 0u; /* Force manifest reassembly with new kernel bytes */
}

__attribute__((export_name("wasm_get_hotswap_digest_ptr")))
uint32_t wasm_get_hotswap_digest_ptr(void) {
    return (uint32_t)(uintptr_t)&g_hotswap_expected_b3[0];
}

__attribute__((export_name("wasm_set_hotswap_mode")))
void wasm_set_hotswap_mode(uint32_t enabled) {
    g_hotswap_active = (enabled != 0u) ? 1u : 0u;
}

__attribute__((export_name("wasm_get_manifest_ptr")))
uint32_t wasm_get_manifest_ptr(void) {
    if (g_manifest_len == 0u) {
        (void)assemble_manifest();
    }
    return (uint32_t)(uintptr_t)&g_manifest_buf[0];
}

__attribute__((export_name("wasm_get_manifest_len")))
uint32_t wasm_get_manifest_len(void) {
    if (g_manifest_len == 0u) {
        (void)assemble_manifest();
    }
    return (uint32_t)g_manifest_len;
}

__attribute__((export_name("wasm_get_stats_ptr")))
uint32_t wasm_get_stats_ptr(void) {
    refresh_stats();
    return (uint32_t)(uintptr_t)&g_stats_export;
}

__attribute__((export_name("wasm_boot")))
int32_t wasm_boot(int32_t tamper_mode, int32_t stub_mode) {
    g_booted = 0;
    g_last_stub_mode = (stub_mode != 0) ? 1 : 0;
    memset(&g_net, 0, sizeof(g_net));
    memset(&g_stats_export, 0, sizeof(g_stats_export));
    g_stats_export.default_port = (uint32_t)noble_app_default_port();

    noble_platform_serial_puts("[BOOT] Noble Freestanding WASM32 Unikernel Platform v2.0 (Direct Noble-SSA WASM)\n");

    /* 1. Assemble manifest (including live Noble-SSA compiled .wasm kernel bytes) and compute
     *    domain-separated BLAKE3 ("noble-pcc-text/v1\0" || manifest || nssa_kernel_wasm_bytes) */
    size_t mlen = assemble_manifest();
    static const char k_dom[] = "noble-pcc-text/v1";
    const size_t dom_len = sizeof(k_dom); /* includes trailing '\0' */

    static uint8_t b3_input[WASM_MANIFEST_BUF_CAP + sizeof(k_dom)];
    memcpy(b3_input, k_dom, dom_len);
    memcpy(b3_input + dom_len, g_manifest_buf, mlen);

    if (tamper_mode != 0) {
        /* Flip 1 bit inside the Noble-SSA compiled .wasm kernel bytes (or manifest payload)
         * to test fail-closed integrity gate. */
        size_t flip_pos = (g_kernel_wasm_len > 0u && mlen > 0u)
            ? (dom_len + mlen - 1u)
            : dom_len;
        b3_input[flip_pos] ^= 0x01u;
    }

    uint8_t actual_b3[32];
    noble_blake3_hash(b3_input, dom_len + mlen, actual_b3);

    const uint8_t *expected_b3 =
        (g_hotswap_active != 0u) ? g_hotswap_expected_b3 : NOBLE_EXPECTED_MANIFEST_BLAKE3;

    if (!b3_ct_equal(actual_b3, expected_b3)) {
        g_stats_export.boot_ok = 0u;
        g_stats_export.tampered = 1u;
        g_stats_export.stubbed = (uint32_t)g_last_stub_mode;

        noble_platform_serial_puts("[B3]   INTEGRITY MISMATCH -> FAIL-CLOSED HALT\n");
        noble_platform_serial_puts("NOBLE_WASM_TAMPER_HALT:{\"app\":\"");
        noble_platform_serial_puts(noble_app_name());
        noble_platform_serial_puts("\",\"event\":\"tamper_halt\",\"actual_blake3\":\"");
        serial_put_hex_bytes(actual_b3, 32u);
        noble_platform_serial_puts("\",\"expected_blake3\":\"");
        serial_put_hex_bytes(expected_b3, 32u);
        noble_platform_serial_puts("\",\"kernel_wasm_bytes\":");
        serial_put_u64((uint64_t)g_kernel_wasm_len);
        noble_platform_serial_puts(",\"status\":\"FAIL_CLOSED\"}\n");
        return -1;
    }

    noble_platform_serial_puts("[B3]   manifest+nssa_wasm_blake3=");
    serial_put_hex_bytes(actual_b3, 32u);
    noble_platform_serial_puts(" kernel_wasm_bytes=");
    serial_put_u64((uint64_t)g_kernel_wasm_len);
    noble_platform_serial_puts(" verified=OK\n");

    /* 2. Initialize pluggable guest app */
    noble_app_init(g_last_stub_mode);

    /* 3. Initialize real RFC 793 Ethernet/ARP/IPv4/ICMP/TCP stack (10.0.2.15:<port>) */
    uint8_t guest_ip[4] = {10u, 0u, 2u, 15u};
    uint8_t gw_ip[4]    = {10u, 0u, 2u, 2u};
    noble_net_config_t cfg;
    memset(&cfg, 0, sizeof(cfg));
    memcpy(&cfg.guest_ip_be, guest_ip, 4u);
    memcpy(&cfg.gateway_ip_be, gw_ip, 4u);
    cfg.listen_port = noble_app_default_port();
    cfg.on_rx = platform_tcp_rx_bridge;
    cfg.log_fn = noble_platform_serial_puts;

    noble_net_state_init(&g_net, k_guest_mac, &cfg);
    noble_net_set_close_cb(&g_net, platform_tcp_close_bridge);

    g_booted = 1;
    g_stats_export.boot_ok = 1u;
    g_stats_export.tampered = 0u;
    g_stats_export.stubbed = (uint32_t)g_last_stub_mode;
    refresh_stats();

    noble_platform_serial_puts("[NET]  virtual-nic mac=52:54:00:4e:4f:42 ip=10.0.2.15 gw=10.0.2.2 port=");
    serial_put_u64((uint64_t)cfg.listen_port);
    noble_platform_serial_puts("\n");

    noble_platform_serial_puts("NOBLE_WASM_UNIKERNEL_READY:{\"app\":\"");
    noble_platform_serial_puts(noble_app_name());
    noble_platform_serial_puts("\",\"ip\":\"10.0.2.15\",\"port\":");
    serial_put_u64((uint64_t)cfg.listen_port);
    noble_platform_serial_puts(",\"mac\":\"52:54:00:4e:4f:42\",\"blake3\":\"");
    serial_put_hex_bytes(actual_b3, 32u);
    noble_platform_serial_puts("\",\"kernel_wasm_bytes\":");
    serial_put_u64((uint64_t)g_kernel_wasm_len);
    noble_platform_serial_puts(",\"hotswap\":");
    serial_put_u64((uint64_t)g_hotswap_active);
    noble_platform_serial_puts(",\"stubbed\":");
    serial_put_u64((uint64_t)g_last_stub_mode);
    noble_platform_serial_puts("}\n");

    return 0;
}

__attribute__((export_name("wasm_rx_eth_frame")))
int32_t wasm_rx_eth_frame(uint32_t ptr, uint32_t len) {
    if (!g_booted || g_stats_export.tampered != 0u) {
        return -1;
    }
    if (ptr == 0u || len == 0u || len > WASM_RX_BUF_CAP) {
        return -2;
    }
    const uint8_t *frame = (const uint8_t *)(uintptr_t)ptr;
    int shutdown_req = noble_net_process_eth_frame(
        &g_net,
        frame,
        (size_t)len,
        wasm_emit_frame_cb,
        NULL);
    if (shutdown_req != 0) {
        g_stats_export.shutdown_requested = 1u;
        noble_platform_serial_puts("NOBLE_WASM_SHUTDOWN:{\"app\":\"");
        noble_platform_serial_puts(noble_app_name());
        noble_platform_serial_puts("\",\"status\":\"CLEAN_SHUTDOWN\"}\n");
    }
    refresh_stats();
    return shutdown_req;
}

__attribute__((export_name("wasm_reset")))
int32_t wasm_reset(void) {
    return wasm_boot(0, 0);
}
