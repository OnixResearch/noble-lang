//! Bare-Metal **Noble OS** Live PCC Service Loader (`OS-3`, `exec:` scheme, SIP 7 `execd`) and
//! Multi-Node Seamless Mesh (`OS-4`, `mesh:` scheme over UDP port `4242`, SIP 8 `meshd`).
//!
//! Exports freestanding zero-libc C11 (`NOBLE_MESH_H`, `NOBLE_MESH_C`) compiled exclusively when
//! `-DNOBLE_OS_MODE` is enabled, so standard 2/4/6/7/9-kernel `build-pvh-unikernel` builds stay
//! byte-identical.
//!
//! - **`exec:` loader:** a static pool of 4 dynamic Ring-0 SIPs, each owning a disjoint 4 KiB
//!   POD-only `World` arena (`[u64; 512]`, zero stored pointers; SIPs reference their arena and
//!   their bound kernel strictly by typed integer handles). Admission binds a SIP to a kernel by
//!   exact `code_blake3` against the in-guest-verified hardware-`RX` `.text.noble_verified` slot
//!   table (re-hashing the live RX slot at admission time; unknown or tampered hashes fail closed
//!   with `ERR_EXEC_UNVERIFIED_HASH`). Hot-swap enforces directional contract subsumption
//!   `c_new ⊑ c_old` (caps subset, stack and budget non-increasing) matching the Verus
//!   `noble-pcc-core::sip_loader` contract, preserving the `World` arena.
//! - **Linear live migration:** `RUNNING -> FROZEN -> TRANSFERRED` (abort `FROZEN -> RUNNING` only
//!   on an explicit peer rejection), so a transferred SIP can never execute locally again.
//! - **`mesh:` transport:** 24-byte little-endian `NMSH` v1 header matching the Verus
//!   `noble-pcc-core::mesh_proto` layout (`magic[4] version[2] op[1] hop_count[1] src_node[2]
//!   dst_node[2] cap_rights[4] seq[4] payload_len[4]`); replies use opcode `0x80 | op` with a
//!   leading little-endian `i32` status. Every request is validated (magic, version, hop limit,
//!   rights mask, exact payload length, destination node) and capability-checked
//!   (`READ` for `KV_GET`/`FS_READ`, `WRITE` for `KV_SET`/`FS_WRITE`, `EXEC` for
//!   `SIP_LOAD`/`SIP_MIGRATE`, `DELEGATE` for `CAP_DELEGATE`) before executing locally through
//!   the scheme bus (`kv:`, `fs:`, `exec:`).

/// Freestanding C11 integration header (`unikernel_mesh.h`).
pub const NOBLE_MESH_H: &str = r#"#ifndef NOBLE_UNIKERNEL_MESH_H
#define NOBLE_UNIKERNEL_MESH_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ---- OS-4 mesh wire protocol (matches `crates/noble-pcc-core/src/mesh_proto.rs`) ---- */
#define NOBLE_MESH_UDP_PORT          4242u
#define NOBLE_MESH_MAGIC             0x4E4D5348u /* "NMSH" */
#define NOBLE_MESH_VERSION           1u
#define NOBLE_MESH_HEADER_BYTES      24u
#define NOBLE_MESH_MAX_HOPS          8u
#define NOBLE_MESH_MAX_PAYLOAD       1376u
#define NOBLE_MESH_RIGHTS_ALL        0x1Fu
#define NOBLE_MESH_RESP_FLAG         0x80u

#define NOBLE_MESH_OP_PING           1u
#define NOBLE_MESH_OP_KV_GET         2u
#define NOBLE_MESH_OP_KV_SET         3u
#define NOBLE_MESH_OP_FS_READ        4u
#define NOBLE_MESH_OP_FS_WRITE       5u
#define NOBLE_MESH_OP_SIP_LOAD       6u
#define NOBLE_MESH_OP_SIP_MIGRATE    7u
#define NOBLE_MESH_OP_CAP_DELEGATE   8u

/* ---- OS-3 dynamic Ring-0 PCC service loader (`exec:`) ---- */
#define NOBLE_EXEC_MAX_SIPS             4u
#define NOBLE_EXEC_WORLD_WORDS          512u   /* 4 KiB POD-only World arena per SIP */
#define NOBLE_EXEC_NAME_MAX             15u
#define NOBLE_EXEC_REGISTRY_SLOTS       9u
#define NOBLE_EXEC_MAX_CODE_LEN         4096u
#define NOBLE_EXEC_MAX_STACK_BYTES      65536u
#define NOBLE_EXEC_MAX_STEP_BUDGET      1000000ULL
#define NOBLE_EXEC_KERNEL_STACK_NEED    256u
#define NOBLE_EXEC_DEFAULT_CAPS         0x07u  /* READ | WRITE | EXEC */
#define NOBLE_EXEC_DEFAULT_STACK        4096u
#define NOBLE_EXEC_DEFAULT_BUDGET       1024ULL
#define NOBLE_EXEC_SNAPSHOT_WORLD_BYTES 64u
#define NOBLE_EXEC_SNAPSHOT_BYTES       128u   /* name[16] code_blake3[32] caps stack budget world[64] */

typedef enum {
    NOBLE_SIP_FREE        = 0,
    NOBLE_SIP_RUNNING     = 1,
    NOBLE_SIP_FROZEN      = 2,
    NOBLE_SIP_TRANSFERRED = 3
} noble_sip_run_state_t;

/* ---- Fail-closed error codes ---- */
#define NOBLE_EXEC_OK                    0
#define NOBLE_ERR_EXEC_UNVERIFIED_HASH   (-10)
#define NOBLE_ERR_EXEC_NOT_STEPPABLE     (-11)
#define NOBLE_ERR_EXEC_POOL_FULL         (-12)
#define NOBLE_ERR_EXEC_NAME_EXISTS       (-13)
#define NOBLE_ERR_EXEC_BAD_CONTRACT      (-14)
#define NOBLE_ERR_SIP_NOT_FOUND          (-15)
#define NOBLE_ERR_SIP_NOT_RUNNING        (-16)
#define NOBLE_ERR_SIP_TRANSFERRED        (-17)
#define NOBLE_ERR_STEP_BUDGET_EXHAUSTED  (-18)
#define NOBLE_ERR_HOTSWAP_ESCALATION     (-19)
#define NOBLE_ERR_EXEC_BAD_NAME          (-20)
#define NOBLE_ERR_SIP_NOT_FROZEN         (-21)
#define NOBLE_ERR_MIGRATE_BAD_SNAPSHOT   (-22)
#define NOBLE_ERR_EXEC_CAPS_INSUFFICIENT (-23)
#define NOBLE_ERR_CAP_DENIED             (-30)
#define NOBLE_ERR_MESH_BAD_MAGIC         (-31)
#define NOBLE_ERR_MESH_BAD_VERSION       (-32)
#define NOBLE_ERR_MESH_HOP_LIMIT         (-33)
#define NOBLE_ERR_MESH_BAD_CAPS          (-34)
#define NOBLE_ERR_MESH_UNKNOWN_OP        (-35)
#define NOBLE_ERR_MESH_TIMEOUT           (-36)
#define NOBLE_ERR_MESH_ARP_TIMEOUT       (-37)
#define NOBLE_ERR_MESH_NET_DOWN          (-38)
#define NOBLE_ERR_MESH_PAYLOAD_TOO_LARGE (-39)
#define NOBLE_ERR_MESH_BAD_LEN           (-40)
#define NOBLE_ERR_MESH_WRONG_NODE        (-41)
#define NOBLE_ERR_MESH_NOT_FOUND         (-42)
#define NOBLE_ERR_MESH_REMOTE_IO         (-43)
#define NOBLE_ERR_MESH_BAD_ARGS          (-44)
#define NOBLE_ERR_MESH_BAD_REPLY         (-45)

/* In-guest `noble-pcc-text/v1` domain-separated BLAKE3 over one hardware-RX slot. */
typedef void (*noble_mesh_text_blake3_fn)(const uint8_t *rx_bytes, size_t len, uint8_t out32[32]);

typedef struct {
    const uint8_t            *slot_rx_ptrs[NOBLE_EXEC_REGISTRY_SLOTS];
    uint32_t                  slot_rx_lens[NOBLE_EXEC_REGISTRY_SLOTS];
    const uint8_t            *slot_hashes[NOBLE_EXEC_REGISTRY_SLOTS];
    noble_mesh_text_blake3_fn text_blake3_fn;
    uint32_t                  guest_ip_be;
    uint32_t                  os_sip_count;
} noble_mesh_init_t;

/* Builds the verified PCC service registry, zeroes the dynamic SIP pool and binds UDP 4242. */
void noble_mesh_init(const noble_mesh_init_t *init);

/* Arena introspection for the OS disjoint W^X arena table. */
void noble_mesh_get_arenas(
    uint64_t *exec_base,
    uint64_t *exec_len,
    uint64_t *mesh_base,
    uint64_t *mesh_len);
uint32_t noble_exec_count_state(uint32_t state);

/* exec: loader API (all fail closed with negative NOBLE_ERR_* codes). */
int     noble_exec_spawn(
    const char *name,
    const char *code_blake3_hex,
    uint32_t caps,
    uint32_t max_stack,
    uint64_t step_budget,
    uint64_t init_state_u64);
int     noble_exec_step(const char *name, uint64_t arg_u64, uint64_t *out_world0, uint64_t *out_steps);
int     noble_exec_hotswap(
    const char *name,
    const char *new_code_blake3_hex,
    uint32_t new_caps,
    uint32_t new_stack,
    uint64_t new_budget);
int     noble_sip_freeze(const char *name);
int64_t noble_sip_export_snapshot(const char *name, uint8_t *out_buf, size_t cap);
int     noble_sip_import_snapshot(const uint8_t *buf, size_t len);

size_t  noble_exec_render_list(uint8_t *out, size_t cap);
size_t  noble_exec_render_registry(uint8_t *out, size_t cap);
size_t  noble_mesh_render_stats(uint8_t *out, size_t cap);
const char *noble_mesh_err_name(int64_t code);

/* mesh: scheme paths `<peer_ip>:kv:<key>` and `<peer_ip>:fs:<file>` (rights = attenuated fd cap). */
int64_t noble_mesh_scheme_read(const char *path, uint32_t rights, uint8_t *out, size_t cap);
int64_t noble_mesh_scheme_write(const char *path, uint32_t rights, const uint8_t *data, size_t len);

/* UDP port 4242 datagram handler (server requests + client reply matching). */
size_t  noble_mesh_udp_on_rx(
    const uint8_t src_ip[4],
    uint16_t src_port,
    const uint8_t *payload,
    size_t payload_len,
    uint8_t *reply_buf,
    size_t reply_cap);

/* Shell commands: spawn/step/hotswap/freeze/sips/registry and `mesh ...`. *handled = 1 if owned. */
size_t  noble_mesh_shell_exec(
    const char *line,
    size_t line_len,
    uint8_t *out_buf,
    size_t out_cap,
    int *handled);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_UNIKERNEL_MESH_H */
"#;

/// Freestanding zero-libc C11 implementation (`unikernel_mesh.c`).
pub const NOBLE_MESH_C: &str = r##"#include "unikernel_mesh.h"
#include "unikernel_os.h"
#include "unikernel_net.h"
#include "unikernel_blk.h"

#if defined(__clang__)
#define NOBLE_MESH_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#else
#define NOBLE_MESH_NO_BUILTIN
#endif

/* Cold shell/telemetry helpers stay out-of-line to keep the RX `.text` footprint minimal. */
#define MESH_COLD __attribute__((noinline, cold))

/* ============================================================================
 * Disjoint 4 KiB-aligned arenas (0 bytes on disk, .bss NOLOAD)
 *   - execd: 4 x 4 KiB POD-only `World` arenas (u64[512]), addressed by pool index only
 *   - meshd: 8 KiB packet staging arena (client TX / client RX reply / server scratch)
 * ============================================================================ */
static uint64_t g_exec_worlds[NOBLE_EXEC_MAX_SIPS][NOBLE_EXEC_WORLD_WORDS] __attribute__((aligned(4096)));
static uint8_t  g_mesh_arena[8192] __attribute__((aligned(4096)));

#define MESH_CLIENT_TX_OFF   0u
#define MESH_CLIENT_RX_OFF   1536u
#define MESH_SERVER_TMP_OFF  4096u
#define MESH_SERVER_TMP_CAP  2048u
#define MESH_SLOT_BYTES      1536u

/* World word layout */
#define W_STATE   0u
#define W_STEPS   1u
#define W_ARG     2u
#define W_LASTRET 3u

/* Steppable kernel kinds bound by registry slot */
enum {
    EXEC_KIND_NONE     = 0,
    EXEC_KIND_FNV1A    = 1,
    EXEC_KIND_BYTES_EQ = 2,
    EXEC_KIND_CKSUM    = 3,
    EXEC_KIND_ROUTER   = 4
};

typedef uint64_t (*mesh_fnv1a_fn)(const uint8_t *input, int64_t n);
typedef int64_t  (*mesh_bytes_eq_fn)(const uint8_t *a, const uint8_t *b, int64_t n);
typedef uint64_t (*mesh_cksum_fn)(const uint8_t *data, int64_t n, uint64_t init_sum);
typedef int64_t  (*mesh_router_fn)(const uint8_t *req, uint64_t req_len, uint8_t *out_meta, uint64_t unused);

typedef struct {
    uint8_t     valid;
    uint8_t     kind;
    uint16_t    slot;
    uint32_t    code_len;
    uint32_t    stack_need;
    uint32_t    required_caps;
    uint64_t    max_step_budget;
    uint8_t     code_blake3[32];
    const char *kernel_name;
    const char *alias;
} noble_exec_registry_entry_t;

typedef struct {
    uint8_t  state;
    uint8_t  reg_idx;   /* typed integer handle into the verified registry */
    uint16_t _pad;
    uint32_t caps;
    uint32_t max_stack;
    uint32_t gen;
    uint64_t step_budget;
    uint8_t  code_blake3[32];
    char     name[16];
} noble_exec_sip_t;

typedef struct {
    uint8_t  active;
    uint8_t  got;
    uint8_t  op;
    uint8_t  _pad;
    uint8_t  peer_ip[4];
    uint32_t seq;
    uint16_t src_node;
    uint16_t _pad2;
    size_t   len;
} mesh_pending_t;

typedef struct {
    uint64_t requests_served;
    uint64_t replies_matched;
    uint64_t cap_denied;
    uint64_t bad_frames;
    uint64_t migrations_in;
    uint64_t migrations_out;
    uint64_t client_requests;
    uint64_t client_timeouts;
} mesh_stats_t;

static noble_exec_registry_entry_t g_exec_registry[NOBLE_EXEC_REGISTRY_SLOTS];
static noble_exec_sip_t            g_exec_sips[NOBLE_EXEC_MAX_SIPS];
static const uint8_t              *g_slot_rx_ptrs[NOBLE_EXEC_REGISTRY_SLOTS];
static noble_mesh_text_blake3_fn   g_text_blake3_fn = NULL;
static uint8_t                     g_guest_ip[4];
static uint16_t                    g_node_id = 0u;
static uint32_t                    g_os_sip_count = 0u;
static uint32_t                    g_mesh_seq = 0u;
static uint32_t                    g_exec_gen = 0u;
static mesh_pending_t              g_pending;
static mesh_stats_t                g_mstats;

/* ============================================================================
 * Freestanding helpers
 * ============================================================================ */
static MESH_COLD NOBLE_MESH_NO_BUILTIN void mesh_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; i++) {
        d[i] = s[i];
        __asm__ __volatile__("" ::: "memory");
    }
}

static MESH_COLD NOBLE_MESH_NO_BUILTIN void mesh_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; i++) {
        d[i] = val;
        __asm__ __volatile__("" ::: "memory");
    }
}

static MESH_COLD int mesh_ct_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    uint8_t diff = 0u;
    for (size_t i = 0u; i < n; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

static MESH_COLD size_t mesh_strlen(const char *s) {
    size_t n = 0u;
    if (s == NULL) {
        return 0u;
    }
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static MESH_COLD int mesh_tok_eq(const char *a, size_t alen, const char *lit) {
    size_t llen = mesh_strlen(lit);
    if (alen != llen) {
        return 0;
    }
    for (size_t i = 0u; i < llen; i++) {
        if (a[i] != lit[i]) {
            return 0;
        }
    }
    return 1;
}

static MESH_COLD void wr_le16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)(v >> 8);
}

static MESH_COLD void wr_le32(uint8_t *p, uint32_t v) {
    for (uint32_t i = 0u; i < 4u; i++) {
        p[i] = (uint8_t)((v >> (8u * i)) & 0xFFu);
    }
}

static MESH_COLD void wr_le64(uint8_t *p, uint64_t v) {
    for (uint32_t i = 0u; i < 8u; i++) {
        p[i] = (uint8_t)((v >> (8u * i)) & 0xFFu);
    }
}

static MESH_COLD uint16_t rd_le16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static MESH_COLD uint32_t rd_le32(const uint8_t *p) {
    uint32_t v = 0u;
    for (uint32_t i = 0u; i < 4u; i++) {
        v |= (uint32_t)p[i] << (8u * i);
    }
    return v;
}

static MESH_COLD uint64_t rd_le64(const uint8_t *p) {
    uint64_t v = 0ULL;
    for (uint32_t i = 0u; i < 8u; i++) {
        v |= (uint64_t)p[i] << (8u * i);
    }
    return v;
}

static uint64_t rotl64(uint64_t v, uint32_t r) {
    return (v << r) | (v >> (64u - r));
}

typedef struct {
    uint8_t *buf;
    size_t   cap;
    size_t   len;
} mesh_writer_t;

static void mw_init(mesh_writer_t *w, uint8_t *buf, size_t cap) {
    w->buf = buf;
    w->cap = cap;
    w->len = 0u;
}

static MESH_COLD void mw_raw(mesh_writer_t *w, const void *src, size_t n) {
    if (w->len >= w->cap || n == 0u) {
        return;
    }
    size_t avail = w->cap - w->len;
    if (n > avail) {
        n = avail;
    }
    mesh_memcpy(w->buf + w->len, src, n);
    w->len += n;
}

static MESH_COLD void mw_putc(mesh_writer_t *w, char c) {
    if (w->len < w->cap) {
        w->buf[w->len++] = (uint8_t)c;
    }
}

static MESH_COLD void mw_puts(mesh_writer_t *w, const char *s) {
    if (s != NULL) {
        mw_raw(w, s, mesh_strlen(s));
    }
}

static MESH_COLD void mw_pad(mesh_writer_t *w, size_t used, size_t width) {
    for (size_t p = used; p < width; p++) {
        mw_putc(w, ' ');
    }
}

static MESH_COLD void mw_u64(mesh_writer_t *w, uint64_t v) {
    char rev[24];
    size_t n = 0u;
    if (v == 0ULL) {
        mw_putc(w, '0');
        return;
    }
    while (v > 0ULL) {
        rev[n++] = (char)('0' + (v % 10ULL));
        v /= 10ULL;
    }
    while (n > 0u) {
        mw_putc(w, rev[--n]);
    }
}

static MESH_COLD void mw_i64(mesh_writer_t *w, int64_t v) {
    if (v < 0) {
        mw_putc(w, '-');
        mw_u64(w, (uint64_t)(-(v + 1)) + 1ULL);
        return;
    }
    mw_u64(w, (uint64_t)v);
}

static MESH_COLD void mw_hex64(mesh_writer_t *w, uint64_t v) {
    static const char HEX[] = "0123456789abcdef";
    mw_puts(w, "0x");
    for (int shift = 60; shift >= 0; shift -= 4) {
        mw_putc(w, HEX[(v >> shift) & 0xFu]);
    }
}

static MESH_COLD void mw_hex8(mesh_writer_t *w, uint32_t v) {
    static const char HEX[] = "0123456789abcdef";
    mw_puts(w, "0x");
    mw_putc(w, HEX[(v >> 4) & 0xFu]);
    mw_putc(w, HEX[v & 0xFu]);
}

static MESH_COLD void mw_hex_bytes(mesh_writer_t *w, const uint8_t *b, size_t n) {
    static const char HEX[] = "0123456789abcdef";
    for (size_t i = 0u; i < n; i++) {
        mw_putc(w, HEX[(b[i] >> 4) & 0xFu]);
        mw_putc(w, HEX[b[i] & 0xFu]);
    }
}

static MESH_COLD void mw_ip(mesh_writer_t *w, const uint8_t ip[4]) {
    for (uint32_t i = 0u; i < 4u; i++) {
        if (i > 0u) {
            mw_putc(w, '.');
        }
        mw_u64(w, (uint64_t)ip[i]);
    }
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    if (c >= 'A' && c <= 'F') {
        return c - 'A' + 10;
    }
    return -1;
}

/* Exact 64-hex-digit BLAKE3 parser (fail closed on any other length or digit). */
static MESH_COLD int parse_hex32(const char *s, size_t n, uint8_t out[32]) {
    if (s == NULL || n != 64u) {
        return 0;
    }
    for (size_t i = 0u; i < 32u; i++) {
        int hi = hex_nibble(s[2u * i]);
        int lo = hex_nibble(s[2u * i + 1u]);
        if (hi < 0 || lo < 0) {
            return 0;
        }
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return 1;
}

/* Parses decimal or 0x-prefixed hex u64 with overflow rejection. */
static MESH_COLD int parse_u64(const char *s, size_t n, uint64_t *out) {
    if (s == NULL || n == 0u || n > 20u) {
        return 0;
    }
    uint64_t v = 0ULL;
    if (n > 2u && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        if (n > 18u) {
            return 0;
        }
        for (size_t i = 2u; i < n; i++) {
            int d = hex_nibble(s[i]);
            if (d < 0) {
                return 0;
            }
            v = (v << 4) | (uint64_t)d;
        }
        *out = v;
        return 1;
    }
    for (size_t i = 0u; i < n; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        uint64_t d = (uint64_t)(s[i] - '0');
        if (v > (0xFFFFFFFFFFFFFFFFULL - d) / 10ULL) {
            return 0;
        }
        v = v * 10ULL + d;
    }
    *out = v;
    return 1;
}

static MESH_COLD int parse_ipv4(const char *s, size_t n, uint8_t out[4]) {
    uint32_t part = 0u;
    uint32_t idx = 0u;
    size_t digits = 0u;
    for (size_t i = 0u; i <= n; i++) {
        if (i == n || s[i] == '.') {
            if (digits == 0u || part > 255u || idx >= 4u) {
                return 0;
            }
            out[idx++] = (uint8_t)part;
            part = 0u;
            digits = 0u;
            continue;
        }
        if (s[i] < '0' || s[i] > '9' || digits >= 3u) {
            return 0;
        }
        part = part * 10u + (uint32_t)(s[i] - '0');
        digits++;
    }
    return idx == 4u;
}

/* Copies a bounded token into a NUL-terminated buffer; returns 0 if it does not fit. */
static MESH_COLD int tok_to_cstr(const char *t, size_t n, char *out, size_t cap) {
    if (t == NULL || n == 0u || n + 1u > cap) {
        return 0;
    }
    mesh_memcpy(out, t, n);
    out[n] = '\0';
    return 1;
}

/* ============================================================================
 * Error names
 * ============================================================================ */
const char *noble_mesh_err_name(int64_t code) {
    switch (code) {
        case NOBLE_EXEC_OK:                    return "OK";
        case NOBLE_ERR_EXEC_UNVERIFIED_HASH:   return "ERR_EXEC_UNVERIFIED_HASH";
        case NOBLE_ERR_EXEC_NOT_STEPPABLE:     return "ERR_EXEC_NOT_STEPPABLE";
        case NOBLE_ERR_EXEC_POOL_FULL:         return "ERR_EXEC_POOL_FULL";
        case NOBLE_ERR_EXEC_NAME_EXISTS:       return "ERR_EXEC_NAME_EXISTS";
        case NOBLE_ERR_EXEC_BAD_CONTRACT:      return "ERR_EXEC_BAD_CONTRACT";
        case NOBLE_ERR_SIP_NOT_FOUND:          return "ERR_SIP_NOT_FOUND";
        case NOBLE_ERR_SIP_NOT_RUNNING:        return "ERR_SIP_NOT_RUNNING";
        case NOBLE_ERR_SIP_TRANSFERRED:        return "ERR_SIP_TRANSFERRED";
        case NOBLE_ERR_STEP_BUDGET_EXHAUSTED:  return "ERR_STEP_BUDGET_EXHAUSTED";
        case NOBLE_ERR_HOTSWAP_ESCALATION:     return "ERR_HOTSWAP_ESCALATION";
        case NOBLE_ERR_EXEC_BAD_NAME:          return "ERR_EXEC_BAD_NAME";
        case NOBLE_ERR_SIP_NOT_FROZEN:         return "ERR_SIP_NOT_FROZEN";
        case NOBLE_ERR_MIGRATE_BAD_SNAPSHOT:   return "ERR_MIGRATE_BAD_SNAPSHOT";
        case NOBLE_ERR_EXEC_CAPS_INSUFFICIENT: return "ERR_EXEC_CAPS_INSUFFICIENT";
        case NOBLE_ERR_CAP_DENIED:             return "ERR_CAP_DENIED";
        case NOBLE_ERR_MESH_BAD_MAGIC:         return "ERR_MESH_BAD_MAGIC";
        case NOBLE_ERR_MESH_BAD_VERSION:       return "ERR_MESH_BAD_VERSION";
        case NOBLE_ERR_MESH_HOP_LIMIT:         return "ERR_MESH_HOP_LIMIT";
        case NOBLE_ERR_MESH_BAD_CAPS:          return "ERR_MESH_BAD_CAPS";
        case NOBLE_ERR_MESH_UNKNOWN_OP:        return "ERR_MESH_UNKNOWN_OP";
        case NOBLE_ERR_MESH_TIMEOUT:           return "ERR_MESH_TIMEOUT";
        case NOBLE_ERR_MESH_ARP_TIMEOUT:       return "ERR_MESH_ARP_TIMEOUT";
        case NOBLE_ERR_MESH_NET_DOWN:          return "ERR_MESH_NET_DOWN";
        case NOBLE_ERR_MESH_PAYLOAD_TOO_LARGE: return "ERR_MESH_PAYLOAD_TOO_LARGE";
        case NOBLE_ERR_MESH_BAD_LEN:           return "ERR_MESH_BAD_LEN";
        case NOBLE_ERR_MESH_WRONG_NODE:        return "ERR_MESH_WRONG_NODE";
        case NOBLE_ERR_MESH_NOT_FOUND:         return "ERR_MESH_NOT_FOUND";
        case NOBLE_ERR_MESH_REMOTE_IO:         return "ERR_MESH_REMOTE_IO";
        case NOBLE_ERR_MESH_BAD_ARGS:          return "ERR_MESH_BAD_ARGS";
        case NOBLE_ERR_MESH_BAD_REPLY:         return "ERR_MESH_BAD_REPLY";
        default:                               return "ERR_UNKNOWN";
    }
}

static const char *sip_state_name(uint8_t st) {
    switch (st) {
        case NOBLE_SIP_RUNNING:     return "RUNNING";
        case NOBLE_SIP_FROZEN:      return "FROZEN";
        case NOBLE_SIP_TRANSFERRED: return "TRANSFERRED";
        default:                    return "FREE";
    }
}

/* ============================================================================
 * Verified PCC Service Registry (hardware-RX `.text.noble_verified` slot table)
 * ============================================================================ */
void noble_mesh_init(const noble_mesh_init_t *init) {
    static const char *const k_names[NOBLE_EXEC_REGISTRY_SLOTS] = {
        "resp_index_lf_avx512",
        "fnv1a_hash_u8",
        "bytes_eq_avx512",
        "rfc1071_cksum_u8",
        "virtio_rx_consume_validate",
        "virtio_rx_recycle_avail",
        "virtio_tx_reclaim_used",
        "virtio_tx_submit_avail",
        "resp_cmd_router"
    };
    static const char *const k_alias[NOBLE_EXEC_REGISTRY_SLOTS] = {
        "resp_index", "fnv1a", "bytes_eq", "cksum", "virtio_consume",
        "virtio_recycle", "virtio_tx_reclaim", "virtio_tx_submit", "router"
    };
    static const uint8_t k_kind[NOBLE_EXEC_REGISTRY_SLOTS] = {
        EXEC_KIND_NONE, EXEC_KIND_FNV1A, EXEC_KIND_BYTES_EQ, EXEC_KIND_CKSUM,
        EXEC_KIND_NONE, EXEC_KIND_NONE, EXEC_KIND_NONE, EXEC_KIND_NONE, EXEC_KIND_ROUTER
    };
    static const uint32_t k_req_caps[NOBLE_EXEC_REGISTRY_SLOTS] = {
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ,
        NOBLE_CAP_RIGHT_EXEC,
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ,
        NOBLE_CAP_RIGHT_EXEC,
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE,
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE,
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE,
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE,
        NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_READ
    };

    mesh_memset(g_exec_registry, 0u, sizeof(g_exec_registry));
    mesh_memset(g_exec_sips, 0u, sizeof(g_exec_sips));
    mesh_memset(g_exec_worlds, 0u, sizeof(g_exec_worlds));
    mesh_memset(g_slot_rx_ptrs, 0u, sizeof(g_slot_rx_ptrs));
    mesh_memset(&g_pending, 0u, sizeof(g_pending));
    mesh_memset(&g_mstats, 0u, sizeof(g_mstats));
    mesh_memset(g_guest_ip, 0u, sizeof(g_guest_ip));
    g_text_blake3_fn = NULL;
    g_node_id = 0u;
    g_os_sip_count = 0u;
    g_mesh_seq = 0x4E000000u;
    g_exec_gen = 0u;
    if (init == NULL) {
        return;
    }
    g_text_blake3_fn = init->text_blake3_fn;
    g_os_sip_count = init->os_sip_count;
    mesh_memcpy(g_guest_ip, &init->guest_ip_be, 4u);
    g_node_id = (uint16_t)g_guest_ip[3];
    for (uint32_t i = 0u; i < NOBLE_EXEC_REGISTRY_SLOTS; i++) {
        noble_exec_registry_entry_t *e = &g_exec_registry[i];
        e->slot = (uint16_t)i;
        e->kind = k_kind[i];
        e->kernel_name = k_names[i];
        e->alias = k_alias[i];
        e->required_caps = k_req_caps[i];
        e->stack_need = NOBLE_EXEC_KERNEL_STACK_NEED;
        e->max_step_budget = NOBLE_EXEC_MAX_STEP_BUDGET;
        e->code_len = init->slot_rx_lens[i];
        g_slot_rx_ptrs[i] = init->slot_rx_ptrs[i];
        if (init->slot_hashes[i] != NULL && init->slot_rx_ptrs[i] != NULL &&
            e->code_len > 0u && e->code_len <= NOBLE_EXEC_MAX_CODE_LEN) {
            mesh_memcpy(e->code_blake3, init->slot_hashes[i], 32u);
            e->valid = 1u;
        }
    }
    noble_net_register_udp_port((uint16_t)NOBLE_MESH_UDP_PORT, noble_mesh_udp_on_rx);
}

void noble_mesh_get_arenas(
    uint64_t *exec_base,
    uint64_t *exec_len,
    uint64_t *mesh_base,
    uint64_t *mesh_len) {
    if (exec_base != NULL) {
        *exec_base = (uint64_t)(uintptr_t)&g_exec_worlds[0][0];
    }
    if (exec_len != NULL) {
        *exec_len = (uint64_t)sizeof(g_exec_worlds);
    }
    if (mesh_base != NULL) {
        *mesh_base = (uint64_t)(uintptr_t)&g_mesh_arena[0];
    }
    if (mesh_len != NULL) {
        *mesh_len = (uint64_t)sizeof(g_mesh_arena);
    }
}

uint32_t noble_exec_count_state(uint32_t state) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < NOBLE_EXEC_MAX_SIPS; i++) {
        if ((uint32_t)g_exec_sips[i].state == state) {
            n++;
        }
    }
    return n;
}

/* Admission: exact BLAKE3 match against the boot-verified registry AND a fresh re-hash of the
 * live hardware-RX slot bytes (detects tampering since boot). Returns registry index or error. */
static int registry_admit_hash(const uint8_t code_blake3[32]) {
    for (uint32_t i = 0u; i < NOBLE_EXEC_REGISTRY_SLOTS; i++) {
        const noble_exec_registry_entry_t *e = &g_exec_registry[i];
        if (!e->valid || !mesh_ct_eq(e->code_blake3, code_blake3, 32u)) {
            continue;
        }
        if (g_text_blake3_fn == NULL || g_slot_rx_ptrs[i] == NULL) {
            return NOBLE_ERR_EXEC_UNVERIFIED_HASH;
        }
        uint8_t live[32];
        g_text_blake3_fn(g_slot_rx_ptrs[i], (size_t)e->code_len, live);
        if (!mesh_ct_eq(live, code_blake3, 32u)) {
            return NOBLE_ERR_EXEC_UNVERIFIED_HASH; /* tampered RX slot */
        }
        if (e->kind == EXEC_KIND_NONE) {
            return NOBLE_ERR_EXEC_NOT_STEPPABLE;
        }
        return (int)i;
    }
    return NOBLE_ERR_EXEC_UNVERIFIED_HASH;
}

/* Resolves an alias (`fnv1a`, `cksum`, `router`, `bytes_eq`, ...) or an exact 64-hex hash. */
static int resolve_kernel_hash(const char *s, size_t n, uint8_t out[32]) {
    for (uint32_t i = 0u; i < NOBLE_EXEC_REGISTRY_SLOTS; i++) {
        const noble_exec_registry_entry_t *e = &g_exec_registry[i];
        if (e->valid && (mesh_tok_eq(s, n, e->alias) || mesh_tok_eq(s, n, e->kernel_name))) {
            mesh_memcpy(out, e->code_blake3, 32u);
            return 1;
        }
    }
    return parse_hex32(s, n, out);
}

static int contract_valid(uint32_t caps, uint32_t max_stack, uint64_t step_budget, uint32_t reg_idx) {
    const noble_exec_registry_entry_t *e = &g_exec_registry[reg_idx];
    if ((caps & ~NOBLE_CAP_RIGHT_ALL) != 0u) {
        return NOBLE_ERR_EXEC_BAD_CONTRACT;
    }
    if (max_stack < e->stack_need || max_stack > NOBLE_EXEC_MAX_STACK_BYTES) {
        return NOBLE_ERR_EXEC_BAD_CONTRACT;
    }
    if (step_budget == 0ULL || step_budget > e->max_step_budget) {
        return NOBLE_ERR_EXEC_BAD_CONTRACT;
    }
    if (e->code_len == 0u || e->code_len > NOBLE_EXEC_MAX_CODE_LEN) {
        return NOBLE_ERR_EXEC_BAD_CONTRACT;
    }
    if ((caps & e->required_caps) != e->required_caps) {
        return NOBLE_ERR_EXEC_CAPS_INSUFFICIENT;
    }
    return NOBLE_EXEC_OK;
}

static int name_valid(const char *name, size_t *out_len) {
    size_t n = mesh_strlen(name);
    if (n == 0u || n > NOBLE_EXEC_NAME_MAX) {
        return 0;
    }
    for (size_t i = 0u; i < n; i++) {
        char c = name[i];
        int ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                 (c >= '0' && c <= '9') || c == '_' || c == '-';
        if (!ok) {
            return 0;
        }
    }
    *out_len = n;
    return 1;
}

static int sip_find(const char *name) {
    size_t n = 0u;
    if (!name_valid(name, &n)) {
        return -1;
    }
    for (uint32_t i = 0u; i < NOBLE_EXEC_MAX_SIPS; i++) {
        if (g_exec_sips[i].state != NOBLE_SIP_FREE &&
            mesh_tok_eq(g_exec_sips[i].name, mesh_strlen(g_exec_sips[i].name), name) &&
            mesh_strlen(g_exec_sips[i].name) == n) {
            return (int)i;
        }
    }
    return -1;
}

/* Allocates a disjoint pool slot: prefers FREE, else reclaims the oldest TRANSFERRED tombstone. */
static int sip_alloc(void) {
    for (uint32_t i = 0u; i < NOBLE_EXEC_MAX_SIPS; i++) {
        if (g_exec_sips[i].state == NOBLE_SIP_FREE) {
            return (int)i;
        }
    }
    int best = -1;
    uint32_t best_gen = 0xFFFFFFFFu;
    for (uint32_t i = 0u; i < NOBLE_EXEC_MAX_SIPS; i++) {
        if (g_exec_sips[i].state == NOBLE_SIP_TRANSFERRED && g_exec_sips[i].gen < best_gen) {
            best = (int)i;
            best_gen = g_exec_sips[i].gen;
        }
    }
    return best;
}

static int exec_spawn_raw(
    const char *name,
    const uint8_t code_blake3[32],
    uint32_t caps,
    uint32_t max_stack,
    uint64_t step_budget,
    uint64_t init_state) {
    size_t nlen = 0u;
    if (!name_valid(name, &nlen)) {
        return NOBLE_ERR_EXEC_BAD_NAME;
    }
    int reg = registry_admit_hash(code_blake3);
    if (reg < 0) {
        return reg;
    }
    int crc = contract_valid(caps, max_stack, step_budget, (uint32_t)reg);
    if (crc != NOBLE_EXEC_OK) {
        return crc;
    }
    int existing = sip_find(name);
    if (existing >= 0) {
        if (g_exec_sips[existing].state != NOBLE_SIP_TRANSFERRED) {
            return NOBLE_ERR_EXEC_NAME_EXISTS;
        }
        mesh_memset(&g_exec_sips[existing], 0u, sizeof(g_exec_sips[existing]));
    }
    int idx = sip_alloc();
    if (idx < 0) {
        return NOBLE_ERR_EXEC_POOL_FULL;
    }
    noble_exec_sip_t *s = &g_exec_sips[idx];
    mesh_memset(s, 0u, sizeof(*s));
    mesh_memset(&g_exec_worlds[idx][0], 0u, sizeof(g_exec_worlds[idx]));
    s->reg_idx = (uint8_t)reg;
    s->caps = caps;
    s->max_stack = max_stack;
    s->step_budget = step_budget;
    s->gen = ++g_exec_gen;
    mesh_memcpy(s->code_blake3, code_blake3, 32u);
    mesh_memcpy(s->name, name, nlen);
    s->name[nlen] = '\0';
    g_exec_worlds[idx][W_STATE] = init_state;
    g_exec_worlds[idx][W_STEPS] = 0ULL;
    s->state = NOBLE_SIP_RUNNING;
    return idx;
}

int noble_exec_spawn(
    const char *name,
    const char *code_blake3_hex,
    uint32_t caps,
    uint32_t max_stack,
    uint64_t step_budget,
    uint64_t init_state_u64) {
    uint8_t h[32];
    if (!parse_hex32(code_blake3_hex, mesh_strlen(code_blake3_hex), h)) {
        return NOBLE_ERR_EXEC_UNVERIFIED_HASH;
    }
    return exec_spawn_raw(name, h, caps, max_stack, step_budget, init_state_u64);
}

/* Invokes the bound PCC-verified kernel over the SIP's own World arena bytes, honoring each
 * kernel's proved call-contract preconditions (readable span, n bounds, disjoint out_meta). */
static int exec_invoke_kernel(uint32_t idx, uint64_t *out_ret) {
    const noble_exec_sip_t *s = &g_exec_sips[idx];
    const noble_exec_registry_entry_t *e = &g_exec_registry[s->reg_idx];
    const uint8_t *rx = g_slot_rx_ptrs[s->reg_idx];
    uint64_t *world = &g_exec_worlds[idx][0];
    uint8_t *wb = (uint8_t *)world;
    if (rx == NULL || !e->valid || !mesh_ct_eq(e->code_blake3, s->code_blake3, 32u)) {
        return NOBLE_ERR_EXEC_UNVERIFIED_HASH;
    }
    switch (e->kind) {
        case EXEC_KIND_FNV1A: {
            mesh_fnv1a_fn fn = (mesh_fnv1a_fn)(uintptr_t)rx;
            uint64_t h = fn(wb, 24);
            world[W_STATE] = h;
            *out_ret = h;
            return NOBLE_EXEC_OK;
        }
        case EXEC_KIND_CKSUM: {
            mesh_cksum_fn fn = (mesh_cksum_fn)(uintptr_t)rx;
            uint64_t c = fn(wb, 24, 0ULL) & 0xFFFFULL;
            world[W_STATE] = rotl64(world[W_STATE], 16u) ^ c;
            *out_ret = c;
            return NOBLE_EXEC_OK;
        }
        case EXEC_KIND_BYTES_EQ: {
            mesh_bytes_eq_fn fn = (mesh_bytes_eq_fn)(uintptr_t)rx;
            int64_t eq = fn(wb + (W_STATE * 8u), wb + (W_ARG * 8u), 8);
            world[W_STATE] = rotl64(world[W_STATE], 1u) ^ (uint64_t)eq ^ world[W_ARG];
            *out_ret = (uint64_t)eq;
            return NOBLE_EXEC_OK;
        }
        case EXEC_KIND_ROUTER: {
            static const char k_ping[] = "*1\r\n$4\r\nPING\r\n";
            mesh_router_fn fn = (mesh_router_fn)(uintptr_t)rx;
            uint8_t *req = wb + 256u;
            uint8_t *meta = wb + 512u; /* 64 B, disjoint from req */
            size_t rlen = sizeof(k_ping) - 1u;
            mesh_memcpy(req, k_ping, rlen);
            mesh_memset(meta, 0u, 64u);
            int64_t r = fn(req, (uint64_t)rlen, meta, 0ULL);
            world[W_STATE] = rotl64(world[W_STATE], 8u) ^ (uint64_t)r ^ world[W_ARG];
            *out_ret = (uint64_t)r;
            return NOBLE_EXEC_OK;
        }
        default:
            return NOBLE_ERR_EXEC_NOT_STEPPABLE;
    }
}

int noble_exec_step(const char *name, uint64_t arg_u64, uint64_t *out_world0, uint64_t *out_steps) {
    int idx = sip_find(name);
    if (idx < 0) {
        return NOBLE_ERR_SIP_NOT_FOUND;
    }
    noble_exec_sip_t *s = &g_exec_sips[idx];
    if (s->state == NOBLE_SIP_TRANSFERRED) {
        return NOBLE_ERR_SIP_TRANSFERRED; /* permanently refused: zero split-brain */
    }
    if (s->state != NOBLE_SIP_RUNNING) {
        return NOBLE_ERR_SIP_NOT_RUNNING;
    }
    uint64_t *world = &g_exec_worlds[idx][0];
    if (world[W_STEPS] >= s->step_budget) {
        return NOBLE_ERR_STEP_BUDGET_EXHAUSTED;
    }
    world[W_ARG] = arg_u64;
    uint64_t ret = 0ULL;
    int rc = exec_invoke_kernel((uint32_t)idx, &ret);
    if (rc != NOBLE_EXEC_OK) {
        return rc;
    }
    world[W_LASTRET] = ret;
    world[W_STEPS] += 1ULL;
    if (out_world0 != NULL) {
        *out_world0 = world[W_STATE];
    }
    if (out_steps != NULL) {
        *out_steps = world[W_STEPS];
    }
    return idx;
}

/* Directional contract subsumption `c_new ⊑ c_old` (Verus `check_hotswap_subsumption`). */
static int hotswap_raw(
    const char *name,
    const uint8_t new_hash[32],
    uint32_t new_caps,
    uint32_t new_stack,
    uint64_t new_budget) {
    int idx = sip_find(name);
    if (idx < 0) {
        return NOBLE_ERR_SIP_NOT_FOUND;
    }
    noble_exec_sip_t *s = &g_exec_sips[idx];
    if (s->state == NOBLE_SIP_TRANSFERRED) {
        return NOBLE_ERR_SIP_TRANSFERRED;
    }
    if (s->state != NOBLE_SIP_RUNNING) {
        return NOBLE_ERR_SIP_NOT_RUNNING;
    }
    if ((new_caps & ~NOBLE_CAP_RIGHT_ALL) != 0u ||
        (new_caps & ~s->caps) != 0u ||
        new_stack > s->max_stack ||
        new_budget > s->step_budget) {
        return NOBLE_ERR_HOTSWAP_ESCALATION;
    }
    int reg = registry_admit_hash(new_hash);
    if (reg < 0) {
        return reg;
    }
    int crc = contract_valid(new_caps, new_stack, new_budget, (uint32_t)reg);
    if (crc != NOBLE_EXEC_OK) {
        return crc;
    }
    if (g_exec_worlds[idx][W_STEPS] > new_budget) {
        return NOBLE_ERR_EXEC_BAD_CONTRACT;
    }
    /* Live swap of the bound code identity; World arena (state, steps) preserved verbatim. */
    s->reg_idx = (uint8_t)reg;
    mesh_memcpy(s->code_blake3, new_hash, 32u);
    s->caps = new_caps;
    s->max_stack = new_stack;
    s->step_budget = new_budget;
    return idx;
}

int noble_exec_hotswap(
    const char *name,
    const char *new_code_blake3_hex,
    uint32_t new_caps,
    uint32_t new_stack,
    uint64_t new_budget) {
    uint8_t h[32];
    if (!parse_hex32(new_code_blake3_hex, mesh_strlen(new_code_blake3_hex), h)) {
        return NOBLE_ERR_EXEC_UNVERIFIED_HASH;
    }
    return hotswap_raw(name, h, new_caps, new_stack, new_budget);
}

/* ============================================================================
 * Linear live-migration state machine: RUNNING -> FROZEN -> TRANSFERRED
 * ============================================================================ */
int noble_sip_freeze(const char *name) {
    int idx = sip_find(name);
    if (idx < 0) {
        return NOBLE_ERR_SIP_NOT_FOUND;
    }
    if (g_exec_sips[idx].state == NOBLE_SIP_TRANSFERRED) {
        return NOBLE_ERR_SIP_TRANSFERRED;
    }
    if (g_exec_sips[idx].state != NOBLE_SIP_RUNNING) {
        return NOBLE_ERR_SIP_NOT_RUNNING;
    }
    g_exec_sips[idx].state = NOBLE_SIP_FROZEN;
    return idx;
}

/* Abort path (FROZEN -> RUNNING) taken only on an explicit peer rejection before transfer. */
static int sip_thaw(const char *name) {
    int idx = sip_find(name);
    if (idx < 0) {
        return NOBLE_ERR_SIP_NOT_FOUND;
    }
    if (g_exec_sips[idx].state != NOBLE_SIP_FROZEN) {
        return NOBLE_ERR_SIP_NOT_FROZEN;
    }
    g_exec_sips[idx].state = NOBLE_SIP_RUNNING;
    return idx;
}

static void sip_serialize(uint32_t idx, uint8_t out[NOBLE_EXEC_SNAPSHOT_BYTES]) {
    const noble_exec_sip_t *s = &g_exec_sips[idx];
    mesh_memset(out, 0u, NOBLE_EXEC_SNAPSHOT_BYTES);
    mesh_memcpy(out + 0u, s->name, mesh_strlen(s->name));
    mesh_memcpy(out + 16u, s->code_blake3, 32u);
    wr_le32(out + 48u, s->caps);
    wr_le32(out + 52u, s->max_stack);
    wr_le64(out + 56u, s->step_budget);
    for (uint32_t i = 0u; i < NOBLE_EXEC_SNAPSHOT_WORLD_BYTES / 8u; i++) {
        wr_le64(out + 64u + 8u * i, g_exec_worlds[idx][i]);
    }
}

int64_t noble_sip_export_snapshot(const char *name, uint8_t *out_buf, size_t cap) {
    int idx = sip_find(name);
    if (idx < 0) {
        return NOBLE_ERR_SIP_NOT_FOUND;
    }
    if (out_buf == NULL || cap < NOBLE_EXEC_SNAPSHOT_BYTES) {
        return NOBLE_ERR_MESH_BAD_ARGS;
    }
    if (g_exec_sips[idx].state == NOBLE_SIP_TRANSFERRED) {
        return NOBLE_ERR_SIP_TRANSFERRED;
    }
    if (g_exec_sips[idx].state != NOBLE_SIP_FROZEN) {
        return NOBLE_ERR_SIP_NOT_FROZEN;
    }
    sip_serialize((uint32_t)idx, out_buf);
    g_exec_sips[idx].state = NOBLE_SIP_TRANSFERRED;
    return (int64_t)NOBLE_EXEC_SNAPSHOT_BYTES;
}

int noble_sip_import_snapshot(const uint8_t *buf, size_t len) {
    if (buf == NULL || len != NOBLE_EXEC_SNAPSHOT_BYTES) {
        return NOBLE_ERR_MIGRATE_BAD_SNAPSHOT;
    }
    char name[16];
    size_t nlen = 0u;
    while (nlen < 16u && buf[nlen] != 0u) {
        nlen++;
    }
    if (nlen == 0u || nlen > NOBLE_EXEC_NAME_MAX) {
        return NOBLE_ERR_MIGRATE_BAD_SNAPSHOT;
    }
    for (size_t i = nlen; i < 16u; i++) {
        if (buf[i] != 0u) {
            return NOBLE_ERR_MIGRATE_BAD_SNAPSHOT;
        }
    }
    mesh_memcpy(name, buf, nlen);
    name[nlen] = '\0';
    uint32_t caps = rd_le32(buf + 48u);
    uint32_t stack = rd_le32(buf + 52u);
    uint64_t budget = rd_le64(buf + 56u);
    uint64_t steps = rd_le64(buf + 64u + 8u * W_STEPS);
    if (steps > budget) {
        return NOBLE_ERR_MIGRATE_BAD_SNAPSHOT;
    }
    /* Cryptographic admission on the receiving node: same verified-registry path as spawn. */
    int idx = exec_spawn_raw(name, buf + 16u, caps, stack, budget, 0ULL);
    if (idx < 0) {
        return idx;
    }
    for (uint32_t i = 0u; i < NOBLE_EXEC_SNAPSHOT_WORLD_BYTES / 8u; i++) {
        g_exec_worlds[idx][i] = rd_le64(buf + 64u + 8u * i);
    }
    g_mstats.migrations_in++;
    return idx;
}

/* ============================================================================
 * Renderers (`exec:list`, `exec:registry`, `mesh:stats`)
 * ============================================================================ */
size_t noble_exec_render_list(uint8_t *out, size_t cap) {
    mesh_writer_t w;
    mw_init(&w, out, cap);
    mw_puts(&w, "DYN NAME            STATE       KERNEL     CODE_BLAKE3_16   CAPS WORLD0             STEPS/BUDGET\n");
    uint32_t shown = 0u;
    for (uint32_t i = 0u; i < NOBLE_EXEC_MAX_SIPS; i++) {
        const noble_exec_sip_t *s = &g_exec_sips[i];
        if (s->state == NOBLE_SIP_FREE) {
            continue;
        }
        shown++;
        const char *kn = g_exec_registry[s->reg_idx].alias;
        mw_u64(&w, (uint64_t)i);
        mw_puts(&w, "   ");
        mw_puts(&w, s->name);
        mw_pad(&w, mesh_strlen(s->name), 16u);
        mw_puts(&w, sip_state_name(s->state));
        mw_pad(&w, mesh_strlen(sip_state_name(s->state)), 12u);
        mw_puts(&w, kn);
        mw_pad(&w, mesh_strlen(kn), 11u);
        mw_hex_bytes(&w, s->code_blake3, 8u);
        mw_putc(&w, ' ');
        mw_hex8(&w, s->caps);
        mw_putc(&w, ' ');
        mw_hex64(&w, g_exec_worlds[i][W_STATE]);
        mw_putc(&w, ' ');
        mw_u64(&w, g_exec_worlds[i][W_STEPS]);
        mw_putc(&w, '/');
        mw_u64(&w, s->step_budget);
        mw_putc(&w, '\n');
    }
    mw_puts(&w, "dynamic_sips=");
    mw_u64(&w, (uint64_t)shown);
    mw_puts(&w, " running=");
    mw_u64(&w, (uint64_t)noble_exec_count_state(NOBLE_SIP_RUNNING));
    mw_puts(&w, " pool=");
    mw_u64(&w, (uint64_t)NOBLE_EXEC_MAX_SIPS);
    mw_puts(&w, " world_arena_bytes=4096\n");
    return w.len;
}

size_t noble_exec_render_registry(uint8_t *out, size_t cap) {
    mesh_writer_t w;
    mw_init(&w, out, cap);
    mw_puts(&w, "SLOT ALIAS             LEN  STEP REQ_CAPS BLAKE3\n");
    for (uint32_t i = 0u; i < NOBLE_EXEC_REGISTRY_SLOTS; i++) {
        const noble_exec_registry_entry_t *e = &g_exec_registry[i];
        mw_u64(&w, (uint64_t)i);
        mw_puts(&w, "    ");
        mw_puts(&w, e->alias != NULL ? e->alias : "-");
        mw_pad(&w, mesh_strlen(e->alias), 18u);
        mw_u64(&w, (uint64_t)e->code_len);
        mw_putc(&w, ' ');
        mw_puts(&w, e->kind != EXEC_KIND_NONE ? "yes  " : "no   ");
        mw_hex8(&w, e->required_caps);
        mw_puts(&w, "     ");
        if (e->valid) {
            mw_hex_bytes(&w, e->code_blake3, 32u);
        } else {
            mw_puts(&w, "(unverified)");
        }
        mw_putc(&w, '\n');
    }
    return w.len;
}

size_t noble_mesh_render_stats(uint8_t *out, size_t cap) {
    mesh_writer_t w;
    mw_init(&w, out, cap);
    uint64_t urx = 0ULL, utx = 0ULL, ubad = 0ULL, arp = 0ULL;
    noble_net_get_udp_stats(&urx, &utx, &ubad, &arp);
    mw_puts(&w, "node=");
    mw_u64(&w, (uint64_t)g_node_id);
    mw_puts(&w, " ip=");
    mw_ip(&w, g_guest_ip);
    mw_puts(&w, " udp_port=");
    mw_u64(&w, (uint64_t)NOBLE_MESH_UDP_PORT);
    mw_puts(&w, " net_ready=");
    mw_u64(&w, (uint64_t)noble_net_is_ready());
    mw_puts(&w, "\nudp_rx=");
    mw_u64(&w, urx);
    mw_puts(&w, " udp_tx=");
    mw_u64(&w, utx);
    mw_puts(&w, " udp_bad=");
    mw_u64(&w, ubad);
    mw_puts(&w, " arp_learned=");
    mw_u64(&w, arp);
    mw_puts(&w, "\nrequests_served=");
    mw_u64(&w, g_mstats.requests_served);
    mw_puts(&w, " replies_matched=");
    mw_u64(&w, g_mstats.replies_matched);
    mw_puts(&w, " cap_denied=");
    mw_u64(&w, g_mstats.cap_denied);
    mw_puts(&w, " bad_frames=");
    mw_u64(&w, g_mstats.bad_frames);
    mw_puts(&w, "\nclient_requests=");
    mw_u64(&w, g_mstats.client_requests);
    mw_puts(&w, " client_timeouts=");
    mw_u64(&w, g_mstats.client_timeouts);
    mw_puts(&w, " migrations_in=");
    mw_u64(&w, g_mstats.migrations_in);
    mw_puts(&w, " migrations_out=");
    mw_u64(&w, g_mstats.migrations_out);
    mw_putc(&w, '\n');
    return w.len;
}

/* ============================================================================
 * Mesh wire header (24 bytes, little-endian, matches Verus `mesh_proto`)
 * ============================================================================ */
typedef struct {
    uint32_t magic;
    uint16_t version;
    uint8_t  op;
    uint8_t  hop_count;
    uint16_t src_node;
    uint16_t dst_node;
    uint32_t cap_rights;
    uint32_t seq;
    uint32_t payload_len;
} mesh_hdr_t;

static void mesh_hdr_encode(const mesh_hdr_t *h, uint8_t out[NOBLE_MESH_HEADER_BYTES]) {
    wr_le32(out + 0u, h->magic);
    wr_le16(out + 4u, h->version);
    out[6] = h->op;
    out[7] = h->hop_count;
    wr_le16(out + 8u, h->src_node);
    wr_le16(out + 10u, h->dst_node);
    wr_le32(out + 12u, h->cap_rights);
    wr_le32(out + 16u, h->seq);
    wr_le32(out + 20u, h->payload_len);
}

static void mesh_hdr_decode(const uint8_t in[NOBLE_MESH_HEADER_BYTES], mesh_hdr_t *h) {
    h->magic = rd_le32(in + 0u);
    h->version = rd_le16(in + 4u);
    h->op = in[6];
    h->hop_count = in[7];
    h->src_node = rd_le16(in + 8u);
    h->dst_node = rd_le16(in + 10u);
    h->cap_rights = rd_le32(in + 12u);
    h->seq = rd_le32(in + 16u);
    h->payload_len = rd_le32(in + 20u);
}

static uint32_t mesh_required_right(uint8_t op) {
    switch (op) {
        case NOBLE_MESH_OP_PING:         return 0u;
        case NOBLE_MESH_OP_KV_GET:       return NOBLE_CAP_RIGHT_READ;
        case NOBLE_MESH_OP_FS_READ:      return NOBLE_CAP_RIGHT_READ;
        case NOBLE_MESH_OP_KV_SET:       return NOBLE_CAP_RIGHT_WRITE;
        case NOBLE_MESH_OP_FS_WRITE:     return NOBLE_CAP_RIGHT_WRITE;
        case NOBLE_MESH_OP_SIP_LOAD:     return NOBLE_CAP_RIGHT_EXEC;
        case NOBLE_MESH_OP_SIP_MIGRATE:  return NOBLE_CAP_RIGHT_EXEC;
        case NOBLE_MESH_OP_CAP_DELEGATE: return NOBLE_CAP_RIGHT_DELEGATE;
        default:                         return 0xFFFFFFFFu;
    }
}

/* Builds `<scheme><name>` NUL-terminated URL; returns 0 if it does not fit. */
static int mesh_make_url(char *url, size_t cap, const char *scheme, const uint8_t *name, size_t nlen) {
    size_t slen = mesh_strlen(scheme);
    if (nlen == 0u || slen + nlen + 1u > cap) {
        return 0;
    }
    for (size_t i = 0u; i < nlen; i++) {
        if (name[i] < 0x21u || name[i] > 0x7Eu) {
            return 0;
        }
    }
    mesh_memcpy(url, scheme, slen);
    mesh_memcpy(url + slen, name, nlen);
    url[slen + nlen] = '\0';
    return 1;
}

static int32_t mesh_map_scheme_err(int64_t rc) {
    if (rc == -3) {
        return NOBLE_ERR_MESH_NOT_FOUND;
    }
    if (rc == -2) {
        return NOBLE_ERR_CAP_DENIED;
    }
    return NOBLE_ERR_MESH_REMOTE_IO;
}

/* Executes one validated, capability-checked request locally through the scheme bus.
 * Writes op-specific reply body into `body` (cap bytes) and returns the status code. */
static int32_t mesh_server_execute(
    const mesh_hdr_t *h,
    const uint8_t *pl,
    size_t plen,
    uint8_t *body,
    size_t cap,
    size_t *out_body_len) {
    *out_body_len = 0u;
    char url[128];
    switch (h->op) {
        case NOBLE_MESH_OP_PING: {
            if (cap < 16u) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            wr_le16(body + 0u, g_node_id);
            wr_le16(body + 2u, (uint16_t)g_os_sip_count);
            wr_le16(body + 4u, (uint16_t)noble_exec_count_state(NOBLE_SIP_RUNNING));
            wr_le16(body + 6u, 0u);
            wr_le64(body + 8u, noble_os_uptime_ms());
            *out_body_len = 16u;
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_KV_GET: {
            if (!mesh_make_url(url, 124u, "kv:", pl, plen)) {
                return NOBLE_ERR_MESH_BAD_ARGS;
            }
            int fd = noble_scheme_open(8u, url, NOBLE_CAP_RIGHT_READ);
            if (fd < 0) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            int64_t n = noble_scheme_read(fd, body, cap);
            (void)noble_scheme_close(fd);
            if (n < 0) {
                return mesh_map_scheme_err(n);
            }
            *out_body_len = (size_t)n;
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_KV_SET: {
            if (plen < 2u) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            size_t klen = (size_t)rd_le16(pl);
            if (klen == 0u || 2u + klen > plen) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            if (!mesh_make_url(url, 124u, "kv:", pl + 2u, klen)) {
                return NOBLE_ERR_MESH_BAD_ARGS;
            }
            int fd = noble_scheme_open(8u, url, NOBLE_CAP_RIGHT_WRITE);
            if (fd < 0) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            int64_t n = noble_scheme_write(fd, pl + 2u + klen, plen - 2u - klen);
            (void)noble_scheme_close(fd);
            if (n < 0) {
                return mesh_map_scheme_err(n);
            }
            if (cap >= 4u) {
                wr_le32(body, (uint32_t)n);
                *out_body_len = 4u;
            }
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_FS_READ: {
            if (plen > NOBLE_CAFS_MAX_NAME_LEN || cap < 32u ||
                !mesh_make_url(url, 124u, "fs:", pl, plen)) {
                return NOBLE_ERR_MESH_BAD_ARGS;
            }
            int fd = noble_scheme_open(8u, url, NOBLE_CAP_RIGHT_READ);
            if (fd < 0) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            int64_t n = noble_scheme_read(fd, body + 32u, cap - 32u);
            (void)noble_scheme_close(fd);
            if (n < 0) {
                return (n == NOBLE_FS_ERR_NOT_FOUND) ? NOBLE_ERR_MESH_NOT_FOUND : NOBLE_ERR_MESH_REMOTE_IO;
            }
            /* BLAKE3 content address of the CAFS entry the bytes were verified against */
            mesh_memset(body, 0u, 32u);
            noble_fs_dirent_info_t de;
            for (uint32_t i = 0u; i < NOBLE_CAFS_MAX_ENTRIES; i++) {
                if (noble_fs_get_entry(i, &de) == 1 && (size_t)de.name_len == plen &&
                    mesh_ct_eq((const uint8_t *)de.name, pl, plen)) {
                    mesh_memcpy(body, de.content_blake3, 32u);
                    break;
                }
            }
            *out_body_len = 32u + (size_t)n;
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_FS_WRITE: {
            if (plen < 2u || cap < 36u) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            size_t nlen = (size_t)rd_le16(pl);
            if (nlen == 0u || nlen > NOBLE_CAFS_MAX_NAME_LEN || 2u + nlen > plen) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            if (!mesh_make_url(url, 124u, "fs:", pl + 2u, nlen)) {
                return NOBLE_ERR_MESH_BAD_ARGS;
            }
            int fd = noble_scheme_open(8u, url, NOBLE_CAP_RIGHT_WRITE);
            if (fd < 0) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            int64_t n = noble_scheme_write(fd, pl + 2u + nlen, plen - 2u - nlen);
            (void)noble_scheme_close(fd);
            if (n < 0) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            wr_le32(body, (uint32_t)n);
            noble_fs_get_last_write_blake3(body + 4u);
            *out_body_len = 36u;
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_SIP_LOAD: {
            /* name[16] code_blake3[32] caps[4] stack[4] budget[8] init[8] */
            if (plen != 72u || cap < 4u) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            char name[16];
            size_t nlen = 0u;
            while (nlen < 15u && pl[nlen] != 0u) {
                name[nlen] = (char)pl[nlen];
                nlen++;
            }
            name[nlen] = '\0';
            int rc = exec_spawn_raw(
                name, pl + 16u, rd_le32(pl + 48u), rd_le32(pl + 52u),
                rd_le64(pl + 56u), rd_le64(pl + 64u));
            if (rc < 0) {
                return rc;
            }
            wr_le32(body, (uint32_t)rc);
            *out_body_len = 4u;
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_SIP_MIGRATE: {
            if (plen != NOBLE_EXEC_SNAPSHOT_BYTES || cap < 20u) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            /* Admit through the `exec:` scheme bus (`exec:import`) */
            int fd = noble_scheme_open(8u, "exec:import", NOBLE_CAP_RIGHT_WRITE);
            if (fd < 0) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            int64_t rc = noble_scheme_write(fd, pl, plen);
            (void)noble_scheme_close(fd);
            if (rc < 0) {
                return (int32_t)rc;
            }
            uint32_t idx = (uint32_t)rc;
            if (idx >= NOBLE_EXEC_MAX_SIPS) {
                return NOBLE_ERR_MESH_REMOTE_IO;
            }
            wr_le32(body + 0u, idx);
            wr_le64(body + 4u, g_exec_worlds[idx][W_STATE]);
            wr_le64(body + 12u, g_exec_worlds[idx][W_STEPS]);
            *out_body_len = 20u;
            return NOBLE_EXEC_OK;
        }
        case NOBLE_MESH_OP_CAP_DELEGATE: {
            if (plen != 4u || cap < 5u) {
                return NOBLE_ERR_MESH_BAD_LEN;
            }
            uint32_t req = rd_le32(pl);
            if ((req & ~NOBLE_MESH_RIGHTS_ALL) != 0u) {
                return NOBLE_ERR_MESH_BAD_CAPS;
            }
            if (h->hop_count >= NOBLE_MESH_MAX_HOPS) {
                return NOBLE_ERR_MESH_HOP_LIMIT;
            }
            uint32_t child = 0u;
            if (noble_os_cap_attenuate(h->cap_rights, req, &child) != 0) {
                return NOBLE_ERR_MESH_BAD_CAPS;
            }
            wr_le32(body, child);
            body[4] = (uint8_t)(h->hop_count + 1u);
            *out_body_len = 5u;
            return NOBLE_EXEC_OK;
        }
        default:
            return NOBLE_ERR_MESH_UNKNOWN_OP;
    }
}

/* Full server path for one request datagram; returns the reply datagram length. */
static size_t mesh_server_handle(
    const mesh_hdr_t *h,
    const uint8_t *pl,
    size_t plen,
    size_t actual_plen,
    uint8_t *reply,
    size_t reply_cap) {
    if (reply_cap < NOBLE_MESH_HEADER_BYTES + 4u) {
        return 0u;
    }
    int32_t status = NOBLE_EXEC_OK;
    if (h->version != NOBLE_MESH_VERSION) {
        status = NOBLE_ERR_MESH_BAD_VERSION;
    } else if (h->hop_count > NOBLE_MESH_MAX_HOPS) {
        status = NOBLE_ERR_MESH_HOP_LIMIT;
    } else if ((h->cap_rights & ~NOBLE_MESH_RIGHTS_ALL) != 0u) {
        status = NOBLE_ERR_MESH_BAD_CAPS;
    } else if (plen > NOBLE_MESH_MAX_PAYLOAD) {
        status = NOBLE_ERR_MESH_PAYLOAD_TOO_LARGE;
    } else if (plen != actual_plen) {
        status = NOBLE_ERR_MESH_BAD_LEN;
    } else if (h->dst_node != 0u && h->dst_node != g_node_id) {
        status = NOBLE_ERR_MESH_WRONG_NODE;
    } else {
        uint32_t need = mesh_required_right(h->op);
        if (need == 0xFFFFFFFFu) {
            status = NOBLE_ERR_MESH_UNKNOWN_OP;
        } else if ((h->cap_rights & need) != need) {
            status = NOBLE_ERR_CAP_DENIED; /* attenuated capability lacks the required right */
            g_mstats.cap_denied++;
        }
    }
    size_t body_len = 0u;
    uint8_t *body = reply + NOBLE_MESH_HEADER_BYTES + 4u;
    size_t body_cap = reply_cap - NOBLE_MESH_HEADER_BYTES - 4u;
    if (body_cap > NOBLE_MESH_MAX_PAYLOAD - 4u) {
        body_cap = NOBLE_MESH_MAX_PAYLOAD - 4u;
    }
    if (status == NOBLE_EXEC_OK) {
        status = mesh_server_execute(h, pl, plen, body, body_cap, &body_len);
        if (status != NOBLE_EXEC_OK) {
            body_len = 0u;
        }
    }
    mesh_hdr_t rh;
    rh.magic = NOBLE_MESH_MAGIC;
    rh.version = NOBLE_MESH_VERSION;
    rh.op = (uint8_t)(NOBLE_MESH_RESP_FLAG | (h->op & 0x7Fu));
    rh.hop_count = (h->hop_count > NOBLE_MESH_MAX_HOPS) ? NOBLE_MESH_MAX_HOPS : h->hop_count;
    rh.src_node = g_node_id;
    rh.dst_node = h->src_node;
    rh.cap_rights = h->cap_rights & NOBLE_MESH_RIGHTS_ALL;
    rh.seq = h->seq;
    rh.payload_len = (uint32_t)(4u + body_len);
    mesh_hdr_encode(&rh, reply);
    wr_le32(reply + NOBLE_MESH_HEADER_BYTES, (uint32_t)status);
    g_mstats.requests_served++;
    return NOBLE_MESH_HEADER_BYTES + 4u + body_len;
}

size_t noble_mesh_udp_on_rx(
    const uint8_t src_ip[4],
    uint16_t src_port,
    const uint8_t *payload,
    size_t payload_len,
    uint8_t *reply_buf,
    size_t reply_cap) {
    (void)src_port;
    if (payload == NULL || payload_len < NOBLE_MESH_HEADER_BYTES) {
        g_mstats.bad_frames++;
        return 0u;
    }
    mesh_hdr_t h;
    mesh_hdr_decode(payload, &h);
    if (h.magic != NOBLE_MESH_MAGIC) {
        g_mstats.bad_frames++;
        return 0u; /* unauthenticated garbage: drop silently */
    }
    const uint8_t *pl = payload + NOBLE_MESH_HEADER_BYTES;
    size_t actual = payload_len - NOBLE_MESH_HEADER_BYTES;
    if ((h.op & NOBLE_MESH_RESP_FLAG) != 0u) {
        /* Client side: match exactly one outstanding request (peer, op, seq). */
        if (g_pending.active && !g_pending.got && h.seq == g_pending.seq &&
            (uint8_t)(h.op & 0x7Fu) == g_pending.op &&
            mesh_ct_eq(src_ip, g_pending.peer_ip, 4u) &&
            h.version == NOBLE_MESH_VERSION &&
            (size_t)h.payload_len == actual && actual >= 4u && actual <= MESH_SLOT_BYTES) {
            mesh_memcpy(&g_mesh_arena[MESH_CLIENT_RX_OFF], pl, actual);
            g_pending.len = actual;
            g_pending.src_node = h.src_node;
            g_pending.got = 1u;
            g_mstats.replies_matched++;
        } else {
            g_mstats.bad_frames++;
        }
        return 0u;
    }
    if (reply_buf == NULL) {
        return 0u;
    }
    return mesh_server_handle(&h, pl, (size_t)h.payload_len, actual, reply_buf, reply_cap);
}

/* ============================================================================
 * Mesh client (bounded, fail-closed request/response over UDP 4242)
 * ============================================================================ */
#define MESH_ARP_ATTEMPTS     5u
#define MESH_ARP_WAIT_MS      200ULL
#define MESH_SPIN_CAP         60000000ULL

static void mesh_wait_ms(uint64_t ms, int (*done)(const uint8_t *), const uint8_t *arg) {
    uint64_t t0 = noble_os_uptime_ms();
    for (uint64_t spins = 0ULL; spins < MESH_SPIN_CAP; spins++) {
        if (done != NULL && done(arg)) {
            return;
        }
        (void)noble_net_poll_nested();
        if (noble_os_uptime_ms() - t0 >= ms) {
            return;
        }
        __asm__ __volatile__("pause" ::: "memory");
    }
}

static int mesh_arp_done(const uint8_t *ip) {
    return noble_net_arp_lookup(ip, NULL);
}

static int mesh_reply_done(const uint8_t *unused) {
    (void)unused;
    return g_pending.got != 0u;
}

typedef struct {
    int32_t        status;
    uint16_t       src_node;
    uint16_t       _pad;
    uint32_t       seq;
    const uint8_t *body;
    size_t         body_len;
} mesh_reply_t;

/* Returns 0 on a matched reply (status in out->status) or a negative transport error. */
static int mesh_client_request(
    const uint8_t peer_ip[4],
    uint8_t op,
    uint32_t rights,
    const uint8_t *payload,
    size_t plen,
    uint64_t timeout_ms,
    uint32_t attempts,
    mesh_reply_t *out) {
    mesh_memset(out, 0u, sizeof(*out));
    if ((rights & ~NOBLE_MESH_RIGHTS_ALL) != 0u) {
        return NOBLE_ERR_MESH_BAD_CAPS;
    }
    if (plen > NOBLE_MESH_MAX_PAYLOAD) {
        return NOBLE_ERR_MESH_PAYLOAD_TOO_LARGE;
    }
    g_mstats.client_requests++;
    uint8_t *tx = &g_mesh_arena[MESH_CLIENT_TX_OFF];
    mesh_hdr_t h;
    h.magic = NOBLE_MESH_MAGIC;
    h.version = NOBLE_MESH_VERSION;
    h.op = op;
    h.hop_count = 0u;
    h.src_node = g_node_id;
    h.dst_node = (uint16_t)peer_ip[3];
    h.cap_rights = rights;
    h.seq = ++g_mesh_seq;
    h.payload_len = (uint32_t)plen;
    mesh_hdr_encode(&h, tx);
    if (plen > 0u && payload != tx + NOBLE_MESH_HEADER_BYTES) {
        mesh_memcpy(tx + NOBLE_MESH_HEADER_BYTES, payload, plen);
    }
    size_t dlen = NOBLE_MESH_HEADER_BYTES + plen;
    out->seq = h.seq;

    if (mesh_ct_eq(peer_ip, g_guest_ip, 4u)) {
        /* Loopback: serve locally through the identical validated server path. */
        uint8_t *rx = &g_mesh_arena[MESH_CLIENT_RX_OFF];
        size_t rlen = mesh_server_handle(&h, tx + NOBLE_MESH_HEADER_BYTES, plen, plen, rx, MESH_SLOT_BYTES);
        if (rlen < NOBLE_MESH_HEADER_BYTES + 4u) {
            return NOBLE_ERR_MESH_BAD_REPLY;
        }
        mesh_memcpy(rx, rx + NOBLE_MESH_HEADER_BYTES, rlen - NOBLE_MESH_HEADER_BYTES);
        out->status = (int32_t)rd_le32(rx);
        out->src_node = g_node_id;
        out->body = rx + 4u;
        out->body_len = rlen - NOBLE_MESH_HEADER_BYTES - 4u;
        return 0;
    }

    if (!noble_net_is_ready()) {
        return NOBLE_ERR_MESH_NET_DOWN;
    }
    if (!noble_net_arp_lookup(peer_ip, NULL)) {
        for (uint32_t a = 0u; a < MESH_ARP_ATTEMPTS && !noble_net_arp_lookup(peer_ip, NULL); a++) {
            (void)noble_net_arp_request(peer_ip);
            mesh_wait_ms(MESH_ARP_WAIT_MS, mesh_arp_done, peer_ip);
        }
        if (!noble_net_arp_lookup(peer_ip, NULL)) {
            return NOBLE_ERR_MESH_ARP_TIMEOUT;
        }
    }
    mesh_memset(&g_pending, 0u, sizeof(g_pending));
    g_pending.active = 1u;
    g_pending.op = op;
    g_pending.seq = h.seq;
    mesh_memcpy(g_pending.peer_ip, peer_ip, 4u);
    for (uint32_t a = 0u; a < attempts && !g_pending.got; a++) {
        if (noble_net_udp_send(peer_ip, (uint16_t)NOBLE_MESH_UDP_PORT, (uint16_t)NOBLE_MESH_UDP_PORT, tx, dlen) != 0) {
            g_pending.active = 0u;
            return NOBLE_ERR_MESH_NET_DOWN;
        }
        mesh_wait_ms(timeout_ms, mesh_reply_done, NULL);
    }
    g_pending.active = 0u;
    if (!g_pending.got) {
        g_mstats.client_timeouts++;
        return NOBLE_ERR_MESH_TIMEOUT;
    }
    const uint8_t *rx = &g_mesh_arena[MESH_CLIENT_RX_OFF];
    out->status = (int32_t)rd_le32(rx);
    out->src_node = g_pending.src_node;
    out->body = rx + 4u;
    out->body_len = g_pending.len - 4u;
    return 0;
}

/* ============================================================================
 * `mesh:` scheme: `<peer_ip>:kv:<key>` / `<peer_ip>:fs:<file>` with attenuated fd rights
 * ============================================================================ */
static int mesh_split_remote(const char *path, uint8_t ip[4], int *is_fs, const char **name, size_t *nlen) {
    size_t plen = mesh_strlen(path);
    size_t colon = 0u;
    while (colon < plen && path[colon] != ':') {
        colon++;
    }
    if (colon == plen || !parse_ipv4(path, colon, ip)) {
        return 0;
    }
    const char *rest = path + colon + 1u;
    size_t rlen = plen - colon - 1u;
    if (rlen > 3u && rest[0] == 'k' && rest[1] == 'v' && rest[2] == ':') {
        *is_fs = 0;
        *name = rest + 3u;
        *nlen = rlen - 3u;
        return *nlen > 0u;
    }
    if (rlen > 3u && rest[0] == 'f' && rest[1] == 's' && rest[2] == ':') {
        *is_fs = 1;
        *name = rest + 3u;
        *nlen = rlen - 3u;
        return *nlen > 0u;
    }
    return 0;
}

int64_t noble_mesh_scheme_read(const char *path, uint32_t rights, uint8_t *out, size_t cap) {
    if (path == NULL || out == NULL) {
        return NOBLE_ERR_MESH_BAD_ARGS;
    }
    if (path[0] == '\0' || mesh_tok_eq(path, mesh_strlen(path), "stats")) {
        return (int64_t)noble_mesh_render_stats(out, cap);
    }
    uint8_t ip[4];
    int is_fs = 0;
    const char *name = NULL;
    size_t nlen = 0u;
    if (!mesh_split_remote(path, ip, &is_fs, &name, &nlen)) {
        return -3;
    }
    mesh_reply_t r;
    int rc = mesh_client_request(
        ip, is_fs ? NOBLE_MESH_OP_FS_READ : NOBLE_MESH_OP_KV_GET, rights & NOBLE_MESH_RIGHTS_ALL,
        (const uint8_t *)name, nlen, 500ULL, 3u, &r);
    if (rc != 0) {
        return rc;
    }
    if (r.status != NOBLE_EXEC_OK) {
        return r.status;
    }
    const uint8_t *data = r.body;
    size_t dlen = r.body_len;
    if (is_fs) {
        if (dlen < 32u) {
            return NOBLE_ERR_MESH_BAD_REPLY;
        }
        data += 32u;
        dlen -= 32u;
    }
    size_t take = (dlen > cap) ? cap : dlen;
    mesh_memcpy(out, data, take);
    return (int64_t)take;
}

static size_t mesh_build_named_payload(uint8_t *dst, const char *name, size_t nlen, const uint8_t *data, size_t dlen) {
    wr_le16(dst, (uint16_t)nlen);
    mesh_memcpy(dst + 2u, name, nlen);
    mesh_memcpy(dst + 2u + nlen, data, dlen);
    return 2u + nlen + dlen;
}

int64_t noble_mesh_scheme_write(const char *path, uint32_t rights, const uint8_t *data, size_t len) {
    uint8_t ip[4];
    int is_fs = 0;
    const char *name = NULL;
    size_t nlen = 0u;
    if (path == NULL || data == NULL || !mesh_split_remote(path, ip, &is_fs, &name, &nlen)) {
        return -3;
    }
    if (2u + nlen + len > NOBLE_MESH_MAX_PAYLOAD) {
        return NOBLE_ERR_MESH_PAYLOAD_TOO_LARGE;
    }
    uint8_t *pl = &g_mesh_arena[MESH_CLIENT_TX_OFF + NOBLE_MESH_HEADER_BYTES];
    size_t plen = mesh_build_named_payload(pl, name, nlen, data, len);
    mesh_reply_t r;
    int rc = mesh_client_request(
        ip, is_fs ? NOBLE_MESH_OP_FS_WRITE : NOBLE_MESH_OP_KV_SET, rights & NOBLE_MESH_RIGHTS_ALL,
        pl, plen, 500ULL, 3u, &r);
    if (rc != 0) {
        return rc;
    }
    if (r.status != NOBLE_EXEC_OK) {
        return r.status;
    }
    return (int64_t)len;
}

/* ============================================================================
 * Shell commands (`spawn`, `step`, `hotswap`, `freeze`, `sips`, `registry`, `mesh ...`)
 * ============================================================================ */
#define MESH_MAX_TOKS 8u

static size_t mesh_split(const char *line, size_t len, const char *tp[MESH_MAX_TOKS], size_t tl[MESH_MAX_TOKS]) {
    size_t pos = 0u;
    size_t ntok = 0u;
    while (pos < len && ntok < MESH_MAX_TOKS) {
        while (pos < len && (line[pos] == ' ' || line[pos] == '\t' || line[pos] == '\r' || line[pos] == '\n')) {
            pos++;
        }
        if (pos >= len) {
            break;
        }
        size_t start = pos;
        while (pos < len && line[pos] != ' ' && line[pos] != '\t' && line[pos] != '\r' && line[pos] != '\n') {
            pos++;
        }
        tp[ntok] = line + start;
        tl[ntok] = pos - start;
        ntok++;
    }
    return ntok;
}

static MESH_COLD void mw_err(mesh_writer_t *w, int64_t code) {
    mw_puts(w, noble_mesh_err_name(code));
    mw_puts(w, " (");
    mw_i64(w, code);
    mw_puts(w, ")");
}

static MESH_COLD int parse_rights_tok(const char *t, size_t n, uint32_t *out) {
    uint64_t v = 0ULL;
    if (!parse_u64(t, n, &v) || v > 0xFFFFFFFFULL) {
        return 0;
    }
    *out = (uint32_t)v;
    return 1;
}

static MESH_COLD void shell_print_sip_line(mesh_writer_t *w, const char *tag, int idx) {
    const noble_exec_sip_t *s = &g_exec_sips[idx];
    mw_puts(w, tag);
    mw_putc(w, ' ');
    mw_puts(w, s->name);
    mw_puts(w, " sip_id=");
    mw_u64(w, (uint64_t)idx);
    mw_puts(w, " kernel=");
    mw_puts(w, g_exec_registry[s->reg_idx].alias);
    mw_puts(w, " code_blake3=");
    mw_hex_bytes(w, s->code_blake3, 8u);
    mw_puts(w, " caps=");
    mw_hex8(w, s->caps);
    mw_puts(w, " world0=");
    mw_hex64(w, g_exec_worlds[idx][W_STATE]);
    mw_puts(w, " steps=");
    mw_u64(w, g_exec_worlds[idx][W_STEPS]);
    mw_puts(w, " state=");
    mw_puts(w, sip_state_name(s->state));
    mw_putc(w, '\n');
}

static MESH_COLD void shell_mesh(mesh_writer_t *w, const char *line, size_t line_len,
                       const char *tp[MESH_MAX_TOKS], const size_t tl[MESH_MAX_TOKS], size_t ntok) {
    if (ntok < 3u) {
        mw_puts(w, "ERR usage: mesh ping|kv-get|kv-set|fs-read|fs-write|migrate|delegate ...\n");
        return;
    }
    const char *sub = tp[1];
    size_t sublen = tl[1];
    uint8_t ip[4];
    mesh_reply_t r;

    if (mesh_tok_eq(sub, sublen, "migrate")) {
        /* mesh migrate <name> <peer_ip> [rights_hex] */
        char name[16];
        uint32_t rights = NOBLE_EXEC_DEFAULT_CAPS;
        if (ntok < 4u || !tok_to_cstr(tp[2], tl[2], name, sizeof(name)) ||
            !parse_ipv4(tp[3], tl[3], ip) ||
            (ntok >= 5u && !parse_rights_tok(tp[4], tl[4], &rights))) {
            mw_puts(w, "ERR usage: mesh migrate <name> <peer_ip> [rights_hex]\n");
            return;
        }
        int idx = noble_sip_freeze(name);
        if (idx < 0) {
            mw_puts(w, "ERR ");
            mw_err(w, idx);
            mw_putc(w, '\n');
            return;
        }
        uint8_t *pl = &g_mesh_arena[MESH_CLIENT_TX_OFF + NOBLE_MESH_HEADER_BYTES];
        sip_serialize((uint32_t)idx, pl);
        int rc = mesh_client_request(ip, NOBLE_MESH_OP_SIP_MIGRATE, rights, pl,
                                     NOBLE_EXEC_SNAPSHOT_BYTES, 3000ULL, 1u, &r);
        if (rc != 0) {
            /* Ambiguous (no ack): stay FROZEN so the SIP can never run on both nodes. */
            mw_puts(w, "ERR ");
            mw_err(w, rc);
            mw_puts(w, " local=FROZEN\n");
            return;
        }
        if (r.status != NOBLE_EXEC_OK) {
            (void)sip_thaw(name);
            mw_puts(w, "ERR peer rejected migration: ");
            mw_err(w, r.status);
            mw_puts(w, " local=RUNNING\n");
            return;
        }
        uint8_t snap[NOBLE_EXEC_SNAPSHOT_BYTES];
        int64_t ex = noble_sip_export_snapshot(name, snap, sizeof(snap));
        if (ex < 0) {
            mw_puts(w, "ERR ");
            mw_err(w, ex);
            mw_putc(w, '\n');
            return;
        }
        g_mstats.migrations_out++;
        uint64_t peer_w0 = (r.body_len >= 20u) ? rd_le64(r.body + 4u) : 0ULL;
        uint64_t peer_steps = (r.body_len >= 20u) ? rd_le64(r.body + 12u) : 0ULL;
        mw_puts(w, "MIGRATED ");
        mw_puts(w, name);
        mw_puts(w, " -> ");
        mw_ip(w, ip);
        mw_puts(w, " world_state=");
        mw_hex64(w, g_exec_worlds[idx][W_STATE]);
        mw_puts(w, " steps=");
        mw_u64(w, g_exec_worlds[idx][W_STEPS]);
        mw_puts(w, " local=TRANSFERRED peer_node=");
        mw_u64(w, (uint64_t)r.src_node);
        mw_puts(w, " peer_world_state=");
        mw_hex64(w, peer_w0);
        mw_puts(w, " peer_steps=");
        mw_u64(w, peer_steps);
        mw_putc(w, '\n');
        return;
    }

    if (!parse_ipv4(tp[2], tl[2], ip)) {
        mw_puts(w, "ERR bad peer ip\n");
        return;
    }

    if (mesh_tok_eq(sub, sublen, "ping")) {
        int rc = mesh_client_request(ip, NOBLE_MESH_OP_PING, 0u, NULL, 0u, 500ULL, 3u, &r);
        if (rc != 0 || r.status != NOBLE_EXEC_OK || r.body_len < 16u) {
            mw_puts(w, "ERR ");
            mw_err(w, rc != 0 ? rc : (r.status != 0 ? r.status : NOBLE_ERR_MESH_BAD_REPLY));
            mw_putc(w, '\n');
            return;
        }
        mw_puts(w, "PONG ");
        mw_ip(w, ip);
        mw_puts(w, " node=");
        mw_u64(w, (uint64_t)rd_le16(r.body + 0u));
        mw_puts(w, " sips=");
        mw_u64(w, (uint64_t)rd_le16(r.body + 2u));
        mw_puts(w, " seq=");
        mw_u64(w, (uint64_t)r.seq);
        mw_puts(w, " dyn_sips=");
        mw_u64(w, (uint64_t)rd_le16(r.body + 4u));
        mw_puts(w, " peer_uptime_ms=");
        mw_u64(w, rd_le64(r.body + 8u));
        mw_putc(w, '\n');
        return;
    }

    if (mesh_tok_eq(sub, sublen, "kv-get") || mesh_tok_eq(sub, sublen, "fs-read")) {
        int is_fs = mesh_tok_eq(sub, sublen, "fs-read");
        uint32_t rights = NOBLE_CAP_RIGHT_READ;
        if (ntok < 4u || tl[3] >= 120u || (ntok >= 5u && !parse_rights_tok(tp[4], tl[4], &rights))) {
            mw_puts(w, is_fs ? "ERR usage: mesh fs-read <ip> <file> [rights_hex]\n"
                             : "ERR usage: mesh kv-get <ip> <key> [rights_hex]\n");
            return;
        }
        int rc = mesh_client_request(ip, is_fs ? NOBLE_MESH_OP_FS_READ : NOBLE_MESH_OP_KV_GET,
                                     rights, (const uint8_t *)tp[3], tl[3], 500ULL, 3u, &r);
        if (rc != 0 || r.status != NOBLE_EXEC_OK) {
            mw_puts(w, "ERR ");
            mw_err(w, rc != 0 ? rc : r.status);
            mw_putc(w, '\n');
            return;
        }
        if (is_fs) {
            if (r.body_len < 32u) {
                mw_puts(w, "ERR ERR_MESH_BAD_REPLY\n");
                return;
            }
            mw_puts(w, "OK ");
            mw_raw(w, tp[3], tl[3]);
            mw_putc(w, ' ');
            mw_u64(w, (uint64_t)(r.body_len - 32u));
            mw_puts(w, "B blake3=");
            mw_hex_bytes(w, r.body, 32u);
            mw_putc(w, '\n');
            mw_raw(w, r.body + 32u, r.body_len - 32u);
        } else {
            mw_raw(w, r.body, r.body_len);
        }
        mw_putc(w, '\n');
        return;
    }

    if (mesh_tok_eq(sub, sublen, "kv-set")) {
        /* mesh kv-set <ip> <key> <val> [rights_hex] */
        uint32_t rights = NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE;
        if (ntok < 5u || tl[3] >= 120u || (ntok >= 6u && !parse_rights_tok(tp[5], tl[5], &rights))) {
            mw_puts(w, "ERR usage: mesh kv-set <ip> <key> <val> [rights_hex]\n");
            return;
        }
        uint8_t *pl = &g_mesh_arena[MESH_CLIENT_TX_OFF + NOBLE_MESH_HEADER_BYTES];
        size_t plen = mesh_build_named_payload(pl, tp[3], tl[3], (const uint8_t *)tp[4], tl[4]);
        int rc = mesh_client_request(ip, NOBLE_MESH_OP_KV_SET, rights, pl, plen, 500ULL, 3u, &r);
        if (rc != 0 || r.status != NOBLE_EXEC_OK) {
            mw_puts(w, "ERR ");
            mw_err(w, rc != 0 ? rc : r.status);
            mw_putc(w, '\n');
            return;
        }
        mw_puts(w, "OK remote kv:");
        mw_raw(w, tp[3], tl[3]);
        mw_puts(w, " @ ");
        mw_ip(w, ip);
        mw_puts(w, " rights=");
        mw_hex8(w, rights);
        mw_putc(w, '\n');
        return;
    }

    if (mesh_tok_eq(sub, sublen, "fs-write")) {
        /* mesh fs-write <ip> <file> <text...> (remainder of the line is the content) */
        if (ntok < 5u || tl[3] == 0u || tl[3] > NOBLE_CAFS_MAX_NAME_LEN) {
            mw_puts(w, "ERR usage: mesh fs-write <ip> <file> <text...>\n");
            return;
        }
        const char *content = tp[4];
        size_t end = line_len;
        while (end > 0u && (line[end - 1u] == '\r' || line[end - 1u] == '\n' || line[end - 1u] == ' ')) {
            end--;
        }
        size_t clen = (size_t)((line + end) - content);
        if (2u + tl[3] + clen > NOBLE_MESH_MAX_PAYLOAD) {
            mw_puts(w, "ERR ERR_MESH_PAYLOAD_TOO_LARGE\n");
            return;
        }
        uint8_t *pl = &g_mesh_arena[MESH_CLIENT_TX_OFF + NOBLE_MESH_HEADER_BYTES];
        size_t plen = mesh_build_named_payload(pl, tp[3], tl[3], (const uint8_t *)content, clen);
        int rc = mesh_client_request(ip, NOBLE_MESH_OP_FS_WRITE,
                                     NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE, pl, plen, 1000ULL, 3u, &r);
        if (rc != 0 || r.status != NOBLE_EXEC_OK || r.body_len < 36u) {
            mw_puts(w, "ERR ");
            mw_err(w, rc != 0 ? rc : (r.status != 0 ? r.status : NOBLE_ERR_MESH_BAD_REPLY));
            mw_putc(w, '\n');
            return;
        }
        mw_puts(w, "OK remote fs:");
        mw_raw(w, tp[3], tl[3]);
        mw_puts(w, " @ ");
        mw_ip(w, ip);
        mw_putc(w, ' ');
        mw_u64(w, (uint64_t)rd_le32(r.body));
        mw_puts(w, "B blake3=");
        mw_hex_bytes(w, r.body + 4u, 32u);
        mw_putc(w, '\n');
        return;
    }

    if (mesh_tok_eq(sub, sublen, "delegate")) {
        /* mesh delegate <ip> <parent_rights_hex> <requested_rights_hex> */
        uint32_t parent = 0u, req = 0u;
        if (ntok < 5u || !parse_rights_tok(tp[3], tl[3], &parent) || !parse_rights_tok(tp[4], tl[4], &req)) {
            mw_puts(w, "ERR usage: mesh delegate <ip> <parent_rights_hex> <requested_rights_hex>\n");
            return;
        }
        uint8_t rq[4];
        wr_le32(rq, req);
        int rc = mesh_client_request(ip, NOBLE_MESH_OP_CAP_DELEGATE, parent, rq, 4u, 500ULL, 3u, &r);
        if (rc != 0 || r.status != NOBLE_EXEC_OK || r.body_len < 5u) {
            mw_puts(w, "ERR ");
            mw_err(w, rc != 0 ? rc : (r.status != 0 ? r.status : NOBLE_ERR_MESH_BAD_REPLY));
            mw_putc(w, '\n');
            return;
        }
        mw_puts(w, "DELEGATED child_rights=");
        mw_hex8(w, rd_le32(r.body));
        mw_puts(w, " hops=");
        mw_u64(w, (uint64_t)r.body[4]);
        mw_putc(w, '\n');
        return;
    }

    mw_puts(w, "ERR unknown mesh subcommand\n");
}

size_t noble_mesh_shell_exec(
    const char *line,
    size_t line_len,
    uint8_t *out_buf,
    size_t out_cap,
    int *handled) {
    if (handled != NULL) {
        *handled = 0;
    }
    if (line == NULL || out_buf == NULL) {
        return 0u;
    }
    const char *tp[MESH_MAX_TOKS];
    size_t tl[MESH_MAX_TOKS];
    size_t ntok = mesh_split(line, line_len, tp, tl);
    if (ntok == 0u) {
        return 0u;
    }
    mesh_writer_t w;
    mw_init(&w, out_buf, out_cap);

    if (mesh_tok_eq(tp[0], tl[0], "mesh")) {
        if (handled != NULL) {
            *handled = 1;
        }
        shell_mesh(&w, line, line_len, tp, tl, ntok);
        return w.len;
    }

    if (mesh_tok_eq(tp[0], tl[0], "sips")) {
        if (handled != NULL) {
            *handled = 1;
        }
        return noble_exec_render_list(out_buf, out_cap);
    }

    if (mesh_tok_eq(tp[0], tl[0], "registry")) {
        if (handled != NULL) {
            *handled = 1;
        }
        return noble_exec_render_registry(out_buf, out_cap);
    }

    if (mesh_tok_eq(tp[0], tl[0], "spawn")) {
        /* spawn <name> <kernel_alias_or_blake3> [init_u64] */
        if (handled != NULL) {
            *handled = 1;
        }
        char name[16];
        uint8_t h[32];
        uint64_t init = 0ULL;
        if (ntok < 3u || !tok_to_cstr(tp[1], tl[1], name, sizeof(name)) ||
            (ntok >= 4u && !parse_u64(tp[3], tl[3], &init))) {
            mw_puts(&w, "ERR usage: spawn <name> <fnv1a|cksum|router|bytes_eq|blake3_hex64> [init_u64]\n");
            return w.len;
        }
        if (!resolve_kernel_hash(tp[2], tl[2], h)) {
            mw_puts(&w, "ERR ");
            mw_err(&w, NOBLE_ERR_EXEC_UNVERIFIED_HASH);
            mw_puts(&w, " unknown kernel alias or malformed BLAKE3\n");
            return w.len;
        }
        int rc = exec_spawn_raw(name, h, NOBLE_EXEC_DEFAULT_CAPS, NOBLE_EXEC_DEFAULT_STACK,
                                NOBLE_EXEC_DEFAULT_BUDGET, init);
        if (rc < 0) {
            mw_puts(&w, "ERR ");
            mw_err(&w, rc);
            if (rc == NOBLE_ERR_EXEC_UNVERIFIED_HASH) {
                mw_puts(&w, " code_blake3=");
                mw_hex_bytes(&w, h, 8u);
                mw_puts(&w, " not in hardware-RX verified registry");
            }
            mw_putc(&w, '\n');
            return w.len;
        }
        shell_print_sip_line(&w, "SPAWNED", rc);
        return w.len;
    }

    if (mesh_tok_eq(tp[0], tl[0], "step")) {
        /* step <name> [arg_u64] */
        if (handled != NULL) {
            *handled = 1;
        }
        char name[16];
        uint64_t arg = 0ULL;
        if (ntok < 2u || !tok_to_cstr(tp[1], tl[1], name, sizeof(name)) ||
            (ntok >= 3u && !parse_u64(tp[2], tl[2], &arg))) {
            mw_puts(&w, "ERR usage: step <name> [arg_u64]\n");
            return w.len;
        }
        int rc = noble_exec_step(name, arg, NULL, NULL);
        if (rc < 0) {
            mw_puts(&w, "ERR ");
            mw_err(&w, rc);
            mw_putc(&w, '\n');
            return w.len;
        }
        shell_print_sip_line(&w, "STEP", rc);
        return w.len;
    }

    if (mesh_tok_eq(tp[0], tl[0], "hotswap")) {
        /* hotswap <name> <new_kernel_alias_or_blake3> <new_caps_hex> [new_stack] [new_budget] */
        if (handled != NULL) {
            *handled = 1;
        }
        char name[16];
        uint8_t h[32];
        uint32_t caps = 0u;
        if (ntok < 4u || !tok_to_cstr(tp[1], tl[1], name, sizeof(name)) ||
            !parse_rights_tok(tp[3], tl[3], &caps)) {
            mw_puts(&w, "ERR usage: hotswap <name> <kernel_alias_or_blake3> <new_caps_hex> [new_stack] [new_budget]\n");
            return w.len;
        }
        int idx = sip_find(name);
        if (idx < 0) {
            mw_puts(&w, "ERR ");
            mw_err(&w, NOBLE_ERR_SIP_NOT_FOUND);
            mw_putc(&w, '\n');
            return w.len;
        }
        uint64_t stack = g_exec_sips[idx].max_stack;
        uint64_t budget = g_exec_sips[idx].step_budget;
        if ((ntok >= 5u && (!parse_u64(tp[4], tl[4], &stack) || stack > 0xFFFFFFFFULL)) ||
            (ntok >= 6u && !parse_u64(tp[5], tl[5], &budget))) {
            mw_puts(&w, "ERR bad stack/budget\n");
            return w.len;
        }
        if (!resolve_kernel_hash(tp[2], tl[2], h)) {
            mw_puts(&w, "ERR ");
            mw_err(&w, NOBLE_ERR_EXEC_UNVERIFIED_HASH);
            mw_putc(&w, '\n');
            return w.len;
        }
        uint32_t old_caps = g_exec_sips[idx].caps;
        int rc = hotswap_raw(name, h, caps, (uint32_t)stack, budget);
        if (rc < 0) {
            mw_puts(&w, "ERR ");
            mw_err(&w, rc);
            if (rc == NOBLE_ERR_HOTSWAP_ESCALATION) {
                mw_puts(&w, " c_new !<= c_old (old_caps=");
                mw_hex8(&w, old_caps);
                mw_puts(&w, " new_caps=");
                mw_hex8(&w, caps);
                mw_puts(&w, ")");
            }
            mw_putc(&w, '\n');
            return w.len;
        }
        shell_print_sip_line(&w, "HOTSWAPPED", rc);
        return w.len;
    }

    if (mesh_tok_eq(tp[0], tl[0], "freeze")) {
        if (handled != NULL) {
            *handled = 1;
        }
        char name[16];
        if (ntok < 2u || !tok_to_cstr(tp[1], tl[1], name, sizeof(name))) {
            mw_puts(&w, "ERR usage: freeze <name>\n");
            return w.len;
        }
        int rc = noble_sip_freeze(name);
        if (rc < 0) {
            mw_puts(&w, "ERR ");
            mw_err(&w, rc);
            mw_putc(&w, '\n');
            return w.len;
        }
        shell_print_sip_line(&w, "FROZEN", rc);
        return w.len;
    }

    return 0u;
}
"##;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unikernel::UNIKERNEL_C_OPT_FLAG;
    use crate::unikernel_blk::NOBLE_BLK_H;
    use crate::unikernel_net::UNIKERNEL_NET_H;
    use crate::unikernel_os::NOBLE_OS_H;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const PINNED_CLANG: &str =
        "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang";
    const PINNED_HOST_CLANG: &str =
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

    fn resolve(pinned: &str) -> String {
        if let Ok(p) = std::env::var("NOBLE_CLANG_BIN") {
            if !p.trim().is_empty() {
                return p;
            }
        }
        if Path::new(pinned).exists() {
            return pinned.to_string();
        }
        "clang".to_string()
    }

    fn temp_test_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "noble-unikernel-mesh-test-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    fn write_headers(dir: &Path) {
        std::fs::write(dir.join("unikernel_mesh.h"), NOBLE_MESH_H).expect("write mesh.h");
        std::fs::write(dir.join("unikernel_mesh.c"), NOBLE_MESH_C).expect("write mesh.c");
        std::fs::write(dir.join("unikernel_os.h"), NOBLE_OS_H).expect("write os.h");
        std::fs::write(dir.join("unikernel_net.h"), UNIKERNEL_NET_H).expect("write net.h");
        std::fs::write(dir.join("unikernel_blk.h"), NOBLE_BLK_H).expect("write blk.h");
    }

    #[test]
    fn mesh_sources_match_verus_wire_layout_and_error_contract() {
        for needle in [
            "NOBLE_MESH_MAGIC             0x4E4D5348u",
            "NOBLE_MESH_HEADER_BYTES      24u",
            "NOBLE_MESH_MAX_HOPS          8u",
            "NOBLE_MESH_UDP_PORT          4242u",
            "NOBLE_MESH_OP_SIP_MIGRATE    7u",
            "NOBLE_MESH_OP_CAP_DELEGATE   8u",
            "NOBLE_EXEC_MAX_SIPS             4u",
            "NOBLE_EXEC_WORLD_WORDS          512u",
            "noble_exec_spawn",
            "noble_exec_step",
            "noble_exec_hotswap",
            "noble_sip_freeze",
            "noble_sip_export_snapshot",
            "noble_sip_import_snapshot",
        ] {
            assert!(NOBLE_MESH_H.contains(needle), "NOBLE_MESH_H missing `{needle}`");
        }
        for needle in [
            "ERR_EXEC_UNVERIFIED_HASH",
            "ERR_HOTSWAP_ESCALATION",
            "ERR_SIP_TRANSFERRED",
            "ERR_CAP_DENIED",
            "PONG ",
            "MIGRATED ",
            "local=TRANSFERRED",
            "exec:import",
            "noble_net_poll_nested",
            "noble_net_udp_send",
        ] {
            assert!(NOBLE_MESH_C.contains(needle), "NOBLE_MESH_C missing `{needle}`");
        }
    }

    #[test]
    fn mesh_c_compiles_freestanding_zero_warnings_zero_libc() {
        let clang = resolve(PINNED_CLANG);
        let dir = temp_test_dir("freestanding");
        write_headers(&dir);
        let obj = dir.join("unikernel_mesh.o");
        let out = Command::new(&clang)
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                UNIKERNEL_C_OPT_FLAG,
                "-std=c11",
                "-ffreestanding",
                "-nostdlib",
                "-fno-builtin",
                "-fno-stack-protector",
                "-fno-pic",
                "-fno-pie",
                "-mcmodel=small",
                "-mno-red-zone",
                "-mno-mmx",
                "-mno-sse",
                "-mno-sse2",
                "-mno-avx",
                "-DNOBLE_OS_MODE",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wshadow",
                "-I",
            ])
            .arg(&dir)
            .arg("-c")
            .arg(dir.join("unikernel_mesh.c"))
            .arg("-o")
            .arg(&obj)
            .output()
            .expect("invoke clang on unikernel_mesh.c");
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "unikernel_mesh.c compile failed or warned:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        if let Ok(nm_out) = Command::new("nm").args(["-u"]).arg(&obj).output() {
            if nm_out.status.success() {
                for line in String::from_utf8_lossy(&nm_out.stdout).lines() {
                    let sym = line.trim().trim_start_matches('U').trim();
                    if sym.is_empty() {
                        continue;
                    }
                    assert!(
                        sym.starts_with("noble_"),
                        "unexpected undefined non-noble symbol in unikernel_mesh.o: `{sym}`"
                    );
                }
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Host-executed functional harness: links the exact freestanding `unikernel_mesh.c` against
    /// mock scheme/net/fs providers and host-native reference kernels, then drives spawn, step,
    /// hot-swap subsumption, linear migration and capability-enforced mesh request handling.
    #[test]
    fn mesh_exec_loader_hotswap_migration_and_cap_enforcement_host_harness() {
        let clang = resolve(PINNED_HOST_CLANG);
        let dir = temp_test_dir("host");
        write_headers(&dir);
        let harness = dir.join("harness.c");
        std::fs::write(&harness, HOST_HARNESS_C).expect("write harness");
        let exe = dir.join("mesh_harness");
        let out = Command::new(&clang)
            .args(["-std=c11", "-O1", "-DNOBLE_OS_MODE", "-Wall", "-Wextra", "-Werror", "-I"])
            .arg(&dir)
            .arg(&harness)
            .arg(dir.join("unikernel_mesh.c"))
            .arg("-o")
            .arg(&exe)
            .output()
            .expect("invoke host clang");
        assert!(
            out.status.success(),
            "host harness compile failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let run = Command::new(&exe).output().expect("run mesh harness");
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success(),
            "mesh harness failed:\nstdout:\n{stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(stdout.contains("MESH_HARNESS_OK"), "harness output:\n{stdout}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    const HOST_HARNESS_C: &str = r#"
#include "unikernel_mesh.h"
#include "unikernel_os.h"
#include "unikernel_net.h"
#include "unikernel_blk.h"
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

#define CHECK(c) do { if (!(c)) { printf("FAIL line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

/* ---- mock providers ---- */
static noble_udp_rx_cb g_cb;
void noble_net_register_udp_port(uint16_t port, noble_udp_rx_cb on_rx) { (void)port; g_cb = on_rx; }
int noble_net_is_ready(void) { return 0; }
int noble_net_arp_lookup(const uint8_t ip[4], uint8_t out_mac[6]) { (void)ip; (void)out_mac; return 0; }
int noble_net_arp_request(const uint8_t ip[4]) { (void)ip; return -1; }
int noble_net_udp_send(const uint8_t d[4], uint16_t s, uint16_t p, const uint8_t *b, size_t n) {
    (void)d; (void)s; (void)p; (void)b; (void)n; return -1;
}
int noble_net_poll_nested(void) { return 0; }
void noble_net_get_udp_stats(uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d) { *a = *b = *c = *d = 0; }
uint64_t noble_os_uptime_ms(void) { static uint64_t t; return t += 10; }
int noble_os_cap_attenuate(uint32_t p, uint32_t m, uint32_t *o) {
    if ((p & ~0x1Fu) || (m & ~0x1Fu)) return -2; *o = p & m; return 0;
}
static char g_kv_key[128]; static char g_kv_val[256]; static size_t g_kv_len; static int g_fd_rights;
static char g_fd_url[128];
int noble_scheme_open(uint16_t sip, const char *url, uint32_t rights) {
    (void)sip; strncpy(g_fd_url, url, sizeof(g_fd_url) - 1); g_fd_rights = (int)rights; return 3;
}
int64_t noble_scheme_read(int fd, uint8_t *out, size_t cap) {
    (void)fd; if (!(g_fd_rights & 1)) return -2;
    if (strncmp(g_fd_url, "kv:", 3) == 0) {
        if (strcmp(g_fd_url + 3, g_kv_key) != 0) return -3;
        size_t n = g_kv_len < cap ? g_kv_len : cap; memcpy(out, g_kv_val, n); return (int64_t)n;
    }
    return -3;
}
int64_t noble_scheme_write(int fd, const uint8_t *data, size_t len) {
    (void)fd; if (!(g_fd_rights & 2)) return -2;
    if (strncmp(g_fd_url, "kv:", 3) == 0) {
        strcpy(g_kv_key, g_fd_url + 3); memcpy(g_kv_val, data, len); g_kv_len = len; return (int64_t)len;
    }
    if (strcmp(g_fd_url, "exec:import") == 0) return noble_sip_import_snapshot(data, len);
    return -3;
}
int noble_scheme_close(int fd) { (void)fd; return 0; }
int noble_fs_get_entry(uint32_t idx, noble_fs_dirent_info_t *out) { (void)idx; (void)out; return 0; }
void noble_fs_get_last_write_blake3(uint8_t out32[32]) { memset(out32, 0xAB, 32); }

/* ---- host reference kernels bound as "RX slots" ---- */
static uint64_t k_fnv(const uint8_t *in, int64_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (int64_t i = 0; i < n; i++) { h ^= in[i]; h *= 0x100000001b3ULL; }
    return h;
}
static uint64_t k_cksum(const uint8_t *d, int64_t n, uint64_t init) {
    uint64_t s = init;
    for (int64_t i = 0; i + 1 < n; i += 2) s += ((uint64_t)d[i] << 8) | d[i + 1];
    if (n & 1) s += (uint64_t)d[n - 1] << 8;
    while (s >> 16) s = (s & 0xFFFF) + (s >> 16);
    return (~s) & 0xFFFF;
}
static int64_t k_dummy(const uint8_t *a, const uint8_t *b, int64_t n) { (void)a; (void)b; (void)n; return 1; }
static int g_tamper;
static void fake_text_b3(const uint8_t *rx, size_t len, uint8_t out[32]) {
    memset(out, 0, 32);
    uint64_t v = (uint64_t)(uintptr_t)rx ^ (uint64_t)len;
    memcpy(out, &v, 8);
    if (g_tamper) out[31] ^= 1;
}

static size_t req(uint8_t *buf, uint8_t op, uint32_t rights, uint16_t dst, const uint8_t *pl, uint32_t plen) {
    uint32_t magic = 0x4E4D5348u;
    memcpy(buf, &magic, 4); buf[4] = 1; buf[5] = 0; buf[6] = op; buf[7] = 0;
    buf[8] = 99; buf[9] = 0; buf[10] = (uint8_t)dst; buf[11] = (uint8_t)(dst >> 8);
    memcpy(buf + 12, &rights, 4); uint32_t seq = 7; memcpy(buf + 16, &seq, 4); memcpy(buf + 20, &plen, 4);
    if (plen) memcpy(buf + 24, pl, plen);
    return 24 + plen;
}
static int32_t status_of(const uint8_t *r) { int32_t s; memcpy(&s, r + 24, 4); return s; }

int main(void) {
    static uint8_t slots[9][64];
    noble_mesh_init_t init;
    memset(&init, 0, sizeof(init));
    static uint8_t hashes[9][32];
    for (int i = 0; i < 9; i++) { init.slot_rx_ptrs[i] = slots[i]; init.slot_rx_lens[i] = 64; }
    init.slot_rx_ptrs[1] = (const uint8_t *)(uintptr_t)k_fnv;
    init.slot_rx_ptrs[2] = (const uint8_t *)(uintptr_t)k_dummy;
    init.slot_rx_ptrs[3] = (const uint8_t *)(uintptr_t)k_cksum;
    for (int i = 0; i < 9; i++) { fake_text_b3(init.slot_rx_ptrs[i], 64, hashes[i]); init.slot_hashes[i] = hashes[i]; }
    init.text_blake3_fn = fake_text_b3;
    init.guest_ip_be = (uint32_t)(172u | (16u << 8) | (2u << 16) | (55u << 24));
    init.os_sip_count = 9;
    noble_mesh_init(&init);
    CHECK(g_cb == noble_mesh_udp_on_rx);

    static uint8_t out[4096]; int handled = 0; size_t n;
#define SH(s) (n = noble_mesh_shell_exec(s, strlen(s), out, sizeof(out), &handled), out[n] = 0, printf("> %s\n%s", s, (char *)out))
    SH("spawn worker1 fnv1a 42"); CHECK(handled && strstr((char *)out, "SPAWNED worker1"));
    SH("step worker1 100"); CHECK(strstr((char *)out, "steps=1"));
    SH("step worker1 200"); CHECK(strstr((char *)out, "steps=2"));
    SH("hotswap worker1 cksum 0x05"); CHECK(strstr((char *)out, "HOTSWAPPED") && strstr((char *)out, "steps=2"));
    SH("hotswap worker1 fnv1a 0x1F"); CHECK(strstr((char *)out, "ERR_HOTSWAP_ESCALATION"));
    SH("hotswap worker1 fnv1a 0x07"); CHECK(strstr((char *)out, "ERR_HOTSWAP_ESCALATION"));
    SH("spawn bad 00000000000000000000000000000000000000000000000000000000deadbeef");
    CHECK(strstr((char *)out, "ERR_EXEC_UNVERIFIED_HASH"));
    SH("spawn r0 resp_index"); CHECK(strstr((char *)out, "ERR_EXEC_NOT_STEPPABLE"));
    g_tamper = 1; SH("spawn t1 fnv1a"); CHECK(strstr((char *)out, "ERR_EXEC_UNVERIFIED_HASH")); g_tamper = 0;
    SH("spawn worker1 fnv1a"); CHECK(strstr((char *)out, "ERR_EXEC_NAME_EXISTS"));

    /* Migration snapshot round trip through the server path (SIP_MIGRATE via exec:import) */
    CHECK(noble_sip_freeze("worker1") >= 0);
    CHECK(noble_exec_step("worker1", 1, NULL, NULL) == NOBLE_ERR_SIP_NOT_RUNNING);
    uint8_t snap[128];
    CHECK(noble_sip_export_snapshot("worker1", snap, sizeof(snap)) == 128);
    CHECK(noble_exec_step("worker1", 300, NULL, NULL) == NOBLE_ERR_SIP_TRANSFERRED);
    CHECK(noble_sip_freeze("worker1") == NOBLE_ERR_SIP_TRANSFERRED);
    static uint8_t pkt[2048], rep[2048];
    /* Without EXEC right: denied */
    size_t pl = req(pkt, 7, 0x03, 55, snap, 128);
    size_t rl = noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(rl >= 28 && rep[6] == 0x87 && status_of(rep) == NOBLE_ERR_CAP_DENIED);
    /* Wrong destination node: refused */
    pl = req(pkt, 7, 0x07, 54, snap, 128);
    rl = noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_MESH_WRONG_NODE);
    pl = req(pkt, 7, 0x07, 55, snap, 128);
    rl = noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == 0);
    SH("step worker1 300"); CHECK(strstr((char *)out, "STEP worker1") && strstr((char *)out, "steps=3"));

    /* Capability enforcement on KV_SET / KV_GET */
    uint8_t kvp[64]; kvp[0] = 5; kvp[1] = 0; memcpy(kvp + 2, "meshk", 5); memcpy(kvp + 7, "from_node_a", 11);
    pl = req(pkt, 3, 0x01, 55, kvp, 18);
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_CAP_DENIED);
    pl = req(pkt, 3, 0x03, 55, kvp, 18);
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == 0 && strcmp(g_kv_key, "meshk") == 0);
    pl = req(pkt, 2, 0x02, 55, (const uint8_t *)"meshk", 5);
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_CAP_DENIED);
    pl = req(pkt, 2, 0x01, 55, (const uint8_t *)"meshk", 5);
    rl = noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == 0 && rl == 28 + 11 && memcmp(rep + 28, "from_node_a", 11) == 0);
    /* Malformed: bad version, hop limit, rights mask, bad magic (silently dropped), length lie */
    pl = req(pkt, 1, 0, 55, NULL, 0); pkt[4] = 2;
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_MESH_BAD_VERSION);
    pl = req(pkt, 1, 0, 55, NULL, 0); pkt[7] = 9;
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_MESH_HOP_LIMIT);
    pl = req(pkt, 1, 0x20, 55, NULL, 0);
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_MESH_BAD_CAPS);
    pl = req(pkt, 1, 0, 55, NULL, 0); pkt[0] ^= 0xFF;
    CHECK(noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400) == 0);
    pl = req(pkt, 2, 0x01, 55, (const uint8_t *)"meshk", 5); pkt[20] = 9;
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_MESH_BAD_LEN);
    pl = req(pkt, 0x3F, 0x1F, 55, NULL, 0);
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == NOBLE_ERR_MESH_UNKNOWN_OP);
    /* PING and delegation attenuation */
    pl = req(pkt, 1, 0, 55, NULL, 0);
    rl = noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    CHECK(status_of(rep) == 0 && rl == 28 + 16 && rep[28] == 55 && rep[30] == 9);
    uint32_t rq = 0x1F;
    pl = req(pkt, 8, 0x09, 55, (const uint8_t *)&rq, 4);
    noble_mesh_udp_on_rx((const uint8_t *)"\xAC\x10\x02\x36", 4242, pkt, pl, rep, 1400);
    uint32_t child; memcpy(&child, rep + 28, 4);
    CHECK(status_of(rep) == 0 && child == 0x09 && rep[32] == 1);
    /* Loopback client path (peer == self) */
    SH("mesh ping 172.16.2.55"); CHECK(strstr((char *)out, "PONG 172.16.2.55 node=55 sips=9"));
    SH("mesh kv-set 172.16.2.55 k2 v2 0x01"); CHECK(strstr((char *)out, "ERR_CAP_DENIED"));
    SH("mesh kv-set 172.16.2.55 k2 v2 0x03"); CHECK(strstr((char *)out, "OK remote kv:k2"));
    SH("mesh kv-get 172.16.2.55 k2"); CHECK(strstr((char *)out, "v2"));
    SH("spawn w2 cksum 7"); CHECK(strstr((char *)out, "SPAWNED w2"));
    SH("mesh migrate w2 172.16.2.55"); CHECK(strstr((char *)out, "ERR"));
    SH("sips"); CHECK(strstr((char *)out, "worker1") && strstr((char *)out, "RUNNING"));
    SH("mesh ping 10.9.9.9"); CHECK(strstr((char *)out, "ERR_MESH_NET_DOWN"));
    SH("uptime"); CHECK(!handled);
    printf("MESH_HARNESS_OK\n");
    return 0;
}
"#;
}
