//! Freestanding, zero-allocation `virtio-net-pci` (legacy I/O BAR0) polling driver
//! and RFC 793 Ethernet / ARP / IPv4 / ICMP / TCP stack for Noble's bare-metal
//! x86_64 PVH RESP unikernel (`GPU-HW-53A`).
//!
//! Exports [`UNIKERNEL_NET_H`] and [`UNIKERNEL_NET_C`] as freestanding C11 sources
//! (`-ffreestanding -nostdlib -mno-red-zone`) with zero libc / allocator dependencies.

/// Default QEMU SLIRP guest IPv4 address (`10.0.2.15`) in network byte order.
pub const DEFAULT_GUEST_IP_BE: u32 = u32::from_be_bytes([10, 0, 2, 15]).to_be();

/// Default QEMU SLIRP gateway IPv4 address (`10.0.2.2`) in network byte order.
pub const DEFAULT_GATEWAY_IP_BE: u32 = u32::from_be_bytes([10, 0, 2, 2]).to_be();

/// Default RESP2 TCP listen port (`6379`, host byte order).
pub const DEFAULT_LISTEN_PORT: u16 = 6379;

/// Integration header (`unikernel_net.h`) linked by `unikernel.c` (`HW-52`) and
/// `unikernel_resp.c` (`HW-53B`).
pub const UNIKERNEL_NET_H: &str = r#"#ifndef NOBLE_UNIKERNEL_NET_H
#define NOBLE_UNIKERNEL_NET_H

#include <stdint.h>
#include <stddef.h>

#define NOBLE_TCP_MAX_CONNS 8u
#define NOBLE_TCP_TX_MSS    1400u
#define NOBLE_TCP_ADV_MSS   1460u

/* Callback supplied by unikernel_resp.c for each TCP payload chunk.
 * Returns number of response bytes written to `tx_buf` (0..tx_cap).
 * Sets `*out_close = 1` if client sent QUIT, `*out_shutdown = 1` if SHUTDOWN.
 */
typedef size_t (*noble_tcp_rx_cb)(
    uint32_t conn_id,
    const uint8_t *rx_buf,
    size_t rx_len,
    uint8_t *tx_buf,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown);

typedef void (*noble_net_log_fn)(const char *msg);
typedef void (*noble_tcp_close_cb)(uint32_t conn_id);
typedef int (*noble_mmio_map_fn)(uint64_t phys_addr, size_t len);

/* Default QEMU SLIRP user-net static config:
 * Guest IP = 10.0.2.15, Gateway = 10.0.2.2, Netmask = 255.255.255.0, Listen Port = 6379.
 */
typedef struct {
    uint32_t guest_ip_be;   /* e.g. htonl(0x0A00020F) = 10.0.2.15 */
    uint32_t gateway_ip_be; /* e.g. htonl(0x0A000202) = 10.0.2.2  */
    uint16_t listen_port;   /* e.g. 6379 */
    noble_tcp_rx_cb on_rx;
    noble_net_log_fn log_fn;
} noble_net_config_t;

typedef struct {
    uint8_t  state;
    uint8_t  peer_mac[6];
    uint8_t  _pad;
    uint8_t  peer_ip[4];
    uint16_t peer_port;
    uint16_t peer_mss;
    uint32_t snd_nxt;
    uint32_t snd_una;
    uint32_t rcv_nxt;
    uint32_t peer_win;
#ifdef NOBLE_OS_MODE
    uint16_t local_port;
    uint16_t _pad_os;
#endif
} noble_tcp_conn_t;

struct noble_net_state {
    uint8_t            mac[6];
    uint8_t            _pad0[2];
    uint8_t            guest_ip[4];
    uint8_t            gateway_ip[4];
    noble_net_config_t cfg;
    noble_tcp_close_cb on_close;
    uint32_t           iss_counter;
    uint16_t           ip_id;
    uint16_t           _pad1;
    uint64_t           rx_frames;
    uint64_t           tx_frames;
    uint64_t           rx_bad_frames;
    uint64_t           tcp_rx_bytes;
    uint64_t           tcp_tx_bytes;
    noble_tcp_conn_t   conns[NOBLE_TCP_MAX_CONNS];
};

/* Initializes PCI scan + virtio-net-pci (Modern VirtIO 1.0 PCI MMIO with automatic fallback
 * to legacy I/O BAR0; vendor 0x1AF4, device 0x1041 or 0x1000).
 * Returns 0 on success (MAC written to out_mac[6]), negative error code on failure.
 */
int noble_virtio_net_init(uint8_t out_mac[6], noble_net_log_fn log_fn);

/* Returns active transport string: "virtio_pci_modern_mmio", "virtio_pci_legacy_pio", or "uninitialized". */
const char *noble_virtio_net_transport(void);

/* Optional MMIO page-table mapper callback registered by unikernel.c before noble_virtio_net_init. */
void noble_net_register_mmio_map_cb(noble_mmio_map_fn map_fn);

/* Optional nanoda-verified Noble RFC 1071 Internet Checksum kernel (X86_64CksumSem.lean, 215B PIC):
 *   %rdi = data     : readable span [data, data + n)
 *   %rsi = n        : 0 <= n < 2^30
 *   %rdx = init_sum : 0 <= init_sum < 2^32
 * Returns %rax in 0..65535 = exact RFC 1071 16-bit one's-complement checksum.
 */
typedef uint64_t (*noble_rfc1071_cksum_fn)(const uint8_t *data, int64_t n, uint64_t init_sum);
void noble_net_register_cksum_fn(noble_rfc1071_cksum_fn fn);
uint64_t noble_net_get_cksum_calls(void);
uint64_t noble_net_get_cksum_precond_rejects(void);

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
/* StoreWorld `.nssa` PVH RFC 1071 checksum, ARP reply/request synthesis, and TCP SYN-ACK/PSH-ACK
 * reply header framing kernel (`kernels/nssa2/pvh_tcp_arp_tx.nssa`, <= 4 KiB single W^X RX page;
 * wired into the 10-kernel PVH unikernel builder via `run_build_unikernel_with_tcp_arp_tx` in
 * `unikernel.rs`). When `-DNOBLE_VERIFIED_TCP_ARP_TX` is set, C checksum folding, ARP
 * reply/request framing, and TCP/IPv4 TX framing are compiled out completely (zero C fallback),
 * and checksums delegate deterministically to `g_noble_tcp_arp_tx_fn`. */
typedef int64_t (*noble_pvh_tcp_arp_tx_fn)(
    uint8_t *pkt,
    uint8_t *io,
    int64_t op,
    int64_t arg);
void noble_net_register_tcp_arp_tx_fn(noble_pvh_tcp_arp_tx_fn fn);
uint64_t noble_net_get_tcp_arp_tx_calls(void);
uint64_t noble_net_get_tcp_arp_tx_rejects(void);
#endif

/* Optional nanoda-verified Noble VirtIO 1.0 split-ring RX kernels (X86_64VirtioDmaSem.lean):
 *   1. virtio_rx_consume_validate (119 B PIC, lfence acquire, zero double-fetch):
 *      %rdi = used_ring (2052 B), %rsi = owner_table (256 B), %rdx = state_out (24 B), %rcx = max_pkt_len
 *      Returns: 0 = empty, 1 = valid, -1 = id>=256, -2 = owner!=device, -3 = len>max_pkt_len
 *   2. virtio_rx_recycle_avail (84 B PIC, sfence release barrier):
 *      %rdi = avail_ring (516 B), %rsi = owner_table (256 B), %rdx = shadow_avail_idx (8 B), %rcx = desc_id
 *      Returns: 1 = recycled, -1 = id>=256, -2 = owner!=cpu
 */
typedef int64_t (*noble_virtio_rx_consume_fn)(
    const volatile void *used_ring,
    uint8_t *owner_table,
    uint64_t *state_out,
    int64_t max_pkt_len);
typedef int64_t (*noble_virtio_rx_recycle_fn)(
    volatile void *avail_ring,
    uint8_t *owner_table,
    uint64_t *shadow_avail_idx,
    int64_t desc_id);
void noble_net_register_virtio_rx_kernels(
    noble_virtio_rx_consume_fn consume_fn,
    noble_virtio_rx_recycle_fn recycle_fn);
uint64_t noble_net_get_virtio_consume_calls(void);
uint64_t noble_net_get_virtio_recycle_calls(void);
uint64_t noble_net_get_virtio_consume_rejects(void);
uint64_t noble_net_get_virtio_recycle_rejects(void);

/* Optional nanoda-verified Noble VirtIO 1.0 split-ring TX kernels (X86_64VirtioTxSem.lean):
 *   1. virtio_tx_reclaim_used (96 B PIC, lfence acquire, zero double-fetch):
 *      %rdi = used_ring (2052 B), %rsi = owner_table (256 B), %rdx = last_used_idx (8 B), %rcx = out_desc_id (8 B)
 *      Returns: 0 = empty, 1 = reclaimed, -1 = id>=256, -2 = owner!=device
 *   2. virtio_tx_submit_avail (84 B PIC, sfence release barrier):
 *      %rdi = avail_ring (516 B), %rsi = owner_table (256 B), %rdx = shadow_avail_idx (8 B), %rcx = desc_id
 *      Returns: 1 = submitted, -1 = id>=256, -2 = owner!=cpu
 */
typedef int64_t (*noble_virtio_tx_reclaim_fn)(
    const volatile void *used_ring,
    uint8_t *owner_table,
    uint64_t *last_used_idx,
    uint64_t *out_desc_id);
typedef int64_t (*noble_virtio_tx_submit_fn)(
    volatile void *avail_ring,
    uint8_t *owner_table,
    uint64_t *shadow_avail_idx,
    int64_t desc_id);
void noble_net_register_virtio_tx_kernels(
    noble_virtio_tx_reclaim_fn reclaim_fn,
    noble_virtio_tx_submit_fn submit_fn);
uint64_t noble_net_get_virtio_tx_reclaim_calls(void);
uint64_t noble_net_get_virtio_tx_submit_calls(void);
uint64_t noble_net_get_virtio_tx_reclaim_rejects(void);
uint64_t noble_net_get_virtio_tx_submit_rejects(void);

/* Polls virtio-net RX/TX rings & runs Ethernet/ARP/IPv4/ICMP/TCP server until
 * `*out_shutdown` is requested (returns 0) or fatal error.
 */
int noble_net_serve_loop(const noble_net_config_t *cfg);

/* Pure protocol-core entrypoints (also exposed for host-side unit testing without PCI/VM!): */
typedef struct noble_net_state noble_net_state_t;
void noble_net_state_init(noble_net_state_t *st, const uint8_t mac[6], const noble_net_config_t *cfg);

/* Optional close-callback registration (e.g. wire `noble_resp_on_close` without altering `noble_net_config_t`). */
void noble_net_set_close_cb(noble_net_state_t *st, noble_tcp_close_cb on_close);
void noble_net_register_global_close_cb(noble_tcp_close_cb on_close);

/* Processes one raw Ethernet frame (without virtio_net_hdr), emitting 0..N raw Ethernet reply
 * frames via `emit_frame(ctx, frame, len)`. Returns 1 if shutdown requested, 0 otherwise. */
typedef void (*noble_emit_frame_fn)(void *ctx, const uint8_t *frame, size_t len);
int noble_net_process_eth_frame(
    noble_net_state_t *st,
    const uint8_t *frame,
    size_t frame_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx);

#ifdef NOBLE_OS_MODE
typedef size_t (*noble_tcp_open_cb)(uint32_t conn_id, uint8_t *tx_buf, size_t tx_cap);
typedef int (*noble_os_poll_cb)(void);

void noble_net_register_shell_port(
    uint16_t port,
    noble_tcp_rx_cb on_rx,
    noble_tcp_close_cb on_close,
    noble_tcp_open_cb on_open);

void noble_net_register_os_poll_cb(noble_os_poll_cb poll_cb);

void noble_net_get_live_stats(
    uint8_t out_mac[6],
    uint64_t *rx_frames,
    uint64_t *tx_frames,
    uint64_t *tcp_rx_bytes,
    uint64_t *tcp_tx_bytes);

/* OS-4 lightweight UDP (IPv4 protocol 17) datagram layer for the `mesh:` scheme (port 4242).
 * Reuses the exact Ethernet/ARP/IPv4 path, PCC-verified rfc1071_cksum_u8 checksums and the
 * PCC-verified VirtIO TX split-ring submit/reclaim kernels. */
#define NOBLE_NET_UDP_MAX_PAYLOAD 1400u
#define NOBLE_NET_ARP_CACHE_SIZE  8u

/* Datagram handler bound to one local UDP port. Returns the reply payload length written to
 * `reply_buf` (0 = no reply); replies are sent back to (src_ip, src_port) from the bound port. */
typedef size_t (*noble_udp_rx_cb)(
    const uint8_t src_ip[4],
    uint16_t src_port,
    const uint8_t *payload,
    size_t payload_len,
    uint8_t *reply_buf,
    size_t reply_cap);

void noble_net_register_udp_port(uint16_t port, noble_udp_rx_cb on_rx);
int  noble_net_is_ready(void);
void noble_net_get_guest_ip(uint8_t out_ip[4]);
/* Returns 1 and fills out_mac if `ip` is in the learned ARP cache, else 0. */
int  noble_net_arp_lookup(const uint8_t ip[4], uint8_t out_mac[6]);
/* Broadcasts one ARP who-has request for `ip`. Returns 0 on submit, negative if net not ready. */
int  noble_net_arp_request(const uint8_t ip[4]);
/* Sends one UDP datagram to an ARP-resolved peer. Returns 0 on submit; -1 net not ready,
 * -2 peer MAC not in ARP cache, -3 payload too large. */
int  noble_net_udp_send(
    const uint8_t dst_ip[4],
    uint16_t src_port,
    uint16_t dst_port,
    const uint8_t *payload,
    size_t len);
/* Bounded nested RX poll used by blocking mesh clients: processes ARP/ICMP/UDP frames while
 * deferring TCP segments (peers retransmit). Returns 1 if any frame was consumed. */
int  noble_net_poll_nested(void);
void noble_net_get_udp_stats(
    uint64_t *udp_rx,
    uint64_t *udp_tx,
    uint64_t *udp_bad,
    uint64_t *arp_learned);

/* Lean-proved Pure Noble SSA Ethernet/ARP/IPv4/ICMP/TCP/UDP frame classifier &
 * canonical UDP/IPv4/Eth TX header builder (`.text.noble_verified` Slot 14). */
extern int64_t noble_os_net_frame_verified_rx(
    uint8_t *pkt,
    uint8_t *io,
    int64_t op,
    int64_t arg);
#endif

#ifdef NOBLE_USE_VERIFIED_V13_KERNELS
/* Noble v1.3.0 verified Ethernet/ARP/IPv4/ICMP/TCP protocol engine
 * (`kernels/os/os_pvh_net_proto.nssa`) and VirtIO-Net RX/TX batch ring dispatcher
 * (`kernels/os/os_pvh_virtio_dispatch.nssa`). When compiled with
 * -DNOBLE_USE_VERIFIED_V13_KERNELS, all C Ethernet/ARP/IPv4/ICMP/TCP parsing, checksums,
 * TCP state machine, VirtIO ring layout/sizing, and RX/TX descriptor batch logic are
 * compiled out completely (zero C fallback symbols in linked ELF). */
typedef int64_t (*noble_pvh_net_proto_fn)(
    uint8_t *state,
    uint8_t *io,
    int64_t op,
    int64_t arg);
typedef int64_t (*noble_pvh_virtio_dispatch_fn)(
    uint8_t *ring_st,
    uint8_t *io,
    int64_t op,
    int64_t arg);
void noble_net_register_v13_kernels(
    noble_pvh_net_proto_fn net_proto_fn,
    noble_pvh_virtio_dispatch_fn virtio_dispatch_fn);
uint64_t noble_net_get_v13_net_proto_calls(void);
uint64_t noble_net_get_v13_virtio_dispatch_calls(void);
#endif

#endif /* NOBLE_UNIKERNEL_NET_H */
"#;

/// Freestanding, zero-libc, zero-alloc C11 implementation (`unikernel_net.c`) of
/// `virtio-net-pci` legacy polling driver + Ethernet/ARP/IPv4/ICMP/TCP stack.
pub const UNIKERNEL_NET_C: &str = r##"#include "unikernel_net.h"

#ifdef NOBLE_USE_VERIFIED_V13_KERNELS

#if defined(__clang__)
#define NOBLE_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#else
#define NOBLE_NO_BUILTIN
#endif

#define V13_PCI_VENDOR_VIRTIO    0x1AF4u
#define V13_PCI_DEV_NET_LEG      0x1000u
#define V13_PCI_DEV_NET_MOD      0x1041u
#define V13_PCI_CAP_VNDR         0x09u
#define V13_VIRTIO_CAP_COMMON    1u
#define V13_VIRTIO_CAP_NOTIFY    2u
#define V13_VIRTIO_CAP_DEVICE    4u
#define V13_STATUS_ACK           0x01u
#define V13_STATUS_DRIVER        0x02u
#define V13_STATUS_DRIVER_OK     0x04u
#define V13_STATUS_FEATURES_OK   0x08u
#define V13_STATUS_FAILED        0x80u
#define V13_FEAT_MAC             (1u << 5)
#define V13_FEAT_VERSION_1_W1    1u
#define V13_MSI_NO_VECTOR        0xFFFFu
#define V13_DESC_F_WRITE         2u
#define V13_PKT_BUF_SIZE         2048u
#define V13_MAX_BUFS             256u
#define V13_VQ_MEM_SIZE          24576u

typedef struct __attribute__((packed)) {
    uint64_t addr;
    uint32_t len;
    uint16_t flags;
    uint16_t next;
} v13_vq_desc_t;

typedef struct __attribute__((packed)) {
    uint16_t flags;
    uint16_t idx;
    uint16_t ring[1024];
} v13_vq_avail_t;

typedef struct __attribute__((packed)) {
    uint32_t id;
    uint32_t len;
} v13_vq_used_elem_t;

typedef struct __attribute__((packed)) {
    uint16_t flags;
    uint16_t idx;
    v13_vq_used_elem_t ring[1024];
} v13_vq_used_t;

typedef struct __attribute__((packed)) {
    uint32_t dev_feat_sel;
    uint32_t dev_feat;
    uint32_t drv_feat_sel;
    uint32_t drv_feat;
    uint16_t msix_cfg;
    uint16_t num_queues;
    uint8_t  dev_status;
    uint8_t  cfg_gen;
    uint16_t q_sel;
    uint16_t q_size;
    uint16_t q_msix;
    uint16_t q_enable;
    uint16_t q_notify_off;
    uint32_t q_desc_lo;
    uint32_t q_desc_hi;
    uint32_t q_drv_lo;
    uint32_t q_drv_hi;
    uint32_t q_dev_lo;
    uint32_t q_dev_hi;
} v13_pci_common_t;

typedef struct {
    uint16_t qsz;
    uint16_t n_bufs;
    volatile v13_vq_desc_t  *desc;
    volatile v13_vq_avail_t *avail;
    volatile v13_vq_used_t  *used;
    volatile uint16_t       *notify_mmio;
} v13_vq_t;

static uint8_t g_v13_proto_state[4096] __attribute__((aligned(16)));
static uint8_t g_v13_proto_io[4096] __attribute__((aligned(16)));
static uint8_t g_v13_ring_state[4096] __attribute__((aligned(16)));
static uint8_t g_v13_ring_io[2048] __attribute__((aligned(16)));
static uint8_t g_v13_rx_vq_mem[V13_VQ_MEM_SIZE] __attribute__((aligned(4096)));
static uint8_t g_v13_tx_vq_mem[V13_VQ_MEM_SIZE] __attribute__((aligned(4096)));
static uint8_t g_v13_rx_bufs[V13_MAX_BUFS][V13_PKT_BUF_SIZE] __attribute__((aligned(4096)));
static uint8_t g_v13_tx_bufs[V13_MAX_BUFS][V13_PKT_BUF_SIZE] __attribute__((aligned(4096)));
static uint8_t g_v13_tx_app_buf[4096];

static noble_pvh_net_proto_fn g_v13_net_proto_fn = (noble_pvh_net_proto_fn)0;
static noble_pvh_virtio_dispatch_fn g_v13_virtio_dispatch_fn = (noble_pvh_virtio_dispatch_fn)0;
static uint64_t g_v13_net_proto_calls = 0ULL;
static uint64_t g_v13_virtio_dispatch_calls = 0ULL;
static noble_mmio_map_fn g_v13_mmio_map_cb = (noble_mmio_map_fn)0;
static noble_tcp_close_cb g_v13_global_close_cb = (noble_tcp_close_cb)0;
static noble_net_state_t g_v13_serve_state;

static struct {
    int initialized;
    int is_modern;
    uint16_t io_base;
    uint16_t hdr_len;
    uint8_t mac[6];
    uint16_t rx_last_used;
    uint16_t tx_last_used;
    v13_vq_t rxq;
    v13_vq_t txq;
} g_v13_virtio;

static NOBLE_NO_BUILTIN void v13_net_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; i++) {
        d[i] = s[i];
        __asm__ __volatile__("" ::: "memory");
    }
}

static NOBLE_NO_BUILTIN void v13_net_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; i++) {
        d[i] = val;
        __asm__ __volatile__("" ::: "memory");
    }
}

static inline void v13_mb(void) { __asm__ __volatile__("mfence" ::: "memory"); }
static inline void v13_pause(void) { __asm__ __volatile__("pause" ::: "memory"); }

static inline void v13_outb(uint16_t p, uint8_t v) {
    __asm__ __volatile__("outb %0, %1" :: "a"(v), "Nd"(p));
}
static inline uint8_t v13_inb(uint16_t p) {
    uint8_t v; __asm__ __volatile__("inb %1, %0" : "=a"(v) : "Nd"(p)); return v;
}
static inline void v13_outw(uint16_t p, uint16_t v) {
    __asm__ __volatile__("outw %0, %1" :: "a"(v), "Nd"(p));
}
static inline uint16_t v13_inw(uint16_t p) {
    uint16_t v; __asm__ __volatile__("inw %1, %0" : "=a"(v) : "Nd"(p)); return v;
}
static inline void v13_outl(uint16_t p, uint32_t v) {
    __asm__ __volatile__("outl %0, %1" :: "a"(v), "Nd"(p));
}
static inline uint32_t v13_inl(uint16_t p) {
    uint32_t v; __asm__ __volatile__("inl %1, %0" : "=a"(v) : "Nd"(p)); return v;
}

static uint32_t v13_pci_read32(uint8_t slot, uint8_t fn, uint8_t off) {
    uint32_t addr = 0x80000000u | ((uint32_t)slot << 11) |
                    ((uint32_t)fn << 8) | (uint32_t)(off & 0xFCu);
    v13_outl(0xCF8u, addr);
    return v13_inl(0xCFCu);
}

static void v13_pci_write32(uint8_t slot, uint8_t fn, uint8_t off, uint32_t val) {
    uint32_t addr = 0x80000000u | ((uint32_t)slot << 11) |
                    ((uint32_t)fn << 8) | (uint32_t)(off & 0xFCu);
    v13_outl(0xCF8u, addr);
    v13_outl(0xCFCu, val);
}

static uint8_t v13_pci_read8(uint8_t slot, uint8_t fn, uint8_t off) {
    return (uint8_t)((v13_pci_read32(slot, fn, off) >> ((off & 3u) * 8u)) & 0xFFu);
}

static uint64_t v13_pci_mmio_bar(uint8_t slot, uint8_t fn, uint8_t bar_idx) {
    if (bar_idx >= 6u) {
        return 0ULL;
    }
    uint8_t reg = (uint8_t)(0x10u + bar_idx * 4u);
    uint32_t lo = v13_pci_read32(slot, fn, reg);
    if ((lo & 1u) != 0u) {
        return 0ULL;
    }
    uint64_t base = (uint64_t)(lo & 0xFFFFFFF0u);
    if (((lo >> 1) & 3u) == 2u && bar_idx < 5u) {
        base |= ((uint64_t)v13_pci_read32(slot, fn, (uint8_t)(reg + 4u)) << 32);
    }
    return base;
}

void noble_net_register_v13_kernels(
    noble_pvh_net_proto_fn net_proto_fn,
    noble_pvh_virtio_dispatch_fn virtio_dispatch_fn) {
    g_v13_net_proto_fn = net_proto_fn;
    g_v13_virtio_dispatch_fn = virtio_dispatch_fn;
    g_v13_net_proto_calls = 0ULL;
    g_v13_virtio_dispatch_calls = 0ULL;
}

uint64_t noble_net_get_v13_net_proto_calls(void) { return g_v13_net_proto_calls; }
uint64_t noble_net_get_v13_virtio_dispatch_calls(void) { return g_v13_virtio_dispatch_calls; }
void noble_net_register_mmio_map_cb(noble_mmio_map_fn map_fn) { g_v13_mmio_map_cb = map_fn; }
void noble_net_register_global_close_cb(noble_tcp_close_cb cb) { g_v13_global_close_cb = cb; }
void noble_net_set_close_cb(noble_net_state_t *st, noble_tcp_close_cb cb) {
    if (st != NULL) { st->on_close = cb; }
}

const char *noble_virtio_net_transport(void) {
    if (!g_v13_virtio.initialized) { return "uninitialized"; }
    return g_v13_virtio.is_modern ? "virtio_pci_modern_mmio" : "virtio_pci_legacy_pio";
}

static inline void v13_notify_q(uint16_t q_idx, const v13_vq_t *vq) {
    if (g_v13_virtio.is_modern) {
        *vq->notify_mmio = q_idx;
    } else {
        v13_outw((uint16_t)(g_v13_virtio.io_base + 0x10u), q_idx);
    }
}

static int v13_vq_setup(
    int is_modern,
    volatile v13_pci_common_t *common,
    uint16_t io_base,
    uint64_t notify_phys,
    uint32_t notify_mul,
    uint16_t q_idx,
    uint8_t *mem,
    v13_vq_t *out_vq) {
    if (g_v13_virtio_dispatch_fn == NULL) {
        return -20;
    }
    uint16_t raw_qsz = 0u;
    if (is_modern) {
        common->q_sel = q_idx;
        v13_mb();
        raw_qsz = common->q_size;
    } else {
        v13_outw((uint16_t)(io_base + 0x0Eu), q_idx);
        raw_qsz = v13_inw((uint16_t)(io_base + 0x0Cu));
    }
    uint64_t *io64 = (uint64_t *)(void *)g_v13_ring_io;
    io64[0] = (uint64_t)raw_qsz;
    int64_t rc = g_v13_virtio_dispatch_fn(
        g_v13_ring_state, g_v13_ring_io, 0, (int64_t)(is_modern ? 1 : 0));
    g_v13_virtio_dispatch_calls++;
    if (rc != 0) {
        return -3;
    }
    uint16_t qsz = (uint16_t)io64[2];
    size_t desc_bytes = (size_t)io64[3];
    size_t used_off = (size_t)io64[4];
    size_t tot = (size_t)io64[5];
    if (tot > V13_VQ_MEM_SIZE) {
        return -4;
    }
    v13_net_memset(mem, 0u, tot);
    out_vq->qsz = qsz;
    out_vq->desc = (volatile v13_vq_desc_t *)(void *)mem;
    out_vq->avail = (volatile v13_vq_avail_t *)(void *)(mem + desc_bytes);
    out_vq->used = (volatile v13_vq_used_t *)(void *)(mem + used_off);
    out_vq->notify_mmio = (volatile uint16_t *)0;

    if (is_modern) {
        uint64_t dpa = (uint64_t)(uintptr_t)mem;
        uint64_t apa = dpa + (uint64_t)desc_bytes;
        uint64_t upa = dpa + (uint64_t)used_off;
        common->q_size = qsz;
        common->q_msix = V13_MSI_NO_VECTOR;
        common->q_desc_lo = (uint32_t)dpa;
        common->q_desc_hi = (uint32_t)(dpa >> 32);
        common->q_drv_lo = (uint32_t)apa;
        common->q_drv_hi = (uint32_t)(apa >> 32);
        common->q_dev_lo = (uint32_t)upa;
        common->q_dev_hi = (uint32_t)(upa >> 32);
        v13_mb();
        uint64_t naddr = notify_phys + (uint64_t)common->q_notify_off * (uint64_t)notify_mul;
        if (g_v13_mmio_map_cb != NULL && g_v13_mmio_map_cb(naddr, 4u) != 0) {
            return -14;
        }
        out_vq->notify_mmio = (volatile uint16_t *)(uintptr_t)naddr;
        common->q_enable = 1u;
    } else {
        v13_outl((uint16_t)(io_base + 0x08u), (uint32_t)((uintptr_t)mem >> 12));
    }
    v13_mb();
    return 0;
}

static int v13_map_mmio_chk(uint64_t pa, uint32_t len, uint32_t min_len) {
    if (g_v13_mmio_map_cb == NULL) {
        return 0;
    }
    return g_v13_mmio_map_cb(pa, (size_t)(len < min_len ? min_len : len));
}

int noble_virtio_net_init(uint8_t out_mac[6], noble_net_log_fn log_fn) {
    v13_net_memset(&g_v13_virtio, 0u, sizeof(g_v13_virtio));
    if (g_v13_virtio_dispatch_fn == NULL) {
        return -20;
    }
    uint8_t f_slot = 0u, f_fn = 0u;
    int found = 0;
    for (uint8_t s = 0u; s < 32u && !found; s++) {
        uint32_t id0 = v13_pci_read32(s, 0u, 0x00u);
        if ((uint16_t)id0 == 0xFFFFu) {
            continue;
        }
        uint8_t mf = ((v13_pci_read32(s, 0u, 0x0Cu) >> 16) & 0x80u) ? 8u : 1u;
        for (uint8_t f = 0u; f < mf; f++) {
            uint32_t id = (f == 0u) ? id0 : v13_pci_read32(s, f, 0x00u);
            uint16_t dev = (uint16_t)(id >> 16);
            if ((uint16_t)id == V13_PCI_VENDOR_VIRTIO &&
                (dev == V13_PCI_DEV_NET_LEG || dev == V13_PCI_DEV_NET_MOD)) {
                found = 1;
                f_slot = s;
                f_fn = f;
                break;
            }
        }
    }
    if (!found) {
        return -1;
    }

    uint32_t cmd_sts = v13_pci_read32(f_slot, f_fn, 0x04u);
    v13_pci_write32(f_slot, f_fn, 0x04u, (cmd_sts & 0xFFFFu) | 0x0407u);

    uint64_t common_pa = 0ULL, notify_pa = 0ULL, dev_pa = 0ULL;
    uint32_t common_len = 0u, notify_len = 0u, dev_len = 0u, notify_mul = 0u;
    if (((cmd_sts >> 16) & 0x0010u) != 0u) {
        uint8_t cp = (uint8_t)(v13_pci_read8(f_slot, f_fn, 0x34u) & 0xFCu);
        for (uint32_t it = 0u; it < 64u && cp >= 0x40u; it++) {
            uint8_t cid = v13_pci_read8(f_slot, f_fn, cp);
            uint8_t cnx = (uint8_t)(v13_pci_read8(f_slot, f_fn, (uint8_t)(cp + 1u)) & 0xFCu);
            uint8_t cln = v13_pci_read8(f_slot, f_fn, (uint8_t)(cp + 2u));
            if (cid == V13_PCI_CAP_VNDR && cln >= 16u) {
                uint8_t ct = v13_pci_read8(f_slot, f_fn, (uint8_t)(cp + 3u));
                uint8_t bi = v13_pci_read8(f_slot, f_fn, (uint8_t)(cp + 4u));
                uint32_t co = v13_pci_read32(f_slot, f_fn, (uint8_t)(cp + 8u));
                uint32_t cs = v13_pci_read32(f_slot, f_fn, (uint8_t)(cp + 12u));
                uint64_t bb = v13_pci_mmio_bar(f_slot, f_fn, bi);
                if (bb != 0ULL) {
                    uint64_t pa = bb + (uint64_t)co;
                    if (ct == V13_VIRTIO_CAP_COMMON && common_pa == 0ULL) {
                        common_pa = pa; common_len = cs;
                    } else if (ct == V13_VIRTIO_CAP_NOTIFY && notify_pa == 0ULL) {
                        notify_pa = pa; notify_len = cs;
                        notify_mul = (cln >= 20u)
                            ? v13_pci_read32(f_slot, f_fn, (uint8_t)(cp + 16u)) : 0u;
                    } else if (ct == V13_VIRTIO_CAP_DEVICE && dev_pa == 0ULL) {
                        dev_pa = pa; dev_len = cs;
                    }
                }
            }
            if (cnx == cp) { break; }
            cp = cnx;
        }
    }

    int is_mod = (common_pa != 0ULL && notify_pa != 0ULL && dev_pa != 0ULL) ? 1 : 0;
    volatile v13_pci_common_t *common = (volatile v13_pci_common_t *)(uintptr_t)common_pa;
    uint16_t io_base = 0u;
    static const uint8_t k_fb_mac[6] = {0x52u, 0x54u, 0x00u, 0x12u, 0x34u, 0x56u};
    v13_net_memcpy(g_v13_virtio.mac, k_fb_mac, 6u);

    if (is_mod) {
        if (v13_map_mmio_chk(common_pa, common_len, 64u) != 0 ||
            v13_map_mmio_chk(notify_pa, notify_len, 4u) != 0 ||
            v13_map_mmio_chk(dev_pa, dev_len, 16u) != 0) {
            return -10;
        }
        common->dev_status = 0u;
        v13_mb();
        for (uint32_t sp = 0u; sp < 1000000u && common->dev_status != 0u; sp++) { v13_pause(); }
        common->dev_status = V13_STATUS_ACK | V13_STATUS_DRIVER;
        v13_mb();
        common->dev_feat_sel = 0u; v13_mb();
        uint32_t f0 = common->dev_feat;
        common->dev_feat_sel = 1u; v13_mb();
        if ((common->dev_feat & V13_FEAT_VERSION_1_W1) == 0u) {
            common->dev_status = V13_STATUS_FAILED; return -11;
        }
        common->drv_feat_sel = 0u; v13_mb(); common->drv_feat = f0 & V13_FEAT_MAC; v13_mb();
        common->drv_feat_sel = 1u; v13_mb(); common->drv_feat = V13_FEAT_VERSION_1_W1; v13_mb();
        common->dev_status = V13_STATUS_ACK | V13_STATUS_DRIVER | V13_STATUS_FEATURES_OK;
        v13_mb();
        if ((common->dev_status & V13_STATUS_FEATURES_OK) == 0u) {
            common->dev_status = V13_STATUS_FAILED; return -12;
        }
        if ((f0 & V13_FEAT_MAC) != 0u) {
            volatile const uint8_t *dc = (volatile const uint8_t *)(uintptr_t)dev_pa;
            for (uint32_t i = 0u; i < 6u; i++) { g_v13_virtio.mac[i] = dc[i]; }
        }
        common->msix_cfg = V13_MSI_NO_VECTOR;
        g_v13_virtio.hdr_len = 12u;
    } else {
        uint32_t bar0 = v13_pci_read32(f_slot, f_fn, 0x10u);
        if ((bar0 & 1u) == 0u) { return -2; }
        io_base = (uint16_t)(bar0 & 0xFFFCu);
        if (io_base == 0u) {
            v13_pci_write32(f_slot, f_fn, 0x10u, 0xC001u);
            io_base = (uint16_t)(v13_pci_read32(f_slot, f_fn, 0x10u) & 0xFFFCu);
            if (io_base == 0u) { return -2; }
        }
        g_v13_virtio.io_base = io_base;
        g_v13_virtio.hdr_len = 10u;
        v13_outb((uint16_t)(io_base + 0x12u), 0u);
        v13_outb((uint16_t)(io_base + 0x12u), V13_STATUS_ACK | V13_STATUS_DRIVER);
        uint32_t gf = v13_inl((uint16_t)(io_base + 0x00u)) & V13_FEAT_MAC;
        v13_outl((uint16_t)(io_base + 0x04u), gf);
        if ((gf & V13_FEAT_MAC) != 0u) {
            for (uint16_t i = 0u; i < 6u; i++) {
                g_v13_virtio.mac[i] = v13_inb((uint16_t)(io_base + 0x14u + i));
            }
        }
    }

    int rc = v13_vq_setup(
        is_mod, common, io_base, notify_pa, notify_mul, 0u, g_v13_rx_vq_mem, &g_v13_virtio.rxq);
    if (rc != 0) { return rc; }
    rc = v13_vq_setup(
        is_mod, common, io_base, notify_pa, notify_mul, 1u, g_v13_tx_vq_mem, &g_v13_virtio.txq);
    if (rc != 0) { return rc; }

    uint64_t *io64 = (uint64_t *)(void *)g_v13_ring_io;
    io64[0] = (uint64_t)g_v13_virtio.rxq.qsz;
    io64[1] = (uint64_t)g_v13_virtio.txq.qsz;
    if (g_v13_virtio_dispatch_fn(
            g_v13_ring_state, g_v13_ring_io, 1, (int64_t)g_v13_virtio.hdr_len) != 0) {
        return -21;
    }
    g_v13_virtio_dispatch_calls++;
    uint16_t n_rx = (uint16_t)io64[2];
    uint16_t n_tx = (uint16_t)io64[3];
    g_v13_virtio.rxq.n_bufs = n_rx;
    g_v13_virtio.txq.n_bufs = n_tx;

    for (uint16_t i = 0u; i < n_rx; i++) {
        g_v13_virtio.rxq.desc[i].addr = (uint64_t)(uintptr_t)&g_v13_rx_bufs[i][0];
        g_v13_virtio.rxq.desc[i].len = V13_PKT_BUF_SIZE;
        g_v13_virtio.rxq.desc[i].flags = V13_DESC_F_WRITE;
        g_v13_virtio.rxq.desc[i].next = 0u;
        g_v13_virtio.rxq.avail->ring[i] = i;
    }
    v13_mb();
    g_v13_virtio.rxq.avail->idx = n_rx;
    g_v13_virtio.is_modern = is_mod;
    g_v13_virtio.initialized = 1;

    v13_mb();
    if (is_mod) {
        common->dev_status =
            V13_STATUS_ACK | V13_STATUS_DRIVER | V13_STATUS_FEATURES_OK | V13_STATUS_DRIVER_OK;
    } else {
        v13_outb(
            (uint16_t)(io_base + 0x12u),
            V13_STATUS_ACK | V13_STATUS_DRIVER | V13_STATUS_DRIVER_OK);
    }
    v13_mb();
    v13_notify_q(0u, &g_v13_virtio.rxq);
    if (out_mac != NULL) {
        v13_net_memcpy(out_mac, g_v13_virtio.mac, 6u);
    }
    if (log_fn != NULL) {
        log_fn(is_mod
            ? "NOBLE_NET_TRANSPORT:virtio_pci_modern_mmio\n"
            : "NOBLE_NET_TRANSPORT:virtio_pci_legacy_pio\n");
    }
    return 0;
}

static uint64_t v13_tx_reclaim_batch(void) {
    v13_vq_t *txq = &g_v13_virtio.txq;
    if (g_v13_virtio_dispatch_fn == NULL) {
        return 0ULL;
    }
    v13_mb();
    uint16_t uidx = txq->used->idx;
    uint16_t mask = (uint16_t)(txq->qsz - 1u);
    uint16_t pending = (uint16_t)(uidx - g_v13_virtio.tx_last_used);
    if (pending == 0u) {
        return 0ULL;
    }
    uint64_t *io64 = (uint64_t *)(void *)g_v13_ring_io;
    io64[0] = (uint64_t)uidx;
    uint16_t n = pending > 16u ? 16u : pending;
    for (uint16_t k = 0u; k < n; k++) {
        uint16_t slot = (uint16_t)((g_v13_virtio.tx_last_used + k) & mask);
        io64[8u + k] = (uint64_t)txq->used->ring[slot].id;
    }
    if (g_v13_virtio_dispatch_fn(g_v13_ring_state, g_v13_ring_io, 5, 16) >= 0) {
        g_v13_virtio_dispatch_calls++;
        g_v13_virtio.tx_last_used = (uint16_t)io64[2];
        return io64[3];
    }
    g_v13_virtio_dispatch_calls++;
    return 0ULL;
}

static void v13_emit_frame_cb(void *ctx, const uint8_t *frame, size_t len) {
    (void)ctx;
    if (!g_v13_virtio.initialized || g_v13_virtio_dispatch_fn == NULL ||
        frame == NULL || len == 0u) {
        return;
    }
    uint64_t *io64 = (uint64_t *)(void *)g_v13_ring_io;
    int64_t rc = 0;
    for (;;) {
        (void)v13_tx_reclaim_batch();
        rc = g_v13_virtio_dispatch_fn(g_v13_ring_state, g_v13_ring_io, 4, (int64_t)len);
        g_v13_virtio_dispatch_calls++;
        if (rc == 1) {
            break;
        }
        if (rc < 0) {
            return;
        }
        v13_pause();
    }
    uint16_t id = (uint16_t)io64[0];
    uint16_t aslot = (uint16_t)io64[1];
    uint16_t new_aidx = (uint16_t)io64[2];
    size_t hdr_len = (size_t)io64[3];
    uint32_t total_len = (uint32_t)io64[4];
    uint8_t *buf = &g_v13_tx_bufs[id][0];
    v13_net_memset(buf, 0u, hdr_len);
    v13_net_memcpy(buf + hdr_len, frame, len);

    v13_vq_t *txq = &g_v13_virtio.txq;
    txq->desc[id].addr = (uint64_t)(uintptr_t)buf;
    txq->desc[id].len = total_len;
    txq->desc[id].flags = 0u;
    txq->desc[id].next = 0u;
    txq->avail->ring[aslot] = id;
    v13_mb();
    txq->avail->idx = new_aidx;
    v13_mb();
    v13_notify_q(1u, txq);
    (void)v13_tx_reclaim_batch();
}

void noble_net_state_init(
    noble_net_state_t *st,
    const uint8_t mac[6],
    const noble_net_config_t *cfg) {
    if (st == NULL || cfg == NULL) {
        return;
    }
    v13_net_memset(st, 0u, sizeof(*st));
    v13_net_memcpy(st->mac, mac, 6u);
    st->cfg = *cfg;
    st->on_close = g_v13_global_close_cb;
    if (g_v13_net_proto_fn != NULL) {
        uint64_t mac48 = 0ULL;
        for (uint32_t i = 0u; i < 6u; i++) {
            mac48 = (mac48 << 8) | (uint64_t)mac[i];
        }
        const uint8_t *ipb = (const uint8_t *)&cfg->guest_ip_be;
        uint64_t ip32 = ((uint64_t)ipb[0] << 24) | ((uint64_t)ipb[1] << 16) |
                        ((uint64_t)ipb[2] << 8) | (uint64_t)ipb[3];
        uint64_t *io64 = (uint64_t *)(void *)g_v13_proto_io;
        io64[0] = mac48;
        io64[1] = ip32;
        io64[2] = (uint64_t)cfg->listen_port;
        (void)g_v13_net_proto_fn(g_v13_proto_state, g_v13_proto_io, 0, 0);
        g_v13_net_proto_calls++;
    }
}

int noble_net_process_eth_frame(
    noble_net_state_t *st,
    const uint8_t *frame,
    size_t frame_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    if (st == NULL || frame == NULL || emit_frame == NULL ||
        g_v13_net_proto_fn == NULL || frame_len > 1536u) {
        return 0;
    }
    v13_net_memcpy(g_v13_proto_io + 64u, frame, frame_len);
    (void)g_v13_net_proto_fn(g_v13_proto_state, g_v13_proto_io, 1, (int64_t)frame_len);
    g_v13_net_proto_calls++;

    uint64_t *io64 = (uint64_t *)(void *)g_v13_proto_io;
    size_t tx_len = (size_t)io64[0];
    uint64_t action = io64[1];
    uint32_t conn_id = (uint32_t)io64[2];
    size_t app_off = (size_t)io64[3];
    size_t app_len = (size_t)io64[4];
    uint64_t rx_meta = io64[5];

    if (action == 1ULL || action == 4ULL) {
        if (tx_len > 0u) {
            emit_frame(emit_ctx, g_v13_proto_io + 2048u, tx_len);
        }
        if (action == 4ULL && st->on_close != NULL) {
            st->on_close(conn_id);
        }
        return 0;
    }
    if (action == 3ULL) {
        if (st->on_close != NULL) {
            st->on_close(conn_id);
        }
        return 0;
    }
    if (action == 2ULL && st->cfg.on_rx != NULL) {
        int req_close = 0, req_shut = 0;
        size_t reply_len = st->cfg.on_rx(
            conn_id,
            g_v13_proto_io + app_off,
            app_len,
            g_v13_tx_app_buf,
            sizeof(g_v13_tx_app_buf),
            &req_close,
            &req_shut);
        uint64_t rx_fin = rx_meta & 1ULL;
        uint64_t send_fin = (req_close || req_shut || rx_fin != 0ULL) ? 1ULL : 0ULL;
        size_t sent = 0u;
        do {
            size_t chunk = reply_len - sent;
            if (chunk > NOBLE_TCP_TX_MSS) {
                chunk = NOBLE_TCP_TX_MSS;
            }
            if (chunk > 0u) {
                v13_net_memcpy(g_v13_proto_io + 2102u, g_v13_tx_app_buf + sent, chunk);
            }
            uint64_t is_last = (sent + chunk >= reply_len) ? 1ULL : 0ULL;
            io64[2] = (uint64_t)conn_id;
            io64[3] = (is_last << 1) | (send_fin << 2) | (rx_fin << 3);
            int64_t eth_tot = g_v13_net_proto_fn(
                g_v13_proto_state, g_v13_proto_io, 2, (int64_t)chunk);
            g_v13_net_proto_calls++;
            if (eth_tot > 0) {
                emit_frame(emit_ctx, g_v13_proto_io + 2048u, (size_t)eth_tot);
            }
            sent += chunk;
        } while (sent < reply_len);
        if (send_fin != 0ULL && st->on_close != NULL) {
            st->on_close(conn_id);
        }
        return req_shut ? 1 : 0;
    }
    return 0;
}

static int v13_poll_rx_once(noble_net_state_t *st) {
    v13_vq_t *rxq = &g_v13_virtio.rxq;
    if (g_v13_virtio_dispatch_fn == NULL) {
        return 0;
    }
    v13_mb();
    uint16_t uidx = rxq->used->idx;
    uint16_t mask = (uint16_t)(rxq->qsz - 1u);
    uint16_t pending = (uint16_t)(uidx - g_v13_virtio.rx_last_used);
    if (pending == 0u) {
        return 0;
    }
    uint64_t *io64 = (uint64_t *)(void *)g_v13_ring_io;
    io64[0] = (uint64_t)uidx;
    uint16_t n = pending > 16u ? 16u : pending;
    for (uint16_t k = 0u; k < n; k++) {
        uint16_t slot = (uint16_t)((g_v13_virtio.rx_last_used + k) & mask);
        uint32_t id = rxq->used->ring[slot].id;
        uint32_t len = rxq->used->ring[slot].len;
        io64[8u + k] = (uint64_t)id | ((uint64_t)len << 32);
    }
    int64_t rc = g_v13_virtio_dispatch_fn(g_v13_ring_state, g_v13_ring_io, 2, 16);
    g_v13_virtio_dispatch_calls++;
    if (rc <= 0) {
        return 0;
    }
    uint64_t cnt = io64[1];
    g_v13_virtio.rx_last_used = (uint16_t)io64[2];
    uint64_t rec_ids[16];
    int shut = 0;
    for (uint64_t k = 0ULL; k < cnt; k++) {
        uint64_t id = io64[32u + k * 3u];
        uint64_t poff = io64[33u + k * 3u];
        uint64_t plen = io64[34u + k * 3u];
        rec_ids[k] = id;
        if (plen > 0ULL && !shut) {
            if (noble_net_process_eth_frame(
                    st, &g_v13_rx_bufs[id][poff], (size_t)plen, v13_emit_frame_cb, NULL) != 0) {
                shut = 1;
            }
        }
        rxq->desc[id].addr = (uint64_t)(uintptr_t)&g_v13_rx_bufs[id][0];
        rxq->desc[id].len = V13_PKT_BUF_SIZE;
        rxq->desc[id].flags = V13_DESC_F_WRITE;
        rxq->desc[id].next = 0u;
    }
    v13_net_memcpy(&io64[8], rec_ids, (size_t)cnt * 8u);
    if (g_v13_virtio_dispatch_fn(g_v13_ring_state, g_v13_ring_io, 3, (int64_t)cnt) > 0) {
        g_v13_virtio_dispatch_calls++;
        uint64_t rcnt = io64[1];
        uint16_t new_aidx = (uint16_t)io64[2];
        for (uint64_t k = 0ULL; k < rcnt; k++) {
            rxq->avail->ring[io64[32u + k * 2u]] = (uint16_t)io64[33u + k * 2u];
        }
        v13_mb();
        rxq->avail->idx = new_aidx;
        v13_mb();
        v13_notify_q(0u, rxq);
    } else {
        g_v13_virtio_dispatch_calls++;
    }
    return 1 | (shut ? 2 : 0);
}

int noble_net_serve_loop(const noble_net_config_t *cfg) {
    if (cfg == NULL || !g_v13_virtio.initialized || g_v13_net_proto_fn == NULL) {
        return -5;
    }
    noble_net_state_init(&g_v13_serve_state, g_v13_virtio.mac, cfg);
    int64_t arp_len = g_v13_net_proto_fn(g_v13_proto_state, g_v13_proto_io, 3, 0);
    g_v13_net_proto_calls++;
    if (arp_len > 0) {
        v13_emit_frame_cb(NULL, g_v13_proto_io + 2048u, (size_t)arp_len);
    }
    for (;;) {
        int pr = v13_poll_rx_once(&g_v13_serve_state);
        (void)v13_tx_reclaim_batch();
        if ((pr & 2) != 0) {
            for (uint32_t sp = 0u; sp < 500000u; sp++) {
                (void)v13_poll_rx_once(&g_v13_serve_state);
                uint64_t tfree = v13_tx_reclaim_batch();
                int64_t open_c = g_v13_net_proto_fn(g_v13_proto_state, g_v13_proto_io, 4, 0);
                g_v13_net_proto_calls++;
                if (open_c == 0 && tfree >= (uint64_t)g_v13_virtio.txq.n_bufs) {
                    break;
                }
                v13_pause();
            }
            return 0;
        }
        if ((pr & 1) == 0) {
            v13_pause();
        }
    }
}

#else /* !NOBLE_USE_VERIFIED_V13_KERNELS */

/* =========================================================================
 * Freestanding zero-libc helpers (guarded against compiler builtin lowering)
 * ========================================================================= */

#if defined(__clang__)
#define NOBLE_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#else
#define NOBLE_NO_BUILTIN
#endif

static NOBLE_NO_BUILTIN void noble_net_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
        __asm__ __volatile__("" ::: "memory");
    }
}

static NOBLE_NO_BUILTIN void noble_net_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) {
        d[i] = val;
        __asm__ __volatile__("" ::: "memory");
    }
}

static NOBLE_NO_BUILTIN int noble_net_memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) {
            return (int)pa[i] - (int)pb[i];
        }
    }
    return 0;
}

/* =========================================================================
 * Byte-order, sequence-number, and RFC 1071 checksum helpers
 * ========================================================================= */

static inline uint16_t rd_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static inline uint32_t rd_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) |
           ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  |
           (uint32_t)p[3];
}

static inline void wr_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)((v >> 8) & 0xFFu);
    p[1] = (uint8_t)(v & 0xFFu);
}

#ifndef NOBLE_VERIFIED_TCP_ARP_TX
static inline void wr_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)((v >> 24) & 0xFFu);
    p[1] = (uint8_t)((v >> 16) & 0xFFu);
    p[2] = (uint8_t)((v >> 8) & 0xFFu);
    p[3] = (uint8_t)(v & 0xFFu);
}
#endif

static inline int32_t tcp_seq_diff(uint32_t a, uint32_t b) {
    return (int32_t)(a - b);
}

#define NOBLE_CKSUM_MAX_LEN (1ULL << 30)

static noble_rfc1071_cksum_fn g_noble_cksum_fn = NULL;
static uint64_t g_noble_cksum_calls = 0ULL;
static uint64_t g_noble_cksum_precond_rejects = 0ULL;

void noble_net_register_cksum_fn(noble_rfc1071_cksum_fn fn) {
    g_noble_cksum_fn = fn;
    g_noble_cksum_calls = 0ULL;
    g_noble_cksum_precond_rejects = 0ULL;
}

uint64_t noble_net_get_cksum_calls(void) {
    return g_noble_cksum_calls;
}

uint64_t noble_net_get_cksum_precond_rejects(void) {
    return g_noble_cksum_precond_rejects;
}

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
#define PVH_TX_OP_CKSUM_FOLD 1LL
#define PVH_TX_OP_BUILD_ARP  2LL
#define PVH_TX_OP_BUILD_TCP  3LL

static noble_pvh_tcp_arp_tx_fn g_noble_tcp_arp_tx_fn = NULL;
static uint64_t g_noble_tcp_arp_tx_calls = 0ULL;
static uint64_t g_noble_tcp_arp_tx_rejects = 0ULL;
static uint8_t  g_tcp_arp_cksum_buf[2048] __attribute__((aligned(64)));

void noble_net_register_tcp_arp_tx_fn(noble_pvh_tcp_arp_tx_fn fn) {
    g_noble_tcp_arp_tx_fn = fn;
    g_noble_tcp_arp_tx_calls = 0ULL;
    g_noble_tcp_arp_tx_rejects = 0ULL;
}

uint64_t noble_net_get_tcp_arp_tx_calls(void) {
    return g_noble_tcp_arp_tx_calls;
}

uint64_t noble_net_get_tcp_arp_tx_rejects(void) {
    return g_noble_tcp_arp_tx_rejects;
}

static uint64_t pack_mac48(const uint8_t m[6]) {
    return ((uint64_t)rd_be32(m) << 16) | (uint64_t)rd_be16(m + 4u);
}
#endif

#if !defined(NOBLE_VERIFIED_CKSUM_ONLY) && !defined(NOBLE_VERIFIED_TCP_ARP_TX)
static uint32_t csum_add_bytes(uint32_t sum, const uint8_t *buf, size_t len) {
    size_t i = 0;
    while (i + 1u < len) {
        sum += ((uint32_t)buf[i] << 8) | (uint32_t)buf[i + 1u];
        i += 2u;
    }
    if (i < len) {
        sum += ((uint32_t)buf[i] << 8);
    }
    return sum;
}

static uint16_t csum_finish(uint32_t sum) {
    while ((sum >> 16) != 0u) {
        sum = (sum & 0xFFFFu) + (sum >> 16);
    }
    return (uint16_t)(~sum & 0xFFFFu);
}
#endif

/* Routes IPv4 header, ICMP echo, UDP, and TCP segment RFC 1071 checksums:
 * - Under -DNOBLE_VERIFIED_TCP_ARP_TX: delegates deterministically and exclusively to
 *   `g_noble_tcp_arp_tx_fn` (`.nssa` StoreWorld kernel pending Option-B PVH bundle wiring),
 *   failing closed (returns 0 without writing `*out_csum`) on NULL/error/len>2048 so no caller
 *   can ever emit a silently corrupted 0xFFFF checksum.
 * - Otherwise: routes through Noble's nanoda-proved `rfc1071_cksum_u8` kernel if registered,
 *   or freestanding C fallback unless -DNOBLE_VERIFIED_CKSUM_ONLY is set. */
__attribute__((noinline))
static int noble_cksum16_checked(
    const uint8_t *buf,
    size_t len,
    uint32_t init_sum,
    uint16_t *out_csum) {
    if (out_csum == NULL) {
        return 0;
    }
    if (buf == NULL && len > 0u) {
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
        g_noble_tcp_arp_tx_rejects++;
#else
        g_noble_cksum_precond_rejects++;
#endif
        return 0;
    }
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
    if (g_noble_tcp_arp_tx_fn != NULL && len <= 2048u) {
        uint64_t io[8];
        noble_net_memset(io, 0u, sizeof(io));
        io[0] = (uint64_t)init_sum;
        if (len > 0u) {
            noble_net_memcpy(g_tcp_arp_cksum_buf, buf, len);
        }
        int64_t res = g_noble_tcp_arp_tx_fn(
            g_tcp_arp_cksum_buf, (uint8_t *)io, PVH_TX_OP_CKSUM_FOLD, (int64_t)len);
        g_noble_tcp_arp_tx_calls++;
        if (res >= 0 && res <= 0xFFFFLL) {
            *out_csum = (uint16_t)res;
            return 1;
        }
    }
    g_noble_tcp_arp_tx_rejects++;
    return 0;
#else
    if (g_noble_cksum_fn != NULL) {
        uint64_t n = (uint64_t)len;
        uint64_t in_lo = (uint64_t)(uintptr_t)buf;
        uint64_t in_hi = 0ULL;
        if (n < NOBLE_CKSUM_MAX_LEN && !__builtin_add_overflow(in_lo, n, &in_hi)) {
            uint64_t res = g_noble_cksum_fn(buf, (int64_t)n, (uint64_t)init_sum);
            g_noble_cksum_calls++;
            *out_csum = (uint16_t)(res & 0xFFFFu);
            return 1;
        }
        g_noble_cksum_precond_rejects++;
    }
#ifdef NOBLE_VERIFIED_CKSUM_ONLY
    return 0;
#else
    *out_csum = csum_finish(csum_add_bytes(init_sum, buf, len));
    return 1;
#endif
#endif
}

static int ipv4_hdr_csum_checked(const uint8_t *hdr, size_t ihl_bytes, uint16_t *out_csum) {
    return noble_cksum16_checked(hdr, ihl_bytes, 0u, out_csum);
}

static int tcp_ipv4_csum_checked(
    const uint8_t src_ip[4],
    const uint8_t dst_ip[4],
    const uint8_t *tcp_seg,
    size_t tcp_len,
    uint16_t *out_csum) {
    uint32_t pseudo = 0u;
    pseudo += ((uint32_t)src_ip[0] << 8) | (uint32_t)src_ip[1];
    pseudo += ((uint32_t)src_ip[2] << 8) | (uint32_t)src_ip[3];
    pseudo += ((uint32_t)dst_ip[0] << 8) | (uint32_t)dst_ip[1];
    pseudo += ((uint32_t)dst_ip[2] << 8) | (uint32_t)dst_ip[3];
    pseudo += 6u; /* IPPROTO_TCP */
    pseudo += (uint32_t)tcp_len;
    return noble_cksum16_checked(tcp_seg, tcp_len, pseudo, out_csum);
}

/* =========================================================================
 * Static protocol scratch buffers (zero heap allocation, small kernel stack)
 * ========================================================================= */

#define NOBLE_TX_SCRATCH_CAP  131072u
#define NOBLE_ETH_FRAME_MAX   1536u

static uint8_t g_tx_scratch[NOBLE_TX_SCRATCH_CAP];
#if defined(NOBLE_OS_MODE) || defined(NOBLE_VERIFIED_TCP_ARP_TX)
static uint8_t g_eth_tx_frame[2048] __attribute__((aligned(64)));
#else
static uint8_t g_eth_tx_frame[NOBLE_ETH_FRAME_MAX];
#endif
#ifdef NOBLE_OS_MODE
static uint8_t g_net_rx_cls_buf[2048] __attribute__((aligned(64)));
#endif
static int g_rx_want_close = 0;
static int g_rx_want_shutdown = 0;
static noble_tcp_close_cb g_global_close_cb = NULL;
#ifdef NOBLE_OS_MODE
static uint16_t           g_shell_port        = 0u;
static noble_tcp_rx_cb    g_shell_on_rx       = NULL;
static noble_tcp_close_cb g_shell_on_close    = NULL;
static noble_tcp_open_cb  g_shell_on_open     = NULL;
static noble_os_poll_cb   g_os_poll_cb        = NULL;
static uint16_t           g_active_local_port = 0u;

void noble_net_register_shell_port(
    uint16_t port,
    noble_tcp_rx_cb on_rx,
    noble_tcp_close_cb on_close,
    noble_tcp_open_cb on_open) {
    g_shell_port     = port;
    g_shell_on_rx    = on_rx;
    g_shell_on_close = on_close;
    g_shell_on_open  = on_open;
}

void noble_net_register_os_poll_cb(noble_os_poll_cb poll_cb) {
    g_os_poll_cb = poll_cb;
}

/* OS-4 UDP datagram layer state (single bound port, learned ARP cache, nested-poll flag) */
typedef struct {
    uint8_t valid;
    uint8_t mac[6];
    uint8_t ip[4];
    uint8_t _pad;
} noble_arp_entry_t;

static noble_arp_entry_t g_arp_cache[NOBLE_NET_ARP_CACHE_SIZE];
static uint32_t          g_arp_next          = 0u;
static uint16_t          g_udp_port          = 0u;
static noble_udp_rx_cb   g_udp_on_rx         = NULL;
static int               g_net_nested        = 0;
static int               g_serve_ready       = 0;
static uint64_t          g_udp_rx            = 0ULL;
static uint64_t          g_udp_tx            = 0ULL;
static uint64_t          g_udp_bad           = 0ULL;
static uint64_t          g_arp_learned       = 0ULL;
static uint8_t           g_udp_reply[NOBLE_NET_UDP_MAX_PAYLOAD + 72u];

void noble_net_register_udp_port(uint16_t port, noble_udp_rx_cb on_rx) {
    g_udp_port  = port;
    g_udp_on_rx = on_rx;
}

static void arp_cache_learn(const uint8_t ip[4], const uint8_t mac[6]) {
    static const uint8_t k_zero_ip[4] = {0u, 0u, 0u, 0u};
    if (noble_net_memcmp(ip, k_zero_ip, 4u) == 0 || (mac[0] & 0x01u) != 0u) {
        return; /* never learn 0.0.0.0 or multicast/broadcast MACs */
    }
    for (uint32_t i = 0u; i < NOBLE_NET_ARP_CACHE_SIZE; i++) {
        if (g_arp_cache[i].valid && noble_net_memcmp(g_arp_cache[i].ip, ip, 4u) == 0) {
            noble_net_memcpy(g_arp_cache[i].mac, mac, 6u);
            return;
        }
    }
    uint32_t slot = g_arp_next % NOBLE_NET_ARP_CACHE_SIZE;
    g_arp_next++;
    g_arp_cache[slot].valid = 1u;
    noble_net_memcpy(g_arp_cache[slot].ip, ip, 4u);
    noble_net_memcpy(g_arp_cache[slot].mac, mac, 6u);
    g_arp_learned++;
}

int noble_net_arp_lookup(const uint8_t ip[4], uint8_t out_mac[6]) {
    if (ip == NULL) {
        return 0;
    }
    for (uint32_t i = 0u; i < NOBLE_NET_ARP_CACHE_SIZE; i++) {
        if (g_arp_cache[i].valid && noble_net_memcmp(g_arp_cache[i].ip, ip, 4u) == 0) {
            if (out_mac != NULL) {
                noble_net_memcpy(out_mac, g_arp_cache[i].mac, 6u);
            }
            return 1;
        }
    }
    return 0;
}

void noble_net_get_udp_stats(
    uint64_t *udp_rx,
    uint64_t *udp_tx,
    uint64_t *udp_bad,
    uint64_t *arp_learned) {
    if (udp_rx != NULL) {
        *udp_rx = g_udp_rx;
    }
    if (udp_tx != NULL) {
        *udp_tx = g_udp_tx;
    }
    if (udp_bad != NULL) {
        *udp_bad = g_udp_bad;
    }
    if (arp_learned != NULL) {
        *arp_learned = g_arp_learned;
    }
}
#endif

/* =========================================================================
 * Protocol constants
 * ========================================================================= */

#define ETH_HDR_LEN     14u
#define ETH_TYPE_IPV4   0x0800u
#define ETH_TYPE_ARP    0x0806u

#define ARP_PKT_LEN     28u
#define ARP_OPER_REQ    1u
#define ARP_OPER_REPLY  2u

#define IP_PROTO_ICMP   1u
#define IP_PROTO_TCP    6u

#define ICMP_TYPE_REPLY 0u
#define ICMP_TYPE_ECHO  8u

#define TCP_FLAG_FIN    0x01u
#define TCP_FLAG_SYN    0x02u
#define TCP_FLAG_RST    0x04u
#define TCP_FLAG_PSH    0x08u
#define TCP_FLAG_ACK    0x10u

enum {
    NOBLE_TCP_CLOSED      = 0u,
    NOBLE_TCP_SYN_RECV    = 1u,
    NOBLE_TCP_ESTABLISHED = 2u,
    NOBLE_TCP_FIN_WAIT    = 3u,
    NOBLE_TCP_LAST_ACK    = 4u
};

/* =========================================================================
 * Pure protocol-core implementation (usable standalone on host or bare-metal)
 * ========================================================================= */

void noble_net_register_global_close_cb(noble_tcp_close_cb on_close) {
    g_global_close_cb = on_close;
}

void noble_net_set_close_cb(noble_net_state_t *st, noble_tcp_close_cb on_close) {
    if (st != NULL) {
        st->on_close = on_close;
    }
}

void noble_net_state_init(
    noble_net_state_t *st,
    const uint8_t mac[6],
    const noble_net_config_t *cfg) {
    if (st == NULL || mac == NULL || cfg == NULL) {
        return;
    }
    noble_net_memset(st, 0u, sizeof(*st));
    noble_net_memcpy(st->mac, mac, 6u);
    noble_net_memcpy(st->guest_ip, &cfg->guest_ip_be, 4u);
    noble_net_memcpy(st->gateway_ip, &cfg->gateway_ip_be, 4u);
    st->cfg = *cfg;
    st->on_close = g_global_close_cb;
    st->iss_counter = 0x10203040u;
    st->ip_id = 1u;
}

static void tcp_close_slot(noble_net_state_t *st, uint32_t conn_id) {
    if (conn_id >= NOBLE_TCP_MAX_CONNS) {
        return;
    }
    uint8_t prev = st->conns[conn_id].state;
#ifdef NOBLE_OS_MODE
    uint16_t prev_lport = st->conns[conn_id].local_port;
#endif
    noble_net_memset(&st->conns[conn_id], 0u, sizeof(st->conns[conn_id]));
    st->conns[conn_id].state = NOBLE_TCP_CLOSED;
    if (prev != NOBLE_TCP_CLOSED) {
#ifdef NOBLE_OS_MODE
        if (g_shell_port != 0u && prev_lport == g_shell_port) {
            if (g_shell_on_close != NULL) {
                g_shell_on_close(conn_id);
            }
            return;
        }
#endif
        if (st->on_close != NULL) {
            st->on_close(conn_id);
        }
    }
}

static void emit_eth_wrapper(
    noble_net_state_t *st,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx,
    const uint8_t *frame,
    size_t len) {
    if (emit_frame != NULL && len >= ETH_HDR_LEN && len <= NOBLE_ETH_FRAME_MAX) {
        st->tx_frames++;
        emit_frame(emit_ctx, frame, len);
    }
}

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
static void emit_verified_arp(
    noble_net_state_t *st,
    int64_t oper,
    const uint8_t peer_mac[6],
    const uint8_t target_ip[4],
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    if (g_noble_tcp_arp_tx_fn == NULL) {
        g_noble_tcp_arp_tx_rejects++;
        return;
    }
    uint64_t io[8];
    noble_net_memset(io, 0u, sizeof(io));
    io[0] = pack_mac48(st->mac);
    io[1] = (uint64_t)rd_be32(st->guest_ip);
    io[2] = (peer_mac != NULL) ? pack_mac48(peer_mac) : 0ULL;
    io[3] = (uint64_t)rd_be32(target_ip);
    int64_t rc = g_noble_tcp_arp_tx_fn(g_eth_tx_frame, (uint8_t *)io, PVH_TX_OP_BUILD_ARP, oper);
    g_noble_tcp_arp_tx_calls++;
    if (rc == 42LL) {
        emit_eth_wrapper(st, emit_frame, emit_ctx, g_eth_tx_frame, 42u);
    } else {
        g_noble_tcp_arp_tx_rejects++;
    }
}
#endif

static void emit_tcp_segment(
    noble_net_state_t *st,
    const uint8_t dst_mac[6],
    const uint8_t dst_ip[4],
    uint16_t dst_port,
    uint32_t seq,
    uint32_t ack,
    uint8_t flags,
    uint16_t win,
    int include_mss_opt,
    const uint8_t *payload,
    size_t payload_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    if (payload == NULL && payload_len > 0u) {
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
        g_noble_tcp_arp_tx_rejects++;
#endif
        return;
    }
    size_t tcp_hdr_len = include_mss_opt ? 24u : 20u;
    size_t max_payload = NOBLE_ETH_FRAME_MAX - ETH_HDR_LEN - 20u - tcp_hdr_len;
    if (payload_len > max_payload) {
        payload_len = max_payload;
    }

    uint8_t *f = g_eth_tx_frame;
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
    if (g_noble_tcp_arp_tx_fn == NULL) {
        g_noble_tcp_arp_tx_rejects++;
        return;
    }
    if (payload_len > 0u) {
        noble_net_memcpy(f + ETH_HDR_LEN + 20u + tcp_hdr_len, payload, payload_len);
    }
#ifdef NOBLE_OS_MODE
    uint16_t src_port = (g_active_local_port != 0u) ? g_active_local_port : st->cfg.listen_port;
#else
    uint16_t src_port = st->cfg.listen_port;
#endif
    uint64_t io[8];
    io[0] = pack_mac48(dst_mac);
    io[1] = pack_mac48(st->mac);
    io[2] = ((uint64_t)rd_be32(st->guest_ip) << 32) | (uint64_t)rd_be32(dst_ip);
    io[3] = ((uint64_t)src_port << 16) | (uint64_t)dst_port;
    io[4] = ((uint64_t)seq << 32) | (uint64_t)ack;
    io[5] = ((uint64_t)(st->ip_id++) << 32) | ((uint64_t)flags << 16) | (uint64_t)win;
    io[6] = ((uint64_t)(include_mss_opt ? 1u : 0u) << 16) | (uint64_t)NOBLE_TCP_ADV_MSS;
    io[7] = 0ULL;
    int64_t eth_tot = g_noble_tcp_arp_tx_fn(f, (uint8_t *)io, PVH_TX_OP_BUILD_TCP, (int64_t)payload_len);
    g_noble_tcp_arp_tx_calls++;
    if (eth_tot < 54LL || (size_t)eth_tot > NOBLE_ETH_FRAME_MAX) {
        g_noble_tcp_arp_tx_rejects++;
        return;
    }
    if (payload_len > 0u) {
        st->tcp_tx_bytes += payload_len;
    }
    emit_eth_wrapper(st, emit_frame, emit_ctx, f, (size_t)eth_tot);
#else
    size_t tcp_total = tcp_hdr_len + payload_len;
    size_t ip_total = 20u + tcp_total;
    size_t eth_total = ETH_HDR_LEN + ip_total;

    /* Ethernet header */
    noble_net_memcpy(f + 0u, dst_mac, 6u);
    noble_net_memcpy(f + 6u, st->mac, 6u);
    wr_be16(f + 12u, ETH_TYPE_IPV4);

    /* IPv4 header (20 bytes) */
    uint8_t *ip = f + ETH_HDR_LEN;
    ip[0] = 0x45u;
    ip[1] = 0x00u;
    wr_be16(ip + 2u, (uint16_t)ip_total);
    wr_be16(ip + 4u, st->ip_id++);
    wr_be16(ip + 6u, 0x4000u); /* Don't Fragment */
    ip[8] = 64u;               /* TTL */
    ip[9] = IP_PROTO_TCP;
    ip[10] = 0u;
    ip[11] = 0u;
    noble_net_memcpy(ip + 12u, st->guest_ip, 4u);
    noble_net_memcpy(ip + 16u, dst_ip, 4u);
    uint16_t ip_cs = 0u;
    if (!ipv4_hdr_csum_checked(ip, 20u, &ip_cs)) {
        return;
    }
    wr_be16(ip + 10u, ip_cs);

    /* TCP header */
    uint8_t *tcp = ip + 20u;
#ifdef NOBLE_OS_MODE
    wr_be16(tcp + 0u, (g_active_local_port != 0u) ? g_active_local_port : st->cfg.listen_port);
#else
    wr_be16(tcp + 0u, st->cfg.listen_port);
#endif
    wr_be16(tcp + 2u, dst_port);
    wr_be32(tcp + 4u, seq);
    wr_be32(tcp + 8u, ack);
    tcp[12] = (uint8_t)((tcp_hdr_len / 4u) << 4);
    tcp[13] = flags;
    wr_be16(tcp + 14u, win);
    tcp[16] = 0u;
    tcp[17] = 0u;
    tcp[18] = 0u;
    tcp[19] = 0u;

    if (include_mss_opt) {
        tcp[20] = 2u; /* Kind = MSS */
        tcp[21] = 4u; /* Length = 4 */
        wr_be16(tcp + 22u, (uint16_t)NOBLE_TCP_ADV_MSS);
    }

    if (payload_len > 0u) {
        noble_net_memcpy(tcp + tcp_hdr_len, payload, payload_len);
    }

    uint16_t tcp_cs = 0u;
    if (!tcp_ipv4_csum_checked(st->guest_ip, dst_ip, tcp, tcp_total, &tcp_cs)) {
        return;
    }
    wr_be16(tcp + 16u, tcp_cs);
    if (payload_len > 0u) {
        st->tcp_tx_bytes += payload_len;
    }
    emit_eth_wrapper(st, emit_frame, emit_ctx, f, eth_total);
#endif
}

static uint16_t parse_tcp_mss_option(const uint8_t *tcp, size_t data_off) {
    uint16_t mss = (uint16_t)NOBLE_TCP_TX_MSS;
    size_t i = 20u;
    while (i < data_off) {
        uint8_t kind = tcp[i];
        if (kind == 0u) {
            break; /* End of options */
        }
        if (kind == 1u) {
            i += 1u; /* NOP */
            continue;
        }
        if (i + 1u >= data_off) {
            break;
        }
        uint8_t opt_len = tcp[i + 1u];
        if (opt_len < 2u || i + opt_len > data_off) {
            break;
        }
        if (kind == 2u && opt_len == 4u) {
            uint16_t parsed = rd_be16(tcp + i + 2u);
            if (parsed < 536u) {
                parsed = 536u;
            }
            if (parsed > (uint16_t)NOBLE_TCP_TX_MSS) {
                parsed = (uint16_t)NOBLE_TCP_TX_MSS;
            }
            mss = parsed;
            break;
        }
        i += opt_len;
    }
    return mss;
}

static void handle_arp(
    noble_net_state_t *st,
    const uint8_t *frame,
    size_t frame_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
#ifdef NOBLE_OS_MODE
    (void)frame_len;
#else
    if (frame_len < ETH_HDR_LEN + ARP_PKT_LEN) {
        st->rx_bad_frames++;
        return;
    }
#endif
    const uint8_t *arp = frame + ETH_HDR_LEN;
    uint16_t htype = rd_be16(arp + 0u);
    uint16_t ptype = rd_be16(arp + 2u);
    uint8_t  hlen  = arp[4];
    uint8_t  plen  = arp[5];
    uint16_t oper  = rd_be16(arp + 6u);

    if (htype != 1u || ptype != ETH_TYPE_IPV4 || hlen != 6u || plen != 4u) {
        return;
    }
#ifdef NOBLE_OS_MODE
    /* Learn (sender IP -> sender MAC) from every well-formed ARP request/reply/gratuitous ARP */
    arp_cache_learn(arp + 14u, arp + 8u);
#endif
    if (oper != ARP_OPER_REQ) {
        return;
    }
    /* Target protocol address must match our guest IP */
    if (noble_net_memcmp(arp + 24u, st->guest_ip, 4u) != 0) {
        return;
    }

    const uint8_t *sha = arp + 8u;
    const uint8_t *spa = arp + 14u;

#ifdef NOBLE_VERIFIED_TCP_ARP_TX
    emit_verified_arp(st, (int64_t)ARP_OPER_REPLY, sha, spa, emit_frame, emit_ctx);
#else
    uint8_t *f = g_eth_tx_frame;
    noble_net_memcpy(f + 0u, sha, 6u);
    noble_net_memcpy(f + 6u, st->mac, 6u);
    wr_be16(f + 12u, ETH_TYPE_ARP);

    uint8_t *rep = f + ETH_HDR_LEN;
    wr_be16(rep + 0u, 1u);
    wr_be16(rep + 2u, ETH_TYPE_IPV4);
    rep[4] = 6u;
    rep[5] = 4u;
    wr_be16(rep + 6u, ARP_OPER_REPLY);
    noble_net_memcpy(rep + 8u, st->mac, 6u);
    noble_net_memcpy(rep + 14u, st->guest_ip, 4u);
    noble_net_memcpy(rep + 18u, sha, 6u);
    noble_net_memcpy(rep + 24u, spa, 4u);

    emit_eth_wrapper(st, emit_frame, emit_ctx, f, ETH_HDR_LEN + ARP_PKT_LEN);
#endif
}

static void handle_icmp(
    noble_net_state_t *st,
    const uint8_t src_mac[6],
    const uint8_t src_ip[4],
    const uint8_t *icmp,
    size_t icmp_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
#ifndef NOBLE_OS_MODE
    if (icmp_len < 8u) {
        st->rx_bad_frames++;
        return;
    }
#endif
    uint16_t icmp_rx_cs = 0u;
    if (!noble_cksum16_checked(icmp, icmp_len, 0u, &icmp_rx_cs) || icmp_rx_cs != 0u) {
        st->rx_bad_frames++;
        return;
    }
    if (icmp[0] != ICMP_TYPE_ECHO || icmp[1] != 0u) {
        return;
    }
    size_t max_icmp = NOBLE_ETH_FRAME_MAX - ETH_HDR_LEN - 20u;
    if (icmp_len > max_icmp) {
        return;
    }

    size_t ip_total = 20u + icmp_len;
    size_t eth_total = ETH_HDR_LEN + ip_total;

    uint8_t *f = g_eth_tx_frame;
    noble_net_memcpy(f + 0u, src_mac, 6u);
    noble_net_memcpy(f + 6u, st->mac, 6u);
    wr_be16(f + 12u, ETH_TYPE_IPV4);

    uint8_t *ip = f + ETH_HDR_LEN;
    ip[0] = 0x45u;
    ip[1] = 0x00u;
    wr_be16(ip + 2u, (uint16_t)ip_total);
    wr_be16(ip + 4u, st->ip_id++);
    wr_be16(ip + 6u, 0x4000u);
    ip[8] = 64u;
    ip[9] = IP_PROTO_ICMP;
    ip[10] = 0u;
    ip[11] = 0u;
    noble_net_memcpy(ip + 12u, st->guest_ip, 4u);
    noble_net_memcpy(ip + 16u, src_ip, 4u);
    uint16_t ip_cs = 0u;
    if (!ipv4_hdr_csum_checked(ip, 20u, &ip_cs)) {
        return;
    }
    wr_be16(ip + 10u, ip_cs);

    uint8_t *rep = ip + 20u;
    noble_net_memcpy(rep, icmp, icmp_len);
    rep[0] = ICMP_TYPE_REPLY;
    rep[1] = 0u;
    rep[2] = 0u;
    rep[3] = 0u;
    uint16_t rep_cs = 0u;
    if (!noble_cksum16_checked(rep, icmp_len, 0u, &rep_cs)) {
        return;
    }
    wr_be16(rep + 2u, rep_cs);

    emit_eth_wrapper(st, emit_frame, emit_ctx, f, eth_total);
}

static int find_tcp_conn(const noble_net_state_t *st, const uint8_t peer_ip[4], uint16_t peer_port) {
    for (uint32_t i = 0u; i < NOBLE_TCP_MAX_CONNS; i++) {
        if (st->conns[i].state != NOBLE_TCP_CLOSED &&
            st->conns[i].peer_port == peer_port &&
#ifdef NOBLE_OS_MODE
            st->conns[i].local_port == g_active_local_port &&
#endif
            noble_net_memcmp(st->conns[i].peer_ip, peer_ip, 4u) == 0) {
            return (int)i;
        }
    }
    return -1;
}

static int alloc_tcp_conn(noble_net_state_t *st) {
#ifdef NOBLE_OS_MODE
    uint32_t lo = 0u;
    uint32_t hi = (g_shell_port != 0u) ? 6u : NOBLE_TCP_MAX_CONNS;
    if (g_shell_port != 0u && g_active_local_port == g_shell_port) {
        lo = 6u;
        hi = NOBLE_TCP_MAX_CONNS;
    }
    for (uint32_t i = lo; i < hi; i++) {
        if (st->conns[i].state == NOBLE_TCP_CLOSED) {
            return (int)i;
        }
    }
    for (uint32_t i = lo; i < hi; i++) {
        if (st->conns[i].state == NOBLE_TCP_FIN_WAIT ||
            st->conns[i].state == NOBLE_TCP_LAST_ACK ||
            st->conns[i].state == NOBLE_TCP_SYN_RECV) {
            tcp_close_slot(st, i);
            return (int)i;
        }
    }
    return -1;
#else
    for (uint32_t i = 0u; i < NOBLE_TCP_MAX_CONNS; i++) {
        if (st->conns[i].state == NOBLE_TCP_CLOSED) {
            return (int)i;
        }
    }
    /* Reclaim half-closed/closing slots if table is full */
    for (uint32_t i = 0u; i < NOBLE_TCP_MAX_CONNS; i++) {
        if (st->conns[i].state == NOBLE_TCP_FIN_WAIT ||
            st->conns[i].state == NOBLE_TCP_LAST_ACK ||
            st->conns[i].state == NOBLE_TCP_SYN_RECV) {
            tcp_close_slot(st, i);
            return (int)i;
        }
    }
    return -1;
#endif
}

static int handle_tcp(
    noble_net_state_t *st,
    const uint8_t src_mac[6],
    const uint8_t src_ip[4],
    const uint8_t *tcp,
    size_t tcp_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
#ifdef NOBLE_OS_MODE
    size_t data_off = (size_t)((tcp[12] >> 4) & 0x0Fu) * 4u;
#else
    if (tcp_len < 20u) {
        st->rx_bad_frames++;
        return 0;
    }
    size_t data_off = (size_t)((tcp[12] >> 4) & 0x0Fu) * 4u;
    if (data_off < 20u || data_off > tcp_len) {
        st->rx_bad_frames++;
        return 0;
    }
#endif
    uint16_t tcp_rx_cs = 0u;
    if (!tcp_ipv4_csum_checked(src_ip, st->guest_ip, tcp, tcp_len, &tcp_rx_cs) || tcp_rx_cs != 0u) {
        st->rx_bad_frames++;
        return 0;
    }

    uint16_t src_port = rd_be16(tcp + 0u);
    uint16_t dst_port = rd_be16(tcp + 2u);
    uint32_t seq      = rd_be32(tcp + 4u);
    uint32_t ack      = rd_be32(tcp + 8u);
    uint8_t  flags    = tcp[13];
    uint16_t peer_win = rd_be16(tcp + 14u);

    const uint8_t *payload = tcp + data_off;
    size_t payload_len = tcp_len - data_off;

#ifdef NOBLE_OS_MODE
    int is_shell = (g_shell_port != 0u && dst_port == g_shell_port);
    if (dst_port != st->cfg.listen_port && !is_shell) {
        return 0;
    }
    g_active_local_port = dst_port;
#else
    if (dst_port != st->cfg.listen_port) {
        return 0;
    }
#endif

    int slot = find_tcp_conn(st, src_ip, src_port);

    /* Incoming RST */
    if ((flags & TCP_FLAG_RST) != 0u) {
        if (slot >= 0) {
            tcp_close_slot(st, (uint32_t)slot);
        }
        return 0;
    }

    /* Incoming SYN (connection open) */
    if ((flags & TCP_FLAG_SYN) != 0u && (flags & TCP_FLAG_ACK) == 0u) {
        if (slot >= 0) {
            noble_tcp_conn_t *existing = &st->conns[slot];
            if (existing->state == NOBLE_TCP_SYN_RECV && seq == existing->rcv_nxt - 1u) {
                /* Duplicate SYN retransmit: resend identical SYN|ACK */
                noble_net_memcpy(existing->peer_mac, src_mac, 6u);
                emit_tcp_segment(
                    st, existing->peer_mac, existing->peer_ip, existing->peer_port,
                    existing->snd_una, existing->rcv_nxt,
                    TCP_FLAG_SYN | TCP_FLAG_ACK, 65535u, 1,
                    NULL, 0u, emit_frame, emit_ctx);
                return 0;
            }
            /* Reused ephemeral port from a prior connection: cleanly reset slot */
            tcp_close_slot(st, (uint32_t)slot);
        } else {
            slot = alloc_tcp_conn(st);
            if (slot < 0) {
                /* All 8 slots active: refuse cleanly with RST|ACK */
                emit_tcp_segment(
                    st, src_mac, src_ip, src_port,
                    0u, seq + 1u,
                    TCP_FLAG_RST | TCP_FLAG_ACK, 0u, 0,
                    NULL, 0u, emit_frame, emit_ctx);
                return 0;
            }
        }

        noble_tcp_conn_t *c = &st->conns[slot];
        noble_net_memset(c, 0u, sizeof(*c));
        c->state = NOBLE_TCP_SYN_RECV;
        noble_net_memcpy(c->peer_mac, src_mac, 6u);
        noble_net_memcpy(c->peer_ip, src_ip, 4u);
        c->peer_port = src_port;
#ifdef NOBLE_OS_MODE
        c->local_port = dst_port;
#endif
        c->peer_mss = parse_tcp_mss_option(tcp, data_off);
        c->peer_win = peer_win;

        st->iss_counter += 0x01010101u;
        uint32_t iss = st->iss_counter;
        c->snd_una = iss;
        c->snd_nxt = iss + 1u;
        c->rcv_nxt = seq + 1u;

        emit_tcp_segment(
            st, c->peer_mac, c->peer_ip, c->peer_port,
            iss, c->rcv_nxt,
            TCP_FLAG_SYN | TCP_FLAG_ACK, 65535u, 1,
            NULL, 0u, emit_frame, emit_ctx);
        return 0;
    }

    /* Non-SYN for unknown connection -> emit RST */
    if (slot < 0) {
        if ((flags & TCP_FLAG_ACK) != 0u) {
            emit_tcp_segment(
                st, src_mac, src_ip, src_port,
                ack, 0u,
                TCP_FLAG_RST, 0u, 0,
                NULL, 0u, emit_frame, emit_ctx);
        } else {
            uint32_t seg_len = (uint32_t)payload_len + (((flags & TCP_FLAG_FIN) != 0u) ? 1u : 0u);
            emit_tcp_segment(
                st, src_mac, src_ip, src_port,
                0u, seq + seg_len,
                TCP_FLAG_RST | TCP_FLAG_ACK, 0u, 0,
                NULL, 0u, emit_frame, emit_ctx);
        }
        return 0;
    }

    uint32_t conn_id = (uint32_t)slot;
    noble_tcp_conn_t *c = &st->conns[conn_id];
    noble_net_memcpy(c->peer_mac, src_mac, 6u);
    c->peer_win = peer_win;

    /* Complete handshake on 3rd-way ACK */
    if (c->state == NOBLE_TCP_SYN_RECV) {
        if ((flags & TCP_FLAG_ACK) != 0u && ack == c->snd_nxt) {
            c->snd_una = ack;
            c->state = NOBLE_TCP_ESTABLISHED;
#ifdef NOBLE_OS_MODE
            if (is_shell && payload_len == 0u && g_shell_on_open != NULL) {
                size_t open_len = g_shell_on_open(conn_id, g_tx_scratch, NOBLE_TX_SCRATCH_CAP);
                if (open_len > 0u && open_len <= NOBLE_TCP_TX_MSS) {
                    emit_tcp_segment(
                        st, c->peer_mac, c->peer_ip, c->peer_port,
                        c->snd_nxt, c->rcv_nxt,
                        TCP_FLAG_PSH | TCP_FLAG_ACK, 65535u, 0,
                        g_tx_scratch, open_len,
                        emit_frame, emit_ctx);
                    c->snd_nxt += (uint32_t)open_len;
                }
            }
#endif
        } else {
            return 0;
        }
    }

    /* Track peer ACK progress */
    if ((flags & TCP_FLAG_ACK) != 0u) {
        if (tcp_seq_diff(ack, c->snd_una) > 0 && tcp_seq_diff(ack, c->snd_nxt) <= 0) {
            c->snd_una = ack;
        }
    }

    /* Final ACK for our passive-close FIN */
    if (c->state == NOBLE_TCP_LAST_ACK) {
        if ((flags & TCP_FLAG_ACK) != 0u && c->snd_una == c->snd_nxt) {
            tcp_close_slot(st, conn_id);
        }
        return 0;
    }

    /* Active-close wait for peer's FIN|ACK */
    if (c->state == NOBLE_TCP_FIN_WAIT) {
        if ((flags & TCP_FLAG_FIN) != 0u) {
            uint32_t fin_seq = seq + (uint32_t)payload_len;
            if (tcp_seq_diff(fin_seq, c->rcv_nxt) == 0) {
                c->rcv_nxt += 1u;
                emit_tcp_segment(
                    st, c->peer_mac, c->peer_ip, c->peer_port,
                    c->snd_nxt, c->rcv_nxt,
                    TCP_FLAG_ACK, 65535u, 0,
                    NULL, 0u, emit_frame, emit_ctx);
                tcp_close_slot(st, conn_id);
            }
        }
        return 0;
    }

    /* State == NOBLE_TCP_ESTABLISHED */
    int shutdown_req = 0;

    if (payload_len > 0u) {
        int32_t delta = tcp_seq_diff(seq, c->rcv_nxt);
        const uint8_t *new_data = NULL;
        size_t new_len = 0u;

        if (delta == 0) {
            /* Exact in-order segment */
            new_data = payload;
            new_len = payload_len;
        } else if (delta < 0) {
            /* Duplicate or partially overlapping retransmit */
            uint32_t overlap = (uint32_t)(c->rcv_nxt - seq);
            if (overlap >= payload_len) {
                /* Pure duplicate: re-ACK current rcv_nxt without re-invoking callback */
                emit_tcp_segment(
                    st, c->peer_mac, c->peer_ip, c->peer_port,
                    c->snd_nxt, c->rcv_nxt,
                    TCP_FLAG_ACK, 65535u, 0,
                    NULL, 0u, emit_frame, emit_ctx);
                return 0;
            }
            new_data = payload + overlap;
            new_len = payload_len - (size_t)overlap;
        } else {
            /* Out-of-order future segment: request immediate retransmit via dup-ACK */
            emit_tcp_segment(
                st, c->peer_mac, c->peer_ip, c->peer_port,
                c->snd_nxt, c->rcv_nxt,
                TCP_FLAG_ACK, 65535u, 0,
                NULL, 0u, emit_frame, emit_ctx);
            return 0;
        }

        c->rcv_nxt += (uint32_t)new_len;
        st->tcp_rx_bytes += new_len;

        g_rx_want_close = 0;
        g_rx_want_shutdown = 0;
        size_t tx_len = 0u;
#ifdef NOBLE_OS_MODE
        noble_tcp_rx_cb active_rx_cb = is_shell ? g_shell_on_rx : st->cfg.on_rx;
        if (active_rx_cb != NULL) {
            tx_len = active_rx_cb(
                conn_id,
                new_data,
                new_len,
                g_tx_scratch,
                NOBLE_TX_SCRATCH_CAP,
                &g_rx_want_close,
                &g_rx_want_shutdown);
            if (tx_len > NOBLE_TX_SCRATCH_CAP) {
                tx_len = NOBLE_TX_SCRATCH_CAP;
            }
        }
#else
        if (st->cfg.on_rx != NULL) {
            tx_len = st->cfg.on_rx(
                conn_id,
                new_data,
                new_len,
                g_tx_scratch,
                NOBLE_TX_SCRATCH_CAP,
                &g_rx_want_close,
                &g_rx_want_shutdown);
            if (tx_len > NOBLE_TX_SCRATCH_CAP) {
                tx_len = NOBLE_TX_SCRATCH_CAP;
            }
        }
#endif
        int want_close = g_rx_want_close;
        int want_shutdown = g_rx_want_shutdown;

        if (tx_len > 0u) {
            size_t mss = (size_t)c->peer_mss;
            if (mss == 0u || mss > NOBLE_TCP_TX_MSS) {
                mss = NOBLE_TCP_TX_MSS;
            }
            size_t off = 0u;
            while (off < tx_len) {
                size_t chunk = tx_len - off;
                if (chunk > mss) {
                    chunk = mss;
                }
                int is_last = (off + chunk == tx_len);
                uint8_t seg_flags = is_last ? (uint8_t)(TCP_FLAG_PSH | TCP_FLAG_ACK)
                                            : (uint8_t)TCP_FLAG_ACK;
                emit_tcp_segment(
                    st, c->peer_mac, c->peer_ip, c->peer_port,
                    c->snd_nxt, c->rcv_nxt,
                    seg_flags, 65535u, 0,
                    g_tx_scratch + off, chunk,
                    emit_frame, emit_ctx);
                c->snd_nxt += (uint32_t)chunk;
                off += chunk;
            }
        } else if ((flags & TCP_FLAG_FIN) == 0u) {
            /* Partial frame buffered (no response bytes yet): ACK immediately to avoid stalls */
            emit_tcp_segment(
                st, c->peer_mac, c->peer_ip, c->peer_port,
                c->snd_nxt, c->rcv_nxt,
                TCP_FLAG_ACK, 65535u, 0,
                NULL, 0u, emit_frame, emit_ctx);
        }

        if (want_shutdown != 0) {
            shutdown_req = 1;
        }
        if (want_close != 0 || want_shutdown != 0) {
            if ((flags & TCP_FLAG_FIN) != 0u) {
                c->rcv_nxt += 1u;
            }
            emit_tcp_segment(
                st, c->peer_mac, c->peer_ip, c->peer_port,
                c->snd_nxt, c->rcv_nxt,
                TCP_FLAG_FIN | TCP_FLAG_ACK, 65535u, 0,
                NULL, 0u, emit_frame, emit_ctx);
            c->snd_nxt += 1u;
            c->state = ((flags & TCP_FLAG_FIN) != 0u)
                           ? NOBLE_TCP_LAST_ACK
                           : NOBLE_TCP_FIN_WAIT;
            return shutdown_req;
        }
    }

    /* Peer-initiated FIN */
    if ((flags & TCP_FLAG_FIN) != 0u) {
        uint32_t fin_seq = seq + (uint32_t)payload_len;
        if (tcp_seq_diff(fin_seq, c->rcv_nxt) == 0) {
            c->rcv_nxt += 1u;
            /* Acknowledge peer's FIN and send our FIN|ACK for clean close */
            emit_tcp_segment(
                st, c->peer_mac, c->peer_ip, c->peer_port,
                c->snd_nxt, c->rcv_nxt,
                TCP_FLAG_ACK, 65535u, 0,
                NULL, 0u, emit_frame, emit_ctx);
            emit_tcp_segment(
                st, c->peer_mac, c->peer_ip, c->peer_port,
                c->snd_nxt, c->rcv_nxt,
                TCP_FLAG_FIN | TCP_FLAG_ACK, 65535u, 0,
                NULL, 0u, emit_frame, emit_ctx);
            c->snd_nxt += 1u;
            c->state = NOBLE_TCP_LAST_ACK;
        }
    }

    return shutdown_req;
}

#ifdef NOBLE_OS_MODE
#define IP_PROTO_UDP 17u
#define UDP_HDR_LEN  8u

static int udp_ipv4_csum_checked(
    const uint8_t src_ip[4],
    const uint8_t dst_ip[4],
    const uint8_t *udp_seg,
    size_t udp_len,
    uint16_t *out_csum) {
    uint32_t pseudo = 0u;
    pseudo += ((uint32_t)src_ip[0] << 8) | (uint32_t)src_ip[1];
    pseudo += ((uint32_t)src_ip[2] << 8) | (uint32_t)src_ip[3];
    pseudo += ((uint32_t)dst_ip[0] << 8) | (uint32_t)dst_ip[1];
    pseudo += ((uint32_t)dst_ip[2] << 8) | (uint32_t)dst_ip[3];
    pseudo += IP_PROTO_UDP;
    pseudo += (uint32_t)udp_len;
    return noble_cksum16_checked(udp_seg, udp_len, pseudo, out_csum);
}

/* Builds Ethernet + IPv4 (proto 17) + UDP into g_eth_tx_frame via Lean-proved
 * `os_net_frame_exec` (op 2 = BUILD_UDP_ETH_IP_HDR) and emits it. Returns 0 or -3. */
static int emit_udp_datagram(
    noble_net_state_t *st,
    const uint8_t dst_mac[6],
    const uint8_t dst_ip[4],
    uint16_t src_port,
    uint16_t dst_port,
    const uint8_t *payload,
    size_t payload_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    if (payload_len > NOBLE_NET_UDP_MAX_PAYLOAD || (payload == NULL && payload_len > 0u)) {
        return -3;
    }
    uint8_t *f = g_eth_tx_frame;
    noble_net_memcpy(f + 0u, dst_mac, 6u);
    noble_net_memcpy(f + 6u, st->mac, 6u);

    uint64_t nio[8];
    noble_net_memset(nio, 0u, sizeof(nio));
    nio[0] = (uint64_t)rd_be32(st->guest_ip);
    nio[1] = (uint64_t)rd_be32(dst_ip);
    nio[2] = (uint64_t)src_port;
    nio[3] = (uint64_t)dst_port;
    nio[4] = (uint64_t)payload_len;
    nio[5] = 0ULL;
    if (noble_os_net_frame_verified_rx(f, (uint8_t *)nio, 2LL, 0LL) != 42LL) {
        return -3;
    }
    /* Compute RFC 1071 IPv4 header checksum and finalize header fail-closed */
    uint16_t ip_cs = 0u;
    if (!ipv4_hdr_csum_checked(f + ETH_HDR_LEN, 20u, &ip_cs)) {
        return -3;
    }
    nio[5] = (uint64_t)ip_cs;
    (void)noble_os_net_frame_verified_rx(f, (uint8_t *)nio, 2LL, 0LL);

    size_t udp_total = UDP_HDR_LEN + payload_len;
    uint8_t *udp = f + 34u;
    if (payload_len > 0u) {
        noble_net_memcpy(f + 42u, payload, payload_len);
    }
    uint16_t cs = 0u;
    if (!udp_ipv4_csum_checked(st->guest_ip, dst_ip, udp, udp_total, &cs)) {
        return -3;
    }
    wr_be16(udp + 6u, (cs == 0u) ? 0xFFFFu : cs);
    g_udp_tx++;
    emit_eth_wrapper(st, emit_frame, emit_ctx, f, 42u + payload_len);
    return 0;
}

static void handle_udp(
    noble_net_state_t *st,
    const uint8_t src_mac[6],
    const uint8_t src_ip[4],
    const uint8_t *udp,
    uint16_t src_port,
    uint16_t dst_port,
    size_t ulen,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    uint16_t ucsum = rd_be16(udp + 6u);
    uint16_t rx_cs = 0u;
    if (ucsum != 0u && (!udp_ipv4_csum_checked(src_ip, st->guest_ip, udp, ulen, &rx_cs) || rx_cs != 0u)) {
        g_udp_bad++;
        st->rx_bad_frames++;
        return;
    }
    arp_cache_learn(src_ip, src_mac);
    if (g_udp_on_rx == NULL || g_udp_port == 0u || dst_port != g_udp_port) {
        return;
    }
    g_udp_rx++;
    size_t rlen = g_udp_on_rx(
        src_ip, src_port, udp + UDP_HDR_LEN, ulen - UDP_HDR_LEN,
        g_udp_reply, NOBLE_NET_UDP_MAX_PAYLOAD);
    if (rlen > 0u && rlen <= NOBLE_NET_UDP_MAX_PAYLOAD) {
        (void)emit_udp_datagram(
            st, src_mac, src_ip, g_udp_port, src_port, g_udp_reply, rlen, emit_frame, emit_ctx);
    }
}
#endif

#ifndef NOBLE_OS_MODE
static int handle_ipv4(
    noble_net_state_t *st,
    const uint8_t *frame,
    size_t frame_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    if (frame_len < ETH_HDR_LEN + 20u) {
        st->rx_bad_frames++;
        return 0;
    }
    const uint8_t *src_mac = frame + 6u;
    const uint8_t *ip = frame + ETH_HDR_LEN;

    uint8_t ver = (uint8_t)(ip[0] >> 4);
    size_t ihl = (size_t)(ip[0] & 0x0Fu) * 4u;
    if (ver != 4u || ihl < 20u || ETH_HDR_LEN + ihl > frame_len) {
        st->rx_bad_frames++;
        return 0;
    }

    uint16_t total_len = rd_be16(ip + 2u);
    if ((size_t)total_len < ihl || ETH_HDR_LEN + (size_t)total_len > frame_len) {
        st->rx_bad_frames++;
        return 0;
    }

    uint16_t ip_rx_cs = 0u;
    if (!ipv4_hdr_csum_checked(ip, ihl, &ip_rx_cs) || ip_rx_cs != 0u) {
        st->rx_bad_frames++;
        return 0;
    }

    /* Drop fragmented IPv4 packets (MF bit or non-zero fragment offset) */
    uint16_t flags_frag = rd_be16(ip + 6u);
    if ((flags_frag & 0x3FFFu) != 0u) {
        st->rx_bad_frames++;
        return 0;
    }

    /* Destination IP must match our configured guest IP */
    if (noble_net_memcmp(ip + 16u, st->guest_ip, 4u) != 0) {
        return 0;
    }

    const uint8_t *src_ip = ip + 12u;
    const uint8_t *l4 = ip + ihl;
    size_t l4_len = (size_t)total_len - ihl;
    uint8_t proto = ip[9];

    if (proto == IP_PROTO_ICMP) {
        handle_icmp(st, src_mac, src_ip, l4, l4_len, emit_frame, emit_ctx);
        return 0;
    }
    if (proto == IP_PROTO_TCP) {
        return handle_tcp(st, src_mac, src_ip, l4, l4_len, emit_frame, emit_ctx);
    }
    return 0;
}
#endif

int noble_net_process_eth_frame(
    noble_net_state_t *st,
    const uint8_t *frame,
    size_t frame_len,
    noble_emit_frame_fn emit_frame,
    void *emit_ctx) {
    if (st == NULL || frame == NULL || frame_len < ETH_HDR_LEN) {
        if (st != NULL) {
            st->rx_bad_frames++;
        }
        return 0;
    }
    st->rx_frames++;

    static const uint8_t k_bcast_mac[6] = {0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu, 0xFFu};
    if (noble_net_memcmp(frame, st->mac, 6u) != 0 &&
        noble_net_memcmp(frame, k_bcast_mac, 6u) != 0) {
        return 0;
    }

#ifdef NOBLE_OS_MODE
    /* Classify Ethernet/ARP/IPv4/ICMP/TCP/UDP via Lean-proved `os_net_frame_exec` (op 1) */
    size_t hdr_n = (frame_len < 64u) ? frame_len : 64u;
    noble_net_memcpy(g_net_rx_cls_buf, frame, hdr_n);
    if (hdr_n < 64u) {
        noble_net_memset(g_net_rx_cls_buf + hdr_n, 0u, 64u - hdr_n);
    }
    uint64_t nio[8];
    noble_net_memset(nio, 0u, sizeof(nio));
    int64_t tag = noble_os_net_frame_verified_rx(
        g_net_rx_cls_buf, (uint8_t *)nio, 1LL, (int64_t)frame_len);
    if (tag < 0LL) {
        st->rx_bad_frames++;
        return 0;
    }
    if (tag == 1LL) {
        handle_arp(st, frame, frame_len, emit_frame, emit_ctx);
        return 0;
    }
    const uint8_t *ip = frame + ETH_HDR_LEN;
    uint16_t ip_rx_cs = 0u;
    if (!ipv4_hdr_csum_checked(ip, 20u, &ip_rx_cs) || ip_rx_cs != 0u || (rd_be16(ip + 6u) & 0x3FFFu) != 0u) {
        st->rx_bad_frames++;
        return 0;
    }
    if ((uint32_t)nio[2] != rd_be32(st->guest_ip)) {
        return 0;
    }
    const uint8_t *src_mac = frame + 6u;
    const uint8_t *src_ip  = ip + 12u;
    const uint8_t *l4      = frame + 34u;
    if (tag == 2LL) {
        handle_icmp(st, src_mac, src_ip, l4, 8u + (size_t)nio[6], emit_frame, emit_ctx);
        return 0;
    }
    if (tag == 4LL) {
        handle_udp(
            st, src_mac, src_ip, l4,
            (uint16_t)nio[3], (uint16_t)nio[4], (size_t)nio[7],
            emit_frame, emit_ctx);
        return 0;
    }
    if (tag == 3LL) {
        if (g_net_nested != 0) {
            return 0; /* deferred during bounded nested mesh-client polls */
        }
        size_t tcp_len = ((size_t)nio[5] - 34u) + (size_t)nio[6];
        return handle_tcp(st, src_mac, src_ip, l4, tcp_len, emit_frame, emit_ctx);
    }
    return 0;
#else
    uint16_t ethertype = rd_be16(frame + 12u);
    if (ethertype == ETH_TYPE_ARP) {
        handle_arp(st, frame, frame_len, emit_frame, emit_ctx);
        return 0;
    }
    if (ethertype == ETH_TYPE_IPV4) {
        return handle_ipv4(st, frame, frame_len, emit_frame, emit_ctx);
    }
    return 0;
#endif
}

/* =========================================================================
 * x86_64 PCI I/O + VirtIO 1.0 Modern MMIO / Legacy PIO Polling Driver (virtio-net-pci)
 * ========================================================================= */

#define PCI_CFG_ADDR_PORT   0x0CF8u
#define PCI_CFG_DATA_PORT   0x0CFCu

#define VIRTIO_PCI_VENDOR       0x1AF4u
#define VIRTIO_PCI_DEV_NET_LEG  0x1000u
#define VIRTIO_PCI_DEV_NET_MOD  0x1041u

#define PCI_CAP_ID_VNDR             0x09u
#define VIRTIO_PCI_CAP_COMMON_CFG   1u
#define VIRTIO_PCI_CAP_NOTIFY_CFG   2u
#define VIRTIO_PCI_CAP_ISR_CFG      3u
#define VIRTIO_PCI_CAP_DEVICE_CFG   4u

/* VirtIO Legacy I/O BAR0 register offsets */
#define VIRTIO_REG_DEV_FEATURES   0x00u
#define VIRTIO_REG_DRV_FEATURES   0x04u
#define VIRTIO_REG_QUEUE_PFN      0x08u
#define VIRTIO_REG_QUEUE_SIZE     0x0Cu
#define VIRTIO_REG_QUEUE_SELECT   0x0Eu
#define VIRTIO_REG_QUEUE_NOTIFY   0x10u
#define VIRTIO_REG_STATUS         0x12u
#define VIRTIO_REG_ISR            0x13u
#define VIRTIO_REG_NET_MAC        0x14u

#define VIRTIO_STATUS_ACK         0x01u
#define VIRTIO_STATUS_DRIVER      0x02u
#define VIRTIO_STATUS_DRIVER_OK   0x04u
#define VIRTIO_STATUS_FEATURES_OK 0x08u
#define VIRTIO_STATUS_FAILED      0x80u

#define VIRTIO_NET_F_MAC          (1u << 5)
#define VIRTIO_F_VERSION_1_WORD1  (1u << 0) /* feature bit 32 */
#define VIRTIO_MSI_NO_VECTOR      0xFFFFu

#define VIRTQ_DESC_F_WRITE        0x0002u
#define VIRTQ_AVAIL_F_NO_INT      0x0001u

#define VIRTIO_NET_HDR_LEN_LEGACY 10u
#define VIRTIO_NET_HDR_LEN_MODERN 12u
#define NOBLE_VQ_MAX_SIZE         1024u
#define NOBLE_VQ_MODERN_MAX_SIZE  256u
#define NOBLE_VQ_RING_BYTES       32768u
#define NOBLE_RX_BUFS             256u
#define NOBLE_TX_BUFS             64u
#define NOBLE_PKT_BUF_SIZE        2048u

typedef struct __attribute__((packed)) {
    uint64_t addr;
    uint32_t len;
    uint16_t flags;
    uint16_t next;
} noble_virtq_desc_t;

typedef struct __attribute__((packed)) {
    uint16_t flags;
    uint16_t idx;
    uint16_t ring[1];
} noble_virtq_avail_t;

typedef struct __attribute__((packed)) {
    uint32_t id;
    uint32_t len;
} noble_virtq_used_elem_t;

typedef struct __attribute__((packed)) {
    uint16_t flags;
    uint16_t idx;
    noble_virtq_used_elem_t ring[1];
} noble_virtq_used_t;

typedef struct __attribute__((packed)) {
    uint8_t  flags;
    uint8_t  gso_type;
    uint16_t hdr_len;
    uint16_t gso_size;
    uint16_t csum_start;
    uint16_t csum_offset;
} noble_virtio_net_hdr_legacy_t;

typedef struct __attribute__((packed)) {
    uint8_t  flags;
    uint8_t  gso_type;
    uint16_t hdr_len;
    uint16_t gso_size;
    uint16_t csum_start;
    uint16_t csum_offset;
    uint16_t num_buffers;
} noble_virtio_net_hdr_v1_t;

typedef struct __attribute__((packed)) {
    uint32_t device_feature_select; /* 0x00 */
    uint32_t device_feature;        /* 0x04 */
    uint32_t driver_feature_select; /* 0x08 */
    uint32_t driver_feature;        /* 0x0C */
    uint16_t msix_config;           /* 0x10 */
    uint16_t num_queues;            /* 0x12 */
    uint8_t  device_status;         /* 0x14 */
    uint8_t  config_generation;     /* 0x15 */
    uint16_t queue_select;          /* 0x16 */
    uint16_t queue_size;            /* 0x18 */
    uint16_t queue_msix_vector;     /* 0x1A */
    uint16_t queue_enable;          /* 0x1C */
    uint16_t queue_notify_off;      /* 0x1E */
    uint32_t queue_desc_lo;         /* 0x20 */
    uint32_t queue_desc_hi;         /* 0x24 */
    uint32_t queue_driver_lo;       /* 0x28 */
    uint32_t queue_driver_hi;       /* 0x2C */
    uint32_t queue_device_lo;       /* 0x30 */
    uint32_t queue_device_hi;       /* 0x34 */
} noble_virtio_pci_common_cfg_t;

typedef char noble_assert_virtio_hdr_legacy_len[(sizeof(noble_virtio_net_hdr_legacy_t) == VIRTIO_NET_HDR_LEN_LEGACY) ? 1 : -1];
typedef char noble_assert_virtio_hdr_v1_len[(sizeof(noble_virtio_net_hdr_v1_t) == VIRTIO_NET_HDR_LEN_MODERN) ? 1 : -1];
typedef char noble_assert_virtio_common_cfg_len[(sizeof(noble_virtio_pci_common_cfg_t) == 56u) ? 1 : -1];

typedef struct {
    volatile noble_virtq_desc_t  *desc;
    volatile noble_virtq_avail_t *avail;
    volatile noble_virtq_used_t  *used;
    volatile uint16_t            *notify_mmio;
    uint16_t qsz;
    uint16_t last_used_idx;
    uint16_t n_bufs;
    uint16_t notify_off;
} noble_vq_t;

typedef struct {
    int        initialized;
    int        is_modern;
    uint16_t   io_base;
    uint16_t   hdr_len;
    uint64_t   common_phys;
    uint64_t   notify_phys;
    uint32_t   notify_off_mul;
    uint64_t   device_phys;
    uint8_t    mac[6];
    noble_vq_t rxq;
    noble_vq_t txq;
    uint16_t   tx_free[NOBLE_TX_BUFS];
    uint16_t   tx_free_cnt;
} noble_virtio_dev_t;

static uint8_t g_rx_vq_mem[NOBLE_VQ_RING_BYTES] __attribute__((aligned(4096)));
static uint8_t g_tx_vq_mem[NOBLE_VQ_RING_BYTES] __attribute__((aligned(4096)));
static uint8_t g_rx_bufs[NOBLE_RX_BUFS][NOBLE_PKT_BUF_SIZE] __attribute__((aligned(64)));
static uint8_t g_tx_bufs[NOBLE_TX_BUFS][NOBLE_PKT_BUF_SIZE] __attribute__((aligned(64)));

static noble_virtio_dev_t g_virtio;
static noble_net_state_t  g_serve_state;
static noble_mmio_map_fn  g_mmio_map_cb = NULL;

static noble_virtio_rx_consume_fn g_noble_virtio_consume_fn = NULL;
static noble_virtio_rx_recycle_fn g_noble_virtio_recycle_fn = NULL;
static uint64_t g_noble_virtio_consume_calls = 0ULL;
static uint64_t g_noble_virtio_recycle_calls = 0ULL;
static uint64_t g_noble_virtio_consume_rejects = 0ULL;
static uint64_t g_noble_virtio_recycle_rejects = 0ULL;
static uint8_t  g_rx_owner_table[256] __attribute__((aligned(64)));
static uint64_t g_rx_consume_state[3] __attribute__((aligned(64)));
static uint64_t g_rx_shadow_avail_idx __attribute__((aligned(64)));

static noble_virtio_tx_reclaim_fn g_noble_virtio_tx_reclaim_fn = NULL;
static noble_virtio_tx_submit_fn g_noble_virtio_tx_submit_fn = NULL;
static uint64_t g_noble_virtio_tx_reclaim_calls = 0ULL;
static uint64_t g_noble_virtio_tx_submit_calls = 0ULL;
static uint64_t g_noble_virtio_tx_reclaim_rejects = 0ULL;
static uint64_t g_noble_virtio_tx_submit_rejects = 0ULL;
#ifdef NOBLE_VERIFIED_VIRTIO_TX
static uint8_t  g_tx_owner_table[256] __attribute__((aligned(64)));
static uint64_t g_tx_last_used_idx __attribute__((aligned(64)));
static uint64_t g_tx_reclaimed_desc_id __attribute__((aligned(64)));
static uint64_t g_tx_shadow_avail_idx __attribute__((aligned(64)));
#endif

void noble_net_register_virtio_rx_kernels(
    noble_virtio_rx_consume_fn consume_fn,
    noble_virtio_rx_recycle_fn recycle_fn) {
    g_noble_virtio_consume_fn = consume_fn;
    g_noble_virtio_recycle_fn = recycle_fn;
    g_noble_virtio_consume_calls = 0ULL;
    g_noble_virtio_recycle_calls = 0ULL;
    g_noble_virtio_consume_rejects = 0ULL;
    g_noble_virtio_recycle_rejects = 0ULL;
}

uint64_t noble_net_get_virtio_consume_calls(void) {
    return g_noble_virtio_consume_calls;
}

uint64_t noble_net_get_virtio_recycle_calls(void) {
    return g_noble_virtio_recycle_calls;
}

uint64_t noble_net_get_virtio_consume_rejects(void) {
    return g_noble_virtio_consume_rejects;
}

uint64_t noble_net_get_virtio_recycle_rejects(void) {
    return g_noble_virtio_recycle_rejects;
}

void noble_net_register_virtio_tx_kernels(
    noble_virtio_tx_reclaim_fn reclaim_fn,
    noble_virtio_tx_submit_fn submit_fn) {
    g_noble_virtio_tx_reclaim_fn = reclaim_fn;
    g_noble_virtio_tx_submit_fn = submit_fn;
    g_noble_virtio_tx_reclaim_calls = 0ULL;
    g_noble_virtio_tx_submit_calls = 0ULL;
    g_noble_virtio_tx_reclaim_rejects = 0ULL;
    g_noble_virtio_tx_submit_rejects = 0ULL;
}

uint64_t noble_net_get_virtio_tx_reclaim_calls(void) {
    return g_noble_virtio_tx_reclaim_calls;
}

uint64_t noble_net_get_virtio_tx_submit_calls(void) {
    return g_noble_virtio_tx_submit_calls;
}

uint64_t noble_net_get_virtio_tx_reclaim_rejects(void) {
    return g_noble_virtio_tx_reclaim_rejects;
}

uint64_t noble_net_get_virtio_tx_submit_rejects(void) {
    return g_noble_virtio_tx_submit_rejects;
}

void noble_net_register_mmio_map_cb(noble_mmio_map_fn map_fn) {
    g_mmio_map_cb = map_fn;
}

const char *noble_virtio_net_transport(void) {
    if (!g_virtio.initialized) {
        return "uninitialized";
    }
    return g_virtio.is_modern ? "virtio_pci_modern_mmio" : "virtio_pci_legacy_pio";
}

#if defined(__x86_64__) || defined(__i386__)
static inline void io_outb(uint16_t port, uint8_t val) {
    __asm__ __volatile__("outb %0, %1" : : "a"(val), "Nd"(port) : "memory");
}

static inline uint8_t io_inb(uint16_t port) {
    uint8_t val;
    __asm__ __volatile__("inb %1, %0" : "=a"(val) : "Nd"(port) : "memory");
    return val;
}

static inline void io_outw(uint16_t port, uint16_t val) {
    __asm__ __volatile__("outw %0, %1" : : "a"(val), "Nd"(port) : "memory");
}

static inline uint16_t io_inw(uint16_t port) {
    uint16_t val;
    __asm__ __volatile__("inw %1, %0" : "=a"(val) : "Nd"(port) : "memory");
    return val;
}

static inline void io_outl(uint16_t port, uint32_t val) {
    __asm__ __volatile__("outl %0, %1" : : "a"(val), "Nd"(port) : "memory");
}

static inline uint32_t io_inl(uint16_t port) {
    uint32_t val;
    __asm__ __volatile__("inl %1, %0" : "=a"(val) : "Nd"(port) : "memory");
    return val;
}

static inline void cpu_mb(void) {
    __asm__ __volatile__("mfence" ::: "memory");
}

static inline void cpu_pause(void) {
    __asm__ __volatile__("pause" ::: "memory");
}
#else
static inline void io_outb(uint16_t port, uint8_t val) { (void)port; (void)val; }
static inline uint8_t io_inb(uint16_t port) { (void)port; return 0u; }
static inline void io_outw(uint16_t port, uint16_t val) { (void)port; (void)val; }
static inline uint16_t io_inw(uint16_t port) { (void)port; return 0u; }
static inline void io_outl(uint16_t port, uint32_t val) { (void)port; (void)val; }
static inline uint32_t io_inl(uint16_t port) { (void)port; return 0u; }
static inline void cpu_mb(void) { __asm__ __volatile__("" ::: "memory"); }
static inline void cpu_pause(void) { __asm__ __volatile__("" ::: "memory"); }
#endif

static uint32_t pci_cfg_read32(uint8_t bus, uint8_t slot, uint8_t func, uint8_t offset) {
    uint32_t addr = 0x80000000u |
                    ((uint32_t)bus << 16) |
                    ((uint32_t)slot << 11) |
                    ((uint32_t)func << 8) |
                    ((uint32_t)offset & 0xFCu);
    io_outl(PCI_CFG_ADDR_PORT, addr);
    return io_inl(PCI_CFG_DATA_PORT);
}

static void pci_cfg_write32(uint8_t bus, uint8_t slot, uint8_t func, uint8_t offset, uint32_t val) {
    uint32_t addr = 0x80000000u |
                    ((uint32_t)bus << 16) |
                    ((uint32_t)slot << 11) |
                    ((uint32_t)func << 8) |
                    ((uint32_t)offset & 0xFCu);
    io_outl(PCI_CFG_ADDR_PORT, addr);
    io_outl(PCI_CFG_DATA_PORT, val);
}

static uint8_t pci_cfg_read8(uint8_t bus, uint8_t slot, uint8_t func, uint8_t offset) {
    uint32_t v = pci_cfg_read32(bus, slot, func, (uint8_t)(offset & 0xFCu));
    return (uint8_t)((v >> ((offset & 3u) * 8u)) & 0xFFu);
}

static uint64_t pci_read_mmio_bar(uint8_t bus, uint8_t slot, uint8_t func, uint8_t bar_idx) {
    if (bar_idx >= 6u) {
        return 0ULL;
    }
    uint8_t bar_reg = (uint8_t)(0x10u + bar_idx * 4u);
    uint32_t bar_lo = pci_cfg_read32(bus, slot, func, bar_reg);
    if ((bar_lo & 0x1u) != 0u) {
        return 0ULL; /* I/O BAR, not MMIO */
    }
    uint32_t bar_type = (bar_lo >> 1) & 0x3u;
    uint64_t base = (uint64_t)(bar_lo & 0xFFFFFFF0u);
    if (bar_type == 0x2u && bar_idx < 5u) {
        uint32_t bar_hi = pci_cfg_read32(bus, slot, func, (uint8_t)(bar_reg + 4u));
        base |= ((uint64_t)bar_hi << 32);
    }
    return base;
}

static size_t vq_legacy_used_offset(uint16_t qsz) {
    size_t desc_bytes = (size_t)qsz * sizeof(noble_virtq_desc_t);
    size_t avail_bytes = 6u + (size_t)qsz * 2u;
    return (desc_bytes + avail_bytes + 4095u) & ~(size_t)4095u;
}

static size_t vq_legacy_total_bytes(uint16_t qsz) {
    size_t used_off = vq_legacy_used_offset(qsz);
    size_t used_bytes = 6u + (size_t)qsz * sizeof(noble_virtq_used_elem_t);
    return used_off + used_bytes;
}

static inline void virtio_notify_queue(uint16_t q_index, const noble_vq_t *vq) {
    if (g_virtio.is_modern) {
        *(vq->notify_mmio) = q_index;
    } else {
        io_outw((uint16_t)(g_virtio.io_base + VIRTIO_REG_QUEUE_NOTIFY), q_index);
    }
}

static int vq_setup_legacy(
    uint16_t io_base,
    uint16_t q_index,
    uint8_t *ring_mem,
    noble_vq_t *out_vq) {
    io_outw((uint16_t)(io_base + VIRTIO_REG_QUEUE_SELECT), q_index);
    uint16_t qsz = io_inw((uint16_t)(io_base + VIRTIO_REG_QUEUE_SIZE));
    if (qsz == 0u || (qsz & (uint16_t)(qsz - 1u)) != 0u || qsz > NOBLE_VQ_MAX_SIZE) {
        return -3;
    }
    if (vq_legacy_total_bytes(qsz) > NOBLE_VQ_RING_BYTES) {
        return -3;
    }

    uintptr_t phys = (uintptr_t)ring_mem;
    if ((phys & 0xFFFu) != 0u || (phys >> 12) > 0xFFFFFFFFu) {
        return -4;
    }

    noble_net_memset(ring_mem, 0u, NOBLE_VQ_RING_BYTES);

    size_t desc_bytes = (size_t)qsz * sizeof(noble_virtq_desc_t);
    size_t used_off = vq_legacy_used_offset(qsz);

    out_vq->desc = (volatile noble_virtq_desc_t *)(void *)ring_mem;
    out_vq->avail = (volatile noble_virtq_avail_t *)(void *)(ring_mem + desc_bytes);
    out_vq->used = (volatile noble_virtq_used_t *)(void *)(ring_mem + used_off);
    out_vq->notify_mmio = NULL;
    out_vq->qsz = qsz;
    out_vq->last_used_idx = 0u;
    out_vq->n_bufs = 0u;
    out_vq->notify_off = 0u;

    /* Pure polling mode: ask host not to inject IRQs */
    out_vq->avail->flags = VIRTQ_AVAIL_F_NO_INT;
    cpu_mb();

    io_outl((uint16_t)(io_base + VIRTIO_REG_QUEUE_PFN), (uint32_t)(phys >> 12));
    return 0;
}

static int vq_setup_modern(
    volatile noble_virtio_pci_common_cfg_t *common,
    uint64_t notify_phys,
    uint32_t notify_off_mul,
    uint16_t q_index,
    uint8_t *ring_mem,
    noble_vq_t *out_vq) {
    common->queue_select = q_index;
    cpu_mb();
    uint16_t max_qsz = common->queue_size;
    if (max_qsz == 0u) {
        return -13;
    }
    uint16_t qsz = max_qsz;
    if (qsz > NOBLE_VQ_MODERN_MAX_SIZE) {
        qsz = NOBLE_VQ_MODERN_MAX_SIZE;
    }
    /* Ensure qsz is a power of two (split virtqueue requirement) */
    uint16_t p2 = 1u;
    while ((uint16_t)(p2 << 1) != 0u && (uint16_t)(p2 << 1) <= qsz) {
        p2 = (uint16_t)(p2 << 1);
    }
    qsz = p2;
    if (vq_legacy_total_bytes(qsz) > NOBLE_VQ_RING_BYTES) {
        return -13;
    }

    noble_net_memset(ring_mem, 0u, NOBLE_VQ_RING_BYTES);

    size_t desc_bytes = (size_t)qsz * sizeof(noble_virtq_desc_t);
    size_t used_off = vq_legacy_used_offset(qsz);

    uint64_t desc_pa  = (uint64_t)(uintptr_t)ring_mem;
    uint64_t avail_pa = desc_pa + (uint64_t)desc_bytes;
    uint64_t used_pa  = desc_pa + (uint64_t)used_off;

    out_vq->desc = (volatile noble_virtq_desc_t *)(void *)ring_mem;
    out_vq->avail = (volatile noble_virtq_avail_t *)(void *)(ring_mem + desc_bytes);
    out_vq->used = (volatile noble_virtq_used_t *)(void *)(ring_mem + used_off);
    out_vq->qsz = qsz;
    out_vq->last_used_idx = 0u;
    out_vq->n_bufs = 0u;

    /* Pure polling mode: suppress device interrupts */
    out_vq->avail->flags = VIRTQ_AVAIL_F_NO_INT;
    cpu_mb();

    common->queue_size = qsz;
    common->queue_msix_vector = VIRTIO_MSI_NO_VECTOR;
    common->queue_desc_lo   = (uint32_t)(desc_pa & 0xFFFFFFFFULL);
    common->queue_desc_hi   = (uint32_t)(desc_pa >> 32);
    common->queue_driver_lo = (uint32_t)(avail_pa & 0xFFFFFFFFULL);
    common->queue_driver_hi = (uint32_t)(avail_pa >> 32);
    common->queue_device_lo = (uint32_t)(used_pa & 0xFFFFFFFFULL);
    common->queue_device_hi = (uint32_t)(used_pa >> 32);
    cpu_mb();

    uint16_t notify_off = common->queue_notify_off;
    uint64_t notify_addr = notify_phys + (uint64_t)notify_off * (uint64_t)notify_off_mul;
    if (g_mmio_map_cb != NULL) {
        if (g_mmio_map_cb(notify_addr, 4u) != 0) {
            return -14;
        }
    }
    out_vq->notify_off = notify_off;
    out_vq->notify_mmio = (volatile uint16_t *)(uintptr_t)notify_addr;

    common->queue_enable = 1u;
    cpu_mb();
    return 0;
}

static char g_log_msg[192];
static size_t g_log_pos = 0u;

#ifdef NOBLE_VERIFIED_VIRTIO_RX_ONLY
#define NOBLE_NET_COLD_NOINLINE __attribute__((noinline))
#else
#define NOBLE_NET_COLD_NOINLINE
#endif

NOBLE_NET_COLD_NOINLINE static void log_append_str(char *buf, size_t cap, size_t *pos, const char *s) {
    while (*s != '\0' && *pos + 1u < cap) {
        buf[(*pos)++] = *s++;
    }
    buf[*pos] = '\0';
}

NOBLE_NET_COLD_NOINLINE static void log_append_hex(char *buf, size_t cap, size_t *pos, uint32_t val, int digits) {
    static const char k_hex[] = "0123456789abcdef";
    for (int i = digits - 1; i >= 0; i--) {
        if (*pos + 1u < cap) {
            buf[(*pos)++] = k_hex[(val >> (uint32_t)(i * 4)) & 0xFu];
        }
    }
    buf[*pos] = '\0';
}

NOBLE_NET_COLD_NOINLINE static void log_append_hex64(char *buf, size_t cap, size_t *pos, uint64_t val) {
    uint32_t hi = (uint32_t)(val >> 32);
    uint32_t lo = (uint32_t)(val & 0xFFFFFFFFULL);
    if (hi != 0u) {
        log_append_hex(buf, cap, pos, hi, 8);
    }
    log_append_hex(buf, cap, pos, lo, 8);
}

static void virtio_populate_rings(void) {
    uint16_t n_rx = g_virtio.rxq.qsz;
    if (n_rx > NOBLE_RX_BUFS) {
        n_rx = NOBLE_RX_BUFS;
    }
    g_virtio.rxq.n_bufs = n_rx;
    for (uint16_t i = 0u; i < n_rx; i++) {
        g_virtio.rxq.desc[i].addr = (uint64_t)(uintptr_t)&g_rx_bufs[i][0];
        g_virtio.rxq.desc[i].len = NOBLE_PKT_BUF_SIZE;
        g_virtio.rxq.desc[i].flags = VIRTQ_DESC_F_WRITE;
        g_virtio.rxq.desc[i].next = 0u;
        g_virtio.rxq.avail->ring[i] = i;
    }
    cpu_mb();
    g_virtio.rxq.avail->idx = n_rx;

    for (uint16_t i = 0u; i < 256u; i++) {
        g_rx_owner_table[i] = (i < n_rx) ? 1u : 0u;
    }
    g_rx_consume_state[0] = 0ULL;
    g_rx_consume_state[1] = 0ULL;
    g_rx_consume_state[2] = 0ULL;
    g_rx_shadow_avail_idx = (uint64_t)n_rx;

    uint16_t n_tx = g_virtio.txq.qsz;
    if (n_tx > NOBLE_TX_BUFS) {
        n_tx = NOBLE_TX_BUFS;
    }
    g_virtio.txq.n_bufs = n_tx;
    g_virtio.tx_free_cnt = n_tx;
    for (uint16_t i = 0u; i < n_tx; i++) {
        g_virtio.tx_free[i] = (uint16_t)(n_tx - 1u - i);
    }
#ifdef NOBLE_VERIFIED_VIRTIO_TX
    for (uint16_t i = 0u; i < 256u; i++) {
        g_tx_owner_table[i] = 0u; /* CPU-owned */
    }
    g_tx_last_used_idx = 0ULL;
    g_tx_reclaimed_desc_id = 0ULL;
    g_tx_shadow_avail_idx = 0ULL;
#endif
}

static int virtio_init_modern(
    uint64_t common_phys,
    uint32_t common_len,
    uint64_t notify_phys,
    uint32_t notify_len,
    uint32_t notify_off_mul,
    uint64_t isr_phys,
    uint32_t isr_len,
    uint64_t device_phys,
    uint32_t device_len,
    noble_net_log_fn log_fn) {
    if (g_mmio_map_cb != NULL) {
        if (g_mmio_map_cb(common_phys, (size_t)(common_len < 64u ? 64u : common_len)) != 0 ||
            g_mmio_map_cb(notify_phys, (size_t)(notify_len < 4u ? 4u : notify_len)) != 0 ||
            g_mmio_map_cb(device_phys, (size_t)(device_len < 16u ? 16u : device_len)) != 0) {
            if (log_fn != NULL) {
                log_fn("virtio-net: modern MMIO page-table mapping failed\n");
            }
            return -10;
        }
        if (isr_phys != 0ULL) {
            (void)g_mmio_map_cb(isr_phys, (size_t)(isr_len < 4u ? 4u : isr_len));
        }
    }

    volatile noble_virtio_pci_common_cfg_t *common =
        (volatile noble_virtio_pci_common_cfg_t *)(uintptr_t)common_phys;

    /* 1. Reset device and poll until device_status == 0 */
    common->device_status = 0u;
    cpu_mb();
    for (uint32_t spin = 0u; spin < 1000000u; spin++) {
        if (common->device_status == 0u) {
            break;
        }
        cpu_pause();
    }

    /* 2. Set ACKNOWLEDGE | DRIVER */
    common->device_status = VIRTIO_STATUS_ACK;
    cpu_mb();
    common->device_status = (uint8_t)(VIRTIO_STATUS_ACK | VIRTIO_STATUS_DRIVER);
    cpu_mb();

    /* 3. Negotiate features: VIRTIO_NET_F_MAC (if offered) + mandatory VIRTIO_F_VERSION_1 */
    common->device_feature_select = 0u;
    cpu_mb();
    uint32_t dev_feat0 = common->device_feature;

    common->device_feature_select = 1u;
    cpu_mb();
    uint32_t dev_feat1 = common->device_feature;

    if ((dev_feat1 & VIRTIO_F_VERSION_1_WORD1) == 0u) {
        common->device_status = VIRTIO_STATUS_FAILED;
        if (log_fn != NULL) {
            log_fn("virtio-net: modern device missing VIRTIO_F_VERSION_1\n");
        }
        return -11;
    }

    uint32_t drv_feat0 = dev_feat0 & VIRTIO_NET_F_MAC;
    uint32_t drv_feat1 = VIRTIO_F_VERSION_1_WORD1;

    common->driver_feature_select = 0u;
    cpu_mb();
    common->driver_feature = drv_feat0;
    cpu_mb();

    common->driver_feature_select = 1u;
    cpu_mb();
    common->driver_feature = drv_feat1;
    cpu_mb();

    /* 4. Set FEATURES_OK and verify device accepted features */
    uint8_t feat_ok_st = (uint8_t)(VIRTIO_STATUS_ACK | VIRTIO_STATUS_DRIVER | VIRTIO_STATUS_FEATURES_OK);
    common->device_status = feat_ok_st;
    cpu_mb();
    if ((common->device_status & VIRTIO_STATUS_FEATURES_OK) == 0u) {
        common->device_status = VIRTIO_STATUS_FAILED;
        if (log_fn != NULL) {
            log_fn("virtio-net: modern device rejected FEATURES_OK\n");
        }
        return -12;
    }

    /* 5. Read MAC from device_cfg MMIO bytes 0..5 */
    if ((drv_feat0 & VIRTIO_NET_F_MAC) != 0u) {
        volatile const uint8_t *dev_cfg = (volatile const uint8_t *)(uintptr_t)device_phys;
        for (uint32_t i = 0u; i < 6u; i++) {
            g_virtio.mac[i] = dev_cfg[i];
        }
    } else {
        static const uint8_t k_fallback_mac[6] = {0x52u, 0x54u, 0x00u, 0x12u, 0x34u, 0x56u};
        noble_net_memcpy(g_virtio.mac, k_fallback_mac, 6u);
    }

    /* 6. Disable config MSI-X vector (pure polling) and setup RX queue 0 + TX queue 1 */
    common->msix_config = VIRTIO_MSI_NO_VECTOR;
    cpu_mb();

    int rc = vq_setup_modern(common, notify_phys, notify_off_mul, 0u, g_rx_vq_mem, &g_virtio.rxq);
    if (rc != 0) {
        common->device_status = VIRTIO_STATUS_FAILED;
        return rc;
    }
    rc = vq_setup_modern(common, notify_phys, notify_off_mul, 1u, g_tx_vq_mem, &g_virtio.txq);
    if (rc != 0) {
        common->device_status = VIRTIO_STATUS_FAILED;
        return rc;
    }

    virtio_populate_rings();

    g_virtio.is_modern = 1;
    g_virtio.hdr_len = VIRTIO_NET_HDR_LEN_MODERN;
    g_virtio.common_phys = common_phys;
    g_virtio.notify_phys = notify_phys;
    g_virtio.notify_off_mul = notify_off_mul;
    g_virtio.device_phys = device_phys;

    /* 7. Set DRIVER_OK and ring RX doorbell via MMIO (zero PIO VM-exit!) */
    cpu_mb();
    common->device_status = (uint8_t)(feat_ok_st | VIRTIO_STATUS_DRIVER_OK);
    cpu_mb();
    virtio_notify_queue(0u, &g_virtio.rxq);
    return 0;
}

static int virtio_init_legacy(
    uint8_t bus,
    uint8_t slot,
    uint8_t func,
    noble_net_log_fn log_fn) {
    /* Read legacy I/O BAR0 */
    uint32_t bar0 = pci_cfg_read32(bus, slot, func, 0x10u);
    if ((bar0 & 0x1u) == 0u) {
        if (log_fn != NULL) {
            log_fn("virtio-net: BAR0 is not legacy I/O space\n");
        }
        return -2;
    }
    uint16_t io_base = (uint16_t)(bar0 & 0xFFFCu);
    if (io_base == 0u) {
        /* Fallback BAR0 assignment if booted without BIOS PCI enumeration */
        pci_cfg_write32(bus, slot, func, 0x10u, 0xC001u);
        bar0 = pci_cfg_read32(bus, slot, func, 0x10u);
        io_base = (uint16_t)(bar0 & 0xFFFCu);
        if (io_base == 0u) {
            return -2;
        }
    }
    g_virtio.io_base = io_base;
    g_virtio.is_modern = 0;
    g_virtio.hdr_len = VIRTIO_NET_HDR_LEN_LEGACY;

    /* VirtIO 0.95/1.0 legacy reset & feature negotiation */
    io_outb((uint16_t)(io_base + VIRTIO_REG_STATUS), 0u);
    io_outb((uint16_t)(io_base + VIRTIO_REG_STATUS), VIRTIO_STATUS_ACK);
    io_outb((uint16_t)(io_base + VIRTIO_REG_STATUS), VIRTIO_STATUS_ACK | VIRTIO_STATUS_DRIVER);

    uint32_t host_features = io_inl((uint16_t)(io_base + VIRTIO_REG_DEV_FEATURES));
    /* Negotiate ONLY VIRTIO_NET_F_MAC (no MRG_RXBUF -> 10-byte virtio_net_hdr, SW checksums) */
    uint32_t guest_features = host_features & VIRTIO_NET_F_MAC;
    io_outl((uint16_t)(io_base + VIRTIO_REG_DRV_FEATURES), guest_features);

    if ((guest_features & VIRTIO_NET_F_MAC) != 0u) {
        for (uint16_t i = 0u; i < 6u; i++) {
            g_virtio.mac[i] = io_inb((uint16_t)(io_base + VIRTIO_REG_NET_MAC + i));
        }
    } else {
        static const uint8_t k_fallback_mac[6] = {0x52u, 0x54u, 0x00u, 0x12u, 0x34u, 0x56u};
        noble_net_memcpy(g_virtio.mac, k_fallback_mac, 6u);
    }

    /* Setup RX queue (0) and TX queue (1) */
    int rc = vq_setup_legacy(io_base, 0u, g_rx_vq_mem, &g_virtio.rxq);
    if (rc != 0) {
        return rc;
    }
    rc = vq_setup_legacy(io_base, 1u, g_tx_vq_mem, &g_virtio.txq);
    if (rc != 0) {
        return rc;
    }

    virtio_populate_rings();

    /* Mark DRIVER_OK and notify RX queue */
    cpu_mb();
    io_outb(
        (uint16_t)(io_base + VIRTIO_REG_STATUS),
        VIRTIO_STATUS_ACK | VIRTIO_STATUS_DRIVER | VIRTIO_STATUS_DRIVER_OK);
    cpu_mb();
    virtio_notify_queue(0u, &g_virtio.rxq);
    return 0;
}

int noble_virtio_net_init(uint8_t out_mac[6], noble_net_log_fn log_fn) {
    noble_net_memset(&g_virtio, 0u, sizeof(g_virtio));

    int found = 0;
    uint8_t found_bus = 0u;
    uint8_t found_slot = 0u;
    uint8_t found_func = 0u;

    for (uint8_t slot = 0u; slot < 32u && !found; slot++) {
        uint32_t id0 = pci_cfg_read32(0u, slot, 0u, 0x00u);
        uint16_t ven0 = (uint16_t)(id0 & 0xFFFFu);
        if (ven0 == 0xFFFFu) {
            continue;
        }
        uint32_t hdr = pci_cfg_read32(0u, slot, 0u, 0x0Cu);
        uint8_t max_fn = ((hdr >> 16) & 0x80u) ? 8u : 1u;
        for (uint8_t fn = 0u; fn < max_fn; fn++) {
            uint32_t id = (fn == 0u) ? id0 : pci_cfg_read32(0u, slot, fn, 0x00u);
            uint16_t ven = (uint16_t)(id & 0xFFFFu);
            uint16_t dev = (uint16_t)((id >> 16) & 0xFFFFu);
            if (ven == VIRTIO_PCI_VENDOR &&
                (dev == VIRTIO_PCI_DEV_NET_LEG || dev == VIRTIO_PCI_DEV_NET_MOD)) {
                found = 1;
                found_bus = 0u;
                found_slot = slot;
                found_func = fn;
                break;
            }
        }
    }

    if (!found) {
        if (log_fn != NULL) {
            log_fn("virtio-net: PCI device 1af4:1000/1041 not found\n");
        }
        return -1;
    }

    /* Enable PCI I/O Space (bit 0), Memory Space (bit 1), Bus Master (bit 2), Interrupt Disable (bit 10) */
    uint32_t cmd_sts = pci_cfg_read32(found_bus, found_slot, found_func, 0x04u);
    uint16_t pci_sts = (uint16_t)((cmd_sts >> 16) & 0xFFFFu);
    uint32_t new_cmd = (cmd_sts & 0xFFFFu) | 0x0001u | 0x0002u | 0x0004u | 0x0400u;
    pci_cfg_write32(found_bus, found_slot, found_func, 0x04u, new_cmd);

    /* Walk PCI Capability List for VirtIO 1.0 PCI MMIO structures */
    uint64_t common_phys = 0ULL, notify_phys = 0ULL, isr_phys = 0ULL, device_phys = 0ULL;
    uint32_t common_len = 0u, notify_len = 0u, isr_len = 0u, device_len = 0u;
    uint32_t notify_off_mul = 0u;

    if ((pci_sts & 0x0010u) != 0u) {
        uint8_t cap_ptr = (uint8_t)(pci_cfg_read8(found_bus, found_slot, found_func, 0x34u) & 0xFCu);
        for (uint32_t cap_iter = 0u; cap_iter < 64u && cap_ptr >= 0x40u; cap_iter++) {
            uint8_t cap_id = pci_cfg_read8(found_bus, found_slot, found_func, cap_ptr);
            uint8_t cap_next = (uint8_t)(pci_cfg_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 1u)) & 0xFCu);
            uint8_t cap_len = pci_cfg_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 2u));

            if (cap_id == PCI_CAP_ID_VNDR && cap_len >= 16u) {
                uint8_t cfg_type = pci_cfg_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 3u));
                uint8_t bar_idx  = pci_cfg_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 4u));
                uint32_t cap_off = pci_cfg_read32(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 8u));
                uint32_t cap_sz  = pci_cfg_read32(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 12u));
                uint64_t bar_base = pci_read_mmio_bar(found_bus, found_slot, found_func, bar_idx);
                if (bar_base != 0ULL) {
                    uint64_t phys = bar_base + (uint64_t)cap_off;
                    if (cfg_type == VIRTIO_PCI_CAP_COMMON_CFG && common_phys == 0ULL) {
                        common_phys = phys;
                        common_len = cap_sz;
                    } else if (cfg_type == VIRTIO_PCI_CAP_NOTIFY_CFG && notify_phys == 0ULL) {
                        notify_phys = phys;
                        notify_len = cap_sz;
                        notify_off_mul = (cap_len >= 20u)
                            ? pci_cfg_read32(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 16u))
                            : 0u;
                    } else if (cfg_type == VIRTIO_PCI_CAP_ISR_CFG && isr_phys == 0ULL) {
                        isr_phys = phys;
                        isr_len = cap_sz;
                    } else if (cfg_type == VIRTIO_PCI_CAP_DEVICE_CFG && device_phys == 0ULL) {
                        device_phys = phys;
                        device_len = cap_sz;
                    }
                }
            }
            if (cap_next == cap_ptr) {
                break;
            }
            cap_ptr = cap_next;
        }
    }

    int rc = -1;
    if (common_phys != 0ULL && notify_phys != 0ULL && device_phys != 0ULL) {
        rc = virtio_init_modern(
            common_phys, common_len,
            notify_phys, notify_len, notify_off_mul,
            isr_phys, isr_len,
            device_phys, device_len,
            log_fn);
    } else {
        rc = virtio_init_legacy(found_bus, found_slot, found_func, log_fn);
    }

    if (rc != 0) {
        return rc;
    }

    g_virtio.initialized = 1;
    if (out_mac != NULL) {
        noble_net_memcpy(out_mac, g_virtio.mac, 6u);
    }

    if (log_fn != NULL) {
        log_fn(g_virtio.is_modern
            ? "NOBLE_NET_TRANSPORT:virtio_pci_modern_mmio\n"
            : "NOBLE_NET_TRANSPORT:virtio_pci_legacy_pio\n");

        g_log_pos = 0u;
        g_log_msg[0] = '\0';
        if (g_virtio.is_modern) {
            log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, "virtio-net: modern mmio common=0x");
            log_append_hex64(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.common_phys);
            log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, " notify=0x");
            log_append_hex64(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.notify_phys);
        } else {
            log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, "virtio-net: legacy io=0x");
            log_append_hex(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.io_base, 4);
        }
        log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, " hdr=");
        log_append_hex(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.hdr_len, 2);
        log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, " rxq=");
        log_append_hex(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.rxq.qsz, 4);
        log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, " txq=");
        log_append_hex(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.txq.qsz, 4);
        log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, " mac=");
        for (int i = 0; i < 6; i++) {
            if (i > 0) {
                log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, ":");
            }
            log_append_hex(g_log_msg, sizeof(g_log_msg), &g_log_pos, g_virtio.mac[i], 2);
        }
        log_append_str(g_log_msg, sizeof(g_log_msg), &g_log_pos, "\n");
        log_fn(g_log_msg);
    }

    return 0;
}

#ifdef NOBLE_VERIFIED_VIRTIO_TX
__attribute__((noinline))
static void virtio_tx_reclaim(void) {
    noble_vq_t *txq = &g_virtio.txq;
    if (g_noble_virtio_tx_reclaim_fn != NULL && txq->qsz == 256u) {
        for (;;) {
            int64_t rc = g_noble_virtio_tx_reclaim_fn(
                (const volatile void *)txq->used,
                g_tx_owner_table,
                &g_tx_last_used_idx,
                &g_tx_reclaimed_desc_id);
            g_noble_virtio_tx_reclaim_calls++;
            if (rc == 0) {
                break;
            }
            if (rc != 1) {
                g_noble_virtio_tx_reclaim_rejects++;
                break;
            }
            uint32_t id = (uint32_t)g_tx_reclaimed_desc_id;
            if (id < txq->n_bufs && g_virtio.tx_free_cnt < NOBLE_TX_BUFS) {
                g_virtio.tx_free[g_virtio.tx_free_cnt++] = (uint16_t)id;
            }
        }
    }
}
#else
static void virtio_tx_reclaim(void) {
    noble_vq_t *txq = &g_virtio.txq;
    uint16_t mask = (uint16_t)(txq->qsz - 1u);
    cpu_mb();
    while (txq->last_used_idx != txq->used->idx) {
        uint16_t slot = (uint16_t)(txq->last_used_idx & mask);
        uint32_t id = txq->used->ring[slot].id;
        txq->last_used_idx++;
        if (id < txq->n_bufs && g_virtio.tx_free_cnt < NOBLE_TX_BUFS) {
            g_virtio.tx_free[g_virtio.tx_free_cnt++] = (uint16_t)id;
        }
    }
}
#endif

static void virtio_tx_drain_all(void) {
    for (uint32_t spins = 0u; spins < 2000000u; spins++) {
        virtio_tx_reclaim();
        if (g_virtio.tx_free_cnt >= g_virtio.txq.n_bufs) {
            return;
        }
        cpu_pause();
    }
}

static void virtio_emit_frame_cb(void *ctx, const uint8_t *frame, size_t len) {
    (void)ctx;
    size_t hdr_len = (size_t)g_virtio.hdr_len;
    if (!g_virtio.initialized || frame == NULL || len == 0u ||
        len + hdr_len > NOBLE_PKT_BUF_SIZE) {
        return;
    }

    /* Reclaim completed TX descriptors synchronously whenever ring is full */
    virtio_tx_reclaim();
    while (g_virtio.tx_free_cnt == 0u) {
        cpu_pause();
        virtio_tx_reclaim();
    }

    uint16_t id = g_virtio.tx_free[--g_virtio.tx_free_cnt];
    uint8_t *buf = &g_tx_bufs[id][0];
    /* Prepend zeroed virtio_net_hdr (12B for Modern VirtIO 1.0, 10B for Legacy) */
    noble_net_memset(buf, 0u, hdr_len);
    noble_net_memcpy(buf + hdr_len, frame, len);

    noble_vq_t *txq = &g_virtio.txq;
    txq->desc[id].addr = (uint64_t)(uintptr_t)buf;
    txq->desc[id].len = (uint32_t)(hdr_len + len);
    txq->desc[id].flags = 0u;
    txq->desc[id].next = 0u;

#ifdef NOBLE_VERIFIED_VIRTIO_TX
    if (g_noble_virtio_tx_submit_fn == NULL || txq->qsz != 256u) {
        g_virtio.tx_free[g_virtio.tx_free_cnt++] = id;
        return;
    }
    int64_t src = g_noble_virtio_tx_submit_fn(
        (volatile void *)txq->avail,
        g_tx_owner_table,
        &g_tx_shadow_avail_idx,
        (int64_t)(uint64_t)id);
    g_noble_virtio_tx_submit_calls++;
    if (src != 1) {
        g_noble_virtio_tx_submit_rejects++;
        g_virtio.tx_free[g_virtio.tx_free_cnt++] = id;
        return;
    }
    cpu_mb();
#else
    uint16_t mask = (uint16_t)(txq->qsz - 1u);
    uint16_t avail_slot = (uint16_t)(txq->avail->idx & mask);
    txq->avail->ring[avail_slot] = id;
    cpu_mb();
    txq->avail->idx++;
    cpu_mb();
#endif

    virtio_notify_queue(1u, txq);
    /* Opportunistic immediate reclaim keeps TX latency & ring occupancy minimal */
    virtio_tx_reclaim();
}

static int net_has_open_conns(const noble_net_state_t *st) {
    for (uint32_t i = 0u; i < NOBLE_TCP_MAX_CONNS; i++) {
        if (st->conns[i].state != NOBLE_TCP_CLOSED) {
            return 1;
        }
    }
    return 0;
}

/* Returns bit 0 = did_work, bit 1 = shutdown_requested. */
#ifdef NOBLE_VERIFIED_VIRTIO_RX_ONLY
__attribute__((noinline))
#endif
static int virtio_poll_rx_once(noble_net_state_t *st) {
    noble_vq_t *rxq = &g_virtio.rxq;
    size_t hdr_len = (size_t)g_virtio.hdr_len;
    int shutdown_req = 0;
    int did_work = 0;

    if (g_noble_virtio_consume_fn != NULL && g_noble_virtio_recycle_fn != NULL &&
        rxq->qsz == 256u && rxq->n_bufs == 256u) {
        for (;;) {
            int64_t rc = g_noble_virtio_consume_fn(
                (const volatile void *)rxq->used,
                g_rx_owner_table,
                g_rx_consume_state,
                (int64_t)NOBLE_PKT_BUF_SIZE);
            g_noble_virtio_consume_calls++;
            if (rc == 0) {
                break;
            }
            if (rc != 1) {
                g_noble_virtio_consume_rejects++;
                break;
            }
            uint32_t id = (uint32_t)g_rx_consume_state[1];
            uint32_t total_len = (uint32_t)g_rx_consume_state[2];
            did_work = 1;

            if (total_len > hdr_len) {
                int s = noble_net_process_eth_frame(
                    st,
                    &g_rx_bufs[id][hdr_len],
                    (size_t)total_len - hdr_len,
                    virtio_emit_frame_cb,
                    NULL);
                if (s != 0) {
                    shutdown_req = 1;
                }
            }

            rxq->desc[id].addr = (uint64_t)(uintptr_t)&g_rx_bufs[id][0];
            rxq->desc[id].len = NOBLE_PKT_BUF_SIZE;
            rxq->desc[id].flags = VIRTQ_DESC_F_WRITE;
            rxq->desc[id].next = 0u;

            int64_t rrc = g_noble_virtio_recycle_fn(
                (volatile void *)rxq->avail,
                g_rx_owner_table,
                &g_rx_shadow_avail_idx,
                (int64_t)(uint64_t)id);
            g_noble_virtio_recycle_calls++;
            if (rrc != 1) {
                g_noble_virtio_recycle_rejects++;
            }

            if (shutdown_req != 0) {
                break;
            }
        }
    }
#ifndef NOBLE_VERIFIED_VIRTIO_RX_ONLY
    else {
        uint16_t mask = (uint16_t)(rxq->qsz - 1u);
        cpu_mb();
        while (rxq->last_used_idx != rxq->used->idx) {
            uint16_t u_slot = (uint16_t)(rxq->last_used_idx & mask);
            uint32_t id = rxq->used->ring[u_slot].id;
            uint32_t total_len = rxq->used->ring[u_slot].len;
            rxq->last_used_idx++;
            did_work = 1;

            if (id < rxq->n_bufs) {
                if (total_len > hdr_len && total_len <= NOBLE_PKT_BUF_SIZE) {
                    int s = noble_net_process_eth_frame(
                        st,
                        &g_rx_bufs[id][hdr_len],
                        (size_t)total_len - hdr_len,
                        virtio_emit_frame_cb,
                        NULL);
                    if (s != 0) {
                        shutdown_req = 1;
                    }
                }

                /* Immediately recycle RX descriptor back to device */
                rxq->desc[id].addr = (uint64_t)(uintptr_t)&g_rx_bufs[id][0];
                rxq->desc[id].len = NOBLE_PKT_BUF_SIZE;
                rxq->desc[id].flags = VIRTQ_DESC_F_WRITE;
                rxq->desc[id].next = 0u;

                uint16_t a_slot = (uint16_t)(rxq->avail->idx & mask);
                rxq->avail->ring[a_slot] = (uint16_t)id;
                cpu_mb();
                rxq->avail->idx++;
            }

            if (shutdown_req != 0) {
                break;
            }
        }
    }
#endif

    if (did_work != 0) {
        cpu_mb();
        virtio_notify_queue(0u, rxq);
    }
    return (did_work ? 1 : 0) | (shutdown_req ? 2 : 0);
}

static void send_arp_request_for_ip(noble_net_state_t *st, const uint8_t target_ip[4]) {
#ifdef NOBLE_VERIFIED_TCP_ARP_TX
    emit_verified_arp(st, (int64_t)ARP_OPER_REQ, NULL, target_ip, virtio_emit_frame_cb, NULL);
#else
    uint8_t *f = g_eth_tx_frame;
    noble_net_memset(f + 0u, 0xFFu, 6u);
    noble_net_memcpy(f + 6u, st->mac, 6u);
    wr_be16(f + 12u, ETH_TYPE_ARP);

    uint8_t *arp = f + ETH_HDR_LEN;
    wr_be16(arp + 0u, 1u);
    wr_be16(arp + 2u, ETH_TYPE_IPV4);
    arp[4] = 6u;
    arp[5] = 4u;
    wr_be16(arp + 6u, ARP_OPER_REQ);
    noble_net_memcpy(arp + 8u, st->mac, 6u);
    noble_net_memcpy(arp + 14u, st->guest_ip, 4u);
    noble_net_memset(arp + 18u, 0u, 6u);
    noble_net_memcpy(arp + 24u, target_ip, 4u);

    emit_eth_wrapper(st, virtio_emit_frame_cb, NULL, f, ETH_HDR_LEN + ARP_PKT_LEN);
#endif
}

static void send_gratuitous_arp(noble_net_state_t *st) {
    send_arp_request_for_ip(st, st->guest_ip);
}

#ifdef NOBLE_OS_MODE
void noble_net_get_live_stats(
    uint8_t out_mac[6],
    uint64_t *rx_frames,
    uint64_t *tx_frames,
    uint64_t *tcp_rx_bytes,
    uint64_t *tcp_tx_bytes) {
    if (out_mac != NULL && g_virtio.initialized) {
        noble_net_memcpy(out_mac, g_virtio.mac, 6u);
    }
    if (rx_frames != NULL) {
        *rx_frames = g_serve_state.rx_frames;
    }
    if (tx_frames != NULL) {
        *tx_frames = g_serve_state.tx_frames;
    }
    if (tcp_rx_bytes != NULL) {
        *tcp_rx_bytes = g_serve_state.tcp_rx_bytes;
    }
    if (tcp_tx_bytes != NULL) {
        *tcp_tx_bytes = g_serve_state.tcp_tx_bytes;
    }
}

int noble_net_is_ready(void) {
    return (g_virtio.initialized && g_serve_ready) ? 1 : 0;
}

void noble_net_get_guest_ip(uint8_t out_ip[4]) {
    if (out_ip != NULL) {
        noble_net_memcpy(out_ip, g_serve_state.guest_ip, 4u);
    }
}

int noble_net_arp_request(const uint8_t ip[4]) {
    if (ip == NULL || !noble_net_is_ready()) {
        return -1;
    }
    send_arp_request_for_ip(&g_serve_state, ip);
    return 0;
}

int noble_net_udp_send(
    const uint8_t dst_ip[4],
    uint16_t src_port,
    uint16_t dst_port,
    const uint8_t *payload,
    size_t len) {
    if (dst_ip == NULL || !noble_net_is_ready()) {
        return -1;
    }
    if (len > NOBLE_NET_UDP_MAX_PAYLOAD) {
        return -3;
    }
    uint8_t mac[6];
    if (!noble_net_arp_lookup(dst_ip, mac)) {
        return -2;
    }
    return emit_udp_datagram(
        &g_serve_state, mac, dst_ip, src_port, dst_port, payload, len, virtio_emit_frame_cb, NULL);
}

int noble_net_poll_nested(void) {
    if (!noble_net_is_ready() || g_net_nested != 0) {
        return 0;
    }
    g_net_nested = 1;
    int res = virtio_poll_rx_once(&g_serve_state);
    virtio_tx_reclaim();
    g_net_nested = 0;
    return res & 1;
}
#endif

int noble_net_serve_loop(const noble_net_config_t *cfg) {
    if (cfg == NULL) {
        return -5;
    }
    if (!g_virtio.initialized) {
        return -6;
    }

    noble_net_state_init(&g_serve_state, g_virtio.mac, cfg);
#ifdef NOBLE_OS_MODE
    g_serve_ready = 1;
#endif
    /* Pre-warm peer/SLIRP ARP cache for minimum cold-boot-to-first-PONG latency */
    send_gratuitous_arp(&g_serve_state);
    if (cfg->log_fn != NULL) {
        cfg->log_fn("virtio-net: entering poll loop\n");
    }

    for (;;) {
        int poll_res = virtio_poll_rx_once(&g_serve_state);
        int did_work = poll_res & 1;
        int shutdown_req = (poll_res & 2) != 0;
        virtio_tx_reclaim();
#ifdef NOBLE_OS_MODE
        if (g_os_poll_cb != NULL) {
            int os_rc = g_os_poll_cb();
            if ((os_rc & 1) != 0) {
                did_work = 1;
            }
            if ((os_rc & 2) != 0) {
                shutdown_req = 1;
            }
        }
#endif

        if (shutdown_req != 0) {
            /* Drain SHUTDOWN +OK and FIN|ACK frames and allow peer FIN/ACK to settle */
            virtio_tx_drain_all();
            for (uint32_t drain_spins = 0u; drain_spins < 500000u; drain_spins++) {
                (void)virtio_poll_rx_once(&g_serve_state);
                virtio_tx_reclaim();
                if (!net_has_open_conns(&g_serve_state) &&
                    g_virtio.tx_free_cnt >= g_virtio.txq.n_bufs) {
                    break;
                }
                cpu_pause();
            }
            virtio_tx_drain_all();
            if (cfg->log_fn != NULL) {
                cfg->log_fn("virtio-net: shutdown complete\n");
            }
            return 0;
        }

        if (did_work == 0) {
            cpu_pause();
        }
    }
}
#endif /* NOBLE_USE_VERIFIED_V13_KERNELS */
"##;
