//! Bare-Metal **Noble OS** Ring-0 PVH Microkernel Runtime (`OS-1` Part B).
//!
//! Exports freestanding x86-64 assembly (`NOBLE_OS_IDT_ASM`) and freestanding zero-libc C11
//! (`NOBLE_OS_H`, `NOBLE_OS_C`) compiled exclusively when `-DNOBLE_OS_MODE` is enabled
//! (keeping standard 2/4/6/7/9-kernel `build-pvh-unikernel` builds byte-identical).
//!
//! Subsystems provided on top of the 9 PCC-verified Noble kernels:
//! - Real 256-entry 64-bit x86-64 IDT (`#DE`, `#UD`, `#DF`, `#GP`, `#PF` reading `CR2`, default)
//! - Real monotonic `RDTSC` hardware timer (CPUID `0x15`/`0x16` + bounded PIT Ch2 + KVM fallback)
//! - Ring-0 9-SIP task table (`kernel`, `ttyd`, `netd`, `kvd`, `shd`, `blkd`, `fsd`, `execd`,
//!   `meshd`) & 12 disjoint 4 KiB W^X arenas/generational capability table matching
//!   `noble-pcc-core::cap_arena`
//! - Redox-style URL scheme bus (`tty:`, `sys:`, `net:`, `kv:`, `proc:`, `blk:`, `fs:`, `exec:`,
//!   `mesh:`), with `kv:` routed directly through the live PCC-verified RESP2/KV engine
//!   (`noble_resp_on_rx`), `exec:` backed by the OS-3 dynamic PCC service loader and `mesh:` by
//!   the OS-4 UDP port `4242` multi-node mesh (`unikernel_mesh`)
//! - Interactive `noble> ` shell served concurrently on COM1 serial (`tty:`) AND TCP port `2323`

/// Freestanding C11 integration header (`unikernel_os.h`).
pub const NOBLE_OS_H: &str = r#"#ifndef NOBLE_UNIKERNEL_OS_H
#define NOBLE_UNIKERNEL_OS_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Capability rights bitmask matching `crates/noble-pcc-core/src/cap_arena.rs` */
#define NOBLE_CAP_RIGHT_READ        (1u << 0)
#define NOBLE_CAP_RIGHT_WRITE       (1u << 1)
#define NOBLE_CAP_RIGHT_EXEC        (1u << 2)
#define NOBLE_CAP_RIGHT_DELEGATE    (1u << 3)
#define NOBLE_CAP_RIGHT_SCHEME_BIND (1u << 4)
#define NOBLE_CAP_RIGHT_ALL         0x1Fu

/* Hardware arena permission flags matching `crates/noble-pcc-core/src/cap_arena.rs` */
#define NOBLE_ARENA_FLAG_READ       (1u << 0)
#define NOBLE_ARENA_FLAG_WRITE      (1u << 1)
#define NOBLE_ARENA_FLAG_EXEC       (1u << 2)
#define NOBLE_PAGE_SIZE_4K          4096ULL

#define NOBLE_OS_SHELL_TCP_PORT     2323u
#define NOBLE_OS_RESP_TCP_PORT      6379u
#define NOBLE_OS_SIP_COUNT          9u
#define NOBLE_OS_SCHEME_COUNT       9u
#define NOBLE_OS_MAX_ARENAS         12u
#define NOBLE_OS_MAX_CAPS           32u
#define NOBLE_OS_MAX_FDS            16u
#define NOBLE_OS_IPC_RING_CAP       16u
#define NOBLE_OS_KV_LOOPBACK_CONN   7u
#define NOBLE_OS_VERIFIED_SLOTS     18u

/* Lean-proved Pure Noble SSA OS kernels (`.text.noble_verified` Slots 9, 10 & 17). */
extern int64_t noble_os_cap_arena_verified_rx(
    uint8_t *arena_buf,
    uint8_t *io_buf,
    int64_t op,
    int64_t arg);
extern int64_t noble_os_linear_ring_verified_rx(
    uint8_t *ring_buf,
    uint8_t *io_buf,
    int64_t op,
    int64_t arg);
extern int64_t noble_os_shell_parse_verified_rx(
    uint8_t *line_buf,
    uint8_t *io_buf,
    int64_t op,
    int64_t arg);

typedef enum {
    NOBLE_RING_OWNER_PRODUCER = 0,
    NOBLE_RING_OWNER_CONSUMER = 1
} noble_ring_owner_t;

typedef struct {
    uint8_t  owner;
    uint8_t  _pad;
    uint16_t arena_id;
    uint32_t byte_len;
    uint32_t seq;
} noble_ring_desc_t;

typedef struct {
    uint32_t cap;
    uint32_t in_flight;
    uint32_t owner_conserved;
    uint32_t _pad;
    uint64_t produced;
    uint64_t consumed;
} noble_ipc_ring_stats_t;

typedef struct {
    uint16_t slot;
    uint16_t _pad;
    uint32_t gen;
    uint32_t rights;
} noble_cap_handle_t;

typedef struct {
    uint8_t  active;
    uint8_t  _pad;
    uint16_t owner_sip;
    uint16_t arena_id;
    uint16_t _pad2;
    uint32_t gen;
    uint32_t rights;
} noble_cap_entry_t;

typedef struct {
    uint64_t    base;
    uint64_t    len;
    uint16_t    owner_sip;
    uint16_t    _pad;
    uint32_t    flags;
    const char *label;
} noble_arena_desc_t;

typedef enum {
    NOBLE_SCHEME_TTY  = 0,
    NOBLE_SCHEME_SYS  = 1,
    NOBLE_SCHEME_NET  = 2,
    NOBLE_SCHEME_KV   = 3,
    NOBLE_SCHEME_PROC = 4,
    NOBLE_SCHEME_BLK  = 5,
    NOBLE_SCHEME_FS   = 6,
    NOBLE_SCHEME_EXEC = 7,
    NOBLE_SCHEME_MESH = 8
} noble_scheme_kind_t;

typedef struct {
    uint8_t     active;
    uint8_t     scheme;
    uint16_t    provider_sip;
    uint16_t    cap_slot;
    uint16_t    _pad;
    uint64_t    cap_epoch;
    const char *name;
} noble_scheme_binding_t;

typedef void (*noble_os_poweroff_fn)(void);
/* In-guest `noble-pcc-text/v1` BLAKE3 over one hardware-RX `.text.noble_verified` slot. */
typedef void (*noble_os_text_blake3_fn)(const uint8_t *rx_bytes, size_t len, uint8_t out32[32]);

typedef struct {
    uint64_t             text_start;
    uint64_t             verified_start;
    uint64_t             verified_end;
    uint64_t             rodata_start;
    uint64_t             rodata_end;
    uint64_t             kernel_stack_start;
    uint64_t             kernel_stack_len;
    uint64_t             verified_exec_bytes;
    uint32_t             verified_kernels_count;
    uint32_t             cr0_wp;
    uint32_t             efer_nxe;
    uint32_t             net_ready;
    uint8_t              mac[6];
    uint8_t              _pad[2];
    const char          *guest_ip_str;
    const char          *transport_name;
    const uint8_t       *slot_hashes[NOBLE_OS_VERIFIED_SLOTS];
    noble_os_poweroff_fn poweroff_fn;
    /* OS-3 `exec:` loader: live hardware-RX slot spans + in-guest PCC text hasher */
    const uint8_t          *slot_rx_ptrs[NOBLE_OS_VERIFIED_SLOTS];
    uint32_t                slot_rx_lens[NOBLE_OS_VERIFIED_SLOTS];
    noble_os_text_blake3_fn text_blake3_fn;
    uint32_t                guest_ip_be;
} noble_os_boot_info_t;

/* Core microkernel init: 256-entry IDT, monotonic RDTSC timer, SIP/arena/cap table,
 * scheme bus, and boot banner JSON + initial `noble> ` prompt over COM1. */
void noble_os_init(const noble_os_boot_info_t *info);

/* Explicit IDT & monotonic hardware timer entrypoints */
void     noble_os_idt_init(void);
void     noble_os_timer_init(void);
uint64_t noble_os_uptime_ms(void);
uint64_t noble_os_tsc_now(void);
uint64_t noble_os_tsc_khz(void);

/* Generational capability operations (mirroring `noble-pcc-core::cap_arena`) */
int noble_os_cap_attenuate(uint32_t parent_rights, uint32_t mask, uint32_t *out_rights);
int noble_os_cap_lookup(
    noble_cap_handle_t handle,
    uint16_t caller_sip,
    uint32_t required_rights,
    noble_cap_entry_t *out_entry);

/* Zero-Copy Linear-Ownership Ring Scheme Bus (matching `noble-pcc-core::linear_ring`) */
void noble_ring_init(void);
int  noble_ring_produce(uint16_t arena_id, uint32_t byte_len);
int  noble_ring_consume(uint16_t *out_arena_id, uint32_t *out_byte_len);
void noble_ring_get_stats(noble_ipc_ring_stats_t *out);

/* Redox-style URL scheme bus (`tty:`, `sys:`, `net:`, `kv:`, `proc:`, `blk:`, `fs:`, `exec:`, `mesh:`) */
int     noble_scheme_open(uint16_t caller_sip, const char *url, uint32_t req_rights);
int64_t noble_scheme_read(int fd, uint8_t *out_buf, size_t cap);
int64_t noble_scheme_write(int fd, const uint8_t *data, size_t len);
int     noble_scheme_close(int fd);

/* Interactive shell execution & transport pollers */
size_t noble_os_shell_exec_line(
    const char *line,
    size_t line_len,
    uint8_t *out_buf,
    size_t out_cap,
    int is_tcp,
    int *out_close,
    int *out_shutdown);

/* Non-blocking COM1 (0x3F8) serial shell poller.
 * Returns bit 0 = did_work, bit 1 = shutdown_requested. */
int noble_os_poll_serial(void);

/* TCP port 2323 shell callbacks matching `unikernel_net.h` ABI */
size_t noble_os_tcp_shell_on_open(uint32_t conn_id, uint8_t *tx_buf, size_t tx_cap);
size_t noble_os_tcp_shell_on_rx(
    uint32_t conn_id,
    const uint8_t *rx_buf,
    size_t rx_len,
    uint8_t *tx_buf,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown);
void noble_os_tcp_shell_on_close(uint32_t conn_id);

/* Assembly-called exception & default IRQ handlers */
void noble_os_exception_handler(uint64_t vector, uint64_t err_code, uint64_t rip, uint64_t cr2);
void noble_os_irq_default_handler(void);

/* Verified PVH Ethernet II / ARP / IPv4 / TCP framing ABI (`kernels/nssa2/pvh_net_frame.nssa`):
 *   %rdi = pkt : writable 2048 B Ethernet II frame buffer
 *   %rsi = io  : writable 64 B (8 x u64 LE) parameter/result block
 *   %rdx = op  : 1=OP_PARSE_RX, 2=OP_BUILD_ARP_REPLY, 3=OP_BUILD_TCP_IPV4
 *   %rcx = arg : frame_len (op 1) or payload_len (op 3)
 */
typedef int64_t (*noble_pvh_net_frame_fn)(
    uint8_t *pkt,
    uint8_t *io,
    int64_t op,
    int64_t arg);

typedef struct {
    uint64_t kind;         /* 1 = ARP, 2 = IPv4/TCP */
    uint32_t src_ip;
    uint32_t dst_ip;
    uint16_t src_port;
    uint16_t dst_port;
    uint32_t tcp_seq;
    uint32_t tcp_ack;
    uint32_t payload_off;
    uint32_t payload_len;
    uint16_t flags_or_oper;
    uint16_t tcp_win;
    uint64_t sender_mac48;
} noble_pvh_rx_frame_info_t;

typedef struct {
    uint64_t our_mac48;
    uint32_t our_ip_be;
    uint32_t peer_ip_be;
    uint64_t peer_mac48;
} noble_pvh_arp_reply_req_t;

typedef struct {
    uint64_t dst_mac48;
    uint64_t src_mac48;
    uint32_t src_ip_be;
    uint32_t dst_ip_be;
    uint16_t src_port;
    uint16_t dst_port;
    uint32_t seq;
    uint32_t ack;
    uint16_t ip_id;
    uint8_t  flags;
    uint8_t  include_mss;
    uint16_t win;
    uint16_t adv_mss;
} noble_pvh_tcp_hdr_req_t;

#ifdef NOBLE_VERIFIED_PVH_NET_FRAME
void     noble_os_register_pvh_net_frame(noble_pvh_net_frame_fn fn);
uint64_t noble_os_get_pvh_net_frame_calls(void);
#endif

int64_t noble_os_pvh_parse_rx_frame(
    uint8_t *pkt,
    size_t frame_len,
    noble_pvh_rx_frame_info_t *out);
int64_t noble_os_pvh_build_arp_reply(
    uint8_t *pkt,
    const noble_pvh_arp_reply_req_t *req);
int64_t noble_os_pvh_build_tcp_ipv4_hdr(
    uint8_t *pkt,
    const noble_pvh_tcp_hdr_req_t *req,
    size_t payload_len);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_UNIKERNEL_OS_H */
"#;

/// Full 256-entry x86-64 IDT vector stub table (`noble_os_idt.S`).
pub const NOBLE_OS_IDT_ASM: &str = r#"/* Noble OS Full 256-Entry 64-bit x86-64 IDT Stubs (Vectors 0..255) */

.section .text.noble_os_idt, "ax", @progbits
.code64

.macro NOBLE_OS_ISR_NOERR vec
.globl noble_os_isr_\vec
noble_os_isr_\vec:
  pushq $0
  pushq $\vec
  jmp noble_os_exc_common
.endm

.macro NOBLE_OS_ISR_ERR vec
.globl noble_os_isr_\vec
noble_os_isr_\vec:
  pushq $\vec
  jmp noble_os_exc_common
.endm

NOBLE_OS_ISR_NOERR 0
NOBLE_OS_ISR_NOERR 1
NOBLE_OS_ISR_NOERR 2
NOBLE_OS_ISR_NOERR 3
NOBLE_OS_ISR_NOERR 4
NOBLE_OS_ISR_NOERR 5
NOBLE_OS_ISR_NOERR 6
NOBLE_OS_ISR_NOERR 7
NOBLE_OS_ISR_ERR   8
NOBLE_OS_ISR_NOERR 9
NOBLE_OS_ISR_ERR   10
NOBLE_OS_ISR_ERR   11
NOBLE_OS_ISR_ERR   12
NOBLE_OS_ISR_ERR   13
NOBLE_OS_ISR_ERR   14
NOBLE_OS_ISR_NOERR 15
NOBLE_OS_ISR_NOERR 16
NOBLE_OS_ISR_ERR   17
NOBLE_OS_ISR_NOERR 18
NOBLE_OS_ISR_NOERR 19
NOBLE_OS_ISR_NOERR 20
NOBLE_OS_ISR_ERR   21
NOBLE_OS_ISR_NOERR 22
NOBLE_OS_ISR_NOERR 23
NOBLE_OS_ISR_NOERR 24
NOBLE_OS_ISR_NOERR 25
NOBLE_OS_ISR_NOERR 26
NOBLE_OS_ISR_NOERR 27
NOBLE_OS_ISR_NOERR 28
NOBLE_OS_ISR_ERR   29
NOBLE_OS_ISR_ERR   30
NOBLE_OS_ISR_NOERR 31

noble_os_exc_common:
  /* Stack top on entry: [rsp+0]=vector, [rsp+8]=err_code, [rsp+16]=rip */
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rdx
  movq %cr2, %rcx
  andq $-16, %rsp
  call noble_os_exception_handler
1:
  cli
  hlt
  jmp 1b

.globl noble_os_irq_default_stub
noble_os_irq_default_stub:
  /* Hardware interrupt frame aligns RSP then pushes 5 qwords (40B => RSP%16==8).
   * Pushing 9 caller-saved GPRs (72B) restores 16-byte stack alignment before call. */
  pushq %rax
  pushq %rcx
  pushq %rdx
  pushq %rsi
  pushq %rdi
  pushq %r8
  pushq %r9
  pushq %r10
  pushq %r11
  call noble_os_irq_default_handler
  popq %r11
  popq %r10
  popq %r9
  popq %r8
  popq %rdi
  popq %rsi
  popq %rdx
  popq %rcx
  popq %rax
  iretq

.section .rodata, "a", @progbits
.p2align 3
.globl noble_os_isr_stub_table
noble_os_isr_stub_table:
  .quad noble_os_isr_0,  noble_os_isr_1,  noble_os_isr_2,  noble_os_isr_3
  .quad noble_os_isr_4,  noble_os_isr_5,  noble_os_isr_6,  noble_os_isr_7
  .quad noble_os_isr_8,  noble_os_isr_9,  noble_os_isr_10, noble_os_isr_11
  .quad noble_os_isr_12, noble_os_isr_13, noble_os_isr_14, noble_os_isr_15
  .quad noble_os_isr_16, noble_os_isr_17, noble_os_isr_18, noble_os_isr_19
  .quad noble_os_isr_20, noble_os_isr_21, noble_os_isr_22, noble_os_isr_23
  .quad noble_os_isr_24, noble_os_isr_25, noble_os_isr_26, noble_os_isr_27
  .quad noble_os_isr_28, noble_os_isr_29, noble_os_isr_30, noble_os_isr_31
  .rept 224
  .quad noble_os_irq_default_stub
  .endr
"#;

/// Freestanding zero-libc C11 Noble OS implementation (`unikernel_os.c`).
pub const NOBLE_OS_C: &str = r##"#include "unikernel_os.h"
#include "unikernel_blk.h"
#include "unikernel_mesh.h"
#include "unikernel_net.h"
#include "unikernel_resp.h"

#if defined(__clang__)
#define NOBLE_OS_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#else
#define NOBLE_OS_NO_BUILTIN
#endif
#define OS_COLD __attribute__((noinline, cold))

extern const uint64_t noble_os_isr_stub_table[256];

/* ============================================================================
 * Dedicated 4 KiB-Aligned Disjoint SIP Arenas (0 bytes on disk, .bss NOLOAD)
 * ============================================================================ */
static uint8_t g_sip_ttyd_arena[4096]  __attribute__((aligned(4096)));
static uint8_t g_sip_netd_arena[8192]  __attribute__((aligned(4096)));
static uint8_t g_sip_kvd_arena[8192]   __attribute__((aligned(4096)));
static uint8_t g_sip_shd_arena[8192]   __attribute__((aligned(4096)));
static uint8_t g_sip_blkd_arena[8192]  __attribute__((aligned(4096)));
static uint8_t g_sip_fsd_arena[16384]  __attribute__((aligned(4096)));

/* ============================================================================
 * Freestanding Memory, String & Formatting Helpers (zero libc dependencies)
 * ============================================================================ */
static NOBLE_OS_NO_BUILTIN void os_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; i++) {
        d[i] = s[i];
        __asm__ __volatile__("" ::: "memory");
    }
}

static NOBLE_OS_NO_BUILTIN void os_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; i++) {
        d[i] = val;
        __asm__ __volatile__("" ::: "memory");
    }
}

static size_t os_strlen(const char *s) {
    size_t n = 0u;
    if (s == NULL) {
        return 0u;
    }
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static OS_COLD int os_streq_n(const char *a, size_t alen, const char *lit) {
    size_t llen = os_strlen(lit);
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

typedef struct {
    uint8_t *buf;
    size_t   cap;
    size_t   len;
} os_writer_t;

static void ow_init(os_writer_t *w, uint8_t *buf, size_t cap) {
    w->buf = buf;
    w->cap = cap;
    w->len = 0u;
}

static OS_COLD void ow_raw(os_writer_t *w, const void *src, size_t n) {
    if (w->len >= w->cap || n == 0u) {
        return;
    }
    size_t avail = w->cap - w->len;
    if (n > avail) {
        n = avail;
    }
    os_memcpy(w->buf + w->len, src, n);
    w->len += n;
}

static OS_COLD void ow_putc(os_writer_t *w, char c) {
    if (w->len < w->cap) {
        w->buf[w->len++] = (uint8_t)c;
    }
}

static OS_COLD void ow_puts(os_writer_t *w, const char *s) {
    if (s != NULL) {
        ow_raw(w, s, os_strlen(s));
    }
}

static OS_COLD void ow_u64(os_writer_t *w, uint64_t v) {
    char rev[24];
    size_t n = 0u;
    if (v == 0ULL) {
        ow_putc(w, '0');
        return;
    }
    while (v > 0ULL) {
        rev[n++] = (char)('0' + (v % 10ULL));
        v /= 10ULL;
    }
    while (n > 0u) {
        ow_putc(w, rev[--n]);
    }
}

static void ow_hex64(os_writer_t *w, uint64_t v) {
    static const char HEX[] = "0123456789abcdef";
    ow_puts(w, "0x");
    int started = 0;
    for (int shift = 60; shift >= 0; shift -= 4) {
        uint8_t nib = (uint8_t)((v >> shift) & 0xFu);
        if (nib != 0u || started || shift == 0) {
            ow_putc(w, HEX[nib]);
            started = 1;
        }
    }
}

static void ow_hex_bytes(os_writer_t *w, const uint8_t *b, size_t n) {
    static const char HEX[] = "0123456789abcdef";
    for (size_t i = 0u; i < n; i++) {
        ow_putc(w, HEX[(b[i] >> 4) & 0xFu]);
        ow_putc(w, HEX[b[i] & 0xFu]);
    }
}

static void ow_mac(os_writer_t *w, const uint8_t mac[6]) {
    static const char HEX[] = "0123456789abcdef";
    for (size_t i = 0u; i < 6u; i++) {
        if (i > 0u) {
            ow_putc(w, ':');
        }
        ow_putc(w, HEX[(mac[i] >> 4) & 0xFu]);
        ow_putc(w, HEX[mac[i] & 0xFu]);
    }
}

static void ow_cap_rights(os_writer_t *w, uint32_t rights) {
    int any = 0;
    if ((rights & NOBLE_CAP_RIGHT_READ) != 0u)        { ow_putc(w, 'R'); any = 1; }
    if ((rights & NOBLE_CAP_RIGHT_WRITE) != 0u)       { ow_putc(w, 'W'); any = 1; }
    if ((rights & NOBLE_CAP_RIGHT_EXEC) != 0u)        { ow_putc(w, 'X'); any = 1; }
    if ((rights & NOBLE_CAP_RIGHT_DELEGATE) != 0u)    { ow_putc(w, 'D'); any = 1; }
    if ((rights & NOBLE_CAP_RIGHT_SCHEME_BIND) != 0u) { ow_putc(w, 'B'); any = 1; }
    if (!any) {
        ow_putc(w, '-');
    }
}

static void ow_arena_flags(os_writer_t *w, uint32_t flags) {
    ow_putc(w, (flags & NOBLE_ARENA_FLAG_READ)  != 0u ? 'R' : '-');
    ow_putc(w, (flags & NOBLE_ARENA_FLAG_WRITE) != 0u ? 'W' : '-');
    ow_putc(w, (flags & NOBLE_ARENA_FLAG_EXEC)  != 0u ? 'X' : '-');
}

/* ============================================================================
 * x86-64 Port I/O, COM1 (0x3F8) Non-Blocking Console & RDTSC Hardware Timer
 * ============================================================================ */
#if defined(__x86_64__) || defined(__i386__)
static inline void os_outb(uint16_t port, uint8_t val) {
    __asm__ __volatile__("outb %0, %1" :: "a"(val), "Nd"(port) : "memory");
}

static inline uint8_t os_inb(uint16_t port) {
    uint8_t val = 0u;
    __asm__ __volatile__("inb %1, %0" : "=a"(val) : "Nd"(port) : "memory");
    return val;
}

static inline uint64_t os_rdtsc(void) {
    uint32_t lo = 0u;
    uint32_t hi = 0u;
    __asm__ __volatile__("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static inline void os_cpuid(
    uint32_t leaf,
    uint32_t subleaf,
    uint32_t *eax,
    uint32_t *ebx,
    uint32_t *ecx,
    uint32_t *edx) {
    __asm__ __volatile__("cpuid"
                         : "=a"(*eax), "=b"(*ebx), "=c"(*ecx), "=d"(*edx)
                         : "a"(leaf), "c"(subleaf));
}
#else
static inline void os_outb(uint16_t port, uint8_t val) { (void)port; (void)val; }
static inline uint8_t os_inb(uint16_t port) { (void)port; return 0u; }
static inline uint64_t os_rdtsc(void) { return 0ULL; }
static inline void os_cpuid(
    uint32_t leaf,
    uint32_t subleaf,
    uint32_t *eax,
    uint32_t *ebx,
    uint32_t *ecx,
    uint32_t *edx) {
    (void)leaf; (void)subleaf;
    *eax = 0u; *ebx = 0u; *ecx = 0u; *edx = 0u;
}
#endif

static void os_com1_putc(char c) {
    for (uint32_t spin = 0u; spin < 100000u; spin++) {
        if ((os_inb(0x3F8u + 5u) & 0x20u) != 0u) {
            break;
        }
    }
    os_outb(0x3F8u, (uint8_t)c);
}

static void os_com1_write(const uint8_t *data, size_t len) {
    for (size_t i = 0u; i < len; i++) {
        os_com1_putc((char)data[i]);
    }
}

static void os_com1_puts(const char *s) {
    if (s != NULL) {
        os_com1_write((const uint8_t *)s, os_strlen(s));
    }
}

static void os_com1_flush(void) {
    for (uint32_t spin = 0u; spin < 200000u; spin++) {
        if ((os_inb(0x3F8u + 5u) & 0x60u) == 0x60u) {
            break;
        }
    }
}

static int os_com1_try_getc(uint8_t *out_ch) {
    if ((os_inb(0x3F8u + 5u) & 0x01u) == 0u) {
        return 0;
    }
    *out_ch = os_inb(0x3F8u);
    return 1;
}

/* ============================================================================
 * Real 256-Entry 64-bit x86-64 IDT & Exception Tracking
 * ============================================================================ */
typedef struct __attribute__((packed)) {
    uint16_t offset_lo;
    uint16_t selector;
    uint8_t  ist;
    uint8_t  type_attr;
    uint16_t offset_mid;
    uint32_t offset_hi;
    uint32_t zero;
} noble_os_idt_entry_t;

typedef struct __attribute__((packed)) {
    uint16_t limit;
    uint64_t base;
} noble_os_idtr_t;

static noble_os_idt_entry_t g_os_idt[256] __attribute__((aligned(16)));
static uint32_t             g_idt_loaded = 0u;
static uint32_t             g_idt_entries = 0u;
static uint64_t             g_exception_count = 0ULL;
static uint64_t             g_irq_count = 0ULL;

static noble_os_boot_info_t g_boot_info;
static uint8_t              g_slot_hashes_copy[NOBLE_OS_VERIFIED_SLOTS][32];

void noble_os_idt_init(void) {
    for (uint32_t i = 0u; i < 256u; i++) {
        uint64_t addr = noble_os_isr_stub_table[i];
        g_os_idt[i].offset_lo  = (uint16_t)(addr & 0xFFFFu);
        g_os_idt[i].selector   = 0x08u; /* 64-bit Ring-0 code segment */
        g_os_idt[i].ist        = 0u;
        g_os_idt[i].type_attr  = 0x8Eu; /* Present, DPL=0, 64-bit Interrupt Gate */
        g_os_idt[i].offset_mid = (uint16_t)((addr >> 16) & 0xFFFFu);
        g_os_idt[i].offset_hi  = (uint32_t)((addr >> 32) & 0xFFFFFFFFu);
        g_os_idt[i].zero       = 0u;
    }
#if defined(__x86_64__)
    noble_os_idtr_t idtr;
    idtr.limit = (uint16_t)(sizeof(g_os_idt) - 1u);
    idtr.base  = (uint64_t)(uintptr_t)&g_os_idt[0];
    __asm__ __volatile__("lidt %0" :: "m"(idtr));
#endif
    g_idt_loaded = 1u;
    g_idt_entries = 256u;
    g_exception_count = 0ULL;
    g_irq_count = 0ULL;
}

void noble_os_exception_handler(uint64_t vector, uint64_t err_code, uint64_t rip, uint64_t cr2) {
    g_exception_count++;
    uint8_t msg[384];
    os_writer_t w;
    ow_init(&w, msg, sizeof(msg));
    ow_puts(&w, "\n{\"event\":\"HARDWARE_FAULT\",\"os\":\"NobleOS\",\"vector\":");
    ow_u64(&w, vector);
    ow_puts(&w, ",\"err_code\":");
    ow_u64(&w, err_code);
    ow_puts(&w, ",\"cr2\":\"");
    ow_hex64(&w, cr2);
    ow_puts(&w, "\",\"rip\":\"");
    ow_hex64(&w, rip);
    ow_puts(&w, "\",\"idt_entries\":");
    ow_u64(&w, (uint64_t)g_idt_entries);
    ow_puts(&w, ",\"exception_count\":");
    ow_u64(&w, g_exception_count);
    ow_puts(&w, "}\n");
    os_com1_write(msg, w.len);
    os_com1_flush();
    if (g_boot_info.poweroff_fn != NULL) {
        g_boot_info.poweroff_fn();
    }
    for (;;) {
#if defined(__x86_64__)
        __asm__ __volatile__("cli\n\thlt");
#endif
    }
}

void noble_os_irq_default_handler(void) {
    g_irq_count++;
}

/* ============================================================================
 * Real Monotonic Hardware Timer (`RDTSC` + CPUID / Bounded PIT Ch2 Calibration)
 * ============================================================================ */
static uint64_t g_boot_tsc = 0ULL;
static uint64_t g_tsc_khz = 3000000ULL; /* ticks per millisecond (default 3.0 GHz KVM) */

void noble_os_timer_init(void) {
    g_boot_tsc = os_rdtsc();
    uint64_t khz = 0ULL;

    uint32_t eax = 0u, ebx = 0u, ecx = 0u, edx = 0u;
    os_cpuid(0u, 0u, &eax, &ebx, &ecx, &edx);
    uint32_t max_leaf = eax;

    /* 1. Try CPUID Leaf 0x15 (TSC / Core Crystal Clock) */
    if (max_leaf >= 0x15u) {
        os_cpuid(0x15u, 0u, &eax, &ebx, &ecx, &edx);
        if (eax != 0u && ebx != 0u && ecx != 0u) {
            uint64_t hz = ((uint64_t)ecx * (uint64_t)ebx) / (uint64_t)eax;
            if (hz >= 100000000ULL && hz <= 10000000000ULL) {
                khz = hz / 1000ULL;
            }
        }
    }

    /* 2. Try CPUID Leaf 0x16 (Processor Base Frequency in MHz) */
    if (khz == 0ULL && max_leaf >= 0x16u) {
        os_cpuid(0x16u, 0u, &eax, &ebx, &ecx, &edx);
        uint32_t mhz = eax & 0xFFFFu;
        if (mhz >= 100u && mhz <= 10000u) {
            khz = (uint64_t)mhz * 1000ULL;
        }
    }

    /* 3. Bounded PIT Channel 2 (ports 0x61/0x43/0x42) 5ms calibration on QEMU KVM.
     *    Skipped cleanly on Cloud Hypervisor where port 0x61 reads 0xFF (no legacy PIT). */
    if (khz == 0ULL) {
        uint8_t p61 = os_inb(0x61u);
        if (p61 != 0xFFu) {
            os_outb(0x61u, (uint8_t)((p61 & 0xFDu) | 0x01u));
            os_outb(0x43u, 0xB0u); /* Ch2, lobyte/hibyte, mode 0 one-shot */
            /* 5ms at 1,193,182 Hz = 5966 ticks = 0x174E */
            os_outb(0x42u, 0x4Eu);
            os_outb(0x42u, 0x17u);
            if ((os_inb(0x61u) & 0x20u) == 0u) {
                uint64_t t0 = os_rdtsc();
                int done = 0;
                for (uint32_t spin = 0u; spin < 10000000u; spin++) {
                    if ((os_inb(0x61u) & 0x20u) != 0u) {
                        done = 1;
                        break;
                    }
                }
                if (done) {
                    uint64_t dt = os_rdtsc() - t0;
                    if (dt >= 500000ULL && dt <= 100000000ULL) {
                        khz = dt / 5ULL;
                    }
                }
            }
        }
    }

    if (khz == 0ULL) {
        khz = 3000000ULL;
    }
    g_tsc_khz = khz;
}

uint64_t noble_os_tsc_now(void) {
    return os_rdtsc();
}

uint64_t noble_os_tsc_khz(void) {
    return g_tsc_khz;
}

uint64_t noble_os_uptime_ms(void) {
    uint64_t now = os_rdtsc();
    uint64_t delta = (now >= g_boot_tsc) ? (now - g_boot_tsc) : 0ULL;
    return delta / g_tsc_khz;
}

/* ============================================================================
 * Ring-0 9-SIP Task Table, Disjoint 4 KiB W^X Arenas & PCC Generational Cap Arena
 * Driven directly by Lean-proved Pure Noble SSA `os_cap_arena_exec` (Slot 9).
 * ============================================================================ */
#define CAP_OP_MINT      1LL
#define CAP_OP_CHECK     2LL
#define CAP_OP_ATTENUATE 3LL
#define CAP_OP_REVOKE    4LL

typedef struct {
    uint16_t    sip_id;
    uint16_t    cap_count;
    uint64_t    calls;
    const char *name;
    const char *scheme_name;
    const char *status;
} noble_sip_t;

static noble_sip_t            g_sips[NOBLE_OS_SIP_COUNT];
static noble_arena_desc_t     g_arenas[NOBLE_OS_MAX_ARENAS];
static uint32_t               g_arena_count = 0u;
static uint32_t               g_arena_disjoint_ok = 0u;
static uint8_t                g_cap_arena_buf[2048] __attribute__((aligned(64)));
static uint16_t               g_cap_owner_sip[NOBLE_OS_MAX_CAPS];
static uint16_t               g_cap_arena_id[NOBLE_OS_MAX_CAPS];
static noble_scheme_binding_t g_schemes[NOBLE_OS_SCHEME_COUNT];
static uint32_t               g_scheme_registry_ok = 0u;

static uint64_t os_rd_u64(const uint8_t *p) {
    uint64_t v = 0ULL;
    for (uint32_t i = 0u; i < 8u; i++) {
        v |= (uint64_t)p[i] << (8u * i);
    }
    return v;
}

static int os_cap_mint(
    uint64_t scheme_id,
    uint32_t rights,
    uint16_t owner_sip,
    uint16_t arena_id,
    uint16_t *out_slot,
    uint64_t *out_epoch) {
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = scheme_id;
    io[1] = (uint64_t)rights;
    int64_t rc = noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)io, CAP_OP_MINT, 0LL);
    if (rc != 0LL) {
        return (int)rc;
    }
    uint16_t slot = (uint16_t)io[4];
    g_cap_owner_sip[slot] = owner_sip;
    g_cap_arena_id[slot]  = arena_id;
    if (out_slot != NULL) {
        *out_slot = slot;
    }
    if (out_epoch != NULL) {
        *out_epoch = io[5];
    }
    return 0;
}

int noble_os_cap_attenuate(uint32_t parent_rights, uint32_t mask, uint32_t *out_rights) {
    if (out_rights == NULL) {
        return -1;
    }
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = 0ULL;
    io[1] = (uint64_t)parent_rights;
    if (noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)io, CAP_OP_MINT, 0LL) != 0LL) {
        return -2;
    }
    uint64_t slot = io[4];
    uint64_t epoch = io[5];
    os_memset(io, 0u, sizeof(io));
    io[0] = slot;
    io[1] = epoch;
    io[2] = (uint64_t)mask;
    int64_t arc = noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)io, CAP_OP_ATTENUATE, 0LL);
    uint32_t attenuated = (uint32_t)io[4];
    os_memset(io, 0u, sizeof(io));
    io[0] = slot;
    io[1] = epoch;
    (void)noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)io, CAP_OP_REVOKE, 0LL);
    if (arc != 0LL) {
        return -2;
    }
    *out_rights = attenuated;
    return 0;
}

int noble_os_cap_lookup(
    noble_cap_handle_t handle,
    uint16_t caller_sip,
    uint32_t required_rights,
    noble_cap_entry_t *out_entry) {
    if (handle.slot >= NOBLE_OS_MAX_CAPS) {
        return -1;
    }
    if (g_cap_owner_sip[handle.slot] != caller_sip) {
        return -5;
    }
    if ((handle.rights & required_rights) != required_rights) {
        return -6;
    }
    const uint8_t *slot_p = g_cap_arena_buf + 64u + (size_t)handle.slot * 32u;
    uint64_t scheme_id = os_rd_u64(slot_p + 8u);
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = (uint64_t)handle.slot;
    io[1] = (uint64_t)handle.gen;
    io[2] = scheme_id;
    io[3] = (uint64_t)required_rights;
    if (noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)io, CAP_OP_CHECK, 0LL) != 0LL) {
        return -30;
    }
    if (out_entry != NULL) {
        out_entry->active    = (uint8_t)os_rd_u64(slot_p + 0u);
        out_entry->_pad      = 0u;
        out_entry->owner_sip = g_cap_owner_sip[handle.slot];
        out_entry->arena_id  = g_cap_arena_id[handle.slot];
        out_entry->_pad2     = 0u;
        out_entry->gen       = (uint32_t)os_rd_u64(slot_p + 24u);
        out_entry->rights    = (uint32_t)os_rd_u64(slot_p + 16u);
    }
    return 0;
}

static int validate_arena_table_disjoint(const noble_arena_desc_t *arenas, uint32_t count) {
    for (uint32_t i = 0u; i < count; i++) {
        uint64_t base = arenas[i].base;
        uint64_t len  = arenas[i].len;
        uint32_t fl   = arenas[i].flags;
        if (base == 0ULL || len == 0ULL) {
            return 0;
        }
        if ((base & (NOBLE_PAGE_SIZE_4K - 1ULL)) != 0ULL ||
            (len & (NOBLE_PAGE_SIZE_4K - 1ULL)) != 0ULL) {
            return 0;
        }
        uint64_t end_i = 0ULL;
        if (__builtin_add_overflow(base, len, &end_i)) {
            return 0;
        }
        /* Strict W^X: never writable AND executable */
        if ((fl & NOBLE_ARENA_FLAG_WRITE) != 0u && (fl & NOBLE_ARENA_FLAG_EXEC) != 0u) {
            return 0;
        }
        for (uint32_t j = 0u; j < i; j++) {
            uint64_t base_j = arenas[j].base;
            uint64_t end_j  = base_j + arenas[j].len;
            if (base < end_j && base_j < end_i) {
                return 0; /* Overlap rejected */
            }
        }
    }
    return 1;
}

static int validate_scheme_registry_unique(const noble_scheme_binding_t *bindings, uint32_t count) {
    for (uint32_t i = 0u; i < count; i++) {
        if (!bindings[i].active) {
            continue;
        }
        for (uint32_t j = 0u; j < i; j++) {
            if (bindings[j].active && bindings[j].scheme == bindings[i].scheme) {
                return 0;
            }
        }
    }
    return 1;
}

static void init_sips_arenas_caps_schemes(void) {
    os_memset(g_sips, 0u, sizeof(g_sips));
    os_memset(g_arenas, 0u, sizeof(g_arenas));
    os_memset(g_cap_arena_buf, 0u, sizeof(g_cap_arena_buf));
    os_memset(g_cap_owner_sip, 0u, sizeof(g_cap_owner_sip));
    os_memset(g_cap_arena_id, 0u, sizeof(g_cap_arena_id));
    os_memset(g_schemes, 0u, sizeof(g_schemes));

    noble_blk_stats_t bst;
    noble_fs_stats_t fst;
    noble_blk_get_stats(&bst);
    noble_fs_get_stats(&fst);

    g_sips[0] = (noble_sip_t){ 0u, 4u, 0ULL, "kernel", "sys:",  "running" };
    g_sips[1] = (noble_sip_t){ 1u, 1u, 0ULL, "ttyd",   "tty:",  "running" };
    g_sips[2] = (noble_sip_t){ 2u, 1u, 0ULL, "netd",   "net:",  g_boot_info.net_ready ? "running" : "standby" };
    g_sips[3] = (noble_sip_t){ 3u, 1u, 0ULL, "kvd",    "kv:",   "running" };
    g_sips[4] = (noble_sip_t){ 4u, 2u, 0ULL, "shd",    "proc:", "running" };
    g_sips[5] = (noble_sip_t){ 5u, 1u, 0ULL, "blkd",   "blk:",  bst.ready ? "running" : "standby" };
    g_sips[6] = (noble_sip_t){ 6u, 1u, 0ULL, "fsd",    "fs:",   fst.mounted ? "running" : "standby" };
    g_sips[7] = (noble_sip_t){ 7u, 1u, 0ULL, "execd",  "exec:", "running" };
    g_sips[8] = (noble_sip_t){ 8u, 1u, 0ULL, "meshd",  "mesh:", g_boot_info.net_ready ? "running" : "standby" };

    /* 12 real, 4 KiB page-aligned, W^X-compliant, pairwise disjoint arenas */
    uint64_t ktext_len = (g_boot_info.verified_start > g_boot_info.text_start)
                             ? (g_boot_info.verified_start - g_boot_info.text_start)
                             : NOBLE_PAGE_SIZE_4K;
    uint64_t pcc_len   = (g_boot_info.verified_end > g_boot_info.verified_start)
                             ? (g_boot_info.verified_end - g_boot_info.verified_start)
                             : 8192ULL;
    uint64_t ro_len    = (g_boot_info.rodata_end > g_boot_info.rodata_start)
                             ? (g_boot_info.rodata_end - g_boot_info.rodata_start)
                             : NOBLE_PAGE_SIZE_4K;

    g_arenas[0] = (noble_arena_desc_t){ g_boot_info.text_start,             ktext_len,                    0u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_EXEC,  "kernel.text"   };
    g_arenas[1] = (noble_arena_desc_t){ g_boot_info.verified_start,         pcc_len,                      0u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_EXEC,  "kernel.pcc_rx" };
    g_arenas[2] = (noble_arena_desc_t){ g_boot_info.rodata_start,           ro_len,                       0u, 0u, NOBLE_ARENA_FLAG_READ,                          "kernel.rodata" };
    g_arenas[3] = (noble_arena_desc_t){ g_boot_info.kernel_stack_start,     g_boot_info.kernel_stack_len, 0u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "kernel.stack"  };
    g_arenas[4] = (noble_arena_desc_t){ (uint64_t)(uintptr_t)g_sip_ttyd_arena, (uint64_t)sizeof(g_sip_ttyd_arena), 1u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "ttyd.ring"   };
    g_arenas[5] = (noble_arena_desc_t){ (uint64_t)(uintptr_t)g_sip_netd_arena, (uint64_t)sizeof(g_sip_netd_arena), 2u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "netd.state"  };
    g_arenas[6] = (noble_arena_desc_t){ (uint64_t)(uintptr_t)g_sip_kvd_arena,  (uint64_t)sizeof(g_sip_kvd_arena),  3u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "kvd.bridge"  };
    g_arenas[7] = (noble_arena_desc_t){ (uint64_t)(uintptr_t)g_sip_shd_arena,  (uint64_t)sizeof(g_sip_shd_arena),  4u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "shd.buf"     };
    g_arenas[8] = (noble_arena_desc_t){ (uint64_t)(uintptr_t)g_sip_blkd_arena, (uint64_t)sizeof(g_sip_blkd_arena), 5u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "blkd.dma"    };
    g_arenas[9] = (noble_arena_desc_t){ (uint64_t)(uintptr_t)g_sip_fsd_arena,  (uint64_t)sizeof(g_sip_fsd_arena),  6u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "fsd.cache"   };
    uint64_t exec_base = 0ULL, exec_len = 0ULL, mesh_base = 0ULL, mesh_len = 0ULL;
    noble_mesh_get_arenas(&exec_base, &exec_len, &mesh_base, &mesh_len);
    g_arenas[10] = (noble_arena_desc_t){ exec_base, exec_len, 7u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "execd.worlds" };
    g_arenas[11] = (noble_arena_desc_t){ mesh_base, mesh_len, 8u, 0u, NOBLE_ARENA_FLAG_READ | NOBLE_ARENA_FLAG_WRITE, "meshd.pkt"    };
    g_arena_count = NOBLE_OS_MAX_ARENAS;
    g_arena_disjoint_ok = (uint32_t)validate_arena_table_disjoint(g_arenas, g_arena_count);

    /* Mint all generational capabilities via Lean-proved `os_cap_arena_exec` (Slot 9). */
    const uint32_t k_rwdb = NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE |
                            NOBLE_CAP_RIGHT_DELEGATE | NOBLE_CAP_RIGHT_SCHEME_BIND;
    uint16_t s_sys = 0u, s_tty = 0u, s_net = 0u, s_kv = 0u, s_proc = 0u;
    uint16_t s_blk = 0u, s_fs = 0u, s_exec = 0u, s_mesh = 0u, s_ro = 0u;
    uint64_t e_sys = 0ULL, e_tty = 0ULL, e_net = 0ULL, e_kv = 0ULL, e_proc = 0ULL;
    uint64_t e_blk = 0ULL, e_fs = 0ULL, e_exec = 0ULL, e_mesh = 0ULL, e_ro = 0ULL;

    (void)os_cap_mint(NOBLE_SCHEME_SYS,  NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_EXEC | NOBLE_CAP_RIGHT_DELEGATE | NOBLE_CAP_RIGHT_SCHEME_BIND, 0u, 0u, NULL, NULL);
    (void)os_cap_mint(NOBLE_SCHEME_SYS,  NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_EXEC, 0u, 1u, NULL, NULL);
    (void)os_cap_mint(NOBLE_SCHEME_SYS,  NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_DELEGATE | NOBLE_CAP_RIGHT_SCHEME_BIND, 0u, 2u, &s_sys, &e_sys);
    (void)os_cap_mint(NOBLE_SCHEME_SYS,  NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_WRITE | NOBLE_CAP_RIGHT_DELEGATE, 0u, 3u, NULL, NULL);
    (void)os_cap_mint(NOBLE_SCHEME_TTY,  k_rwdb, 1u, 4u, &s_tty, &e_tty);
    (void)os_cap_mint(NOBLE_SCHEME_NET,  k_rwdb, 2u, 5u, &s_net, &e_net);
    (void)os_cap_mint(NOBLE_SCHEME_KV,   k_rwdb, 3u, 6u, &s_kv, &e_kv);
    (void)os_cap_mint(NOBLE_SCHEME_PROC, k_rwdb, 4u, 7u, &s_proc, &e_proc);

    /* Monotone capability attenuation via Lean-proved `os_cap_arena_exec` (ATTENUATE): */
    if (os_cap_mint(NOBLE_SCHEME_SYS, NOBLE_CAP_RIGHT_READ | NOBLE_CAP_RIGHT_DELEGATE | NOBLE_CAP_RIGHT_SCHEME_BIND, 4u, 2u, &s_ro, &e_ro) == 0) {
        uint64_t aio[8];
        os_memset(aio, 0u, sizeof(aio));
        aio[0] = (uint64_t)s_ro;
        aio[1] = e_ro;
        aio[2] = (uint64_t)NOBLE_CAP_RIGHT_READ;
        (void)noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)aio, CAP_OP_ATTENUATE, 0LL);
    }
    (void)os_cap_mint(NOBLE_SCHEME_BLK,  k_rwdb, 5u, 8u, &s_blk, &e_blk);
    (void)os_cap_mint(NOBLE_SCHEME_FS,   k_rwdb, 6u, 9u, &s_fs, &e_fs);
    (void)os_cap_mint(NOBLE_SCHEME_EXEC, NOBLE_CAP_RIGHT_ALL, 7u, 10u, &s_exec, &e_exec);
    (void)os_cap_mint(NOBLE_SCHEME_MESH, NOBLE_CAP_RIGHT_ALL, 8u, 11u, &s_mesh, &e_mesh);

    /* Unique Redox-style scheme registry (9 schemes) bound to PCC capability handles */
    g_schemes[0] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_TTY,  1u, s_tty,  0u, e_tty,  "tty:"  };
    g_schemes[1] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_SYS,  0u, s_sys,  0u, e_sys,  "sys:"  };
    g_schemes[2] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_NET,  2u, s_net,  0u, e_net,  "net:"  };
    g_schemes[3] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_KV,   3u, s_kv,   0u, e_kv,   "kv:"   };
    g_schemes[4] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_PROC, 4u, s_proc, 0u, e_proc, "proc:" };
    g_schemes[5] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_BLK,  5u, s_blk,  0u, e_blk,  "blk:"  };
    g_schemes[6] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_FS,   6u, s_fs,   0u, e_fs,   "fs:"   };
    g_schemes[7] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_EXEC, 7u, s_exec, 0u, e_exec, "exec:" };
    g_schemes[8] = (noble_scheme_binding_t){ 1u, (uint8_t)NOBLE_SCHEME_MESH, 8u, s_mesh, 0u, e_mesh, "mesh:" };
    g_scheme_registry_ok = (uint32_t)validate_scheme_registry_unique(g_schemes, NOBLE_OS_SCHEME_COUNT);
}

/* ============================================================================
 * Zero-Copy Linear-Ownership Ring Scheme Bus (16 slots, owner conservation)
 * Driven directly by Lean-proved Pure Noble SSA `os_linear_ring_exec` (Slot 10).
 * ============================================================================ */
#define RING_OP_ACQUIRE_TX  1LL
#define RING_OP_PUBLISH     2LL
#define RING_OP_CONSUME_RX  3LL
#define RING_OP_RECYCLE     4LL

static uint8_t g_ipc_ring_buf[2048] __attribute__((aligned(64)));

void noble_ring_init(void) {
    os_memset(g_ipc_ring_buf, 0u, sizeof(g_ipc_ring_buf));
}

int noble_ring_produce(uint16_t arena_id, uint32_t byte_len) {
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = 4ULL; /* producer SIP id */
    int64_t rc = noble_os_linear_ring_verified_rx(g_ipc_ring_buf, (uint8_t *)io, RING_OP_ACQUIRE_TX, 0LL);
    if (rc != 0LL) {
        return (int)rc;
    }
    uint64_t slot = io[4];
    os_memset(io, 0u, sizeof(io));
    io[0] = slot;
    io[1] = 4ULL;
    io[2] = (uint64_t)arena_id;
    io[3] = (uint64_t)byte_len;
    io[4] = 0ULL;
    rc = noble_os_linear_ring_verified_rx(g_ipc_ring_buf, (uint8_t *)io, RING_OP_PUBLISH, 0LL);
    if (rc != 0LL) {
        return (int)rc;
    }
    return (int)slot;
}

int noble_ring_consume(uint16_t *out_arena_id, uint32_t *out_byte_len) {
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = 0ULL; /* consumer SIP id */
    int64_t rc = noble_os_linear_ring_verified_rx(g_ipc_ring_buf, (uint8_t *)io, RING_OP_CONSUME_RX, 0LL);
    if (rc != 0LL) {
        return (int)rc;
    }
    uint64_t slot = io[4];
    uint16_t arena = (uint16_t)io[5];
    uint32_t len = (uint32_t)io[6];
    os_memset(io, 0u, sizeof(io));
    io[0] = slot;
    io[1] = 0ULL;
    rc = noble_os_linear_ring_verified_rx(g_ipc_ring_buf, (uint8_t *)io, RING_OP_RECYCLE, 0LL);
    if (rc != 0LL) {
        return (int)rc;
    }
    if (out_arena_id != NULL) {
        *out_arena_id = arena;
    }
    if (out_byte_len != NULL) {
        *out_byte_len = len;
    }
    return (int)slot;
}

void noble_ring_get_stats(noble_ipc_ring_stats_t *out) {
    if (out == NULL) {
        return;
    }
    uint64_t ready    = os_rd_u64(g_ipc_ring_buf + 16u);
    uint64_t pub      = os_rd_u64(g_ipc_ring_buf + 24u);
    uint64_t cons     = os_rd_u64(g_ipc_ring_buf + 32u);
    out->cap             = NOBLE_OS_IPC_RING_CAP;
    out->in_flight       = (uint32_t)ready;
    out->owner_conserved = (ready <= 16ULL && pub >= cons && (pub - cons) == ready) ? 1u : 0u;
    out->_pad            = 0u;
    out->produced        = pub;
    out->consumed        = cons;
}

static uint16_t sip_default_arena_id(uint16_t sip) {
    if (sip == 0u) {
        return 3u;
    }
    if (sip < NOBLE_OS_SIP_COUNT) {
        return (uint16_t)(sip + 3u);
    }
    return 7u;
}

/* ============================================================================
 * Redox-Style Scheme Bus (`noble_scheme_open/read/write/close`)
 * ============================================================================ */
typedef struct {
    uint8_t  active;
    uint8_t  scheme;
    uint16_t caller_sip;
    uint32_t rights;
    char     path[128];
} noble_scheme_fd_t;

static noble_scheme_fd_t g_fds[NOBLE_OS_MAX_FDS];

/* Routes `kv:` scheme operations through the LIVE PCC-verified RESP2/KV engine
 * (`resp_index_lf_avx512` + `resp_cmd_router` + `fnv1a_hash_u8` + `bytes_eq_avx512`)
 * using `kvd`'s dedicated disjoint 8 KiB arena (`g_sip_kvd_arena`) and loopback conn 7! */
static int64_t kv_scheme_read_via_resp(const char *key, uint8_t *out_buf, size_t cap) {
    size_t klen = os_strlen(key);
    if (klen == 0u || klen > 512u) {
        return -1;
    }
    uint8_t *req = &g_sip_kvd_arena[0];
    uint8_t *rsp = &g_sip_kvd_arena[4096];
    os_writer_t w;
    ow_init(&w, req, 4096u);
    ow_puts(&w, "*2\r\n$3\r\nGET\r\n$");
    ow_u64(&w, (uint64_t)klen);
    ow_puts(&w, "\r\n");
    ow_raw(&w, key, klen);
    ow_puts(&w, "\r\n");

    int want_close = 0;
    int want_shut = 0;
    noble_resp_on_close(NOBLE_OS_KV_LOOPBACK_CONN);
    size_t rlen = noble_resp_on_rx(
        NOBLE_OS_KV_LOOPBACK_CONN, req, w.len, rsp, 4096u, &want_close, &want_shut);
    noble_resp_on_close(NOBLE_OS_KV_LOOPBACK_CONN);

    /* Bulk string reply: "$<n>\r\n<bytes>\r\n" or nil "$-1\r\n" */
    if (rlen < 5u || rsp[0] != (uint8_t)'$') {
        return -2;
    }
    if (rsp[1] == (uint8_t)'-') {
        return -3; /* Not found */
    }
    size_t pos = 1u;
    size_t vlen = 0u;
    while (pos < rlen && rsp[pos] >= (uint8_t)'0' && rsp[pos] <= (uint8_t)'9') {
        vlen = vlen * 10u + (size_t)(rsp[pos] - (uint8_t)'0');
        pos++;
    }
    if (pos + 2u > rlen || rsp[pos] != (uint8_t)'\r' || rsp[pos + 1u] != (uint8_t)'\n') {
        return -2;
    }
    pos += 2u;
    if (pos + vlen > rlen) {
        return -2;
    }
    size_t take = (vlen > cap) ? cap : vlen;
    os_memcpy(out_buf, rsp + pos, take);
    return (int64_t)take;
}

static int64_t kv_scheme_write_via_resp(const char *key, const uint8_t *val, size_t vlen) {
    size_t klen = os_strlen(key);
    if (klen == 0u || klen > 512u || vlen > 2048u) {
        return -1;
    }
    uint8_t *req = &g_sip_kvd_arena[0];
    uint8_t *rsp = &g_sip_kvd_arena[4096];
    os_writer_t w;
    ow_init(&w, req, 4096u);
    ow_puts(&w, "*3\r\n$3\r\nSET\r\n$");
    ow_u64(&w, (uint64_t)klen);
    ow_puts(&w, "\r\n");
    ow_raw(&w, key, klen);
    ow_puts(&w, "\r\n$");
    ow_u64(&w, (uint64_t)vlen);
    ow_puts(&w, "\r\n");
    ow_raw(&w, val, vlen);
    ow_puts(&w, "\r\n");

    int want_close = 0;
    int want_shut = 0;
    noble_resp_on_close(NOBLE_OS_KV_LOOPBACK_CONN);
    size_t rlen = noble_resp_on_rx(
        NOBLE_OS_KV_LOOPBACK_CONN, req, w.len, rsp, 4096u, &want_close, &want_shut);
    noble_resp_on_close(NOBLE_OS_KV_LOOPBACK_CONN);

    if (rlen >= 3u && rsp[0] == (uint8_t)'+' && rsp[1] == (uint8_t)'O' && rsp[2] == (uint8_t)'K') {
        return (int64_t)vlen;
    }
    return -2;
}

static int64_t kv_scheme_del_via_resp(const char *key) {
    size_t klen = os_strlen(key);
    if (klen == 0u || klen > 512u) {
        return -1;
    }
    uint8_t *req = &g_sip_kvd_arena[0];
    uint8_t *rsp = &g_sip_kvd_arena[4096];
    os_writer_t w;
    ow_init(&w, req, 4096u);
    ow_puts(&w, "*2\r\n$3\r\nDEL\r\n$");
    ow_u64(&w, (uint64_t)klen);
    ow_puts(&w, "\r\n");
    ow_raw(&w, key, klen);
    ow_puts(&w, "\r\n");

    int want_close = 0;
    int want_shut = 0;
    noble_resp_on_close(NOBLE_OS_KV_LOOPBACK_CONN);
    size_t rlen = noble_resp_on_rx(
        NOBLE_OS_KV_LOOPBACK_CONN, req, w.len, rsp, 4096u, &want_close, &want_shut);
    noble_resp_on_close(NOBLE_OS_KV_LOOPBACK_CONN);

    if (rlen >= 2u && rsp[0] == (uint8_t)':') {
        return (rsp[1] == (uint8_t)'1') ? 1 : 0;
    }
    return -2;
}

#define SHELL_OP_PARSE_CMD 1LL

int noble_scheme_open(uint16_t caller_sip, const char *url, uint32_t req_rights) {
    if (url == NULL || (req_rights & ~NOBLE_CAP_RIGHT_ALL) != 0u) {
        return -1;
    }
    /* Parse `<scheme>:<path>` directly via Lean-proved `os_shell_parse_exec` (Slot 17). */
    size_t ulen = os_strlen(url);
    if (ulen == 0u || ulen > 250u) {
        return -2;
    }
    uint8_t pbuf[256];
    pbuf[0] = (uint8_t)'c';
    pbuf[1] = (uint8_t)' ';
    os_memcpy(pbuf + 2u, url, ulen);
    uint64_t pio[8];
    os_memset(pio, 0u, sizeof(pio));
    (void)noble_os_shell_parse_verified_rx(pbuf, (uint8_t *)pio, SHELL_OP_PARSE_CMD, (int64_t)(ulen + 2u));
    int64_t scheme = (int64_t)pio[3];
    uint64_t path_off = pio[4];
    if (scheme < 0LL || scheme >= (int64_t)NOBLE_OS_SCHEME_COUNT ||
        path_off < 2ULL || path_off > (uint64_t)(ulen + 2u)) {
        return -2; /* Unknown scheme */
    }
    const char *path = url + (size_t)(path_off - 2ULL);

    const noble_scheme_binding_t *bind = &g_schemes[scheme];
    if (!bind->active) {
        return -3;
    }

    /* Validate provider SIP's bound capability via Lean-proved `os_cap_arena_exec` (CHECK) */
    uint64_t cio[8];
    os_memset(cio, 0u, sizeof(cio));
    cio[0] = (uint64_t)bind->cap_slot;
    cio[1] = bind->cap_epoch;
    cio[2] = (uint64_t)scheme;
    cio[3] = (uint64_t)NOBLE_CAP_RIGHT_SCHEME_BIND;
    if (noble_os_cap_arena_verified_rx(g_cap_arena_buf, (uint8_t *)cio, CAP_OP_CHECK, 0LL) != 0LL) {
        return -4;
    }

    int fd = -1;
    for (int i = 0; i < (int)NOBLE_OS_MAX_FDS; i++) {
        if (!g_fds[i].active) {
            fd = i;
            break;
        }
    }
    if (fd < 0) {
        return -5;
    }

    g_fds[fd].active     = 1u;
    g_fds[fd].scheme     = (uint8_t)scheme;
    g_fds[fd].caller_sip = caller_sip;
    g_fds[fd].rights     = req_rights;
    size_t plen = os_strlen(path);
    if (plen >= sizeof(g_fds[fd].path)) {
        plen = sizeof(g_fds[fd].path) - 1u;
    }
    os_memcpy(g_fds[fd].path, path, plen);
    g_fds[fd].path[plen] = '\0';

    if (bind->provider_sip < NOBLE_OS_SIP_COUNT) {
        g_sips[bind->provider_sip].calls++;
    }
    return fd;
}

static size_t render_sys_info(uint8_t *out, size_t cap) {
    os_writer_t w;
    ow_init(&w, out, cap);
    ow_puts(&w, "os=NobleOS\nversion=0.1.0\narch=x86_64-pvh-ring0\ntransport=");
    ow_puts(&w, g_boot_info.transport_name ? g_boot_info.transport_name : "none");
    ow_puts(&w, "\nverified_kernels=");
    ow_u64(&w, (uint64_t)g_boot_info.verified_kernels_count);
    ow_puts(&w, "\nverified_exec_bytes=");
    ow_u64(&w, g_boot_info.verified_exec_bytes);
    ow_puts(&w, "\ncr0_wp=");
    ow_u64(&w, (uint64_t)g_boot_info.cr0_wp);
    ow_puts(&w, "\nefer_nxe=");
    ow_u64(&w, (uint64_t)g_boot_info.efer_nxe);
    ow_puts(&w, "\nidt_loaded=");
    ow_u64(&w, (uint64_t)g_idt_loaded);
    ow_puts(&w, "\nidt_entries=");
    ow_u64(&w, (uint64_t)g_idt_entries);
    ow_puts(&w, "\nexception_count=");
    ow_u64(&w, g_exception_count);
    ow_puts(&w, "\narena_disjoint_ok=");
    ow_u64(&w, (uint64_t)g_arena_disjoint_ok);
    ow_puts(&w, "\nscheme_registry_ok=");
    ow_u64(&w, (uint64_t)g_scheme_registry_ok);
    ow_puts(&w, "\nuptime_ms=");
    ow_u64(&w, noble_os_uptime_ms());
    ow_puts(&w, "\nrx_slot0_blake3=");
    ow_hex_bytes(&w, g_slot_hashes_copy[0], 32u);
    ow_puts(&w, "\nrx_slot8_blake3=");
    ow_hex_bytes(&w, g_slot_hashes_copy[8], 32u);
    ow_puts(&w, "\n");
    return w.len;
}

static size_t render_sys_mem(uint8_t *out, size_t cap) {
    os_writer_t w;
    ow_init(&w, out, cap);
    ow_puts(&w, "ID OWNER BASE       LEN        FLAGS LABEL\n");
    for (uint32_t i = 0u; i < g_arena_count; i++) {
        ow_u64(&w, (uint64_t)i);
        ow_puts(&w, "  sip");
        ow_u64(&w, (uint64_t)g_arenas[i].owner_sip);
        ow_puts(&w, "  ");
        ow_hex64(&w, g_arenas[i].base);
        ow_puts(&w, " ");
        ow_u64(&w, g_arenas[i].len);
        ow_puts(&w, " ");
        ow_arena_flags(&w, g_arenas[i].flags);
        ow_puts(&w, "   ");
        ow_puts(&w, g_arenas[i].label);
        ow_puts(&w, "\n");
    }
    ow_puts(&w, "arena_disjoint_ok=");
    ow_u64(&w, (uint64_t)g_arena_disjoint_ok);
    ow_puts(&w, " wx_enforced=1\n");
    return w.len;
}

static size_t render_proc_list(uint8_t *out, size_t cap) {
    os_writer_t w;
    ow_init(&w, out, cap);
    ow_puts(&w, "SIP NAME   SCHEME CAPS CALLS STATUS\n");
    for (uint32_t i = 0u; i < NOBLE_OS_SIP_COUNT; i++) {
        ow_u64(&w, (uint64_t)g_sips[i].sip_id);
        ow_puts(&w, "   ");
        ow_puts(&w, g_sips[i].name);
        size_t nlen = os_strlen(g_sips[i].name);
        for (size_t p = nlen; p < 7u; p++) {
            ow_putc(&w, ' ');
        }
        ow_puts(&w, g_sips[i].scheme_name);
        size_t slen = os_strlen(g_sips[i].scheme_name);
        for (size_t p = slen; p < 7u; p++) {
            ow_putc(&w, ' ');
        }
        ow_u64(&w, (uint64_t)g_sips[i].cap_count);
        ow_puts(&w, "    ");
        ow_u64(&w, g_sips[i].calls);
        ow_puts(&w, "     ");
        ow_puts(&w, g_sips[i].status);
        ow_puts(&w, "\n");
    }
    return w.len;
}

static size_t render_net_stats(uint8_t *out, size_t cap) {
    os_writer_t w;
    ow_init(&w, out, cap);

    uint8_t live_mac[6];
    os_memcpy(live_mac, g_boot_info.mac, 6u);
    uint64_t rx_frames = 0ULL, tx_frames = 0ULL, tcp_rx = 0ULL, tcp_tx = 0ULL;
    noble_net_get_live_stats(live_mac, &rx_frames, &tx_frames, &tcp_rx, &tcp_tx);

    noble_resp_stats_t rstats;
    os_memset(&rstats, 0u, sizeof(rstats));
    noble_resp_get_stats(&rstats);

    ow_puts(&w, "ip=");
    ow_puts(&w, g_boot_info.guest_ip_str ? g_boot_info.guest_ip_str : "172.16.2.54");
    ow_puts(&w, "\nmac=");
    ow_mac(&w, live_mac);
    ow_puts(&w, "\ntransport=");
    ow_puts(&w, g_boot_info.transport_name ? g_boot_info.transport_name : "none");
    ow_puts(&w, "\nnet_ready=");
    ow_u64(&w, (uint64_t)g_boot_info.net_ready);
    ow_puts(&w, "\nrx_frames=");
    ow_u64(&w, rx_frames);
    ow_puts(&w, "\ntx_frames=");
    ow_u64(&w, tx_frames);
    ow_puts(&w, "\ntcp_rx_bytes=");
    ow_u64(&w, tcp_rx);
    ow_puts(&w, "\ntcp_tx_bytes=");
    ow_u64(&w, tcp_tx);
    ow_puts(&w, "\nrx_consume=");
    ow_u64(&w, noble_net_get_virtio_consume_calls());
    ow_puts(&w, "\nrx_recycle=");
    ow_u64(&w, noble_net_get_virtio_recycle_calls());
    ow_puts(&w, "\ntx_submit=");
    ow_u64(&w, noble_net_get_virtio_tx_submit_calls());
    ow_puts(&w, "\ntx_reclaim=");
    ow_u64(&w, noble_net_get_virtio_tx_reclaim_calls());
    ow_puts(&w, "\ncksum=");
    ow_u64(&w, noble_net_get_cksum_calls());
    ow_puts(&w, "\ncmd_router=");
    ow_u64(&w, rstats.verified_cmd_router_calls);
    ow_puts(&w, "\nindex_calls=");
    ow_u64(&w, rstats.index_calls);
    ow_puts(&w, "\nfnv1a_calls=");
    ow_u64(&w, rstats.fnv1a_calls);
    ow_puts(&w, "\nmemeq_calls=");
    ow_u64(&w, rstats.memeq_calls);
    ow_puts(&w, "\nlive_keys=");
    ow_u64(&w, rstats.live_keys);
    ow_puts(&w, "\n");
    return w.len;
}

static size_t render_sys_rings(uint8_t *out, size_t cap) {
    noble_ipc_ring_stats_t rs;
    noble_ring_get_stats(&rs);
    os_writer_t w;
    ow_init(&w, out, cap);
    ow_puts(&w, "cap=");
    ow_u64(&w, (uint64_t)rs.cap);
    ow_puts(&w, " produced=");
    ow_u64(&w, rs.produced);
    ow_puts(&w, " consumed=");
    ow_u64(&w, rs.consumed);
    ow_puts(&w, " in_flight=");
    ow_u64(&w, (uint64_t)rs.in_flight);
    ow_puts(&w, " owner_conserved=");
    ow_u64(&w, (uint64_t)rs.owner_conserved);
    ow_puts(&w, "\n");
    return w.len;
}

static size_t render_blk_info(uint8_t *out, size_t cap) {
    noble_blk_stats_t bs;
    noble_blk_get_stats(&bs);
    os_writer_t w;
    ow_init(&w, out, cap);
    ow_puts(&w, "ready=");
    ow_u64(&w, (uint64_t)bs.ready);
    ow_puts(&w, " sectors=");
    ow_u64(&w, bs.sectors);
    ow_puts(&w, " capacity_kib=");
    ow_u64(&w, bs.sectors / 2ULL);
    ow_puts(&w, " reads=");
    ow_u64(&w, bs.reads);
    ow_puts(&w, " writes=");
    ow_u64(&w, bs.writes);
    ow_puts(&w, " errors=");
    ow_u64(&w, bs.errors);
    ow_puts(&w, "\n");
    return w.len;
}

static int64_t render_fs_list(uint8_t *out, size_t cap) {
    noble_fs_stats_t fst;
    noble_fs_get_stats(&fst);
    if (!fst.mounted) {
        return fst.corrupt ? NOBLE_FS_ERR_CORRUPT : NOBLE_FS_ERR_NOT_MOUNTED;
    }
    os_writer_t w;
    ow_init(&w, out, cap);
    ow_puts(&w, "NAME             BYTES    BLOCK    BLAKE3_16\n");
    noble_fs_dirent_info_t de;
    for (uint32_t i = 0u; i < NOBLE_CAFS_MAX_ENTRIES; i++) {
        if (noble_fs_get_entry(i, &de) != 1) {
            continue;
        }
        ow_raw(&w, de.name, (size_t)de.name_len);
        for (size_t p = (size_t)de.name_len; p < 17u; p++) {
            ow_putc(&w, ' ');
        }
        ow_u64(&w, de.byte_len);
        ow_puts(&w, "        ");
        ow_u64(&w, de.start_block);
        ow_puts(&w, "        ");
        ow_hex_bytes(&w, de.content_blake3, 8u);
        ow_puts(&w, "\n");
    }
    return (int64_t)w.len;
}

int64_t noble_scheme_read(int fd, uint8_t *out_buf, size_t cap) {
    if (fd < 0 || fd >= (int)NOBLE_OS_MAX_FDS || !g_fds[fd].active || out_buf == NULL) {
        return -1;
    }
    if ((g_fds[fd].rights & NOBLE_CAP_RIGHT_READ) == 0u) {
        return -2;
    }
    /* Zero-copy linear-ownership ring IPC handoff: caller SIP -> provider SIP */
    uint16_t caller_arena = sip_default_arena_id(g_fds[fd].caller_sip);
    if (noble_ring_produce(caller_arena, (uint32_t)cap) < 0) {
        return -9;
    }
    uint16_t rx_arena = 0u;
    uint32_t rx_len   = 0u;
    if (noble_ring_consume(&rx_arena, &rx_len) < 0) {
        return -9;
    }
    (void)rx_arena;
    (void)rx_len;

    const char *path = g_fds[fd].path;
    switch (g_fds[fd].scheme) {
        case NOBLE_SCHEME_TTY: {
            size_t n = 0u;
            uint8_t ch = 0u;
            while (n < cap && os_com1_try_getc(&ch)) {
                out_buf[n++] = ch;
            }
            return (int64_t)n;
        }
        case NOBLE_SCHEME_SYS:
            if (os_streq_n(path, os_strlen(path), "info")) {
                return (int64_t)render_sys_info(out_buf, cap);
            }
            if (os_streq_n(path, os_strlen(path), "mem")) {
                return (int64_t)render_sys_mem(out_buf, cap);
            }
            if (os_streq_n(path, os_strlen(path), "rings")) {
                return (int64_t)render_sys_rings(out_buf, cap);
            }
            return -3;
        case NOBLE_SCHEME_PROC:
            if (os_streq_n(path, os_strlen(path), "list")) {
                return (int64_t)render_proc_list(out_buf, cap);
            }
            return -3;
        case NOBLE_SCHEME_NET:
            if (os_streq_n(path, os_strlen(path), "stats")) {
                return (int64_t)render_net_stats(out_buf, cap);
            }
            return -3;
        case NOBLE_SCHEME_KV:
            return kv_scheme_read_via_resp(path, out_buf, cap);
        case NOBLE_SCHEME_BLK:
            if (os_streq_n(path, os_strlen(path), "info")) {
                return (int64_t)render_blk_info(out_buf, cap);
            }
            return -3;
        case NOBLE_SCHEME_FS:
            if (path[0] == '\0') {
                return render_fs_list(out_buf, cap);
            }
            {
                size_t flen = 0u;
                int64_t frc = noble_fs_read(path, g_sip_fsd_arena, sizeof(g_sip_fsd_arena), &flen, NULL);
                if (frc < 0) {
                    return frc;
                }
                size_t take = (flen > cap) ? cap : flen;
                if (take > 0u) {
                    os_memcpy(out_buf, g_sip_fsd_arena, take);
                }
                return (int64_t)take;
            }
        case NOBLE_SCHEME_EXEC:
            g_sips[7].calls++;
            if (path[0] == '\0' || os_streq_n(path, os_strlen(path), "list")) {
                return (int64_t)noble_exec_render_list(out_buf, cap);
            }
            if (os_streq_n(path, os_strlen(path), "registry")) {
                return (int64_t)noble_exec_render_registry(out_buf, cap);
            }
            return -3;
        case NOBLE_SCHEME_MESH:
            g_sips[8].calls++;
            return noble_mesh_scheme_read(path, g_fds[fd].rights, out_buf, cap);
        default:
            return -4;
    }
}

int64_t noble_scheme_write(int fd, const uint8_t *data, size_t len) {
    if (fd < 0 || fd >= (int)NOBLE_OS_MAX_FDS || !g_fds[fd].active || data == NULL) {
        return -1;
    }
    if ((g_fds[fd].rights & NOBLE_CAP_RIGHT_WRITE) == 0u) {
        return -2;
    }
    /* Zero-copy linear-ownership ring IPC handoff: caller SIP -> provider SIP */
    uint16_t caller_arena = sip_default_arena_id(g_fds[fd].caller_sip);
    if (noble_ring_produce(caller_arena, (uint32_t)len) < 0) {
        return -9;
    }
    uint16_t rx_arena = 0u;
    uint32_t rx_len   = 0u;
    if (noble_ring_consume(&rx_arena, &rx_len) < 0) {
        return -9;
    }
    (void)rx_arena;
    (void)rx_len;

    switch (g_fds[fd].scheme) {
        case NOBLE_SCHEME_TTY:
            os_com1_write(data, len);
            return (int64_t)len;
        case NOBLE_SCHEME_KV:
            return kv_scheme_write_via_resp(g_fds[fd].path, data, len);
        case NOBLE_SCHEME_FS:
            return noble_fs_write(g_fds[fd].path, data, len, NULL);
        case NOBLE_SCHEME_EXEC:
            g_sips[7].calls++;
            if (os_streq_n(g_fds[fd].path, os_strlen(g_fds[fd].path), "import")) {
                return (int64_t)noble_sip_import_snapshot(data, len);
            }
            return -3;
        case NOBLE_SCHEME_MESH:
            g_sips[8].calls++;
            return noble_mesh_scheme_write(g_fds[fd].path, g_fds[fd].rights, data, len);
        default:
            return -3;
    }
}

int noble_scheme_close(int fd) {
    if (fd < 0 || fd >= (int)NOBLE_OS_MAX_FDS || !g_fds[fd].active) {
        return -1;
    }
    g_fds[fd].active = 0u;
    return 0;
}

/* ============================================================================
 * Interactive Shell (`shd`, SIP 4) — Shared Across COM1 Serial & TCP Port 2323
 * ============================================================================ */
static void shell_cat_url(os_writer_t *w, const char *url) {
    int fd = noble_scheme_open(4u, url, NOBLE_CAP_RIGHT_READ);
    if (fd < 0) {
        ow_puts(w, "ERR cannot open ");
        ow_puts(w, url);
        ow_puts(w, "\n");
        return;
    }
    /* Read into `shd`'s disjoint 8 KiB arena (`g_sip_shd_arena[0..4096)`) */
    int64_t n = noble_scheme_read(fd, &g_sip_shd_arena[0], 4096u);
    (void)noble_scheme_close(fd);
    if (n < 0) {
        if (n == NOBLE_FS_ERR_CORRUPT) {
            ow_puts(w, "ERR_CAFS_CORRUPT\n");
        } else if ((url[0] == 'k' || url[0] == 'f') && n == -3) {
            ow_puts(w, "ERR not found\n");
        } else {
            ow_puts(w, "ERR read failed for ");
            ow_puts(w, url);
            ow_puts(w, "\n");
        }
        return;
    }
    ow_raw(w, &g_sip_shd_arena[0], (size_t)n);
    if (n > 0 && g_sip_shd_arena[n - 1] != (uint8_t)'\n') {
        ow_putc(w, '\n');
    }
}

static void os_split_arg_tail(
    const char *line,
    size_t line_len,
    size_t arg_off,
    size_t arg_len,
    const char **a1,
    size_t *a1_len,
    const char **rest,
    size_t *rest_len) {
    *a1 = NULL;
    *a1_len = 0u;
    *rest = NULL;
    *rest_len = 0u;
    if (arg_len == 0u || arg_off >= line_len) {
        return;
    }
    size_t p = arg_off;
    while (p < line_len && (uint8_t)line[p] > 0x20u) {
        p++;
    }
    *a1 = line + arg_off;
    *a1_len = p - arg_off;
    while (p < line_len && (line[p] == ' ' || line[p] == '\t')) {
        p++;
    }
    size_t end = line_len;
    while (end > p && (line[end - 1u] == '\r' || line[end - 1u] == '\n')) {
        end--;
    }
    if (end > p) {
        *rest = line + p;
        *rest_len = end - p;
    }
}

size_t noble_os_shell_exec_line(
    const char *line,
    size_t line_len,
    uint8_t *out_buf,
    size_t out_cap,
    int is_tcp,
    int *out_close,
    int *out_shutdown) {
    if (out_close != NULL) {
        *out_close = 0;
    }
    if (out_shutdown != NULL) {
        *out_shutdown = 0;
    }
    os_writer_t w;
    ow_init(&w, out_buf, out_cap);

    /* Tokenize & classify command directly via Lean-proved `os_shell_parse_exec` (Slot 17). */
    size_t plen = (line_len > 256u) ? 256u : line_len;
    uint8_t pbuf[256];
    if (plen > 0u) {
        os_memcpy(pbuf, line, plen);
    }
    uint64_t pio[8];
    os_memset(pio, 0u, sizeof(pio));
    int64_t cmd_id = noble_os_shell_parse_verified_rx(pbuf, (uint8_t *)pio, SHELL_OP_PARSE_CMD, (int64_t)plen);
    if (cmd_id == 0LL) {
        return 0u;
    }

    const char *a1 = NULL;
    size_t      a1_len = 0u;
    const char *rest = NULL;
    size_t      rest_len = 0u;
    os_split_arg_tail(line, line_len, (size_t)pio[1], (size_t)pio[2], &a1, &a1_len, &rest, &rest_len);

    g_sips[4].calls++;

    switch (cmd_id) {
    case 1: /* help */
        ow_puts(&w,
            "NobleOS 0.1.0 commands:\n"
            "  help                  - show commands and schemes\n"
            "  uname                 - print OS & PCC kernel banner\n"
            "  ps                    - list Ring-0 SIPs (cat proc:list)\n"
            "  schemes               - list registered Redox-style schemes\n"
            "  mem                   - list hardware W^X regions & SIP arenas (cat sys:mem)\n"
            "  caps                  - list active generational capability handles\n"
            "  cat <scheme:path>     - read scheme (sys:info, sys:mem, sys:rings, proc:list, net:stats, blk:info, kv:<k>, fs:<f>)\n"
            "  ls                    - list active content-addressed fs: files\n"
            "  write <name> <text>   - write & BLAKE3-hash file to persistent fs: disk\n"
            "  mkfs                  - format attached VirtIO-blk disk with NOBLCAFS\n"
            "  set <key> <val>       - store key=val via kv: scheme (PCC-verified RESP2/KV)\n"
            "  get <key>             - fetch key via kv: scheme (PCC-verified RESP2/KV)\n"
            "  del <key>             - delete key via kv: scheme\n"
            "  verify                - show in-guest RX BLAKE3 hashes & hardware invariants\n"
            "  uptime                - show monotonic hardware RDTSC uptime_ms and tsc\n"
            "  spawn <n> <k> [init]  - admit dynamic SIP bound to verified kernel (fnv1a|cksum|router|bytes_eq|blake3)\n"
            "  step <n> [arg]        - run one bounded step of dynamic SIP over its 4 KiB World arena\n"
            "  hotswap <n> <k> <caps>- live code swap under contract subsumption c_new <= c_old\n"
            "  freeze <n> | sips     - freeze SIP / list dynamic SIPs (cat exec:list, exec:registry)\n"
            "  registry              - list hardware-RX verified PCC service registry\n"
            "  mesh ping <ip>        - UDP 4242 mesh ping (also: kv-get kv-set fs-read fs-write delegate)\n"
            "  mesh migrate <n> <ip> - live SIP migration (World arena + code BLAKE3) to peer node\n"
            "  shutdown | halt       - cleanly power off the VM\n"
            "Schemes: tty: sys: net: kv: proc: blk: fs: exec: mesh:\n");
        return w.len;

    case 2: /* ps */
        shell_cat_url(&w, "proc:list");
        return w.len;

    case 3: /* schemes */
        ow_puts(&w, "SCHEME PROVIDER_SIP CAP_SLOT RIGHTS\n");
        for (uint32_t i = 0u; i < NOBLE_OS_SCHEME_COUNT; i++) {
            const noble_scheme_binding_t *sb = &g_schemes[i];
            if (!sb->active) {
                continue;
            }
            ow_puts(&w, sb->name);
            size_t slen = os_strlen(sb->name);
            for (size_t p = slen; p < 7u; p++) {
                ow_putc(&w, ' ');
            }
            ow_u64(&w, (uint64_t)sb->provider_sip);
            ow_puts(&w, " (");
            ow_puts(&w, g_sips[sb->provider_sip].name);
            ow_puts(&w, ")");
            size_t nlen = os_strlen(g_sips[sb->provider_sip].name);
            for (size_t p = nlen; p < 7u; p++) {
                ow_putc(&w, ' ');
            }
            ow_u64(&w, (uint64_t)sb->cap_slot);
            ow_puts(&w, "        ");
            ow_cap_rights(&w, (uint32_t)os_rd_u64(g_cap_arena_buf + 64u + (size_t)sb->cap_slot * 32u + 16u));
            ow_puts(&w, "\n");
        }
        return w.len;

    case 4: /* mem */
        shell_cat_url(&w, "sys:mem");
        return w.len;

    case 5: /* ls */
        shell_cat_url(&w, "fs:");
        return w.len;

    case 6: { /* cat */
        if (a1_len == 0u || a1_len >= 128u) {
            ow_puts(&w, "ERR usage: cat <scheme:path>\n");
            return w.len;
        }
        char url[128];
        os_memcpy(url, a1, a1_len);
        url[a1_len] = '\0';
        shell_cat_url(&w, url);
        return w.len;
    }

    case 7: { /* write */
        if (a1_len == 0u || rest_len == 0u || a1_len > NOBLE_CAFS_MAX_NAME_LEN) {
            ow_puts(&w, "ERR usage: write <name> <content>\n");
            return w.len;
        }
        char url[128];
        url[0] = 'f'; url[1] = 's'; url[2] = ':';
        os_memcpy(url + 3u, a1, a1_len);
        url[3u + a1_len] = '\0';
        int fd = noble_scheme_open(4u, url, NOBLE_CAP_RIGHT_WRITE);
        if (fd < 0) {
            ow_puts(&w, "ERR cannot open fs: scheme\n");
            return w.len;
        }
        int64_t wn = noble_scheme_write(fd, (const uint8_t *)rest, rest_len);
        (void)noble_scheme_close(fd);
        if (wn < 0) {
            ow_puts(&w, "ERR fs write failed\n");
        } else {
            uint8_t b3[32];
            noble_fs_get_last_write_blake3(b3);
            ow_puts(&w, "OK ");
            ow_raw(&w, a1, a1_len);
            ow_putc(&w, ' ');
            ow_u64(&w, (uint64_t)wn);
            ow_puts(&w, "B blake3=");
            ow_hex_bytes(&w, b3, 32u);
            ow_putc(&w, '\n');
        }
        return w.len;
    }

    case 8: { /* mkfs */
        g_sips[6].calls++;
        int mrc = noble_fs_mkfs();
        if (mrc != 0) {
            ow_puts(&w, "ERR mkfs failed\n");
        } else {
            g_sips[6].status = "running";
            noble_fs_stats_t fst;
            noble_fs_get_stats(&fst);
            ow_puts(&w, "OK mkfs total_blocks=");
            ow_u64(&w, fst.total_blocks);
            ow_puts(&w, " data_start=16\n");
        }
        return w.len;
    }

    case 9: { /* get */
        if (a1_len == 0u || a1_len >= 120u) {
            ow_puts(&w, "ERR usage: get <key>\n");
            return w.len;
        }
        char url[128];
        url[0] = 'k'; url[1] = 'v'; url[2] = ':';
        os_memcpy(url + 3u, a1, a1_len);
        url[3u + a1_len] = '\0';
        shell_cat_url(&w, url);
        return w.len;
    }

    case 10: { /* set */
        if (a1_len == 0u || rest_len == 0u || a1_len >= 120u) {
            ow_puts(&w, "ERR usage: set <key> <val>\n");
            return w.len;
        }
        char url[128];
        url[0] = 'k'; url[1] = 'v'; url[2] = ':';
        os_memcpy(url + 3u, a1, a1_len);
        url[3u + a1_len] = '\0';
        int fd = noble_scheme_open(4u, url, NOBLE_CAP_RIGHT_WRITE);
        if (fd < 0) {
            ow_puts(&w, "ERR cannot open kv: scheme\n");
            return w.len;
        }
        int64_t wn = noble_scheme_write(fd, (const uint8_t *)rest, rest_len);
        (void)noble_scheme_close(fd);
        if (wn < 0) {
            ow_puts(&w, "ERR kv write failed\n");
        } else {
            ow_puts(&w, "OK\n");
        }
        return w.len;
    }

    case 11: { /* del */
        if (a1_len == 0u || a1_len >= 120u) {
            ow_puts(&w, "ERR usage: del <key>\n");
            return w.len;
        }
        char key[128];
        os_memcpy(key, a1, a1_len);
        key[a1_len] = '\0';
        g_sips[3].calls++;
        int64_t drc = kv_scheme_del_via_resp(key);
        if (drc < 0) {
            ow_puts(&w, "ERR del failed\n");
        } else {
            ow_u64(&w, (uint64_t)drc);
            ow_putc(&w, '\n');
        }
        return w.len;
    }

    case 12: /* spawn */
    case 13: /* step */
    case 14: /* hotswap */
    case 15: { /* mesh */
        int mesh_handled = 0;
        size_t mlen = noble_mesh_shell_exec(line, line_len, out_buf, out_cap, &mesh_handled);
        if (mesh_handled) {
            g_sips[(cmd_id == 15LL) ? 8u : 7u].calls++;
            return mlen;
        }
        break;
    }

    case 16: /* shutdown */
        ow_puts(&w, "NobleOS shutting down...\n");
        if (out_shutdown != NULL) {
            *out_shutdown = 1;
        }
        return w.len;

    default:
        break;
    }

    /* Secondary commands not in the 16-verb core table (`uname`, `caps`, `verify`, `uptime`,
     * `halt`, `exit`, `quit`, `freeze`, `sips`, `registry`). */
    size_t vs = 0u;
    while (vs < line_len && (uint8_t)line[vs] <= 0x20u) {
        vs++;
    }
    size_t ve = vs;
    while (ve < line_len && (uint8_t)line[ve] > 0x20u) {
        ve++;
    }
    const char *verb = line + vs;
    size_t vlen = ve - vs;

    if (os_streq_n(verb, vlen, "uname")) {
        ow_puts(&w, "NobleOS 0.1.0 x86_64 PVH Ring-0 PCC-SIP (18 verified kernels, 9 SIPs, 9 Lean-proved Noble SSA OS engines)\n");
        return w.len;
    }

    if (os_streq_n(verb, vlen, "caps")) {
        ow_puts(&w, "SLOT GEN OWNER ARENA RIGHTS\n");
        for (uint32_t i = 0u; i < NOBLE_OS_MAX_CAPS; i++) {
            const uint8_t *slot_p = g_cap_arena_buf + 64u + (size_t)i * 32u;
            if (os_rd_u64(slot_p + 0u) == 0ULL) {
                continue;
            }
            ow_u64(&w, (uint64_t)i);
            ow_puts(&w, "    ");
            ow_u64(&w, os_rd_u64(slot_p + 24u));
            ow_puts(&w, "   sip");
            ow_u64(&w, (uint64_t)g_cap_owner_sip[i]);
            ow_puts(&w, "  ");
            ow_u64(&w, (uint64_t)g_cap_arena_id[i]);
            ow_puts(&w, "     ");
            ow_cap_rights(&w, (uint32_t)os_rd_u64(slot_p + 16u));
            ow_puts(&w, "\n");
        }
        return w.len;
    }

    if (os_streq_n(verb, vlen, "verify")) {
        static const char *const k_slot_names[NOBLE_OS_VERIFIED_SLOTS] = {
            "resp_index_lf_avx512",
            "fnv1a_hash_u8",
            "bytes_eq_avx512",
            "rfc1071_cksum_u8",
            "virtio_rx_consume_validate",
            "virtio_rx_recycle_avail",
            "virtio_tx_reclaim_used",
            "virtio_tx_submit_avail",
            "resp_cmd_router",
            "os_cap_arena_exec",
            "os_linear_ring_exec",
            "os_cafs_engine_exec",
            "os_sip_exec_step",
            "os_mesh_proto_exec",
            "os_net_frame_exec",
            "os_kv_engine_exec",
            "os_virtio_blk_ring_exec",
            "os_shell_parse_exec"
        };
        ow_puts(&w, "verified_slots=18/18 verified_exec_bytes=");
        ow_u64(&w, g_boot_info.verified_exec_bytes);
        ow_puts(&w, " idt_entries=");
        ow_u64(&w, (uint64_t)g_idt_entries);
        ow_puts(&w, " arena_disjoint_ok=");
        ow_u64(&w, (uint64_t)g_arena_disjoint_ok);
        ow_puts(&w, " cr0_wp=");
        ow_u64(&w, (uint64_t)g_boot_info.cr0_wp);
        ow_puts(&w, " efer_nxe=");
        ow_u64(&w, (uint64_t)g_boot_info.efer_nxe);
        ow_puts(&w, "\n");
        for (uint32_t si = 0u; si < NOBLE_OS_VERIFIED_SLOTS; si++) {
            ow_puts(&w, "slot[");
            ow_u64(&w, (uint64_t)si);
            ow_puts(&w, "] ");
            ow_puts(&w, k_slot_names[si]);
            ow_puts(&w, " blake3=");
            ow_hex_bytes(&w, g_slot_hashes_copy[si], 32u);
            ow_puts(&w, "\n");
        }
        return w.len;
    }

    if (os_streq_n(verb, vlen, "uptime")) {
        ow_puts(&w, "uptime_ms=");
        ow_u64(&w, noble_os_uptime_ms());
        ow_puts(&w, " tsc=");
        ow_u64(&w, noble_os_tsc_now());
        ow_puts(&w, " tsc_khz=");
        ow_u64(&w, noble_os_tsc_khz());
        ow_puts(&w, "\n");
        return w.len;
    }

    if (os_streq_n(verb, vlen, "halt")) {
        ow_puts(&w, "NobleOS shutting down...\n");
        if (out_shutdown != NULL) {
            *out_shutdown = 1;
        }
        return w.len;
    }

    if (os_streq_n(verb, vlen, "exit") || os_streq_n(verb, vlen, "quit")) {
        if (is_tcp) {
            ow_puts(&w, "bye\n");
            if (out_close != NULL) {
                *out_close = 1;
            }
        } else {
            ow_puts(&w, "Use 'shutdown' or 'halt' to power off the VM.\n");
        }
        return w.len;
    }

    {
        int mesh_handled = 0;
        size_t mlen = noble_mesh_shell_exec(line, line_len, out_buf, out_cap, &mesh_handled);
        if (mesh_handled) {
            g_sips[7].calls++;
            return mlen;
        }
    }

    ow_puts(&w, "ERR unknown command: ");
    ow_raw(&w, verb, vlen);
    ow_puts(&w, " (try 'help')\n");
    return w.len;
}

/* ============================================================================
 * Non-Blocking COM1 Serial Shell Poller (ttyd SIP 1 -> shd SIP 4)
 * ============================================================================ */
static char   g_serial_line[512];
static size_t g_serial_len = 0u;
static int    g_serial_prev_cr = 0;

int noble_os_poll_serial(void) {
    int did_work = 0;
    uint8_t ch = 0u;
    for (uint32_t budget = 0u; budget < 64u; budget++) {
        if (!os_com1_try_getc(&ch)) {
            break;
        }
        did_work = 1;
        g_sips[1].calls++;

        if (ch == (uint8_t)'\n' && g_serial_prev_cr) {
            g_serial_prev_cr = 0;
            continue;
        }
        g_serial_prev_cr = (ch == (uint8_t)'\r') ? 1 : 0;

        if (ch == (uint8_t)'\r' || ch == (uint8_t)'\n') {
            os_com1_putc('\n');
            int want_close = 0;
            int want_shutdown = 0;
            uint8_t *out = &g_sip_shd_arena[4096];
            size_t out_len = noble_os_shell_exec_line(
                g_serial_line, g_serial_len, out, 4096u, 0, &want_close, &want_shutdown);
            g_serial_len = 0u;
            if (out_len > 0u) {
                os_com1_write(out, out_len);
            }
            if (want_shutdown) {
                os_com1_flush();
                return 3; /* did_work | shutdown_requested */
            }
            os_com1_puts("noble> ");
            os_com1_flush();
            return 1;
        }

        if (ch == 0x08u || ch == 0x7Fu) {
            if (g_serial_len > 0u) {
                g_serial_len--;
                os_com1_puts("\b \b");
            }
            continue;
        }

        if (ch >= 0x20u && ch < 0x7Fu && g_serial_len + 1u < sizeof(g_serial_line)) {
            g_serial_line[g_serial_len++] = (char)ch;
            os_com1_putc((char)ch);
        }
    }
    return did_work;
}

/* ============================================================================
 * TCP Port 2323 Shell Transport (`unikernel_net.c` -> `shd`)
 * ============================================================================ */
static char   g_tcp_lines[NOBLE_TCP_MAX_CONNS][512];
static size_t g_tcp_line_lens[NOBLE_TCP_MAX_CONNS];

size_t noble_os_tcp_shell_on_open(uint32_t conn_id, uint8_t *tx_buf, size_t tx_cap) {
    if (conn_id < NOBLE_TCP_MAX_CONNS) {
        g_tcp_line_lens[conn_id] = 0u;
    }
    static const char k_prompt[] = "noble> ";
    size_t plen = sizeof(k_prompt) - 1u;
    if (tx_buf == NULL || tx_cap < plen) {
        return 0u;
    }
    os_memcpy(tx_buf, k_prompt, plen);
    return plen;
}

void noble_os_tcp_shell_on_close(uint32_t conn_id) {
    if (conn_id < NOBLE_TCP_MAX_CONNS) {
        g_tcp_line_lens[conn_id] = 0u;
    }
}

size_t noble_os_tcp_shell_on_rx(
    uint32_t conn_id,
    const uint8_t *rx_buf,
    size_t rx_len,
    uint8_t *tx_buf,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown) {
    if (out_close != NULL) {
        *out_close = 0;
    }
    if (out_shutdown != NULL) {
        *out_shutdown = 0;
    }
    if (conn_id >= NOBLE_TCP_MAX_CONNS || rx_buf == NULL || tx_buf == NULL) {
        return 0u;
    }
    g_sips[2].calls++;

    os_writer_t w;
    ow_init(&w, tx_buf, tx_cap);

    char *lbuf = g_tcp_lines[conn_id];
    size_t llen = g_tcp_line_lens[conn_id];

    for (size_t i = 0u; i < rx_len; i++) {
        uint8_t ch = rx_buf[i];
        if (ch == (uint8_t)'\r') {
            continue;
        }
        if (ch == (uint8_t)'\n') {
            int want_close = 0;
            int want_shutdown = 0;
            uint8_t *tmp = &g_sip_shd_arena[4096];
            size_t olen = noble_os_shell_exec_line(
                lbuf, llen, tmp, 4096u, 1, &want_close, &want_shutdown);
            llen = 0u;
            if (olen > 0u) {
                ow_raw(&w, tmp, olen);
            }
            if (want_shutdown) {
                if (out_shutdown != NULL) {
                    *out_shutdown = 1;
                }
                break;
            }
            if (want_close) {
                if (out_close != NULL) {
                    *out_close = 1;
                }
                break;
            }
            ow_puts(&w, "noble> ");
            continue;
        }
        if (ch >= 0x20u && ch < 0x7Fu && llen + 1u < 512u) {
            lbuf[llen++] = (char)ch;
        }
    }

    g_tcp_line_lens[conn_id] = llen;
    return w.len;
}

/* ============================================================================
 * Top-Level Noble OS Microkernel Boot Initializer
 * ============================================================================ */
void noble_os_init(const noble_os_boot_info_t *info) {
    os_memset(&g_boot_info, 0u, sizeof(g_boot_info));
    os_memset(g_slot_hashes_copy, 0u, sizeof(g_slot_hashes_copy));
    os_memset(g_fds, 0u, sizeof(g_fds));
    os_memset(g_tcp_line_lens, 0u, sizeof(g_tcp_line_lens));
    g_serial_len = 0u;
    g_serial_prev_cr = 0;

    if (info != NULL) {
        os_memcpy(&g_boot_info, info, sizeof(g_boot_info));
        for (uint32_t i = 0u; i < NOBLE_OS_VERIFIED_SLOTS; i++) {
            if (info->slot_hashes[i] != NULL) {
                os_memcpy(g_slot_hashes_copy[i], info->slot_hashes[i], 32u);
            }
        }
    }

    /* 1. Install real 256-entry 64-bit IDT and execute `lidt` */
    noble_os_idt_init();

    /* 2. Calibrate monotonic hardware RDTSC timer */
    noble_os_timer_init();

    /* 3. Initialize Zero-Copy Linear-Ownership Ring Scheme Bus */
    noble_ring_init();

    /* 4. OS-3/OS-4: verified PCC service registry, dynamic SIP pool & UDP 4242 mesh binding */
    {
        noble_mesh_init_t mi;
        os_memset(&mi, 0u, sizeof(mi));
        for (uint32_t i = 0u; i < NOBLE_EXEC_REGISTRY_SLOTS; i++) {
            mi.slot_rx_ptrs[i] = g_boot_info.slot_rx_ptrs[i];
            mi.slot_rx_lens[i] = g_boot_info.slot_rx_lens[i];
            mi.slot_hashes[i]  = (info != NULL && info->slot_hashes[i] != NULL) ? g_slot_hashes_copy[i] : NULL;
        }
        mi.text_blake3_fn = g_boot_info.text_blake3_fn;
        mi.guest_ip_be    = g_boot_info.guest_ip_be;
        mi.os_sip_count   = NOBLE_OS_SIP_COUNT;
        noble_mesh_init(&mi);
    }

    /* 5. Build 9 SIPs, 12 disjoint 4 KiB W^X arenas, generational cap table & 9 schemes */
    init_sips_arenas_caps_schemes();

    noble_blk_stats_t bst;
    noble_fs_stats_t fst;
    noble_blk_get_stats(&bst);
    noble_fs_get_stats(&fst);

    /* 6. Emit structured `noble_os_ready` JSON boot banner + initial `noble> ` prompt */
    uint8_t *banner = &g_sip_ttyd_arena[0];
    os_writer_t w;
    ow_init(&w, banner, sizeof(g_sip_ttyd_arena));
    ow_puts(&w, "\n{\"event\":\"noble_os_ready\",\"os\":\"NobleOS\",\"version\":\"0.1.0\",\"idt_entries\":");
    ow_u64(&w, (uint64_t)g_idt_entries);
    ow_puts(&w, ",\"sips\":");
    ow_u64(&w, (uint64_t)NOBLE_OS_SIP_COUNT);
    ow_puts(&w, ",\"schemes\":[\"tty\",\"sys\",\"net\",\"kv\",\"proc\",\"blk\",\"fs\",\"exec\",\"mesh\"],\"verified_kernels\":");
    ow_u64(&w, (uint64_t)g_boot_info.verified_kernels_count);
    ow_puts(&w, ",\"verified_exec_bytes\":");
    ow_u64(&w, g_boot_info.verified_exec_bytes);
    ow_puts(&w, ",\"noble_os_pcc_engines\":[\"os_cap_arena\",\"os_linear_ring\",\"os_cafs_engine\",\"os_sip_exec\",\"os_mesh_proto\",\"os_net_frame\",\"os_kv_engine\",\"os_virtio_blk_ring\",\"os_shell_parse\"]");
    ow_puts(&w, ",\"arena_disjoint_ok\":");
    ow_u64(&w, (uint64_t)g_arena_disjoint_ok);
    ow_puts(&w, ",\"shell_tcp_port\":");
    ow_u64(&w, (uint64_t)NOBLE_OS_SHELL_TCP_PORT);
    ow_puts(&w, ",\"resp_tcp_port\":");
    ow_u64(&w, (uint64_t)NOBLE_OS_RESP_TCP_PORT);
    ow_puts(&w, ",\"mesh_udp_port\":");
    ow_u64(&w, (uint64_t)NOBLE_MESH_UDP_PORT);
    ow_puts(&w, ",\"guest_ip\":\"");
    ow_puts(&w, g_boot_info.guest_ip_str ? g_boot_info.guest_ip_str : "none");
    ow_puts(&w, "\",\"exec_pool\":");
    ow_u64(&w, (uint64_t)NOBLE_EXEC_MAX_SIPS);
    ow_puts(&w, ",\"net_ready\":");
    ow_puts(&w, g_boot_info.net_ready ? "true" : "false");
    ow_puts(&w, ",\"blk_ready\":");
    ow_puts(&w, bst.ready ? "true" : "false");
    ow_puts(&w, ",\"blk_sectors\":");
    ow_u64(&w, bst.sectors);
    ow_puts(&w, ",\"fs_mounted\":");
    ow_puts(&w, fst.mounted ? "true" : "false");
    ow_puts(&w, ",\"fs_files\":");
    ow_u64(&w, (uint64_t)fst.entry_count);
    ow_puts(&w, ",\"transport\":\"");
    ow_puts(&w, g_boot_info.transport_name ? g_boot_info.transport_name : "none");
    ow_puts(&w, "\"}\nnoble> ");
    os_com1_write(banner, w.len);
    os_com1_flush();
}

/* ============================================================================
 * PVH Ethernet II / ARP / IPv4 / TCP Frame Parser & TX Header Builder
 * (Compiled out via `#ifdef NOBLE_VERIFIED_PVH_NET_FRAME` at equal `-O2`!)
 * ============================================================================ */
#ifdef NOBLE_VERIFIED_PVH_NET_FRAME
#define PVH_NET_OP_PARSE_RX        1LL
#define PVH_NET_OP_BUILD_ARP_REPLY 2LL
#define PVH_NET_OP_BUILD_TCP_IPV4  3LL

static noble_pvh_net_frame_fn g_pvh_net_frame_fn = NULL;
static uint64_t               g_pvh_net_frame_calls = 0ULL;

void noble_os_register_pvh_net_frame(noble_pvh_net_frame_fn fn) {
    g_pvh_net_frame_fn = fn;
    g_pvh_net_frame_calls = 0ULL;
}

uint64_t noble_os_get_pvh_net_frame_calls(void) {
    return g_pvh_net_frame_calls;
}

int64_t noble_os_pvh_parse_rx_frame(
    uint8_t *pkt,
    size_t frame_len,
    noble_pvh_rx_frame_info_t *out) {
    if (g_pvh_net_frame_fn == NULL || pkt == NULL || out == NULL) {
        return -1LL;
    }
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    int64_t rc = g_pvh_net_frame_fn(pkt, (uint8_t *)io, PVH_NET_OP_PARSE_RX, (int64_t)frame_len);
    g_pvh_net_frame_calls++;
    if (rc <= 0LL) {
        return -1LL;
    }
    os_memset(out, 0u, sizeof(*out));
    out->kind   = io[0];
    out->src_ip = (uint32_t)io[1];
    out->dst_ip = (uint32_t)io[2];
    if (rc == 1LL) {
        out->flags_or_oper = (uint16_t)io[3];
        out->sender_mac48  = io[4];
        out->payload_off   = (uint32_t)io[5];
        out->payload_len   = (uint32_t)io[6];
    } else {
        out->src_port      = (uint16_t)(io[3] >> 16);
        out->dst_port      = (uint16_t)(io[3] & 0xFFFFu);
        out->tcp_seq       = (uint32_t)io[4];
        out->tcp_ack       = (uint32_t)io[5];
        out->payload_off   = (uint32_t)(io[6] >> 32);
        out->payload_len   = (uint32_t)(io[6] & 0xFFFFFFFFu);
        out->flags_or_oper = (uint16_t)((io[7] >> 16) & 0xFFu);
        out->tcp_win       = (uint16_t)(io[7] & 0xFFFFu);
    }
    return rc;
}

int64_t noble_os_pvh_build_arp_reply(
    uint8_t *pkt,
    const noble_pvh_arp_reply_req_t *req) {
    if (g_pvh_net_frame_fn == NULL || pkt == NULL || req == NULL) {
        return -1LL;
    }
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = req->our_mac48;
    io[1] = (uint64_t)req->our_ip_be;
    io[2] = req->peer_mac48;
    io[3] = (uint64_t)req->peer_ip_be;
    int64_t rc = g_pvh_net_frame_fn(pkt, (uint8_t *)io, PVH_NET_OP_BUILD_ARP_REPLY, 0LL);
    g_pvh_net_frame_calls++;
    return rc;
}

int64_t noble_os_pvh_build_tcp_ipv4_hdr(
    uint8_t *pkt,
    const noble_pvh_tcp_hdr_req_t *req,
    size_t payload_len) {
    if (g_pvh_net_frame_fn == NULL || pkt == NULL || req == NULL) {
        return -1LL;
    }
    uint64_t io[8];
    os_memset(io, 0u, sizeof(io));
    io[0] = req->dst_mac48;
    io[1] = req->src_mac48;
    io[2] = ((uint64_t)req->src_ip_be << 32) | (uint64_t)req->dst_ip_be;
    io[3] = ((uint64_t)req->src_port << 16) | (uint64_t)req->dst_port;
    io[4] = ((uint64_t)req->seq << 32) | (uint64_t)req->ack;
    io[5] = ((uint64_t)req->ip_id << 32) | ((uint64_t)req->flags << 16) | (uint64_t)req->win;
    io[6] = ((uint64_t)(req->include_mss ? 1u : 0u) << 16) | (uint64_t)req->adv_mss;
    int64_t rc = g_pvh_net_frame_fn(
        pkt, (uint8_t *)io, PVH_NET_OP_BUILD_TCP_IPV4, (int64_t)payload_len);
    g_pvh_net_frame_calls++;
    return rc;
}
#else
static uint16_t pvh_rd_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static uint32_t pvh_rd_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24)
         | ((uint32_t)p[1] << 16)
         | ((uint32_t)p[2] << 8)
         | (uint32_t)p[3];
}

static void pvh_wr_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v >> 8);
    p[1] = (uint8_t)(v & 0xFFu);
}

static void pvh_wr_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)(v & 0xFFu);
}

static void pvh_wr_mac48(uint8_t *p, uint64_t mac48) {
    pvh_wr_be32(p, (uint32_t)(mac48 >> 16));
    pvh_wr_be16(p + 4u, (uint16_t)(mac48 & 0xFFFFu));
}

int64_t noble_os_pvh_parse_rx_frame(
    uint8_t *pkt,
    size_t frame_len,
    noble_pvh_rx_frame_info_t *out) {
    if (pkt == NULL || out == NULL || frame_len < 14u || frame_len > 1518u) {
        return -1LL;
    }
    uint16_t et = pvh_rd_be16(pkt + 12u);
    if (et == 0x0806u) {
        if (frame_len < 42u) {
            return -1LL;
        }
        uint16_t htype = pvh_rd_be16(pkt + 14u);
        uint16_t ptype = pvh_rd_be16(pkt + 16u);
        uint8_t  hlen  = pkt[18];
        uint8_t  plen  = pkt[19];
        uint16_t oper  = pvh_rd_be16(pkt + 20u);
        if (htype != 1u || ptype != 0x0800u || hlen != 6u || plen != 4u ||
            (oper != 1u && oper != 2u)) {
            return -1LL;
        }
        os_memset(out, 0u, sizeof(*out));
        out->kind          = 1ULL;
        out->src_ip        = pvh_rd_be32(pkt + 28u);
        out->dst_ip        = pvh_rd_be32(pkt + 38u);
        out->flags_or_oper = oper;
        out->sender_mac48  = ((uint64_t)pvh_rd_be32(pkt + 22u) << 16)
                           | (uint64_t)pvh_rd_be16(pkt + 26u);
        out->payload_off   = 14u;
        out->payload_len   = 28u;
        return 1LL;
    }
    if (et == 0x0800u) {
        if (frame_len < 34u || pkt[14] != 0x45u || pkt[23] != 6u) {
            return -1LL;
        }
        uint16_t ip_tot = pvh_rd_be16(pkt + 16u);
        if (ip_tot < 40u || (size_t)ip_tot + 14u > frame_len) {
            return -1LL;
        }
        uint32_t l4_avail = (uint32_t)ip_tot - 20u;
        uint32_t tcp_hl   = (uint32_t)(pkt[46] >> 4) * 4u;
        if (tcp_hl < 20u || tcp_hl > l4_avail) {
            return -1LL;
        }
        os_memset(out, 0u, sizeof(*out));
        out->kind          = 2ULL;
        out->src_ip        = pvh_rd_be32(pkt + 26u);
        out->dst_ip        = pvh_rd_be32(pkt + 30u);
        out->src_port      = pvh_rd_be16(pkt + 34u);
        out->dst_port      = pvh_rd_be16(pkt + 36u);
        out->tcp_seq       = pvh_rd_be32(pkt + 38u);
        out->tcp_ack       = pvh_rd_be32(pkt + 42u);
        out->payload_off   = 34u + tcp_hl;
        out->payload_len   = l4_avail - tcp_hl;
        out->flags_or_oper = (uint16_t)pkt[47];
        out->tcp_win       = pvh_rd_be16(pkt + 48u);
        return 2LL;
    }
    return -1LL;
}

int64_t noble_os_pvh_build_arp_reply(
    uint8_t *pkt,
    const noble_pvh_arp_reply_req_t *req) {
    if (pkt == NULL || req == NULL) {
        return -1LL;
    }
    pvh_wr_mac48(pkt + 0u, req->peer_mac48);
    pvh_wr_mac48(pkt + 6u, req->our_mac48);
    pvh_wr_be16(pkt + 12u, 0x0806u);
    pvh_wr_be16(pkt + 14u, 1u);
    pvh_wr_be16(pkt + 16u, 0x0800u);
    pkt[18] = 6u;
    pkt[19] = 4u;
    pvh_wr_be16(pkt + 20u, 2u);
    pvh_wr_mac48(pkt + 22u, req->our_mac48);
    pvh_wr_be32(pkt + 28u, req->our_ip_be);
    pvh_wr_mac48(pkt + 32u, req->peer_mac48);
    pvh_wr_be32(pkt + 38u, req->peer_ip_be);
    return 42LL;
}

int64_t noble_os_pvh_build_tcp_ipv4_hdr(
    uint8_t *pkt,
    const noble_pvh_tcp_hdr_req_t *req,
    size_t payload_len) {
    if (pkt == NULL || req == NULL) {
        return -1LL;
    }
    size_t tcp_hl  = req->include_mss ? 24u : 20u;
    size_t max_pay = req->include_mss ? 1456u : 1460u;
    if (payload_len > max_pay) {
        return -1LL;
    }
    size_t ip_tot = 20u + tcp_hl + payload_len;
    pvh_wr_mac48(pkt + 0u, req->dst_mac48);
    pvh_wr_mac48(pkt + 6u, req->src_mac48);
    pvh_wr_be16(pkt + 12u, 0x0800u);
    pkt[14] = 0x45u;
    pkt[15] = 0x00u;
    pvh_wr_be16(pkt + 16u, (uint16_t)ip_tot);
    pvh_wr_be16(pkt + 18u, req->ip_id);
    pvh_wr_be16(pkt + 20u, 0x4000u);
    pkt[22] = 64u;
    pkt[23] = 6u;
    pvh_wr_be16(pkt + 24u, 0u);
    pvh_wr_be32(pkt + 26u, req->src_ip_be);
    pvh_wr_be32(pkt + 30u, req->dst_ip_be);
    pvh_wr_be16(pkt + 34u, req->src_port);
    pvh_wr_be16(pkt + 36u, req->dst_port);
    pvh_wr_be32(pkt + 38u, req->seq);
    pvh_wr_be32(pkt + 42u, req->ack);
    pkt[46] = (uint8_t)((tcp_hl / 4u) << 4);
    pkt[47] = req->flags;
    pvh_wr_be16(pkt + 48u, req->win);
    pvh_wr_be16(pkt + 50u, 0u);
    pvh_wr_be16(pkt + 52u, 0u);
    if (req->include_mss) {
        pkt[54] = 2u;
        pkt[55] = 4u;
        pvh_wr_be16(pkt + 56u, req->adv_mss);
    }
    return (int64_t)(34u + tcp_hl);
}
#endif
"##;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unikernel::UNIKERNEL_C_OPT_FLAG;
    use crate::unikernel_blk::NOBLE_BLK_H;
    use crate::unikernel_mesh::NOBLE_MESH_H;
    use crate::unikernel_net::UNIKERNEL_NET_H;
    use crate::unikernel_resp::UNIKERNEL_RESP_H;
    use std::path::PathBuf;
    use std::process::Command;

    const PINNED_CLANG: &str =
        "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang";

    fn resolve_clang() -> String {
        if let Ok(p) = std::env::var("NOBLE_CLANG_BIN") {
            if !p.trim().is_empty() {
                return p;
            }
        }
        if std::path::Path::new(PINNED_CLANG).exists() {
            return PINNED_CLANG.to_string();
        }
        "clang".to_string()
    }

    fn temp_test_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "noble-unikernel-os-test-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    #[test]
    fn noble_os_sources_contain_required_subsystems_and_cap_arena_constants() {
        for needle in [
            "NOBLE_CAP_RIGHT_READ",
            "NOBLE_CAP_RIGHT_WRITE",
            "NOBLE_CAP_RIGHT_EXEC",
            "NOBLE_CAP_RIGHT_DELEGATE",
            "NOBLE_CAP_RIGHT_SCHEME_BIND",
            "NOBLE_CAP_RIGHT_ALL",
            "noble_os_idt_init",
            "noble_os_timer_init",
            "noble_os_uptime_ms",
            "noble_ring_init",
            "noble_ring_produce",
            "noble_ring_consume",
            "noble_ring_get_stats",
            "noble_scheme_open",
            "noble_scheme_read",
            "noble_scheme_write",
            "noble_scheme_close",
            "noble_os_shell_exec_line",
            "noble_os_poll_serial",
        ] {
            assert!(
                NOBLE_OS_H.contains(needle),
                "NOBLE_OS_H missing `{needle}`"
            );
        }

        for needle in [
            "noble_os_ready",
            "NobleOS 0.1.0 x86_64 PVH Ring-0 PCC-SIP",
            "noble> ",
            "tty:",
            "sys:",
            "net:",
            "kv:",
            "proc:",
            "blk:",
            "fs:",
            "exec:",
            "mesh:",
            "execd",
            "meshd",
            "mesh_udp_port",
            "noble_mesh_init",
            "noble_mesh_shell_exec",
            "noble_sip_import_snapshot",
            "ERR_CAFS_CORRUPT",
            "blk_ready",
            "blk_sectors",
            "fs_mounted",
            "fs_files",
            "owner_conserved=",
            "g_idt_loaded",
            "g_idt_entries",
            "g_exception_count",
            "g_arena_disjoint_ok",
            "noble_resp_on_rx",
        ] {
            assert!(
                NOBLE_OS_C.contains(needle),
                "NOBLE_OS_C missing `{needle}`"
            );
        }

        assert!(NOBLE_OS_IDT_ASM.contains("noble_os_isr_stub_table"));
        assert!(NOBLE_OS_IDT_ASM.contains(".rept 224"));
        assert!(NOBLE_OS_IDT_ASM.contains("iretq"));
    }

    #[test]
    fn noble_os_c_and_idt_asm_compile_freestanding_zero_warnings_zero_libc() {
        let clang = resolve_clang();
        let dir = temp_test_dir("freestanding");
        let os_h = dir.join("unikernel_os.h");
        let os_c = dir.join("unikernel_os.c");
        let os_o = dir.join("unikernel_os.o");
        let idt_s = dir.join("noble_os_idt.S");
        let idt_o = dir.join("noble_os_idt.o");
        let net_h = dir.join("unikernel_net.h");
        let resp_h = dir.join("unikernel_resp.h");
        let blk_h = dir.join("unikernel_blk.h");
        let mesh_h = dir.join("unikernel_mesh.h");

        std::fs::write(&os_h, NOBLE_OS_H).expect("write unikernel_os.h");
        std::fs::write(&os_c, NOBLE_OS_C).expect("write unikernel_os.c");
        std::fs::write(&idt_s, NOBLE_OS_IDT_ASM).expect("write noble_os_idt.S");
        std::fs::write(&net_h, UNIKERNEL_NET_H).expect("write unikernel_net.h");
        std::fs::write(&resp_h, UNIKERNEL_RESP_H).expect("write unikernel_resp.h");
        std::fs::write(&blk_h, NOBLE_BLK_H).expect("write unikernel_blk.h");
        std::fs::write(&mesh_h, NOBLE_MESH_H).expect("write unikernel_mesh.h");

        let out_c = Command::new(&clang)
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
            .args(["-c"])
            .arg(&os_c)
            .args(["-o"])
            .arg(&os_o)
            .output()
            .expect("invoke clang on unikernel_os.c");

        assert!(
            out_c.status.success(),
            "unikernel_os.c compile failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out_c.stdout),
            String::from_utf8_lossy(&out_c.stderr)
        );
        assert!(
            out_c.stderr.is_empty(),
            "expected zero warnings for unikernel_os.c, got:\n{}",
            String::from_utf8_lossy(&out_c.stderr)
        );

        let out_s = Command::new(&clang)
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-ffreestanding",
                "-nostdlib",
                "-fno-pic",
                "-fno-pie",
                "-c",
            ])
            .arg(&idt_s)
            .args(["-o"])
            .arg(&idt_o)
            .output()
            .expect("invoke clang on noble_os_idt.S");

        assert!(
            out_s.status.success(),
            "noble_os_idt.S assemble failed:\nstderr: {}",
            String::from_utf8_lossy(&out_s.stderr)
        );

        // Verify zero undefined libc symbols (only expected Noble cross-TU symbols allowed)
        if let Ok(nm_out) = Command::new("nm").args(["-u"]).arg(&os_o).output() {
            if nm_out.status.success() {
                let undef = String::from_utf8_lossy(&nm_out.stdout);
                for line in undef.lines() {
                    let sym = line.trim().trim_start_matches('U').trim();
                    if sym.is_empty() {
                        continue;
                    }
                    assert!(
                        sym.starts_with("noble_"),
                        "unexpected undefined non-noble symbol in unikernel_os.o: `{sym}`"
                    );
                }
            }
        }

        let _ = std::fs::remove_dir_all(&dir);
    }
}
