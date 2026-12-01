#ifndef NOBLE_WASM_APP_H
#define NOBLE_WASM_APP_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Noble Reusable Browser WASM Unikernel — Generic Guest App ABI
 *
 * Any freestanding C11 guest application implements these 6 core functions
 * and links against `wasm_platform.c` + `unikernel_net.c` to obtain:
 *   - Freestanding BLAKE3 boot integrity verification (fail-closed)
 *   - Virtual COM1 serial console
 *   - Real zero-alloc RFC 793 Ethernet / ARP / IPv4 / ICMP / TCP stack
 *   - Live browser / Bun telemetry & `NobleUnikernel.boot()` SDK support
 * ========================================================================= */

const char *noble_app_name(void);
uint16_t noble_app_default_port(void);
void noble_app_init(int stub_mode);

size_t noble_app_on_rx(
    uint32_t conn_id,
    const uint8_t *rx,
    size_t len,
    uint8_t *tx,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown);

void noble_app_on_close(uint32_t conn_id);

void noble_app_get_metrics(
    uint64_t *out_kernel_calls,
    uint64_t *out_kernel_bytes,
    uint64_t *out_ops_served,
    uint64_t *out_state_items);

/* Optional app extensions (weak defaults supplied by wasm_platform.c) */
const uint8_t *noble_app_manifest_bytes(size_t *out_len);
void noble_app_get_extra_metrics(
    uint64_t *out_fast_skips,
    uint64_t *out_precond_rejects);

/* Platform service exported to apps */
void noble_platform_serial_puts(const char *s);

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_WASM_APP_H */
