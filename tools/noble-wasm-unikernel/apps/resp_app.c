/* =========================================================================
 * Pluggable Guest App #1: Noble RESP2 KV Store (`noble-resp.wasm`, port 6379)
 *
 * Wraps the REAL freestanding `unikernel_resp.c` engine from
 * `tools/noble-gpu-lower/src/unikernel_resp.rs` and binds a WASM SIMD128
 * `v128` implementation of Noble's verified `K1_resp_wire_ctrl_scan` kernel!
 * ========================================================================= */

#include <stdint.h>
#include <stddef.h>
#include <wasm_simd128.h>
#include "unikernel_resp.h"
#include "wasm_app.h"

/* Canonical Noble SSA manifest for K1_resp_wire_ctrl_scan (hashed by platform BLAKE3) */
static const uint8_t k_resp_k1_manifest[] =
    "fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {\n"
    "  %cnt = iterate %n (%i, %acc = 0) {\n"
    "    %b = buf.load.u8 %input, %i\n"
    "    %c0 = i64.eq %b, 36\n"
    "    %c1 = i64.eq %b, 43\n"
    "    %c2 = i64.eq %b, 58\n"
    "    %c3 = i64.eq %b, 45\n"
    "    %c4 = i64.eq %b, 42\n"
    "    %c5 = i64.eq %b, 13\n"
    "    %c6 = i64.eq %b, 10\n"
    "    %o1 = i64.or %c0, %c1\n"
    "    %o2 = i64.or %c2, %c3\n"
    "    %o3 = i64.or %c4, %c5\n"
    "    %o4 = i64.or %o1, %o2\n"
    "    %o5 = i64.or %o3, %c6\n"
    "    %hit = i64.or %o4, %o5\n"
    "    %next = i64.add %acc, %hit\n"
    "    yield %next\n"
    "  }\n"
    "  buf.store %out_stats, 0, %cnt\n"
    "  ret %cnt\n"
    "}\n"
    "|target=wasm32-simd128|ctrl_bytes=36,43,58,45,42,13,10";

/* Exact WASM SIMD128 `v128` realization of K1_resp_wire_ctrl_scan:
 * Counts occurrences of {'$', '+', ':', '-', '*', '\r', '\n'} across `input[0..n)`. */
static int64_t k1_wasm_simd128_scan(const uint8_t *input, int64_t *out_stats, int64_t n) {
    int64_t cnt = 0;
    int64_t i = 0;

    const v128_t v_dollar = wasm_i8x16_splat(36);
    const v128_t v_plus   = wasm_i8x16_splat(43);
    const v128_t v_colon  = wasm_i8x16_splat(58);
    const v128_t v_minus  = wasm_i8x16_splat(45);
    const v128_t v_star   = wasm_i8x16_splat(42);
    const v128_t v_cr     = wasm_i8x16_splat(13);
    const v128_t v_lf     = wasm_i8x16_splat(10);

    for (; i + 16 <= n; i += 16) {
        v128_t chunk = wasm_v128_load(input + i);
        v128_t m0 = wasm_v128_or(wasm_i8x16_eq(chunk, v_dollar), wasm_i8x16_eq(chunk, v_plus));
        v128_t m1 = wasm_v128_or(wasm_i8x16_eq(chunk, v_colon),  wasm_i8x16_eq(chunk, v_minus));
        v128_t m2 = wasm_v128_or(wasm_i8x16_eq(chunk, v_star),   wasm_i8x16_eq(chunk, v_cr));
        v128_t m  = wasm_v128_or(wasm_v128_or(m0, m1), wasm_v128_or(m2, wasm_i8x16_eq(chunk, v_lf)));
        uint32_t bits = (uint32_t)wasm_i8x16_bitmask(m);
        cnt += (int64_t)__builtin_popcount(bits);
    }

    for (; i < n; i++) {
        uint8_t b = input[i];
        if (b == 36u || b == 43u || b == 58u || b == 45u || b == 42u || b == 13u || b == 10u) {
            cnt++;
        }
    }

    if (out_stats != (int64_t *)0) {
        out_stats[0] = cnt;
    }
    return cnt;
}

/* Causal ablation stub: returns 0 structural bytes so unikernel_resp.c takes its
 * verified fast-skip branch — proving K1 is causally on the live protocol hot path. */
static int64_t k1_wasm_stub_ablation(const uint8_t *input, int64_t *out_stats, int64_t n) {
    (void)input;
    (void)n;
    if (out_stats != (int64_t *)0) {
        out_stats[0] = 0;
    }
    return 0;
}

const char *noble_app_name(void) {
    return "noble-resp2";
}

uint16_t noble_app_default_port(void) {
    return 6379u;
}

const uint8_t *noble_app_manifest_bytes(size_t *out_len) {
    if (out_len != NULL) {
        *out_len = sizeof(k_resp_k1_manifest) - 1u;
    }
    return k_resp_k1_manifest;
}

void noble_app_init(int stub_mode) {
    if (stub_mode != 0) {
        noble_resp_engine_init(k1_wasm_stub_ablation);
        noble_platform_serial_puts("[APP]  noble-resp2 engine ready (kernel=STUB_ABLATION, port=6379)\n");
    } else {
        noble_resp_engine_init(k1_wasm_simd128_scan);
        noble_platform_serial_puts("[APP]  noble-resp2 engine ready (kernel=K1_wasm_simd128, port=6379)\n");
    }
}

size_t noble_app_on_rx(
    uint32_t conn_id,
    const uint8_t *rx,
    size_t len,
    uint8_t *tx,
    size_t tx_cap,
    int *out_close,
    int *out_shutdown) {
    return noble_resp_on_rx(conn_id, rx, len, tx, tx_cap, out_close, out_shutdown);
}

void noble_app_on_close(uint32_t conn_id) {
    noble_resp_on_close(conn_id);
}

void noble_app_get_metrics(
    uint64_t *out_kernel_calls,
    uint64_t *out_kernel_bytes,
    uint64_t *out_ops_served,
    uint64_t *out_state_items) {
    noble_resp_stats_t s;
    noble_resp_get_stats(&s);
    if (out_kernel_calls != NULL) *out_kernel_calls = s.k1_calls;
    if (out_kernel_bytes != NULL) *out_kernel_bytes = s.k1_ctrl_bytes;
    if (out_ops_served   != NULL) *out_ops_served   = s.cmds_served;
    if (out_state_items  != NULL) *out_state_items  = s.live_keys;
}

void noble_app_get_extra_metrics(
    uint64_t *out_fast_skips,
    uint64_t *out_precond_rejects) {
    noble_resp_stats_t s;
    noble_resp_get_stats(&s);
    if (out_fast_skips      != NULL) *out_fast_skips      = s.k1_fast_skips;
    if (out_precond_rejects != NULL) *out_precond_rejects = s.k1_precond_rejects;
}
