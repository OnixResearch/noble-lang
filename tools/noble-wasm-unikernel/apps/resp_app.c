/* =========================================================================
 * Pluggable Guest App #1: Noble RESP2 KV Store (`noble-resp.wasm`, port 6379)
 *
 * Wraps the REAL freestanding `unikernel_resp.c` engine from
 * `crates/noble-lower/src/unikernel_resp.rs` and imports the REAL
 * Noble-SSA-compiled WebAssembly kernel `env.noble_k1_scan` (compiled directly
 * from `kernels/k1_resp_ctrl_scan.nssa` by `nssa-to-wasm.mjs` — ZERO Clang/LLVM
 * for the Noble kernel, ZERO hand-written C scanner, pure direct WASM-to-WASM
 * call over shared `env.memory`!).
 * ========================================================================= */

#include <stdint.h>
#include <stddef.h>
#include "unikernel_resp.h"
#include "wasm_app.h"

/* Direct WASM-to-WASM import of Noble-SSA-compiled `resp_wire_ctrl_scan`
 * sharing the exact same `env.memory` linear memory (ZERO JS trampoline!). */
__attribute__((import_module("env"), import_name("noble_k1_scan")))
extern int64_t noble_k1_scan(const uint8_t *input, int64_t *out_stats, int64_t n);

/* Canonical Noble SSA manifest for K1_resp_wire_ctrl_scan (hashed together with
 * the actual compiled Noble-SSA `.wasm` bytecode by platform BLAKE3). */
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
    "|target=noble-ssa-direct-wasm32|ctrl_bytes=36,43,58,45,42,13,10";

/* Causal ablation stub: returns 0 structural bytes so unikernel_resp.c takes its
 * verified fast-skip branch — proving the imported Noble-SSA K1 WASM kernel is
 * causally on the live protocol hot path. */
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

/* LF delimiter offset indexer adapter matching `noble_resp_index_fn` ABI. */
static int64_t wasm_resp_index_lf(
    const uint8_t *input,
    uint64_t *out_offsets,
    int64_t n,
    int64_t max_offsets) {
    int64_t count = 0;
    for (int64_t i = 0; i < n && count < max_offsets; i++) {
        if (input[i] == (uint8_t)'\n') {
            out_offsets[count++] = (uint64_t)i;
        }
    }
    return count;
}

void noble_app_init(int stub_mode) {
    if (stub_mode != 0) {
        noble_resp_engine_init(wasm_resp_index_lf, k1_wasm_stub_ablation, 0);
        noble_platform_serial_puts("[APP]  noble-resp2 engine ready (kernel=STUB_ABLATION, port=6379)\n");
    } else {
        noble_resp_engine_init(wasm_resp_index_lf, noble_k1_scan, 1);
        noble_platform_serial_puts("[APP]  noble-resp2 engine ready (kernel=NOBLE_SSA_WASM:resp_wire_ctrl_scan, port=6379)\n");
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
