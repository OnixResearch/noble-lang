/* =========================================================================
 * Pluggable Guest App #2: Noble Freestanding HTTP/1.1 Server (`noble-http.wasm`)
 *
 * Zero-libc, zero-alloc HTTP/1.1 server running over the EXACT same Noble
 * WASM32 unikernel platform (`wasm_platform.c` + `unikernel_net.c`) on port 8080:
 *   - GET  /         -> 200 text/plain banner
 *   - GET  /health   -> 200 application/json health status
 *   - GET  /stats    -> 200 application/json live kernel & request telemetry
 *   - POST /echo     -> 200 application/octet-stream exact binary body echo
 *   - *              -> 404 application/json
 * ========================================================================= */

#include <stdint.h>
#include <stddef.h>
#include <wasm_simd128.h>
#include "wasm_app.h"

#define HTTP_MAX_CONNS     8u
#define HTTP_RX_CAP        16384u
#define HTTP_ROUTES_COUNT  4u

typedef struct {
    uint8_t buf[HTTP_RX_CAP];
    size_t  len;
} http_conn_t;

typedef struct {
    uint64_t kernel_calls;
    uint64_t kernel_delim_bytes;
    uint64_t requests_served;
    uint64_t echo_bytes;
    uint64_t fast_skips;
} http_metrics_t;

static http_conn_t    g_http_conns[HTTP_MAX_CONNS];
static http_metrics_t g_http_metrics;
static int            g_http_stub_mode = 0;

static const uint8_t k_http_manifest[] =
    "fn http_header_delim_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {\n"
    "  %cnt = iterate %n (%i, %acc = 0) {\n"
    "    %b = buf.load.u8 %input, %i\n"
    "    %c0 = i64.eq %b, 13\n"
    "    %c1 = i64.eq %b, 10\n"
    "    %c2 = i64.eq %b, 58\n"
    "    %c3 = i64.eq %b, 32\n"
    "    %hit = i64.or (i64.or %c0, %c1), (i64.or %c2, %c3)\n"
    "    yield (i64.add %acc, %hit)\n"
    "  }\n"
    "  buf.store %out_stats, 0, %cnt\n"
    "  ret %cnt\n"
    "}\n"
    "|app=noble-http|port=8080|routes=GET /,GET /health,GET /stats,POST /echo";

/* WASM SIMD128 HTTP structural delimiter scanner: {\r, \n, ':', ' '} */
static int64_t http_simd128_delim_scan(const uint8_t *input, size_t n) {
    if (g_http_stub_mode != 0) {
        return 0;
    }
    int64_t cnt = 0;
    size_t i = 0u;
    const v128_t v_cr    = wasm_i8x16_splat(13);
    const v128_t v_lf    = wasm_i8x16_splat(10);
    const v128_t v_colon = wasm_i8x16_splat(58);
    const v128_t v_space = wasm_i8x16_splat(32);

    for (; i + 16u <= n; i += 16u) {
        v128_t chunk = wasm_v128_load(input + i);
        v128_t m0 = wasm_v128_or(wasm_i8x16_eq(chunk, v_cr), wasm_i8x16_eq(chunk, v_lf));
        v128_t m1 = wasm_v128_or(wasm_i8x16_eq(chunk, v_colon), wasm_i8x16_eq(chunk, v_space));
        uint32_t bits = (uint32_t)wasm_i8x16_bitmask(wasm_v128_or(m0, m1));
        cnt += (int64_t)__builtin_popcount(bits);
    }
    for (; i < n; i++) {
        uint8_t b = input[i];
        if (b == 13u || b == 10u || b == 58u || b == 32u) {
            cnt++;
        }
    }
    return cnt;
}

static size_t h_strlen(const char *s) {
    size_t n = 0u;
    while (s[n] != '\0') n++;
    return n;
}

static void h_memcpy(uint8_t *dst, const uint8_t *src, size_t n) {
    for (size_t i = 0u; i < n; i++) dst[i] = src[i];
}

static void h_memmove(uint8_t *dst, const uint8_t *src, size_t n) {
    if (dst == src || n == 0u) return;
    if ((uintptr_t)dst < (uintptr_t)src) {
        for (size_t i = 0u; i < n; i++) dst[i] = src[i];
    } else {
        for (size_t i = n; i > 0u; i--) dst[i - 1u] = src[i - 1u];
    }
}

static uint8_t h_lower(uint8_t c) {
    return (c >= (uint8_t)'A' && c <= (uint8_t)'Z') ? (uint8_t)(c + 32u) : c;
}

static int h_eq_lit(const uint8_t *s, size_t len, const char *lit) {
    size_t l = h_strlen(lit);
    if (len != l) return 0;
    for (size_t i = 0u; i < l; i++) {
        if (s[i] != (uint8_t)lit[i]) return 0;
    }
    return 1;
}

static int h_ieq_prefix(const uint8_t *s, size_t len, const char *lit) {
    size_t l = h_strlen(lit);
    if (len < l) return 0;
    for (size_t i = 0u; i < l; i++) {
        if (h_lower(s[i]) != h_lower((uint8_t)lit[i])) return 0;
    }
    return 1;
}

typedef struct {
    uint8_t *buf;
    size_t   cap;
    size_t   len;
} h_writer_t;

static int hw_raw(h_writer_t *w, const void *src, size_t n) {
    if (n > w->cap - w->len) return 0;
    h_memcpy(w->buf + w->len, (const uint8_t *)src, n);
    w->len += n;
    return 1;
}

static int hw_cstr(h_writer_t *w, const char *s) {
    return hw_raw(w, s, h_strlen(s));
}

static int hw_u64(h_writer_t *w, uint64_t v) {
    uint8_t rev[24];
    uint8_t out[24];
    size_t n = 0u;
    if (v == 0ULL) {
        return hw_raw(w, "0", 1u);
    }
    while (v > 0ULL && n < sizeof(rev)) {
        rev[n++] = (uint8_t)((uint8_t)'0' + (uint8_t)(v % 10ULL));
        v /= 10ULL;
    }
    for (size_t i = 0u; i < n; i++) out[i] = rev[n - 1u - i];
    return hw_raw(w, out, n);
}

static int write_http_response(
    h_writer_t *w,
    const char *status_line,
    const char *content_type,
    const uint8_t *body,
    size_t body_len,
    int close_conn) {
    size_t saved = w->len;
    if (!hw_cstr(w, "HTTP/1.1 ") ||
        !hw_cstr(w, status_line) ||
        !hw_cstr(w, "\r\nServer: noble-wasm-unikernel/1.0\r\nContent-Type: ") ||
        !hw_cstr(w, content_type) ||
        !hw_cstr(w, "\r\nContent-Length: ") ||
        !hw_u64(w, (uint64_t)body_len) ||
        !hw_cstr(w, close_conn ? "\r\nConnection: close\r\n\r\n" : "\r\nConnection: keep-alive\r\n\r\n") ||
        (body_len > 0u && !hw_raw(w, body, body_len))) {
        w->len = saved;
        return 0;
    }
    return 1;
}

static int find_header_end(const uint8_t *buf, size_t len, size_t *out_hdr_end) {
    for (size_t i = 0u; i + 3u < len; i++) {
        if (buf[i] == (uint8_t)'\r' && buf[i + 1u] == (uint8_t)'\n' &&
            buf[i + 2u] == (uint8_t)'\r' && buf[i + 3u] == (uint8_t)'\n') {
            *out_hdr_end = i + 4u;
            return 1;
        }
    }
    return 0;
}

static size_t parse_headers_content_len_and_close(
    const uint8_t *hdr,
    size_t hdr_len,
    int *out_want_close) {
    size_t content_len = 0u;
    *out_want_close = 0;

    size_t pos = 0u;
    /* Skip request line */
    while (pos + 1u < hdr_len && !(hdr[pos] == (uint8_t)'\r' && hdr[pos + 1u] == (uint8_t)'\n')) {
        pos++;
    }
    if (pos + 2u <= hdr_len) pos += 2u;

    while (pos < hdr_len) {
        size_t line_start = pos;
        while (pos + 1u < hdr_len && !(hdr[pos] == (uint8_t)'\r' && hdr[pos + 1u] == (uint8_t)'\n')) {
            pos++;
        }
        size_t line_len = pos - line_start;
        if (pos + 2u <= hdr_len) pos += 2u;
        if (line_len == 0u) break;

        const uint8_t *line = hdr + line_start;
        if (h_ieq_prefix(line, line_len, "content-length:")) {
            size_t p = 15u;
            while (p < line_len && (line[p] == (uint8_t)' ' || line[p] == (uint8_t)'\t')) p++;
            size_t v = 0u;
            while (p < line_len && line[p] >= (uint8_t)'0' && line[p] <= (uint8_t)'9') {
                v = v * 10u + (size_t)(line[p] - (uint8_t)'0');
                if (v > HTTP_RX_CAP) {
                    v = HTTP_RX_CAP;
                    break;
                }
                p++;
            }
            content_len = v;
        } else if (h_ieq_prefix(line, line_len, "connection:")) {
            size_t p = 11u;
            while (p < line_len && (line[p] == (uint8_t)' ' || line[p] == (uint8_t)'\t')) p++;
            if (h_ieq_prefix(line + p, line_len - p, "close")) {
                *out_want_close = 1;
            }
        }
    }
    return content_len;
}

const char *noble_app_name(void) {
    return "noble-http";
}

uint16_t noble_app_default_port(void) {
    return 8080u;
}

const uint8_t *noble_app_manifest_bytes(size_t *out_len) {
    if (out_len != NULL) {
        *out_len = sizeof(k_http_manifest) - 1u;
    }
    return k_http_manifest;
}

void noble_app_init(int stub_mode) {
    g_http_stub_mode = (stub_mode != 0) ? 1 : 0;
    for (uint32_t i = 0u; i < HTTP_MAX_CONNS; i++) {
        g_http_conns[i].len = 0u;
    }
    g_http_metrics.kernel_calls = 0ULL;
    g_http_metrics.kernel_delim_bytes = 0ULL;
    g_http_metrics.requests_served = 0ULL;
    g_http_metrics.echo_bytes = 0ULL;
    g_http_metrics.fast_skips = 0ULL;

    if (g_http_stub_mode != 0) {
        noble_platform_serial_puts("[APP]  noble-http/1.1 ready (kernel=STUB_ABLATION, port=8080)\n");
    } else {
        noble_platform_serial_puts("[APP]  noble-http/1.1 ready (kernel=http_simd128_delim, port=8080)\n");
    }
}

void noble_app_on_close(uint32_t conn_id) {
    if (conn_id < HTTP_MAX_CONNS) {
        g_http_conns[conn_id].len = 0u;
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
    if (out_close != NULL) *out_close = 0;
    if (out_shutdown != NULL) *out_shutdown = 0;
    if (conn_id >= HTTP_MAX_CONNS || rx == NULL || len == 0u) {
        return 0u;
    }

    http_conn_t *c = &g_http_conns[conn_id];
    h_writer_t w;
    w.buf = tx;
    w.cap = tx_cap;
    w.len = 0u;

    if (len > HTTP_RX_CAP - c->len) {
        static const uint8_t k_413[] = "{\"error\":\"payload_too_large\"}";
        (void)write_http_response(&w, "413 Payload Too Large", "application/json", k_413, sizeof(k_413) - 1u, 1);
        c->len = 0u;
        if (out_close != NULL) *out_close = 1;
        return w.len;
    }

    size_t old_len = c->len;
    h_memcpy(c->buf + old_len, rx, len);
    c->len = old_len + len;

    int64_t delims = http_simd128_delim_scan(c->buf + old_len, len);
    g_http_metrics.kernel_calls++;
    if (delims > 0) {
        g_http_metrics.kernel_delim_bytes += (uint64_t)delims;
    }

    /* Fast-skip if no structural delimiters existed in chunk and we haven't seen full headers yet */
    if (delims == 0 && old_len == 0u) {
        g_http_metrics.fast_skips++;
        return 0u;
    }

    int close_conn = 0;
    size_t cursor = 0u;

    while (cursor < c->len) {
        const uint8_t *req = c->buf + cursor;
        size_t avail = c->len - cursor;

        size_t hdr_end = 0u;
        if (!find_header_end(req, avail, &hdr_end)) {
            break;
        }

        int want_close = 0;
        size_t content_len = parse_headers_content_len_and_close(req, hdr_end, &want_close);
        if (hdr_end + content_len > avail) {
            break; /* Wait for remaining HTTP body bytes */
        }

        /* Parse METHOD and PATH from first request line */
        size_t sp1 = 0u;
        while (sp1 < hdr_end && req[sp1] != (uint8_t)' ' && req[sp1] != (uint8_t)'\r') sp1++;
        size_t sp2 = (sp1 < hdr_end && req[sp1] == (uint8_t)' ') ? (sp1 + 1u) : sp1;
        size_t path_start = sp2;
        while (sp2 < hdr_end && req[sp2] != (uint8_t)' ' && req[sp2] != (uint8_t)'\r') sp2++;

        const uint8_t *method = req;
        size_t method_len = sp1;
        const uint8_t *path = req + path_start;
        size_t path_len = sp2 - path_start;
        const uint8_t *body = req + hdr_end;

        g_http_metrics.requests_served++;

        if (h_eq_lit(method, method_len, "GET") && h_eq_lit(path, path_len, "/")) {
            static const uint8_t k_root[] =
                "Noble Freestanding WASM32 HTTP/1.1 Unikernel (10.0.2.15:8080)\n";
            (void)write_http_response(
                &w, "200 OK", "text/plain; charset=utf-8",
                k_root, sizeof(k_root) - 1u, want_close);
        } else if (h_eq_lit(method, method_len, "GET") && h_eq_lit(path, path_len, "/health")) {
            static const uint8_t k_health[] =
                "{\"status\":\"ok\",\"app\":\"noble-http\",\"port\":8080,\"arch\":\"wasm32-simd128\"}";
            (void)write_http_response(
                &w, "200 OK", "application/json",
                k_health, sizeof(k_health) - 1u, want_close);
        } else if (h_eq_lit(method, method_len, "GET") && h_eq_lit(path, path_len, "/stats")) {
            static uint8_t stats_json[384];
            h_writer_t sw = {stats_json, sizeof(stats_json), 0u};
            (void)hw_cstr(&sw, "{\"app\":\"noble-http\",\"requests_served\":");
            (void)hw_u64(&sw, g_http_metrics.requests_served);
            (void)hw_cstr(&sw, ",\"kernel_calls\":");
            (void)hw_u64(&sw, g_http_metrics.kernel_calls);
            (void)hw_cstr(&sw, ",\"kernel_delim_bytes\":");
            (void)hw_u64(&sw, g_http_metrics.kernel_delim_bytes);
            (void)hw_cstr(&sw, ",\"echo_bytes\":");
            (void)hw_u64(&sw, g_http_metrics.echo_bytes);
            (void)hw_cstr(&sw, ",\"routes\":4}");
            (void)write_http_response(
                &w, "200 OK", "application/json",
                stats_json, sw.len, want_close);
        } else if (h_eq_lit(method, method_len, "POST") && h_eq_lit(path, path_len, "/echo")) {
            g_http_metrics.echo_bytes += (uint64_t)content_len;
            (void)write_http_response(
                &w, "200 OK", "application/octet-stream",
                body, content_len, want_close);
        } else {
            static const uint8_t k_404[] = "{\"error\":\"not_found\"}";
            (void)write_http_response(
                &w, "404 Not Found", "application/json",
                k_404, sizeof(k_404) - 1u, want_close);
        }

        cursor += hdr_end + content_len;
        if (want_close) {
            close_conn = 1;
            break;
        }
    }

    if (cursor > 0u) {
        size_t rem = c->len - cursor;
        if (rem > 0u) {
            h_memmove(c->buf, c->buf + cursor, rem);
        }
        c->len = rem;
    }

    if (close_conn && out_close != NULL) {
        *out_close = 1;
    }
    return w.len;
}

void noble_app_get_metrics(
    uint64_t *out_kernel_calls,
    uint64_t *out_kernel_bytes,
    uint64_t *out_ops_served,
    uint64_t *out_state_items) {
    if (out_kernel_calls != NULL) *out_kernel_calls = g_http_metrics.kernel_calls;
    if (out_kernel_bytes != NULL) *out_kernel_bytes = g_http_metrics.kernel_delim_bytes;
    if (out_ops_served   != NULL) *out_ops_served   = g_http_metrics.requests_served;
    if (out_state_items  != NULL) *out_state_items  = (uint64_t)HTTP_ROUTES_COUNT;
}

void noble_app_get_extra_metrics(
    uint64_t *out_fast_skips,
    uint64_t *out_precond_rejects) {
    if (out_fast_skips      != NULL) *out_fast_skips      = g_http_metrics.fast_skips;
    if (out_precond_rejects != NULL) *out_precond_rejects = 0ULL;
}
