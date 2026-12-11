/*
 * clang_gate_ref.c — Honest idiomatic C99 reference implementations for
 * RFC 9112 HTTP/1.1 anti-smuggling gate and RFC 1035 DNS compression-loop gate,
 * compiled with `NIX_ENFORCE_NO_NATIVE=0 clang -O3 -march=native` for AMD Zen 5
 * differential verification and Pareto benchmarking (strictly out-of-TCB).
 */

#include <stdint.h>

/* Exact RFC 9112 anti-smuggling gate parity with `http1SmugglingGateCodeBytes`:
 * Reads (cl_count, te_count, bad_flags, payload_len, max_payload) from in5[0..4].
 * Returns flags | (cl >> 1) | ((cl != 0 && te != 0) ? 1 : 0) | ((pay > max_pay) ? 1 : 0).
 */
__attribute__((noinline))
uint64_t clang_http1_smuggling_gate_o3_native(const uint64_t in5[5]) {
    uint64_t cl = in5[0];
    uint64_t te = in5[1];
    uint64_t flags = in5[2];
    uint64_t pay = in5[3];
    uint64_t max_pay = in5[4];
    uint64_t dup_cl = cl >> 1;
    uint64_t cl_te = (cl != 0ULL && te != 0ULL) ? 1ULL : 0ULL;
    uint64_t over = (pay > max_pay) ? 1ULL : 0ULL;
    return flags | dup_cl | cl_te | over;
}

/* Branching scalar baseline for HTTP/1.1 gate (models non-branch-free parser guard). */
__attribute__((noinline))
uint64_t clang_http1_smuggling_gate_branching(const uint64_t in5[5]) {
    uint64_t cl = in5[0];
    uint64_t te = in5[1];
    uint64_t flags = in5[2];
    uint64_t pay = in5[3];
    uint64_t max_pay = in5[4];
    volatile uint64_t acc = flags;
    if (cl > 1ULL) acc |= (cl >> 1);
    if (cl != 0ULL && te != 0ULL) acc |= 1ULL;
    if (pay > max_pay) acc |= 1ULL;
    return acc;
}

/* Exact RFC 1035 compression-loop gate parity with `dnsPtrLoopGateCodeBytes`:
 * Reads (target_ptr, cur_offset, label_len, name_len, hop_count) from in5[0..4].
 * Returns 1 iff target < cur && label <= 63 && name <= 255 && hops <= 63; else 0.
 */
__attribute__((noinline))
uint64_t clang_dns_ptr_loop_gate_o3_native(const uint64_t in5[5]) {
    uint64_t target = in5[0];
    uint64_t cur = in5[1];
    uint64_t lbl = in5[2];
    uint64_t nm = in5[3];
    uint64_t hops = in5[4];
    return (target < cur && lbl <= 63ULL && nm <= 255ULL && hops <= 63ULL) ? 1ULL : 0ULL;
}

/* Branching scalar baseline for DNS gate. */
__attribute__((noinline))
uint64_t clang_dns_ptr_loop_gate_branching(const uint64_t in5[5]) {
    uint64_t target = in5[0];
    uint64_t cur = in5[1];
    uint64_t lbl = in5[2];
    uint64_t nm = in5[3];
    uint64_t hops = in5[4];
    volatile uint64_t ok = 1ULL;
    if (target >= cur) ok = 0ULL;
    if (lbl > 63ULL) ok = 0ULL;
    if (nm > 255ULL) ok = 0ULL;
    if (hops > 63ULL) ok = 0ULL;
    return ok;
}
