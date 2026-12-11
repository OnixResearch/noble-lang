/*
 * clang_utf8_ref.c — Honest idiomatic C99 RFC 3629 strict UTF-8 validator compiled with
 * `NIX_ENFORCE_NO_NATIVE=0 clang -O3 -march=native` for AMD Zen 5 Pareto benchmarking
 * and differential verification inside `tools/noble-rsi-factory/` (strictly out-of-TCB).
 *
 * Exact System V AMD64 4-arg ABI parity with `noble_utf8_validate_fast`:
 *   int64_t clang_utf8_validate_o3_native(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len)
 *   - op != 1              -> -44 (zero mutation)
 *   - len < 0 || len > 65536 -> -1 (zero mutation)
 *   - valid RFC 3629 UTF-8 -> 0
 *   - invalid UTF-8        -> -2
 */

#include <stddef.h>
#include <stdint.h>

__attribute__((noinline))
int64_t clang_utf8_validate_o3_native(
    uint8_t *ctx,
    uint8_t *io,
    int64_t op,
    int64_t len
) {
    (void)ctx;
    if (op != 1) {
        return -44;
    }
    if ((uint64_t)len > 65536ULL) {
        return -1;
    }
    size_t n = (size_t)len;
    size_t i = 0;
    while (i < n) {
        uint8_t b0 = io[i];
        if (b0 < 0x80u) {
            i += 1;
            continue;
        }
        if (b0 < 0xC2u) {
            return -2;
        }
        if (b0 < 0xE0u) {
            if (i + 2 > n) return -2;
            uint8_t b1 = io[i + 1];
            if ((uint8_t)(b1 - 0x80u) >= 0x40u) return -2;
            i += 2;
            continue;
        }
        if (b0 < 0xF0u) {
            if (i + 3 > n) return -2;
            uint8_t b1 = io[i + 1];
            uint8_t b2 = io[i + 2];
            if ((uint8_t)(b2 - 0x80u) >= 0x40u) return -2;
            if (b0 == 0xE0u) {
                if ((uint8_t)(b1 - 0xA0u) >= 0x20u) return -2;
            } else if (b0 == 0xEDu) {
                if ((uint8_t)(b1 - 0x80u) >= 0x20u) return -2;
            } else {
                if ((uint8_t)(b1 - 0x80u) >= 0x40u) return -2;
            }
            i += 3;
            continue;
        }
        if (b0 <= 0xF4u) {
            if (i + 4 > n) return -2;
            uint8_t b1 = io[i + 1];
            uint8_t b2 = io[i + 2];
            uint8_t b3 = io[i + 3];
            if ((uint8_t)(b2 - 0x80u) >= 0x40u) return -2;
            if ((uint8_t)(b3 - 0x80u) >= 0x40u) return -2;
            if (b0 == 0xF0u) {
                if ((uint8_t)(b1 - 0x90u) >= 0x30u) return -2;
            } else if (b0 == 0xF4u) {
                if ((uint8_t)(b1 - 0x80u) >= 0x10u) return -2;
            } else {
                if ((uint8_t)(b1 - 0x80u) >= 0x40u) return -2;
            }
            i += 4;
            continue;
        }
        return -2;
    }
    return 0;
}
