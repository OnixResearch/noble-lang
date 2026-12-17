/*
 * noble_npkg_port_baremetal.h — Strict Freestanding C99 Bare-Metal / OnixOS W^X Arena Host Port
 *
 * Strictly outside Noble's Lean/Verus Trusted Computing Base (TCB).
 * Zero POSIX, zero libc, zero dynamic allocation: includes ONLY <stddef.h>, <stdint.h>,
 * <stdbool.h>, and "noble_npkg_core.h".
 *
 * Implements a caller-supplied, alignment-verified W^X arena (`noble_npkg_baremetal_arena_t`)
 * with an explicit page-protection hook (`mark_rx`, plus optional `mark_rw` for unmap/reclaim)
 * that plugs directly into `noble_npkg_host_port_t` via `noble_npkg_make_baremetal_port()`.
 *
 * Security invariants:
 *   - Fails closed on NULL pointers, non-power-of-two or < 16 B alignment, unaligned arena base,
 *     capacity overflow, integer wraparound, or `mark_rx` failure.
 *   - Zero-fills trailing alignment padding bytes before `mark_rx` is invoked.
 *   - On `mark_rx` failure, zeroes the copied region and does not advance arena high-water mark.
 */

#ifndef NOBLE_NPKG_PORT_BAREMETAL_H
#define NOBLE_NPKG_PORT_BAREMETAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "noble_npkg_core.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef bool (*noble_npkg_baremetal_mark_rx_fn_t)(void *user_ctx, void *base, size_t len);
typedef bool (*noble_npkg_baremetal_mark_rw_fn_t)(void *user_ctx, void *base, size_t len);

typedef struct {
    uint8_t                          *base;
    size_t                            capacity;
    size_t                            used;
    size_t                            alignment;
    uint32_t                          isa_caps;
    noble_npkg_baremetal_mark_rx_fn_t mark_rx;
    noble_npkg_baremetal_mark_rw_fn_t mark_rw;
    void                             *user_ctx;
    uint64_t                          map_rx_calls;
    uint64_t                          unmap_rx_calls;
} noble_npkg_baremetal_arena_t;

static inline bool noble_npkg_bm_is_valid_align_(size_t alignment) {
    return alignment >= 16u && (alignment & (alignment - 1u)) == 0u;
}

static inline bool noble_npkg_bm_align_up_(size_t val, size_t alignment, size_t *out) {
    if (!noble_npkg_bm_is_valid_align_(alignment)) {
        return false;
    }
    size_t mask = alignment - 1u;
    if (val > ((size_t)-1) - mask) {
        return false;
    }
    *out = (val + mask) & ~mask;
    return true;
}

static NOBLE_NPKG_UNUSED bool noble_npkg_baremetal_arena_init(
    noble_npkg_baremetal_arena_t *arena,
    uint8_t *backing_mem,
    size_t capacity,
    size_t alignment,
    uint32_t isa_caps,
    noble_npkg_baremetal_mark_rx_fn_t mark_rx,
    noble_npkg_baremetal_mark_rw_fn_t mark_rw,
    void *user_ctx,
    const char **err_out) {
    if (arena != NULL) {
        noble_npkg_memset(arena, 0, sizeof(*arena));
    }
    if (arena == NULL || backing_mem == NULL || capacity == 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return false;
    }
    size_t eff_align = (alignment == 0u) ? (size_t)NOBLE_NPKG_PAGE_SIZE : alignment;
    if (!noble_npkg_bm_is_valid_align_(eff_align)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_UNALIGNED));
        return false;
    }
    if ((((uintptr_t)backing_mem) & (uintptr_t)(eff_align - 1u)) != 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_UNALIGNED));
        return false;
    }
    if (capacity < eff_align || (capacity & (eff_align - 1u)) != 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_UNALIGNED));
        return false;
    }

    arena->base = backing_mem;
    arena->capacity = capacity;
    arena->used = 0u;
    arena->alignment = eff_align;
    arena->isa_caps = isa_caps;
    arena->mark_rx = mark_rx;
    arena->mark_rw = mark_rw;
    arena->user_ctx = user_ctx;
    arena->map_rx_calls = 0u;
    arena->unmap_rx_calls = 0u;
    return true;
}

static void *noble_npkg_baremetal_map_rx_(void *ctx, const uint8_t *code_bytes,
                                          size_t code_len, const char **err_out) {
    noble_npkg_baremetal_arena_t *arena = (noble_npkg_baremetal_arena_t *)ctx;
    if (arena == NULL || arena->base == NULL || code_bytes == NULL || code_len == 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_NULL_ARG));
        return NULL;
    }
    if (!noble_npkg_bm_is_valid_align_(arena->alignment) ||
        (((uintptr_t)arena->base) & (uintptr_t)(arena->alignment - 1u)) != 0u) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_UNALIGNED));
        return NULL;
    }
    if (arena->used > arena->capacity) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_CAPACITY));
        return NULL;
    }

    size_t start = 0u;
    size_t alloc_len = 0u;
    if (!noble_npkg_bm_align_up_(arena->used, arena->alignment, &start) ||
        !noble_npkg_bm_align_up_(code_len, arena->alignment, &alloc_len)) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_CAPACITY));
        return NULL;
    }
    if (start > arena->capacity || alloc_len > arena->capacity - start) {
        noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_ARENA_CAPACITY));
        return NULL;
    }

    uint8_t *dst = arena->base + start;
    noble_npkg_memcpy(dst, code_bytes, code_len);
    if (alloc_len > code_len) {
        noble_npkg_memset(dst + code_len, 0, alloc_len - code_len);
    }

    if (arena->mark_rx != NULL) {
        if (!arena->mark_rx(arena->user_ctx, dst, alloc_len)) {
            noble_npkg_memset(dst, 0, alloc_len);
            noble_npkg_set_err_(err_out, noble_npkg_err_str(NOBLE_NPKG_ERR_MARK_RX_FAILED));
            return NULL;
        }
    }

    arena->used = start + alloc_len;
    arena->map_rx_calls++;
    return (void *)dst;
}

static void noble_npkg_baremetal_unmap_rx_(void *ctx, void *rx_base, size_t rx_len) {
    noble_npkg_baremetal_arena_t *arena = (noble_npkg_baremetal_arena_t *)ctx;
    if (arena == NULL || arena->base == NULL || rx_base == NULL || rx_len == 0u) {
        return;
    }
    if (!noble_npkg_bm_is_valid_align_(arena->alignment)) {
        return;
    }
    uintptr_t align_mask = (uintptr_t)(arena->alignment - 1u);
    uintptr_t base_addr = (uintptr_t)arena->base;
    uintptr_t rx_addr = (uintptr_t)rx_base;
    if ((base_addr & align_mask) != 0u || (rx_addr & align_mask) != 0u) {
        return;
    }
    if (rx_addr < base_addr) {
        return;
    }
    size_t rel_off = (size_t)(rx_addr - base_addr);
    if ((rel_off & (arena->alignment - 1u)) != 0u) {
        return;
    }
    size_t alloc_len = 0u;
    if (!noble_npkg_bm_align_up_(rx_len, arena->alignment, &alloc_len)) {
        return;
    }
    if (rel_off > arena->used || alloc_len > arena->used - rel_off) {
        return;
    }

    bool can_reclaim = (arena->mark_rx == NULL);
    if (arena->mark_rw != NULL) {
        can_reclaim = arena->mark_rw(arena->user_ctx, rx_base, alloc_len);
    }
    if (can_reclaim) {
        noble_npkg_memset(rx_base, 0, alloc_len);
        if (rel_off + alloc_len == arena->used) {
            arena->used = rel_off;
        }
    }
    arena->unmap_rx_calls++;
}

static uint32_t noble_npkg_baremetal_detect_caps_(void *ctx) {
    const noble_npkg_baremetal_arena_t *arena = (const noble_npkg_baremetal_arena_t *)ctx;
    if (arena == NULL) {
        return 0u;
    }
    return arena->isa_caps;
}

static NOBLE_NPKG_UNUSED noble_npkg_host_port_t noble_npkg_make_baremetal_port(
    noble_npkg_baremetal_arena_t *arena) {
    noble_npkg_host_port_t port;
    port.map_rx = noble_npkg_baremetal_map_rx_;
    port.unmap_rx = noble_npkg_baremetal_unmap_rx_;
    port.detect_cpu_caps = noble_npkg_baremetal_detect_caps_;
    port.ctx = (void *)arena;
    return port;
}

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_NPKG_PORT_BAREMETAL_H */
