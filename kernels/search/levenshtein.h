#ifndef NOBLE_LEVENSHTEIN_H
#define NOBLE_LEVENSHTEIN_H

// Host adapter, System V AMD64. All edit-distance computation is in the two
// .nssa kernels. Pass either symbol to the same pair/batch interface.
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#define NOBLE_LEV_MAX UINT64_C(1073741823)

typedef struct { size_t offset, length; } noble_word;
typedef int64_t noble_lev_kernel(uint64_t *ctx, const uint8_t *bytes, uint64_t m, uint64_t n);
extern noble_lev_kernel noble_levenshtein;
extern noble_lev_kernel noble_levenshtein_scalar;

// The two offsets are followed by dirty scratch. Size is for the shorter
// word, not the sum; no input copying or precomputed masks are needed.
static inline size_t noble_lev_context_bytes(size_t m) {
    return m <= NOBLE_LEV_MAX ? 16 + 2048 + 40 * m : 0;
}

static inline int noble_lev_valid(noble_word w, size_t size) {
    return w.length <= NOBLE_LEV_MAX && w.offset <= size && w.length <= size - w.offset;
}

// Internal: caller validated the spans and reserved a disjoint context.
static inline int64_t noble_lev_pair(noble_lev_kernel *fn, uint64_t *ctx,
                                     const uint8_t *bytes, noble_word x, noble_word y) {
    if (x.length > y.length) {
        noble_word tmp = x;
        x = y;
        y = tmp;
    }
    ctx[0] = x.offset;
    ctx[1] = y.offset;
    return fn(ctx, bytes, x.length, y.length);
}

// Distance or Scalar. Invalid range = -1; insufficient scratch = -2.
static inline int64_t noble_distance(noble_lev_kernel *fn, const uint8_t *bytes, size_t size,
                                      noble_word x, noble_word y, uint64_t *ctx, size_t capacity) {
    if (!fn || (!bytes && size) || !noble_lev_valid(x, size) || !noble_lev_valid(y, size)) return -1;
    size_t m = x.length < y.length ? x.length : y.length;
    if (!m) return (int64_t)(x.length + y.length);
    if (!ctx || capacity < noble_lev_context_bytes(m)) return -2;
    return noble_lev_pair(fn, ctx, bytes, x, y);
}

// Distances or ScalarDistances. Returns count, -1 for invalid input, -2
// for overflow/OOM. On success free(*out); empty batches yield NULL.
static inline int64_t noble_distances(noble_lev_kernel *fn, const uint8_t *bytes, size_t size,
                                       const noble_word *words, size_t count, int64_t **out) {
    if (!out) return -1;
    *out = NULL;
    if (!fn || (!bytes && size) || (!words && count)) return -1;
    if (count < 2) return !count || noble_lev_valid(words[0], size) ? 0 : -1;
    if (count > SIZE_MAX / (count - 1)) return -2;
    size_t pairs = count * (count - 1) / 2;
    if (pairs > SIZE_MAX / sizeof(int64_t)) return -2;
    size_t longest = 0, second = 0;
    for (size_t i = 0; i < count; i++) {
        if (!noble_lev_valid(words[i], size)) return -1;
        size_t len = words[i].length;
        if (len >= longest) {
            second = longest;
            longest = len;
        } else if (len > second) {
            second = len;
        }
    }
    int64_t *result = malloc(pairs * sizeof(*result));
    if (!result) return -2;
    uint64_t *ctx = malloc(noble_lev_context_bytes(second));
    if (!ctx) {
        free(result);
        return -2;
    }
    size_t k = 0;
    for (size_t i = 0; i < count; i++) {
        for (size_t j = i + 1; j < count; j++) {
            result[k++] = noble_lev_pair(fn, ctx, bytes, words[i], words[j]);
        }
    }
    free(ctx);
    *out = result;
    return (int64_t)pairs;
}
#endif
