// Test-only C translations of https://pastebin.com/8mRh8GDp, not the
// original compiler's binary. Same packed ABI and scratch reuse as Noble.
#include "../../kernels/search/levenshtein.h"
#include <string.h>

// S(i,j) = i + j - D(i,j); keep two complete rows like ScalarRow.
int64_t paste_scalar(uint64_t *ctx, const uint8_t *io, uint64_t m, uint64_t n) {
    if (!m) return n;
    const uint8_t *x = io + ctx[0], *y = io + ctx[1];
    uint64_t *prev = ctx + 2, *curr = prev + m;
    memset(prev, 0, m * sizeof(*prev));
    for (size_t i = 0; i < n; ++i) {
        uint64_t diagonal = 0, left = 0;
        for (size_t j = 0; j < m; ++j) {
            uint64_t above = prev[j], candidate = diagonal + 1 + (x[j] == y[i]);
            if (candidate < above) candidate = above;
            if (left < candidate) left = candidate;
            curr[j] = left;
            diagonal = above;
        }
        uint64_t *tmp = prev;
        prev = curr;
        curr = tmp;
    }
    return m + n - prev[m - 1];
}

#include <immintrin.h>
// Slide across all 32 lanes, including the 128-bit sublane boundaries.
#define SLIDE(v, before, k) _mm512_permutex2var_epi16((before), _mm512_sub_epi16(positions, _mm512_set1_epi16(k)), (v))
#define PREFIX(k) v = _mm512_min_epi16(v, SLIDE(v, high, k))

__attribute__((target("avx512bw,avx512vl")))
int64_t paste_simd(uint64_t *ctx, const uint8_t *io, uint64_t m, uint64_t n) {
    if (!m) return n;
    if (n > INT16_MAX) return paste_scalar(ctx, io, m, n);
    const uint8_t *x = io + ctx[0], *y = io + ctx[1];
    const __m512i positions = (__m512i)(__v32hi){
        32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,
        48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63};
    const __m512i high = _mm512_set1_epi16(INT16_MAX);
    const __m512i one = _mm512_set1_epi16(1);
    size_t blocks = (m + 31) / 32;
    __m512i_u *letters = (__m512i_u *)(ctx + 2), *prev = letters + blocks, *curr = prev + blocks;
    for (size_t k = 0; k < blocks; ++k) {
        size_t len = m - k * 32;
        __mmask32 mask = len >= 32 ? UINT32_MAX : (1u << len) - 1;
        letters[k] = _mm512_cvtepu8_epi16(_mm256_maskz_loadu_epi8(mask, x + k * 32));
        prev[k] = _mm512_setzero_si512();
    }
    for (size_t i = 0; i < n; ++i) {
        __m512i ch = _mm512_set1_epi16(y[i]);
        __m512i before = _mm512_set1_epi16(i), left = _mm512_add_epi16(before, one);
        for (size_t k = 0; k < blocks; ++k) {
            __m512i above = prev[k], diag = SLIDE(above, before, 1);
            __mmask32 equal = _mm512_cmpeq_epi16_mask(letters[k], ch);
            __m512i v = _mm512_min_epi16(_mm512_add_epi16(above, one),
                                          _mm512_mask_sub_epi16(diag, equal, diag, one));
            PREFIX(1); PREFIX(2); PREFIX(4); PREFIX(8); PREFIX(16);
            curr[k] = _mm512_min_epi16(left, v);
            left = _mm512_permutexvar_epi16(_mm512_set1_epi16(31), curr[k]);
            before = above;
        }
        __m512i_u *tmp = prev;
        prev = curr;
        curr = tmp;
    }
    int16_t value;
    memcpy(&value, (uint8_t *)prev + 2 * (m - 1), sizeof(value));
    return (int64_t)m + value;
}
