// Standalone Linux/x86-64 differential and timing driver. Never a PCC verifier.
#include "../../tools/pqc-silicon-harness/zen5_guard.c"
#include "../../kernels/search/levenshtein.h"
#include "plan.h"
#include "corpus.h"
#include <assert.h>
#include <inttypes.h>
#include <sched.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>

extern noble_lev_kernel paste_scalar, paste_simd;
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
static struct { const char *name; noble_lev_kernel *fn; } arms[] = {
    {"scalar_ra", NULL}, {"scalar_so", NULL}, {"myers_ra", NULL}, {"myers_so", NULL},
    {"paste_scalar", paste_scalar}, {"paste_simd", paste_simd},
};
static size_t n_arms = COUNT(arms);
static uint32_t state = SEED;
static uint32_t next(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

// Classic unit-cost distance, no score transform or bit vectors.
static int64_t oracle(const uint8_t *x, const uint8_t *y, size_t m, size_t n) {
    uint32_t row[1025];
    assert(m < COUNT(row));
    for (size_t j = 0; j <= m; ++j) row[j] = j;
    for (size_t i = 0; i < n; ++i) {
        uint32_t diag = row[0]++;
        for (size_t j = 1; j <= m; ++j) {
            uint32_t a = row[j], b = row[j - 1];
            uint32_t edit = 1 + (a < b ? a : b), sub = diag + (x[j - 1] != y[i]);
            row[j] = edit < sub ? edit : sub;
            diag = a;
        }
    }
    return row[m];
}

static void guard_control(const uint8_t *end) {
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        setrlimit(RLIMIT_CORE, &(struct rlimit){0, 0});
        (void)*(const volatile uint8_t *)end;
        _exit(1);
    }
    int status;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV);
}

static void parity(void) {
    GuardBuf in, work;
    size_t pg = sysconf(_SC_PAGESIZE);
    assert(!alloc_guard_buf(&in, 65536));
    assert(!alloc_guard_buf(&work, noble_lev_context_bytes(1024)));
    uint8_t *lo = in.base + pg, *hi = in.base + in.total_len - pg;
    guard_control(hi);
    const unsigned edges[] = {0,1,2,7,8,15,16,31,32,33,62,63,64,65,66,95,127,128,129,191,192,193,255,256,257,511,512,513,1024};
    for (size_t t = 0; t < GUARD_CASES; ++t) {
        size_t m = t < COUNT(edges)*8 ? edges[t/8] : next() % 155;
        size_t n = m + (t % 3 ? next() % 61 : 0);
        if (t >= GUARD_CASES - 6) {
            m = t % 2 ? 65 : 1;
            n = 32766 + (t % 3);
        }
        // Keep the ranges against opposite guards. Swap their physical order
        // independently of the length order, leaving a large hole between.
        size_t x = (t & 1) ? 0 : (size_t)(hi - lo) - m;
        size_t y = (t & 1) ? (size_t)(hi - lo) - n : 0;
        uint8_t mask = t % 4 == 1 ? 1 : 255;
        for (size_t j = 0; j < m; ++j) lo[x+j] = next() & mask;
        for (size_t j = 0; j < n; ++j) lo[y+j] = next() & mask;
        switch (t % 8) {
        case 0: memcpy(lo+y, lo+x, m); break;
        case 2: memset(lo+x, 0, m); memset(lo+y, 255, n); break;
        case 3: if (m) memcpy(lo+y+1, lo+x, m-1); break;
        case 4: if (m) { memcpy(lo+y, lo+x, m); lo[y+m-1] ^= 128; } break;
        case 5: memset(lo+x, 255, m); memset(lo+y, 255, n); break;
        }
        int64_t want = oracle(lo+x, lo+y, m, n);
        assert(!mprotect(lo, hi-lo, PROT_READ));
        size_t cap = noble_lev_context_bytes(m);
        uint8_t *buf = (t & 2) ? work.base + pg : work.base + work.total_len - pg - cap;
        uint64_t *ctx = (uint64_t *)buf;
        for (size_t k = 0; k < n_arms; ++k) {
            memset(buf, 1 + (t % 255), cap);
            ctx[0] = x;
            ctx[1] = y;
            int clobber;
            int64_t got = call_with_abi_check((sw_fn_t)arms[k].fn, buf, lo, m, n, &clobber);
            if (got != want || clobber || ctx[0] != x || ctx[1] != y) {
                fprintf(stderr, "%s case %zu (%zu,%zu) got %"PRId64" expected %"PRId64" clobber %d\n",
                        arms[k].name, t, m, n, got, want, clobber);
                exit(1);
            }
        }
        assert(!mprotect(lo, hi-lo, PROT_READ | PROT_WRITE));
    }
    free_guard_buf(&in);
    free_guard_buf(&work);
}

static void api_checks(void) {
    _Static_assert(COUNT(model_words) == 20 && COUNT(model_distances) == 190, "model corpus");
    const uint8_t bytes[] = "kittensitting\0\xff";
    const noble_word words[] = {{6,7},{0,6},{0,0},{0,6},{13,2}};
    const int64_t expected[] = {3,7,3,7,6,0,6,6,2,6};
    uint64_t ctx[512];
    for (size_t k = 0; k < 4; ++k) {
        noble_lev_kernel *f = arms[k].fn;
        assert(f(NULL, NULL, 2, 1) == -1);
        assert(f(NULL, NULL, 0, NOBLE_LEV_MAX + 1) == -1);
        assert(f(NULL, NULL, UINT64_MAX, 1) == -1);
        assert(f(NULL, NULL, 1, UINT64_MAX) == -1);
        assert(f(NULL, NULL, 0, NOBLE_LEV_MAX) == NOBLE_LEV_MAX);
        assert(noble_distance(f, bytes, 15, words[0], words[1], ctx, sizeof(ctx)) == 3);
        assert(noble_distance(f, bytes, 15, words[0], words[1], ctx, noble_lev_context_bytes(6)-1) == -2);
        assert(noble_distance(f, bytes, 15, (noble_word){SIZE_MAX,1}, words[1], ctx, sizeof(ctx)) == -1);
        int64_t *out;
        assert(noble_distances(f, NULL, 0, NULL, 0, &out) == 0 && !out);
        assert(noble_distances(f, bytes, 15, words, 1, &out) == 0 && !out);
        assert(noble_distances(f, bytes, 12, words, 1, &out) == -1 && !out);
        assert(noble_distances(f, bytes, 14, words, COUNT(words), &out) == -1 && !out);
        assert(noble_distances(f, bytes, 15, words, SIZE_MAX, &out) == -2 && !out);
        assert(noble_distances(f, bytes, 15, words, COUNT(words), &out) == (int64_t)COUNT(expected));
        assert(!memcmp(out, expected, sizeof(expected)));
        free(out);
        assert(noble_distances(f, model_bytes, sizeof(model_bytes), model_words, COUNT(model_words), &out)
               == (int64_t)COUNT(model_distances));
        assert(!memcmp(out, model_distances, sizeof(model_distances)));
        free(out);
    }
}

static uint64_t ns(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC_RAW, &t));
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void measure(unsigned m, unsigned n, int batch) {
    uint8_t bytes[65536];
    uint64_t ctx[2048];
    noble_word words[WORDS];
    size_t used = 0, count = batch ? WORDS : 2;
    for (size_t i = 0; i < count; i++) {
        size_t len = batch ? 3 + next() % 14 : (i ? n : m);
        words[i] = (noble_word){used, len};
        for (size_t j = 0; j < len; j++) bytes[used++] = 'a' + next() % 26;
    }
    size_t pairs = count*(count-1)/2;
    int64_t expected[WORDS*(WORDS-1)/2];
    size_t at = 0;
    for (size_t i = 0; i < count; i++) {
        for (size_t j = i+1; j < count; j++) {
            expected[at++] = oracle(bytes+words[i].offset, bytes+words[j].offset, words[i].length, words[j].length);
        }
    }
    unsigned reps = batch ? 1 : 1 + 250000 / (m * n);
    // Warm each arm. Rotate the first arm every sample on identical inputs.
    for (unsigned s = 0; s <= SAMPLES; s++) {
        for (size_t i = 0; i < n_arms; i++) {
            size_t k = (i+s) % n_arms;
            noble_lev_kernel *f = arms[k].fn;
            uint64_t start, elapsed;
            if (batch) {
                int64_t *out;
                start = ns();
                int64_t len = noble_distances(f, bytes, used, words, count, &out);
                elapsed = ns() - start;
                assert(len == (int64_t)pairs && !memcmp(out, expected, pairs*sizeof(*out)));
                free(out);
            } else {
                int64_t sum = 0;
                assert(sizeof(ctx) >= noble_lev_context_bytes(m));
                start = ns();
                for (unsigned r = 0; r < reps; r++) sum += noble_lev_pair(f, ctx, bytes, words[0], words[1]);
                elapsed = ns() - start;
                assert(sum == expected[0] * reps);
            }
            if (s) printf("%u,%u,%zu,%s,%u,%u,%"PRIu64"\n", m,n,pairs,arms[k].name,s,reps,elapsed);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    for (int i = 0; i < 4; i++) {
        void *h = dlopen(argv[i+1], RTLD_NOW | RTLD_LOCAL);
        if (!h) { fprintf(stderr, "%s\n", dlerror()); return 2; }
        arms[i].fn = (noble_lev_kernel *)dlsym(h, i < 2 ? "noble_levenshtein_scalar" : "noble_levenshtein");
        if (!arms[i].fn) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    }
    if (!__builtin_cpu_supports("avx512bw") || !__builtin_cpu_supports("avx512vl")) {
        fprintf(stderr, "paste_simd unmeasured: AVX512BW/VL unavailable\n");
        n_arms--;
    }
    cpu_set_t pin;
    CPU_ZERO(&pin);
    int cpu = sched_getcpu();
    assert(cpu >= 0 && cpu < CPU_SETSIZE);
    CPU_SET(cpu, &pin);
    assert(!sched_setaffinity(0, sizeof(pin), &pin));
    api_checks();
    parity();
    printf("guarded,%d,%zu,%d\n", GUARD_CASES, n_arms, cpu);
    for (size_t i = 0; i < COUNT(shapes); i++) measure(shapes[i][0], shapes[i][1], 0);
    measure(0, 0, 1);
    return 0;
}
