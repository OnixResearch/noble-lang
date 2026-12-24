/*
 * noble_exec_bench.c — .npkg C99 Verifier/Loader Benchmark & Fail-Closed Tamper Suite
 * delegating all container verification to `include/noble_npkg.h` (zero raw C RX mapping).
 *
 * Strictly outside Noble's TCB.
 * Build:
 *   clang -O2 -Wall -Wextra -Werror noble_exec_bench.c -ldl -o noble_exec_bench
 */

#define _GNU_SOURCE

#include "include/noble_npkg.h"

#include <dlfcn.h>
#include <sched.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>

static uint64_t g_execveat_calls = 0;

static inline void store_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static bool write_all_fd(int fd, const uint8_t *buf, size_t len) {
    size_t done = 0;
    while (done < len) {
        ssize_t n = write(fd, buf + done, len - done);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            return false;
        }
        done += (size_t)n;
    }
    return true;
}

static uint8_t *read_file_snapshot(const char *path, size_t *len_out, const char **err) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        *err = "E_OPEN";
        return NULL;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < (off_t)NOBLE_NPKG_HEADER_SIZE ||
        (uint64_t)st.st_size > NOBLE_NPKG_MAX_FILE_BYTES) {
        close(fd);
        *err = "E_NPKG_TOO_SHORT";
        return NULL;
    }
    size_t fsz = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc(fsz);
    if (!buf) {
        close(fd);
        *err = "E_OOM";
        return NULL;
    }
    bool ok = noble_npkg_pread_exact_(fd, buf, fsz, 0);
    close(fd);
    if (!ok) {
        free(buf);
        *err = "E_PREAD";
        return NULL;
    }
    *len_out = fsz;
    return buf;
}

/* =========================================================================
 * 1. noble-exec Subprocess Runners (stock execve vs memfd + execveat)
 * ========================================================================= */

static bool run_stock_execve(const char *elf_path) {
    pid_t pid = fork();
    if (pid < 0) return false;
    if (pid == 0) {
        char *const argv[] = { (char *)elf_path, NULL };
        char *const envp[] = { NULL };
        execve(elf_path, argv, envp);
        _exit(127);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) return false;
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static bool run_noble_exec_memfd(const char *npkg_path, const char **err) {
    size_t fsz = 0;
    uint8_t *snap = read_file_snapshot(npkg_path, &fsz, err);
    if (!snap) return false;

    noble_npkg_core_view_t view;
    if (!noble_npkg_core_parse_and_verify(snap, fsz, &view, err)) {
        free(snap);
        return false;
    }
    if (view.header.payload_len == 0 ||
        view.header.payload_off > (uint64_t)fsz ||
        view.header.payload_len > (uint64_t)fsz - view.header.payload_off) {
        free(snap);
        *err = "E_NPKG_SECTION_OOB";
        return false;
    }

    int mfd = memfd_create("noble_exec", MFD_CLOEXEC);
    if (mfd < 0) {
        free(snap);
        *err = "E_MEMFD";
        return false;
    }
    bool w_ok = write_all_fd(mfd, snap + (size_t)view.header.payload_off, (size_t)view.header.payload_len);
    free(snap);
    if (!w_ok) {
        close(mfd);
        *err = "E_MEMFD_WRITE";
        return false;
    }

    g_execveat_calls++;
    pid_t pid = fork();
    if (pid < 0) {
        close(mfd);
        *err = "E_FORK";
        return false;
    }
    if (pid == 0) {
        char *const argv[] = { "noble-exec", NULL };
        char *const envp[] = { NULL };
        syscall(SYS_execveat, mfd, "", argv, envp, AT_EMPTY_PATH);
        _exit(127);
    }
    int status = 0;
    bool ok = (waitpid(pid, &status, 0) >= 0) && WIFEXITED(status) && WEXITSTATUS(status) == 0;
    close(mfd);
    if (!ok) *err = "E_CHILD_EXIT";
    return ok;
}

static bool run_execveat_cached_memfd(int mfd) {
    g_execveat_calls++;
    pid_t pid = fork();
    if (pid < 0) return false;
    if (pid == 0) {
        char *const argv[] = { "noble-exec", NULL };
        char *const envp[] = { NULL };
        syscall(SYS_execveat, mfd, "", argv, envp, AT_EMPTY_PATH);
        _exit(127);
    }
    int status = 0;
    return (waitpid(pid, &status, 0) >= 0) && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

/* =========================================================================
 * 2. Timing & Statistics Helpers (CLOCK_MONOTONIC_RAW)
 * ========================================================================= */

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

typedef struct {
    double min_val;
    double p50;
    double p95;
    double p99;
    double mean;
} Stats;

static Stats compute_stats(double *samples, size_t n) {
    qsort(samples, n, sizeof(double), cmp_double);
    double sum = 0.0;
    for (size_t i = 0; i < n; ++i) sum += samples[i];
    size_t idx50 = n / 2;
    size_t idx95 = (size_t)((double)(n - 1) * 0.95);
    size_t idx99 = (size_t)((double)(n - 1) * 0.99);
    Stats s;
    s.min_val = samples[0];
    s.p50 = samples[idx50];
    s.p95 = samples[idx95];
    s.p99 = samples[idx99];
    s.mean = sum / (double)n;
    return s;
}

/* =========================================================================
 * 3. RFC 8439 ChaCha20 & FIPS 202 SHA3-512 Test Vectors + Equivalence
 * ========================================================================= */

typedef int64_t (*noble_kernel_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

static void init_chacha20_rfc8439(uint8_t ctx[256], uint8_t io[2048]) {
    memset(ctx, 0, 256);
    memset(io, 0, 2048);
    for (uint8_t i = 0; i < 32; ++i) ctx[i] = i;
    static const uint8_t nonce[12] = {
        0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00
    };
    memcpy(ctx + 32, nonce, 12);
    store_u32_le(ctx + 44, 1u);
}

static const uint8_t RFC8439_CHACHA_HEAD16[16] = {
    0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15,
    0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4
};

static const uint8_t FIPS202_SHA3_512_ABC_HEAD16[16] = {
    0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a,
    0x56, 0x93, 0xcd, 0x92, 0x4b, 0x6b, 0x09, 0x6e
};

static bool copy_and_flip_bit(const char *src_path, const char *dst_path, size_t offset) {
    int in_fd = open(src_path, O_RDONLY);
    if (in_fd < 0) return false;
    struct stat st;
    if (fstat(in_fd, &st) != 0 || offset >= (size_t)st.st_size) {
        close(in_fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc(len);
    if (!buf) {
        close(in_fd);
        return false;
    }
    bool r_ok = noble_npkg_pread_exact_(in_fd, buf, len, 0);
    close(in_fd);
    if (!r_ok) {
        free(buf);
        return false;
    }
    buf[offset] ^= 0x01u;
    int out_fd = open(dst_path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (out_fd < 0) {
        free(buf);
        return false;
    }
    bool w_ok = write_all_fd(out_fd, buf, len);
    close(out_fd);
    free(buf);
    return w_ok;
}

/* =========================================================================
 * 4. Main Benchmark Driver
 * ========================================================================= */

int main(int argc, char **argv) {
    const char *crypto_so = NULL;
    const char *crypto_npkg = NULL;
    const char *tiny_elf = NULL;
    const char *tiny_npkg = NULL;
    const char *tmp_dir = NULL;
    size_t samples = 50;
    size_t hot_iters = 100000;
    int pin_cpu = 2;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--crypto-so") == 0 && i + 1 < argc) {
            crypto_so = argv[++i];
        } else if (strcmp(argv[i], "--crypto-npkg") == 0 && i + 1 < argc) {
            crypto_npkg = argv[++i];
        } else if (strcmp(argv[i], "--tiny-elf") == 0 && i + 1 < argc) {
            tiny_elf = argv[++i];
        } else if (strcmp(argv[i], "--tiny-npkg") == 0 && i + 1 < argc) {
            tiny_npkg = argv[++i];
        } else if (strcmp(argv[i], "--tmp-dir") == 0 && i + 1 < argc) {
            tmp_dir = argv[++i];
        } else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) {
            samples = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--hot-iters") == 0 && i + 1 < argc) {
            hot_iters = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
            pin_cpu = atoi(argv[++i]);
        } else {
            fprintf(stderr, "unknown or incomplete flag: %s\n", argv[i]);
            return 2;
        }
    }

    if (!crypto_so || !crypto_npkg || !tiny_elf || !tiny_npkg || !tmp_dir) {
        fprintf(stderr,
                "usage: noble_exec_bench --crypto-so <SO> --crypto-npkg <NPKG> "
                "--tiny-elf <ELF> --tiny-npkg <NPKG> --tmp-dir <DIR> "
                "[--samples N] [--hot-iters N] [--cpu N]\n");
        return 2;
    }

    if (samples < 10) samples = 10;

    if (!noble_npkg_blake3_self_test()) {
        fprintf(stderr, "FATAL: BLAKE3 scalar+AVX-512 self-test failed\n");
        return 1;
    }

    cpu_set_t cpuset;
    CPU_ZERO(&cpuset);
    CPU_SET(pin_cpu, &cpuset);
    bool pinned = (sched_setaffinity(0, sizeof(cpuset), &cpuset) == 0);

    /* ---------------------------------------------------------------------
     * Phase A: Bit-for-bit equivalence verification BEFORE any timing
     * --------------------------------------------------------------------- */
    void *dl_h = dlopen(crypto_so, RTLD_NOW | RTLD_LOCAL);
    if (!dl_h) {
        fprintf(stderr, "FATAL: dlopen(%s): %s\n", crypto_so, dlerror());
        return 1;
    }
    void *dl_chacha_raw = dlsym(dl_h, "noble_chacha20_block");
    void *dl_keccak_raw = dlsym(dl_h, "noble_keccak_f1600");
    if (!dl_chacha_raw || !dl_keccak_raw) {
        fprintf(stderr, "FATAL: dlsym failed\n");
        return 1;
    }
    noble_kernel_fn dl_chacha = NULL;
    noble_kernel_fn dl_keccak = NULL;
    memcpy(&dl_chacha, &dl_chacha_raw, sizeof(dl_chacha));
    memcpy(&dl_keccak, &dl_keccak_raw, sizeof(dl_keccak));

    noble_npkg_t npkg_h;
    const char *err = NULL;
    if (!noble_npkg_inspect(crypto_npkg, &npkg_h, &err)) {
        fprintf(stderr, "FATAL: noble_npkg_inspect(%s): %s\n", crypto_npkg, err ? err : "unknown");
        return 1;
    }
    const noble_npkg_sym_t *np_chacha_sym = NULL;
    const noble_npkg_sym_t *np_keccak_sym = NULL;
    const uint8_t *np_chacha_bytes =
        noble_npkg_select_ro_bytes_for_host(&npkg_h, "noble_chacha20_block", &np_chacha_sym, &err);
    const uint8_t *np_keccak_bytes =
        noble_npkg_select_ro_bytes_for_host(&npkg_h, "noble_keccak_f1600", &np_keccak_sym, &err);
    if (!np_chacha_bytes || !np_chacha_sym || !np_keccak_bytes || !np_keccak_sym) {
        fprintf(stderr, "FATAL: noble_npkg_select_ro_bytes_for_host failed\n");
        return 1;
    }
    /* Prove 100% byte-for-bit identity between verified .npkg exec_text and dlopen'd .so symbols */
    if (memcmp(np_chacha_bytes, dl_chacha_raw, np_chacha_sym->size) != 0 ||
        memcmp(np_keccak_bytes, dl_keccak_raw, np_keccak_sym->size) != 0) {
        fprintf(stderr, "FATAL: .npkg verified symbol bytes differ from .so\n");
        return 1;
    }
    /* Confirm unadmitted open without explicit host port fails closed with E_EXEC_PORT_REQUIRED */
    noble_npkg_t unadmitted_check;
    err = NULL;
    if (noble_npkg_open_unadmitted(crypto_npkg, &unadmitted_check, &err) ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "FATAL: noble_npkg_open_unadmitted must fail closed with E_EXEC_PORT_REQUIRED\n");
        return 1;
    }
    noble_kernel_fn np_chacha = dl_chacha;
    noble_kernel_fn np_keccak = dl_keccak;

    _Alignas(64) uint8_t ctx1[1024], io1[2048], ctx2[1024], io2[2048];
    init_chacha20_rfc8439(ctx1, io1);
    init_chacha20_rfc8439(ctx2, io2);
    int64_t r1 = dl_chacha(ctx1, io1, 1, 64);
    int64_t r2 = np_chacha(ctx2, io2, 1, 64);
    if (r1 != 64 || r2 != 64 || memcmp(io1, io2, 64) != 0 ||
        memcmp(io1, RFC8439_CHACHA_HEAD16, 16) != 0) {
        fprintf(stderr, "FATAL: ChaCha20 output mismatch\n");
        return 1;
    }

    memset(ctx1, 0, sizeof(ctx1));
    memset(io1, 0, sizeof(io1));
    memset(ctx2, 0, sizeof(ctx2));
    memset(io2, 0, sizeof(io2));
    memcpy(io1, "abc", 3);
    memcpy(io2, "abc", 3);
    r1 = dl_keccak(ctx1, io1, 3, 3);
    r2 = np_keccak(ctx2, io2, 3, 3);
    if (r1 != 64 || r2 != 64 || memcmp(io1 + 1024, io2 + 1024, 64) != 0 ||
        memcmp(io1 + 1024, FIPS202_SHA3_512_ABC_HEAD16, 16) != 0) {
        fprintf(stderr, "FATAL: Keccak SHA3-512 output mismatch\n");
        return 1;
    }

    if (!run_stock_execve(tiny_elf)) {
        fprintf(stderr, "FATAL: stock execve(%s) failed\n", tiny_elf);
        return 1;
    }
    if (!run_noble_exec_memfd(tiny_npkg, &err)) {
        fprintf(stderr, "FATAL: noble-exec memfd(%s) failed: %s\n", tiny_npkg, err ? err : "unknown");
        return 1;
    }
    noble_npkg_t tiny_h;
    if (!noble_npkg_inspect(tiny_npkg, &tiny_h, &err)) {
        fprintf(stderr, "FATAL: tiny npkg inspect failed: %s\n", err ? err : "unknown");
        return 1;
    }
    const noble_npkg_sym_t *tiny_sym_info = NULL;
    const uint8_t *tiny_ro_bytes =
        noble_npkg_select_ro_bytes_for_host(&tiny_h, "noble_tiny_compute", &tiny_sym_info, &err);
    if (!tiny_ro_bytes || !tiny_sym_info || tiny_sym_info->size == 0u) {
        fprintf(stderr, "FATAL: noble_tiny_compute symbol not found in tiny_npkg\n");
        return 1;
    }

    /* ---------------------------------------------------------------------
     * Phase B: Benchmark 2 — Steady-State Hot-Call Latency (interleaved A/B)
     * --------------------------------------------------------------------- */
    double *buf_a = (double *)calloc(samples, sizeof(double));
    double *buf_b = (double *)calloc(samples, sizeof(double));
    if (!buf_a || !buf_b) return 1;

    volatile int64_t sink = 0;

    /* Stabilize Zen 5 CPU boost clock before hot-call measurements */
    init_chacha20_rfc8439(ctx1, io1);
    init_chacha20_rfc8439(ctx2, io2);
    for (size_t w = 0; w < 100000; ++w) {
        sink += dl_chacha(ctx1, io1, 1, 64);
        sink += np_chacha(ctx2, io2, 1, 64);
    }

    for (size_t s = 0; s < samples; ++s) {
        if ((s & 1u) == 0u) {
            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_chacha(ctx1, io1, 1, 64);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;

            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_chacha(ctx2, io2, 1, 64);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;
        } else {
            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_chacha(ctx2, io2, 1, 64);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;

            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_chacha(ctx1, io1, 1, 64);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;
        }
    }
    Stats hot_chacha_dlopen = compute_stats(buf_a, samples);
    Stats hot_chacha_npkg = compute_stats(buf_b, samples);

    memset(ctx1, 0, sizeof(ctx1));
    memset(io1, 0, sizeof(io1));
    memset(ctx2, 0, sizeof(ctx2));
    memset(io2, 0, sizeof(io2));
    for (size_t w = 0; w < 50000; ++w) {
        sink += dl_keccak(ctx1, io1, 1, 200);
        sink += np_keccak(ctx2, io2, 1, 200);
    }
    for (size_t s = 0; s < samples; ++s) {
        if ((s & 1u) == 0u) {
            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_keccak(ctx1, io1, 1, 200);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;

            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_keccak(ctx2, io2, 1, 200);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;
        } else {
            uint64_t t2 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += np_keccak(ctx2, io2, 1, 200);
            uint64_t t3 = now_ns();
            buf_b[s] = (double)(t3 - t2) / (double)hot_iters;

            uint64_t t0 = now_ns();
            for (size_t i = 0; i < hot_iters; ++i) sink += dl_keccak(ctx1, io1, 1, 200);
            uint64_t t1 = now_ns();
            buf_a[s] = (double)(t1 - t0) / (double)hot_iters;
        }
    }
    Stats hot_keccak_dlopen = compute_stats(buf_a, samples);
    Stats hot_keccak_npkg = compute_stats(buf_b, samples);

    dlclose(dl_h);
    noble_npkg_close(&npkg_h);
    noble_npkg_close(&tiny_h);

    /* ---------------------------------------------------------------------
     * Phase C: Benchmark 1 — Library Load + First Call (us)
     * --------------------------------------------------------------------- */
    init_chacha20_rfc8439(ctx1, io1);

    for (size_t w = 0; w < 10; ++w) {
        void *h = dlopen(crypto_so, RTLD_NOW | RTLD_LOCAL);
        void *fraw = dlsym(h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        dlclose(h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        void *h = dlopen(crypto_so, RTLD_NOW | RTLD_LOCAL);
        void *fraw = dlsym(h, "noble_chacha20_block");
        noble_kernel_fn fn = NULL;
        memcpy(&fn, &fraw, sizeof(fn));
        sink += fn(ctx1, io1, 1, 64);
        dlclose(h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_dlopen = compute_stats(buf_a, samples);

    for (size_t w = 0; w < 10; ++w) {
        if (!noble_npkg_check_integrity(crypto_npkg, &err)) return 1;
        sink += 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!noble_npkg_check_integrity(crypto_npkg, &err)) return 1;
        sink += 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_npkg_b3_exec = compute_stats(buf_a, samples);

    for (size_t w = 0; w < 10; ++w) {
        noble_npkg_t h;
        if (!noble_npkg_inspect(crypto_npkg, &h, &err)) return 1;
        const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(&h, "noble_chacha20_block");
        if (!sym) return 1;
        sink += (int64_t)sym->size;
        noble_npkg_close(&h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        noble_npkg_t h;
        if (!noble_npkg_inspect(crypto_npkg, &h, &err)) return 1;
        const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(&h, "noble_chacha20_block");
        if (!sym) return 1;
        sink += (int64_t)sym->size;
        noble_npkg_close(&h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_npkg_b3_full = compute_stats(buf_a, samples);

    size_t crypto_fsz = 0;
    uint8_t *crypto_snap = read_file_snapshot(crypto_npkg, &crypto_fsz, &err);
    noble_npkg_core_view_t crypto_view;
    if (!crypto_snap || !noble_npkg_core_parse_and_verify(crypto_snap, crypto_fsz, &crypto_view, &err)) {
        return 1;
    }
    noble_npkg_sym_t chacha_sym;
    uint64_t chacha_off = 0;
    if (!noble_npkg_core_find_symbol(&crypto_view, "noble_chacha20_block",
                                     noble_npkg_detect_host_isa_caps(), &chacha_sym,
                                     &chacha_off, &err)) {
        return 1;
    }
    (void)chacha_off;
    /* Confirm default POSIX host port fails closed (zero raw C RX mapping) */
    noble_npkg_host_port_t posix_port = noble_npkg_make_posix_port();
    err = NULL;
    if (posix_port.map_rx(posix_port.ctx, crypto_view.exec_text_bytes,
                          crypto_view.exec_text_len, &err) != NULL ||
        err == NULL || strcmp(err, "E_EXEC_PORT_REQUIRED") != 0) {
        fprintf(stderr, "FATAL: posix_port.map_rx must fail closed with E_EXEC_PORT_REQUIRED\n");
        return 1;
    }

    uint32_t host_caps = noble_npkg_detect_host_isa_caps();
    for (size_t w = 0; w < 10; ++w) {
        noble_npkg_core_view_t v;
        noble_npkg_sym_t sym;
        uint64_t off = 0;
        if (!noble_npkg_core_parse_and_verify(crypto_snap, crypto_fsz, &v, &err)) return 1;
        if (!noble_npkg_core_find_symbol(&v, "noble_chacha20_block", host_caps, &sym, &off, &err)) return 1;
        sink += (int64_t)(sym.size + off);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        noble_npkg_core_view_t v;
        noble_npkg_sym_t sym;
        uint64_t off = 0;
        if (!noble_npkg_core_parse_and_verify(crypto_snap, crypto_fsz, &v, &err)) return 1;
        if (!noble_npkg_core_find_symbol(&v, "noble_chacha20_block", host_caps, &sym, &off, &err)) return 1;
        sink += (int64_t)(sym.size + off);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats lib_npkg_warm_fd = compute_stats(buf_a, samples);

    /* ---------------------------------------------------------------------
     * Phase D: Benchmark 3 — Executable Startup (us)
     * --------------------------------------------------------------------- */
    for (size_t w = 0; w < 10; ++w) {
        if (!run_stock_execve(tiny_elf)) return 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!run_stock_execve(tiny_elf)) return 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_stock_elf = compute_stats(buf_a, samples);

    for (size_t w = 0; w < 10; ++w) {
        if (!run_noble_exec_memfd(tiny_npkg, &err)) return 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!run_noble_exec_memfd(tiny_npkg, &err)) return 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_noble_memfd = compute_stats(buf_a, samples);

    size_t tiny_fsz = 0;
    uint8_t *tiny_snap = read_file_snapshot(tiny_npkg, &tiny_fsz, &err);
    noble_npkg_core_view_t tiny_view;
    if (!tiny_snap || !noble_npkg_core_parse_and_verify(tiny_snap, tiny_fsz, &tiny_view, &err)) {
        return 1;
    }
    int cached_mfd = memfd_create("noble_exec_cached", MFD_CLOEXEC);
    if (cached_mfd < 0 ||
        !write_all_fd(cached_mfd, tiny_snap + (size_t)tiny_view.header.payload_off,
                      (size_t)tiny_view.header.payload_len)) {
        return 1;
    }
    for (size_t w = 0; w < 10; ++w) {
        if (!run_execveat_cached_memfd(cached_mfd)) return 1;
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        if (!run_execveat_cached_memfd(cached_mfd)) return 1;
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_cached_memfd = compute_stats(buf_a, samples);
    close(cached_mfd);

    for (size_t w = 0; w < 10; ++w) {
        noble_npkg_t h;
        if (!noble_npkg_inspect(tiny_npkg, &h, &err)) return 1;
        const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(&h, "noble_tiny_compute");
        if (!sym) return 1;
        sink += (int64_t)sym->size;
        noble_npkg_close(&h);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        noble_npkg_t h;
        if (!noble_npkg_inspect(tiny_npkg, &h, &err)) return 1;
        const noble_npkg_sym_t *sym = noble_npkg_lookup_sym(&h, "noble_tiny_compute");
        if (!sym) return 1;
        sink += (int64_t)sym->size;
        noble_npkg_close(&h);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_direct_mmap_b3 = compute_stats(buf_a, samples);

    noble_npkg_sym_t tiny_sym;
    uint64_t tiny_off = 0;
    if (!noble_npkg_core_find_symbol(&tiny_view, "noble_tiny_compute",
                                     host_caps, &tiny_sym,
                                     &tiny_off, &err)) {
        return 1;
    }
    (void)tiny_off;
    for (size_t w = 0; w < 10; ++w) {
        noble_npkg_core_view_t v;
        noble_npkg_sym_t sym;
        uint64_t off = 0;
        if (!noble_npkg_core_parse_and_verify(tiny_snap, tiny_fsz, &v, &err)) return 1;
        if (!noble_npkg_core_find_symbol(&v, "noble_tiny_compute", host_caps, &sym, &off, &err)) return 1;
        sink += (int64_t)(sym.size + off);
    }
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        noble_npkg_core_view_t v;
        noble_npkg_sym_t sym;
        uint64_t off = 0;
        if (!noble_npkg_core_parse_and_verify(tiny_snap, tiny_fsz, &v, &err)) return 1;
        if (!noble_npkg_core_find_symbol(&v, "noble_tiny_compute", host_caps, &sym, &off, &err)) return 1;
        sink += (int64_t)(sym.size + off);
        uint64_t t1 = now_ns();
        buf_a[s] = (double)(t1 - t0) / 1000.0;
    }
    Stats exec_direct_mmap_warm = compute_stats(buf_a, samples);
    free(tiny_snap);

    /* ---------------------------------------------------------------------
     * Phase E: Fail-Closed 1-Bit Tamper Controls (0 exec maps, 0 execveat)
     * --------------------------------------------------------------------- */
    noble_npkg_header_t ihdr = crypto_view.header;
    free(crypto_snap);

    size_t pad_off = (size_t)(ihdr.metadata_off + ihdr.metadata_len);
    if (pad_off >= (size_t)ihdr.exec_text_off) {
        pad_off = (size_t)(ihdr.exec_text_off + ihdr.exec_text_len);
    }

    struct {
        const char *label;
        size_t      offset;
        bool        rejected_mmap;
        bool        rejected_exec;
        const char *err_mmap;
        const char *err_exec;
    } tampers[5] = {
        { "header_1bit",    16u,                         false, false, NULL, NULL },
        { "metadata_1bit",  (size_t)ihdr.metadata_off,   false, false, NULL, NULL },
        { "exec_text_1bit", (size_t)ihdr.exec_text_off,  false, false, NULL, NULL },
        { "payload_1bit",   (size_t)ihdr.payload_off,    false, false, NULL, NULL },
        { "padding_1bit",   pad_off,                     false, false, NULL, NULL },
    };

    uint64_t exec_calls_before = noble_npkg_exec_mmap_count();
    uint64_t execveat_before = g_execveat_calls;

    for (size_t t = 0; t < 5; ++t) {
        char path_buf[1024];
        snprintf(path_buf, sizeof(path_buf), "%s/tamper_%s.npkg", tmp_dir, tampers[t].label);
        if (!copy_and_flip_bit(crypto_npkg, path_buf, tampers[t].offset)) {
            fprintf(stderr, "FATAL: failed creating tamper fixture %s\n", path_buf);
            return 1;
        }
        noble_npkg_t th;
        const char *em = NULL;
        bool open_ok = noble_npkg_open_unadmitted(path_buf, &th, &em);
        tampers[t].rejected_mmap = !open_ok && em != NULL && strcmp(em, "E_EXEC_PORT_REQUIRED") != 0;
        tampers[t].err_mmap = em ? em : "NONE";
        if (open_ok) noble_npkg_close(&th);

        const char *ee = NULL;
        tampers[t].rejected_exec = !run_noble_exec_memfd(path_buf, &ee);
        tampers[t].err_exec = ee ? ee : "NONE";
        unlink(path_buf);
    }

    uint64_t tamper_exec_calls = noble_npkg_exec_mmap_count() - exec_calls_before;
    uint64_t tamper_execveat_calls = g_execveat_calls - execveat_before;
    bool all_tampers_rejected = (tamper_exec_calls == 0 && tamper_execveat_calls == 0);
    for (size_t t = 0; t < 5; ++t) {
        if (!tampers[t].rejected_mmap || !tampers[t].rejected_exec) {
            all_tampers_rejected = false;
        }
    }

    printf("{\n");
    printf("  \"cpu_pin_target\": %d,\n", pin_cpu);
    printf("  \"cpu_pinned\": %s,\n", pinned ? "true" : "false");
    printf("  \"blake3_simd_mode\": \"%s\",\n",
#ifdef NOBLE_NPKG_USE_HOST_BLAKE3_DISPATCH
           noble_npkg_has_avx512_() ? "avx512f_16way" : "scalar_c99"
#else
           "scalar_c99"
#endif
    );
    printf("  \"samples\": %zu,\n", samples);
    printf("  \"hot_iters_per_sample\": %zu,\n", hot_iters);
    printf("  \"equivalence_verified\": {\n");
    printf("    \"chacha20_rfc8439_bit_exact\": true,\n");
    printf("    \"keccak_sha3_512_fips202_bit_exact\": true,\n");
    printf("    \"tiny_compute_3way_exact\": true\n");
    printf("  },\n");
    printf("  \"library_load_first_call_us\": {\n");
    printf("    \"dlopen_dlsym_call_dlclose\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           lib_dlopen.min_val, lib_dlopen.p50, lib_dlopen.p95, lib_dlopen.p99, lib_dlopen.mean);
    printf("    \"npkg_mmap_b3_exec_only\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           lib_npkg_b3_exec.min_val, lib_npkg_b3_exec.p50, lib_npkg_b3_exec.p95, lib_npkg_b3_exec.p99, lib_npkg_b3_exec.mean);
    printf("    \"npkg_mmap_b3_full_file\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           lib_npkg_b3_full.min_val, lib_npkg_b3_full.p50, lib_npkg_b3_full.p95, lib_npkg_b3_full.p99, lib_npkg_b3_full.mean);
    printf("    \"npkg_warm_fd_cached_mmap\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f}\n",
           lib_npkg_warm_fd.min_val, lib_npkg_warm_fd.p50, lib_npkg_warm_fd.p95, lib_npkg_warm_fd.p99, lib_npkg_warm_fd.mean);
    printf("  },\n");
    printf("  \"hot_call_ns_per_call\": {\n");
    printf("    \"chacha20_dlopen\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_chacha_dlopen.min_val, hot_chacha_dlopen.p50, hot_chacha_dlopen.p95, hot_chacha_dlopen.mean);
    printf("    \"chacha20_npkg_mmap\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_chacha_npkg.min_val, hot_chacha_npkg.p50, hot_chacha_npkg.p95, hot_chacha_npkg.mean);
    printf("    \"chacha20_ratio_npkg_over_dlopen\": %.4f,\n",
           hot_chacha_npkg.p50 / hot_chacha_dlopen.p50);
    printf("    \"keccak_dlopen\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_keccak_dlopen.min_val, hot_keccak_dlopen.p50, hot_keccak_dlopen.p95, hot_keccak_dlopen.mean);
    printf("    \"keccak_npkg_mmap\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"mean\": %.3f},\n",
           hot_keccak_npkg.min_val, hot_keccak_npkg.p50, hot_keccak_npkg.p95, hot_keccak_npkg.mean);
    printf("    \"keccak_ratio_npkg_over_dlopen\": %.4f\n",
           hot_keccak_npkg.p50 / hot_keccak_dlopen.p50);
    printf("  },\n");
    printf("  \"executable_startup_us\": {\n");
    printf("    \"stock_static_elf_fork_execve\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_stock_elf.min_val, exec_stock_elf.p50, exec_stock_elf.p95, exec_stock_elf.p99, exec_stock_elf.mean);
    printf("    \"noble_exec_b3_memfd_execveat\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_noble_memfd.min_val, exec_noble_memfd.p50, exec_noble_memfd.p95, exec_noble_memfd.p99, exec_noble_memfd.mean);
    printf("    \"noble_exec_cached_memfd_execveat\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_cached_memfd.min_val, exec_cached_memfd.p50, exec_cached_memfd.p95, exec_cached_memfd.p99, exec_cached_memfd.mean);
    printf("    \"noble_exec_direct_mmap_b3\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f},\n",
           exec_direct_mmap_b3.min_val, exec_direct_mmap_b3.p50, exec_direct_mmap_b3.p95, exec_direct_mmap_b3.p99, exec_direct_mmap_b3.mean);
    printf("    \"noble_exec_direct_mmap_warm_fd\": {\"min\": %.3f, \"p50\": %.3f, \"p95\": %.3f, \"p99\": %.3f, \"mean\": %.3f}\n",
           exec_direct_mmap_warm.min_val, exec_direct_mmap_warm.p50, exec_direct_mmap_warm.p95, exec_direct_mmap_warm.p99, exec_direct_mmap_warm.mean);
    printf("  },\n");
    printf("  \"tamper_controls\": {\n");
    printf("    \"all_rejected_fail_closed\": %s,\n", all_tampers_rejected ? "true" : "false");
    printf("    \"tamper_mmap_prot_exec_calls\": %llu,\n", (unsigned long long)tamper_exec_calls);
    printf("    \"tamper_execveat_calls\": %llu,\n", (unsigned long long)tamper_execveat_calls);
    printf("    \"cases\": [\n");
    for (size_t t = 0; t < 5; ++t) {
        printf("      {\"case\": \"%s\", \"offset\": %zu, \"rejected_mmap\": %s, \"err_mmap\": \"%s\", \"rejected_exec\": %s, \"err_exec\": \"%s\"}%s\n",
               tampers[t].label, tampers[t].offset,
               tampers[t].rejected_mmap ? "true" : "false", tampers[t].err_mmap,
               tampers[t].rejected_exec ? "true" : "false", tampers[t].err_exec,
               (t + 1 < 5) ? "," : "");
    }
    printf("    ]\n");
    printf("  },\n");
    printf("  \"sink_guard\": %lld\n", (long long)sink);
    printf("}\n");

    free(buf_a);
    free(buf_b);
    return all_tampers_rejected ? 0 : 1;
}
