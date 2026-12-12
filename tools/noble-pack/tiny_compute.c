/*
 * Minimal freestanding static ELF64 compute executable for noble-exec vs stock execve
 * startup benchmarking. Zero libc, zero dynamic linker, pure position-independent code.
 *
 * Build:
 *   NIX_HARDENING_ENABLE="" clang -O2 -fPIC -nostdlib -static -fno-stack-protector \
 *     -falign-functions=1 -falign-loops=1 -Wl,--build-id=none -Wl,-z,noexecstack -Wall -Wextra -Werror \
 *     tiny_compute.c -o tiny_compute.elf
 */

#include <stdint.h>

#define NOBLE_TINY_SEED   0x0123456789ABCDEFULL
#define NOBLE_TINY_ROUNDS 64ULL
#define NOBLE_TINY_EXPECT 0xCF11599FFB987389ULL

static inline uint64_t rotl64(uint64_t x, unsigned r) {
    return (x << r) | (x >> (64u - r));
}

/*
 * Pure PIC compute kernel (zero global/data accesses, System V AMD64 ABI).
 * Callable both from _start (in-ELF execve) and directly via .npkg zero-copy mmap.
 */
__attribute__((noinline, aligned(1), section(".text.noble_tiny_compute")))
uint64_t noble_tiny_compute(uint64_t seed, uint64_t rounds) {
    uint64_t a = seed ^ 0x9E3779B97F4A7C15ULL;
    uint64_t b = 0xBF58476D1CE4E5B9ULL;
    for (uint64_t i = 0; i < rounds; ++i) {
        a += b;
        b = rotl64(b, 13) ^ a;
        a = rotl64(a, 32);
        a ^= (i + 1ULL) * 0x94D049BB133111EBULL;
        b += a;
        a = rotl64(a, 17) ^ b;
    }
    return a ^ b;
}

__attribute__((noreturn, aligned(1)))
void _start(void) {
    uint64_t res = noble_tiny_compute(NOBLE_TINY_SEED, NOBLE_TINY_ROUNDS);
    long status = (res == NOBLE_TINY_EXPECT) ? 0L : 99L;
    __asm__ volatile(
        "syscall"
        :
        : "a"(231L), "D"(status)
        : "rcx", "r11", "memory"
    );
    __builtin_unreachable();
}
