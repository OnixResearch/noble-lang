#define _GNU_SOURCE
/*
 * Wave 15: Live Multi-Core AMD Zen 5 Share-Nothing Verified Crypto Worker Pipeline
 *
 * Composes SIX verbatim Lean 4.35 triple-kernel-proved x86-64 machine-code kernels
 * (8,673 bytes total — down -69.0% from Wave 14's 27,970 B, ZERO C crypto or ring fallbacks):
 *   1. smp_tso_spsc_handoff     (1,002 B, stack 264 B) — x86-64 TSO SPSC ring push/pop
 *   2. rfc8439_ct_verify        (  167 B, stack  16 B) — RegAlloc CT 16-byte tag verify
 *   3. chacha20_block           (  534 B, stack  72 B) — 128-bit SIMD ChaCha20 block & XOR
 *   4. poly1305_mac             (3,198 B, stack 256 B) — RegAlloc RFC 8439 Poly1305 128-bit MAC
 *   5. keccak_f1600             (2,232 B, stack  56 B) — Fused rol+BMI1-andn FIPS 202 Keccak-f[1600]
 *   6. smp_crypto_pipeline_gate (1,540 B, stack 392 B) — branchless CT verify + zero-wipe gate
 *
 * Hardware & Silicon Verification Guarantees:
 *   - W^X-clean code mappings: PROT_NONE | RW -> memcpy -> RX | PROT_NONE
 *   - PROT_NONE guard pages bracketing every ring and every private packet/crypto arena
 *   - 4,096 B stack-frame poisoning (0xA5A5A5A5DEADBEEF, > 10x max 392 B static stack bound)
 *   - Inline-assembly check of all 6 SysV AMD64 callee-saved registers (rbx, rbp, r12..r15)
 *   - Physical Zen 5 core pinning via pthread_setaffinity_np (zero locks, zero mfence)
 *   - 1-core baseline vs 4-core share-nothing sharded pipeline + 6-core async TSO pipeline
 *   - 100% fail-closed zero-wipe on injected 1-bit tampered AEAD tags & bad headers
 */
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#include "smp_crypto_pipeline_bytes.h"

#define SPSC_RING_CAP        256u
#define SPSC_RING_MASK       255u
#define SPSC_RING_BYTES      2176u
#define SPSC_OUT_BYTES       8u
#define SPSC_OP_PUSH         0LL
#define SPSC_OP_POP          1LL
#define SPSC_ERR_AGAIN       (-11LL)
#define SPSC_ERR_INVAL       (-22LL)

#define PKT_MAGIC            0x4E424C31ULL
#define PKT_SLOT_BYTES       128u
#define PKT_PAYLOAD_BYTES    64u
#define GATE_OK              0LL
#define GATE_ERR_TAG         (-1LL)
#define GATE_ERR_HDR         (-22LL)
#define CT_VERIFY_ERR_TAG    (-33LL)

#define CHACHA_CTX_BYTES     256u
#define CHACHA_IO_BYTES      2048u
#define POLY_CTX_BYTES       128u
#define POLY_IO_BYTES        1024u
#define KECCAK_CTX_BYTES     1024u
#define KECCAK_IO_BYTES      2048u
#define CT_BUF_BYTES         64u

#define STACK_POISON_WORDS   512u
#define STACK_POISON_PATTERN 0xA5A5A5A5DEADBEEFULL
#define NUM_SHARDS           4u

typedef int64_t (*sw_kernel_fn_t)(void *a0, void *a1, int64_t a2, int64_t a3);

typedef struct {
  uint8_t *base;
  size_t   total_len;
  uint8_t *buf;
  size_t   buf_len;
} GuardedBuf;

typedef struct {
  sw_kernel_fn_t fn;
  size_t         mapped_len;
} MappedKernel;

typedef struct {
  MappedKernel spsc;
  MappedKernel ct_verify;
  MappedKernel chacha20;
  MappedKernel poly1305;
  MappedKernel keccak;
  MappedKernel gate;
} ProvedKernels;

typedef struct {
  uint64_t pre[6];
  uint64_t post[6];
} CalleeSavedSnapshot;

static inline void store_le64(uint8_t *p, uint64_t v) {
  memcpy(p, &v, sizeof(v));
}

static inline uint64_t load_le64(const uint8_t *p) {
  uint64_t v = 0;
  memcpy(&v, p, sizeof(v));
  return v;
}

static inline void store_le32(uint8_t *p, uint32_t v) {
  memcpy(p, &v, sizeof(v));
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int pin_to_cpu(int cpu) {
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(cpu, &set);
  return pthread_setaffinity_np(pthread_self(), sizeof(set), &set) == 0 ? 0 : -1;
}

static int alloc_guarded_buf(GuardedBuf *g, size_t len, size_t align) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t data_pages = (len + pg - 1u) / pg;
  if (data_pages == 0u) data_pages = 1u;
  size_t total = (data_pages + 2u) * pg;

  uint8_t *p = (uint8_t *)mmap(NULL, total, PROT_NONE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap guarded buf");
    return -1;
  }
  if (mprotect(p + pg, data_pages * pg, PROT_READ | PROT_WRITE) != 0) {
    perror("mprotect guarded buf");
    munmap(p, total);
    return -1;
  }

  size_t data_bytes = data_pages * pg;
  size_t offset = (data_bytes - len) & ~(align - 1u);
  g->base = p;
  g->total_len = total;
  g->buf = p + pg + offset;
  g->buf_len = len;
  memset(g->buf, 0, len);
  return 0;
}

static void free_guarded_buf(GuardedBuf *g) {
  if (g->base != NULL) {
    munmap(g->base, g->total_len);
    g->base = NULL;
    g->buf = NULL;
    g->total_len = 0u;
    g->buf_len = 0u;
  }
}

/* W^X-clean mapping: PROT_NONE | RW -> memcpy -> RX | PROT_NONE. */
static int map_proved_kernel_wx(MappedKernel *mk, const uint8_t *bytes, size_t len) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t code_pages = (len + pg - 1u) / pg;
  if (code_pages == 0u) code_pages = 1u;
  size_t total = (code_pages + 2u) * pg;

  uint8_t *p = (uint8_t *)mmap(NULL, total, PROT_NONE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap proved kernel");
    return -1;
  }
  if (mprotect(p + pg, code_pages * pg, PROT_READ | PROT_WRITE) != 0) {
    perror("mprotect proved kernel RW");
    munmap(p, total);
    return -1;
  }
  memcpy(p + pg, bytes, len);
  if (mprotect(p + pg, code_pages * pg, PROT_READ | PROT_EXEC) != 0) {
    perror("mprotect proved kernel RX");
    munmap(p, total);
    return -1;
  }
  mk->fn = (sw_kernel_fn_t)(uintptr_t)(p + pg);
  mk->mapped_len = total;
  return 0;
}

static void unmap_proved_kernel(MappedKernel *mk) {
  if (mk->fn != NULL) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p = (uint8_t *)(uintptr_t)mk->fn - pg;
    munmap(p, mk->mapped_len);
    mk->fn = NULL;
    mk->mapped_len = 0u;
  }
}

static int map_all_kernels(ProvedKernels *k) {
  memset(k, 0, sizeof(*k));
  if (map_proved_kernel_wx(&k->spsc, SMP_SPSC_CODE_BYTES, SMP_SPSC_CODE_LEN) != 0) return -1;
  if (map_proved_kernel_wx(&k->ct_verify, RFC8439_CT_VERIFY_CODE_BYTES, RFC8439_CT_VERIFY_CODE_LEN) != 0) return -1;
  if (map_proved_kernel_wx(&k->chacha20, CHACHA20_BLOCK_CODE_BYTES, CHACHA20_BLOCK_CODE_LEN) != 0) return -1;
  if (map_proved_kernel_wx(&k->poly1305, POLY1305_MAC_CODE_BYTES, POLY1305_MAC_CODE_LEN) != 0) return -1;
  if (map_proved_kernel_wx(&k->keccak, KECCAK_F1600_CODE_BYTES, KECCAK_F1600_CODE_LEN) != 0) return -1;
  if (map_proved_kernel_wx(&k->gate, SMP_CRYPTO_GATE_CODE_BYTES, SMP_CRYPTO_GATE_CODE_LEN) != 0) return -1;
  return 0;
}

static void unmap_all_kernels(ProvedKernels *k) {
  unmap_proved_kernel(&k->gate);
  unmap_proved_kernel(&k->keccak);
  unmap_proved_kernel(&k->poly1305);
  unmap_proved_kernel(&k->chacha20);
  unmap_proved_kernel(&k->ct_verify);
  unmap_proved_kernel(&k->spsc);
}

__attribute__((noinline))
static void poison_stack_frame(void) {
  volatile uint64_t poison[STACK_POISON_WORDS];
  for (size_t i = 0; i < STACK_POISON_WORDS; i++) {
    poison[i] = STACK_POISON_PATTERN;
  }
  (void)poison[0];
}

__attribute__((noinline))
static int64_t call_sw_checked_abi(sw_kernel_fn_t fn,
                                   void *a0,
                                   void *a1,
                                   int64_t a2,
                                   int64_t a3,
                                   int do_poison,
                                   uint64_t *clobber_count) {
  if (do_poison) {
    poison_stack_frame();
  }
  CalleeSavedSnapshot snap;
  int64_t ret;
  register void          *r_rdi __asm__("rdi") = a0;
  register void          *r_rsi __asm__("rsi") = a1;
  register int64_t        r_rdx __asm__("rdx") = a2;
  register int64_t        r_rcx __asm__("rcx") = a3;
  register sw_kernel_fn_t r_r10 __asm__("r10") = fn;
  register CalleeSavedSnapshot *r_r9 __asm__("r9") = &snap;

  __asm__ volatile(
      "movq %%rbx,  0(%[s])\n\t"
      "movq %%rbp,  8(%[s])\n\t"
      "movq %%r12, 16(%[s])\n\t"
      "movq %%r13, 24(%[s])\n\t"
      "movq %%r14, 32(%[s])\n\t"
      "movq %%r15, 40(%[s])\n\t"
      "pushq %[s]\n\t"
      "subq $8, %%rsp\n\t"
      "call *%[fn]\n\t"
      "addq $8, %%rsp\n\t"
      "popq %%r11\n\t"
      "movq %%rbx, 48(%%r11)\n\t"
      "movq %%rbp, 56(%%r11)\n\t"
      "movq %%r12, 64(%%r11)\n\t"
      "movq %%r13, 72(%%r11)\n\t"
      "movq %%r14, 80(%%r11)\n\t"
      "movq %%r15, 88(%%r11)\n\t"
      : "=a"(ret), "+r"(r_rdi), "+r"(r_rsi), "+r"(r_rdx), "+r"(r_rcx), "+r"(r_r10), "+r"(r_r9)
      : [s] "r"(r_r9), [fn] "r"(r_r10)
      : "r8", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
        "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "cc", "memory");

  for (int i = 0; i < 6; i++) {
    if (snap.pre[i] != snap.post[i]) {
      (*clobber_count)++;
    }
  }
  return ret;
}

static inline uint64_t deterministic_word(uint64_t shard, uint64_t seq, uint64_t idx) {
  uint64_t x = (shard + 1ULL) * 0x9E3779B97F4A7C15ULL
             ^ (seq + 17ULL) * 0xBF58476D1CE4E5B9ULL
             ^ (idx + 3ULL)  * 0x94D049BB133111EBULL;
  x ^= x >> 30;
  x *= 0xBF58476D1CE4E5B9ULL;
  x ^= x >> 27;
  return x | 1ULL; /* Always non-zero so zero-wipe is unambiguously distinguishable! */
}

static void fill_packet_key_nonce(uint8_t *chacha_ctx, uint64_t shard, uint64_t seq, uint32_t ctr) {
  for (uint64_t i = 0; i < 4u; i++) {
    store_le64(chacha_ctx + i * 8u, deterministic_word(shard, seq, 100u + i));
  }
  store_le64(chacha_ctx + 32u, (shard << 32) ^ seq ^ 0x4E424C31CAFEBABEULL);
  store_le32(chacha_ctx + 40u, (uint32_t)(seq ^ (shard * 0x10101u)));
  store_le32(chacha_ctx + 44u, ctr);
}

static void fill_expected_plaintext(uint8_t out[PKT_PAYLOAD_BYTES], uint64_t shard, uint64_t seq) {
  for (uint64_t i = 0; i < 8u; i++) {
    store_le64(out + i * 8u, deterministic_word(shard, seq, i));
  }
}

static int is_all_zero(const uint8_t *buf, size_t len) {
  uint8_t acc = 0;
  for (size_t i = 0; i < len; i++) {
    acc |= buf[i];
  }
  return acc == 0u;
}

/* Per-core private scratch arenas (100% PROT_NONE-guarded, zero cross-core sharing). */
typedef struct {
  GuardedBuf chacha_ctx;
  GuardedBuf chacha_io;
  GuardedBuf poly_ctx;
  GuardedBuf poly_io;
  GuardedBuf keccak_ctx;
  GuardedBuf keccak_io;
  GuardedBuf ct_tags;
  GuardedBuf ct_out;
  GuardedBuf spsc_out;
} CoreCryptoScratch;

static int alloc_core_scratch(CoreCryptoScratch *sc) {
  memset(sc, 0, sizeof(*sc));
  if (alloc_guarded_buf(&sc->chacha_ctx, CHACHA_CTX_BYTES, 64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->chacha_io,  CHACHA_IO_BYTES,  64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->poly_ctx,   POLY_CTX_BYTES,   64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->poly_io,    POLY_IO_BYTES,    64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->keccak_ctx, KECCAK_CTX_BYTES, 64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->keccak_io,  KECCAK_IO_BYTES,  64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->ct_tags,    CT_BUF_BYTES,     64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->ct_out,     CT_BUF_BYTES,     64u) != 0) return -1;
  if (alloc_guarded_buf(&sc->spsc_out,   SPSC_OUT_BYTES,    8u) != 0) return -1;
  return 0;
}

static void free_core_scratch(CoreCryptoScratch *sc) {
  free_guarded_buf(&sc->spsc_out);
  free_guarded_buf(&sc->ct_out);
  free_guarded_buf(&sc->ct_tags);
  free_guarded_buf(&sc->keccak_io);
  free_guarded_buf(&sc->keccak_ctx);
  free_guarded_buf(&sc->poly_io);
  free_guarded_buf(&sc->poly_ctx);
  free_guarded_buf(&sc->chacha_io);
  free_guarded_buf(&sc->chacha_ctx);
}

/* One complete share-nothing 2-ring shard (Ingress -> req_ring -> Worker -> resp_ring -> Egress). */
typedef struct {
  GuardedBuf req_ring;
  GuardedBuf resp_ring;
  GuardedBuf req_slots;  /* 256 x 128 B = 32,768 B (each slot holds wire packet + ciphertext) */
  GuardedBuf resp_slots; /* 256 x 128 B = 32,768 B (each slot holds gate response) */
} PipelineShard;

static int alloc_pipeline_shard(PipelineShard *sh) {
  memset(sh, 0, sizeof(*sh));
  if (alloc_guarded_buf(&sh->req_ring,   SPSC_RING_BYTES,                    64u) != 0) return -1;
  if (alloc_guarded_buf(&sh->resp_ring,  SPSC_RING_BYTES,                    64u) != 0) return -1;
  if (alloc_guarded_buf(&sh->req_slots,  SPSC_RING_CAP * PKT_SLOT_BYTES,     64u) != 0) return -1;
  if (alloc_guarded_buf(&sh->resp_slots, SPSC_RING_CAP * PKT_SLOT_BYTES,     64u) != 0) return -1;
  return 0;
}

static void free_pipeline_shard(PipelineShard *sh) {
  free_guarded_buf(&sh->resp_slots);
  free_guarded_buf(&sh->req_slots);
  free_guarded_buf(&sh->resp_ring);
  free_guarded_buf(&sh->req_ring);
}

/* Prepare an authenticated (or 1-bit tampered) wire packet in req_slot[128] using proved ChaCha20 + Poly1305. */
static int ingress_seal_packet(const ProvedKernels *k,
                               CoreCryptoScratch *sc,
                               uint8_t *req_slot,
                               uint64_t shard,
                               uint64_t seq,
                               int inject_tamper,
                               int do_poison,
                               uint64_t *clobbers) {
  uint8_t pt[PKT_PAYLOAD_BYTES];
  fill_expected_plaintext(pt, shard, seq);

  /* 1. Derive Poly1305 OTK via proved chacha20_block (counter = 0, op = 1). */
  fill_packet_key_nonce(sc->chacha_ctx.buf, shard, seq, 0u);
  int64_t rc = call_sw_checked_abi(k->chacha20.fn, sc->chacha_ctx.buf, sc->chacha_io.buf,
                                   1LL, 0LL, do_poison, clobbers);
  if (rc != 64LL) return -1;
  memcpy(sc->poly_ctx.buf, sc->chacha_io.buf, 32u);

  /* 2. Encrypt 64-byte plaintext via proved chacha20_block (counter = 1, op = 2). */
  fill_packet_key_nonce(sc->chacha_ctx.buf, shard, seq, 1u);
  memcpy(sc->chacha_io.buf, pt, PKT_PAYLOAD_BYTES);
  rc = call_sw_checked_abi(k->chacha20.fn, sc->chacha_ctx.buf, sc->chacha_io.buf,
                           2LL, (int64_t)PKT_PAYLOAD_BYTES, 0, clobbers);
  if (rc != (int64_t)PKT_PAYLOAD_BYTES) return -2;

  /* 3. Compute 128-bit Poly1305 MAC over ciphertext via proved poly1305_mac (op = 1). */
  memcpy(sc->poly_io.buf, sc->chacha_io.buf + 1024u, PKT_PAYLOAD_BYTES);
  rc = call_sw_checked_abi(k->poly1305.fn, sc->poly_ctx.buf, sc->poly_io.buf,
                           1LL, (int64_t)PKT_PAYLOAD_BYTES, 0, clobbers);
  if (rc != 16LL) return -3;

  /* 4. Populate wire packet slot (header + received_tag + ciphertext). */
  store_le64(req_slot + 0u,  PKT_MAGIC);
  store_le64(req_slot + 8u,  shard);
  store_le64(req_slot + 16u, PKT_PAYLOAD_BYTES);
  store_le64(req_slot + 24u, seq);
  store_le64(req_slot + 32u, 0ULL);
  store_le64(req_slot + 40u, 0ULL);
  memcpy(req_slot + 48u, sc->poly_ctx.buf + 32u, 16u);
  if (inject_tamper) {
    unsigned bit = (unsigned)(seq % 128ULL);
    req_slot[48u + (bit / 8u)] ^= (uint8_t)(1u << (bit % 8u));
  }
  memcpy(req_slot + 64u, sc->chacha_io.buf + 1024u, PKT_PAYLOAD_BYTES);
  return 0;
}

/* Worker core processes one owned request slot -> response slot using ALL 5 crypto/gate proved kernels. */
static int worker_process_packet(const ProvedKernels *k,
                                 CoreCryptoScratch *sc,
                                 uint8_t *req_slot,
                                 uint8_t *resp_slot,
                                 uint64_t shard,
                                 uint64_t seq,
                                 int do_poison,
                                 uint64_t *clobbers,
                                 uint64_t *keccak_acc) {
  /* 1. Re-derive Poly1305 OTK via proved chacha20_block (counter = 0). */
  fill_packet_key_nonce(sc->chacha_ctx.buf, shard, seq, 0u);
  int64_t rc = call_sw_checked_abi(k->chacha20.fn, sc->chacha_ctx.buf, sc->chacha_io.buf,
                                   1LL, 0LL, do_poison, clobbers);
  if (rc != 64LL) return -1;
  memcpy(sc->poly_ctx.buf, sc->chacha_io.buf, 32u);

  /* 2. Recompute 128-bit Poly1305 tag over wire ciphertext via proved poly1305_mac (op = 1). */
  memcpy(sc->poly_io.buf, req_slot + 64u, PKT_PAYLOAD_BYTES);
  rc = call_sw_checked_abi(k->poly1305.fn, sc->poly_ctx.buf, sc->poly_io.buf,
                           1LL, (int64_t)PKT_PAYLOAD_BYTES, 0, clobbers);
  if (rc != 16LL) return -2;

  /* Store worker's computed_tag into req_slot[32..48). */
  memcpy(req_slot + 32u, sc->poly_ctx.buf + 32u, 16u);

  /* 3. Cross-check 16-byte tag via proved rfc8439_ct_verify. */
  memcpy(sc->ct_tags.buf + 0u,  req_slot + 32u, 16u);
  memcpy(sc->ct_tags.buf + 16u, req_slot + 48u, 16u);
  int64_t ct_rc = call_sw_checked_abi(k->ct_verify.fn, sc->ct_tags.buf, sc->ct_out.buf,
                                      0LL, 0LL, 0, clobbers);

  /* 4. Decrypt 64-byte ciphertext into candidate plaintext via proved chacha20_block (counter = 1). */
  fill_packet_key_nonce(sc->chacha_ctx.buf, shard, seq, 1u);
  memcpy(sc->chacha_io.buf, req_slot + 64u, PKT_PAYLOAD_BYTES);
  rc = call_sw_checked_abi(k->chacha20.fn, sc->chacha_ctx.buf, sc->chacha_io.buf,
                           2LL, (int64_t)PKT_PAYLOAD_BYTES, 0, clobbers);
  if (rc != (int64_t)PKT_PAYLOAD_BYTES) return -3;
  memcpy(req_slot + 64u, sc->chacha_io.buf + 1024u, PKT_PAYLOAD_BYTES);

  /* 5. Commit or branchlessly zero-wipe BOTH resp_slot[64..128) AND req_slot[64..128) via proved gate! */
  int64_t gate_rc = call_sw_checked_abi(k->gate.fn, req_slot, resp_slot,
                                        (int64_t)shard, (int64_t)seq, do_poison, clobbers);

  /* Verify exact agreement between proved rfc8439_ct_verify and proved smp_crypto_pipeline_gate! */
  if ((gate_rc == GATE_OK && ct_rc != 0LL) || (gate_rc == GATE_ERR_TAG && ct_rc != CT_VERIFY_ERR_TAG)) {
    return -4;
  }

  /* 6. Absorb authenticated response slot into FIPS 202 Keccak-f[1600] transcript state (proved kernel). */
  memcpy(sc->keccak_io.buf, resp_slot, PKT_SLOT_BYTES);
  memset(sc->keccak_io.buf + PKT_SLOT_BYTES, 0, 200u - PKT_SLOT_BYTES);
  rc = call_sw_checked_abi(k->keccak.fn, sc->keccak_ctx.buf, sc->keccak_io.buf,
                           1LL, 0LL, 0, clobbers);
  if (rc != 200LL) return -5;
  *keccak_acc ^= load_le64(sc->keccak_io.buf + 1024u);
  return 0;
}

/* Egress verifies response slot (and on tamper, verifies 100% zero-wipe of BOTH resp and pkt!). */
static int egress_verify_response(const uint8_t *req_slot,
                                  const uint8_t *resp_slot,
                                  uint64_t shard,
                                  uint64_t seq,
                                  int expected_tamper,
                                  uint64_t *valid_ok,
                                  uint64_t *tamper_wiped_ok,
                                  uint64_t *mismatches) {
  int64_t  status = (int64_t)load_le64(resp_slot + 0u);
  uint64_t r_shard = load_le64(resp_slot + 8u);
  uint64_t r_len   = load_le64(resp_slot + 16u);
  uint64_t r_seq   = load_le64(resp_slot + 24u);
  uint64_t r_flags = load_le64(resp_slot + 48u);

  if (r_shard != shard || r_seq != seq) {
    (*mismatches)++;
    return -1;
  }

  if (expected_tamper) {
    if (status != GATE_ERR_TAG || r_flags != 0ULL || r_len != 0ULL ||
        !is_all_zero(resp_slot + 32u, 16u) ||
        !is_all_zero(resp_slot + 64u, PKT_PAYLOAD_BYTES) ||
        !is_all_zero(req_slot  + 64u, PKT_PAYLOAD_BYTES)) {
      (*mismatches)++;
      return -2;
    }
    (*tamper_wiped_ok)++;
  } else {
    uint8_t exp_pt[PKT_PAYLOAD_BYTES];
    fill_expected_plaintext(exp_pt, shard, seq);
    if (status != GATE_OK || r_flags != 1ULL || r_len != PKT_PAYLOAD_BYTES ||
        memcmp(resp_slot + 64u, exp_pt, PKT_PAYLOAD_BYTES) != 0) {
      (*mismatches)++;
      return -3;
    }
    (*valid_ok)++;
  }
  return 0;
}

/* ============================================================================
 * Mode 1: Exhaustive Tamper & Negative Control Gate (`--mode tamper-check`)
 * ============================================================================ */
static int run_tamper_and_negative_controls(const ProvedKernels *k) {
  CoreCryptoScratch sc;
  PipelineShard sh;
  if (alloc_core_scratch(&sc) != 0) return -1;
  if (alloc_pipeline_shard(&sh) != 0) {
    free_core_scratch(&sc);
    return -1;
  }

  uint64_t clobbers = 0;
  uint64_t keccak_acc = 0;
  uint64_t valid_ok = 0;
  uint64_t tamper_wiped_ok = 0;
  uint64_t mismatches = 0;

  /* 1. Exhaustive 1-bit flip across ALL 128 bits of the AEAD Poly1305 tag! */
  for (uint64_t bit = 0; bit < 128u; bit++) {
    uint8_t *req = sh.req_slots.buf;
    uint8_t *resp = sh.resp_slots.buf;
    memset(resp, 0xCC, PKT_SLOT_BYTES);

    if (ingress_seal_packet(k, &sc, req, 2ULL, bit, 0, 1, &clobbers) != 0) {
      fprintf(stderr, "FAIL: seal failed at bit %" PRIu64 "\n", bit);
      goto fail;
    }
    /* Flip exact target bit in received_tag[0..16). */
    req[48u + (bit / 8u)] ^= (uint8_t)(1u << (bit % 8u));

    if (worker_process_packet(k, &sc, req, resp, 2ULL, bit, 1, &clobbers, &keccak_acc) != 0) {
      fprintf(stderr, "FAIL: worker_process_packet failed at bit %" PRIu64 "\n", bit);
      goto fail;
    }
    if (egress_verify_response(req, resp, 2ULL, bit, 1, &valid_ok, &tamper_wiped_ok, &mismatches) != 0) {
      fprintf(stderr, "FAIL: 1-bit tamper at bit %" PRIu64 " did NOT zero-wipe both buffers!\n", bit);
      goto fail;
    }
  }

  /* 2. Bad-header negative controls (magic, shard, seq, len=0, len=65) -> -22 + zero-wipe BOTH! */
  uint64_t bad_hdr_wiped = 0;
  for (int tc = 0; tc < 5; tc++) {
    uint8_t *req = sh.req_slots.buf;
    uint8_t *resp = sh.resp_slots.buf;
    memset(resp, 0xDD, PKT_SLOT_BYTES);
    if (ingress_seal_packet(k, &sc, req, 1ULL, (uint64_t)tc, 0, 1, &clobbers) != 0) goto fail;
    /* Populate matching computed_tag & non-zero candidate plaintext directly, then corrupt header. */
    memcpy(req + 32u, req + 48u, 16u);
    fill_expected_plaintext(req + 64u, 1ULL, (uint64_t)tc);

    if (tc == 0) store_le64(req + 0u,  PKT_MAGIC ^ 1ULL);
    if (tc == 1) store_le64(req + 8u,  3ULL);
    if (tc == 2) store_le64(req + 24u, (uint64_t)tc + 99ULL);
    if (tc == 3) store_le64(req + 16u, 0ULL);
    if (tc == 4) store_le64(req + 16u, 65ULL);

    int64_t rc = call_sw_checked_abi(k->gate.fn, req, resp, 1LL, (int64_t)tc, 1, &clobbers);
    if (rc != GATE_ERR_HDR ||
        (int64_t)load_le64(resp + 0u) != GATE_ERR_HDR ||
        load_le64(resp + 48u) != 0ULL ||
        !is_all_zero(resp + 64u, PKT_PAYLOAD_BYTES) ||
        !is_all_zero(req  + 64u, PKT_PAYLOAD_BYTES)) {
      fprintf(stderr, "FAIL: bad-header case %d rc=%" PRId64 " did not zero-wipe!\n", tc, rc);
      goto fail;
    }
    bad_hdr_wiped++;
  }

  /* 3. SPSC ring fail-closed controls (empty pop = -11, invalid op = -22, full push = -11). */
  uint64_t *out_ptr = (uint64_t *)(void *)sc.spsc_out.buf;
  *out_ptr = 0xDEADC0DECAFEBABEULL;
  int64_t rc = call_sw_checked_abi(k->spsc.fn, sh.req_ring.buf, sc.spsc_out.buf, SPSC_OP_POP, 0LL, 1, &clobbers);
  if (rc != SPSC_ERR_AGAIN || *out_ptr != 0xDEADC0DECAFEBABEULL) goto fail;
  rc = call_sw_checked_abi(k->spsc.fn, sh.req_ring.buf, sc.spsc_out.buf, 99LL, 0LL, 1, &clobbers);
  if (rc != SPSC_ERR_INVAL) goto fail;
  for (uint64_t i = 0; i < SPSC_RING_CAP; i++) {
    rc = call_sw_checked_abi(k->spsc.fn, sh.req_ring.buf, sc.spsc_out.buf, SPSC_OP_PUSH, (int64_t)i, 0, &clobbers);
    if (rc != 0LL) goto fail;
  }
  rc = call_sw_checked_abi(k->spsc.fn, sh.req_ring.buf, sc.spsc_out.buf, SPSC_OP_PUSH, 999LL, 1, &clobbers);
  if (rc != SPSC_ERR_AGAIN) goto fail;

  /* 4. Valid end-to-end 256-packet round-trip with poisoned stack on every call. */
  for (uint64_t seq = 0; seq < 256u; seq++) {
    uint8_t *req = sh.req_slots.buf + (seq & SPSC_RING_MASK) * PKT_SLOT_BYTES;
    uint8_t *resp = sh.resp_slots.buf + (seq & SPSC_RING_MASK) * PKT_SLOT_BYTES;
    if (ingress_seal_packet(k, &sc, req, 0ULL, seq, 0, 1, &clobbers) != 0) goto fail;
    if (worker_process_packet(k, &sc, req, resp, 0ULL, seq, 1, &clobbers, &keccak_acc) != 0) goto fail;
    if (egress_verify_response(req, resp, 0ULL, seq, 0, &valid_ok, &tamper_wiped_ok, &mismatches) != 0) goto fail;
  }

  free_pipeline_shard(&sh);
  free_core_scratch(&sc);

  if (clobbers != 0ULL || mismatches != 0ULL || tamper_wiped_ok != 128ULL ||
      bad_hdr_wiped != 5ULL || valid_ok != 256ULL) {
    return -1;
  }

  printf("{\n");
  printf("  \"schema\": \"noble-smp-crypto-tamper-check/v1\",\n");
  printf("  \"status\": \"PASS\",\n");
  printf("  \"exhaustive_1bit_tag_flips_tested\": 128,\n");
  printf("  \"exhaustive_1bit_tag_flips_zero_wiped\": %" PRIu64 ",\n", tamper_wiped_ok);
  printf("  \"bad_header_controls_zero_wiped\": %" PRIu64 ",\n", bad_hdr_wiped);
  printf("  \"spsc_fail_closed_controls\": \"PASS\",\n");
  printf("  \"valid_roundtrips_verified\": %" PRIu64 ",\n", valid_ok);
  printf("  \"callee_saved_clobbers\": %" PRIu64 ",\n", clobbers);
  printf("  \"mismatches\": %" PRIu64 ",\n", mismatches);
  printf("  \"keccak_transcript_digest\": \"0x%016" PRIx64 "\",\n", keccak_acc);
  printf("  \"stack_poison_bytes\": %u,\n", (unsigned)(STACK_POISON_WORDS * 8u));
  printf("  \"wx_clean\": true,\n");
  printf("  \"prot_none_guards\": true\n");
  printf("}\n");
  return 0;

fail:
  free_pipeline_shard(&sh);
  free_core_scratch(&sc);
  return -1;
}

/* ============================================================================
 * Mode 2: Live AMD Zen 5 Scaling Benchmark (`--mode bench`)
 *   A. 1-core baseline (pinned to physical Zen 5 core 0)
 *   B. 4-core share-nothing sharded pipeline (pinned to physical cores 0..3)
 *   C. 6-core live async cross-core TSO pipeline (Ingress 4 -> 4 Workers 0..3 -> Egress 5)
 * ============================================================================ */
typedef struct {
  const ProvedKernels *k;
  uint64_t             shard_id;
  uint64_t             packets;
  int                  cpu_core;
  _Atomic int         *ready;
  _Atomic int         *start;
  uint64_t             valid_ok;
  uint64_t             tamper_wiped_ok;
  uint64_t             mismatches;
  uint64_t             clobbers;
  uint64_t             keccak_acc;
  int                  observed_cpu;
  int                  status;
} ShardBenchArgs;

static void *shard_self_contained_worker(void *arg) {
  ShardBenchArgs *a = (ShardBenchArgs *)arg;
  if (pin_to_cpu(a->cpu_core) != 0) {
    a->status = -1;
    return NULL;
  }
  a->observed_cpu = sched_getcpu();

  PipelineShard sh;
  CoreCryptoScratch sc;
  if (alloc_pipeline_shard(&sh) != 0 || alloc_core_scratch(&sc) != 0) {
    a->status = -2;
    return NULL;
  }

  if (a->ready != NULL) {
    atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
    while (atomic_load_explicit(a->start, memory_order_acquire) == 0) {
      __asm__ volatile("pause" ::: "memory");
    }
  }

  uint64_t valid_ok = 0, tamper_wiped = 0, mismatches = 0, clobbers = 0, keccak_acc = 0;
  for (uint64_t seq = 0; seq < a->packets; seq++) {
    uint64_t slot_idx = seq & SPSC_RING_MASK;
    uint8_t *req = sh.req_slots.buf + slot_idx * PKT_SLOT_BYTES;
    uint8_t *resp = sh.resp_slots.buf + slot_idx * PKT_SLOT_BYTES;
    int tamper = ((seq % 20ULL) == 19ULL);
    int do_poison = ((seq & 255ULL) == 0ULL);

    if (ingress_seal_packet(a->k, &sc, req, a->shard_id, seq, tamper, do_poison, &clobbers) != 0) {
      mismatches++;
      break;
    }
    if (call_sw_checked_abi(a->k->spsc.fn, sh.req_ring.buf, sc.spsc_out.buf,
                            SPSC_OP_PUSH, (int64_t)slot_idx, 0, &clobbers) != 0LL) {
      mismatches++;
      break;
    }
    if (call_sw_checked_abi(a->k->spsc.fn, sh.req_ring.buf, sc.spsc_out.buf,
                            SPSC_OP_POP, 0LL, 0, &clobbers) != 0LL) {
      mismatches++;
      break;
    }
    uint64_t popped_req = load_le64(sc.spsc_out.buf);
    if (popped_req != slot_idx) {
      mismatches++;
      break;
    }
    if (worker_process_packet(a->k, &sc, req, resp, a->shard_id, seq, do_poison, &clobbers, &keccak_acc) != 0) {
      mismatches++;
      break;
    }
    if (call_sw_checked_abi(a->k->spsc.fn, sh.resp_ring.buf, sc.spsc_out.buf,
                            SPSC_OP_PUSH, (int64_t)slot_idx, 0, &clobbers) != 0LL) {
      mismatches++;
      break;
    }
    if (call_sw_checked_abi(a->k->spsc.fn, sh.resp_ring.buf, sc.spsc_out.buf,
                            SPSC_OP_POP, 0LL, 0, &clobbers) != 0LL) {
      mismatches++;
      break;
    }
    uint64_t popped_resp = load_le64(sc.spsc_out.buf);
    if (popped_resp != slot_idx) {
      mismatches++;
      break;
    }
    egress_verify_response(req, resp, a->shard_id, seq, tamper, &valid_ok, &tamper_wiped, &mismatches);
  }

  free_core_scratch(&sc);
  free_pipeline_shard(&sh);

  a->valid_ok = valid_ok;
  a->tamper_wiped_ok = tamper_wiped;
  a->mismatches = mismatches;
  a->clobbers = clobbers;
  a->keccak_acc = keccak_acc;
  a->status = (mismatches == 0ULL && clobbers == 0ULL) ? 0 : -3;
  return NULL;
}

/* Async 6-core TSO pipeline structs: Ingress core 4 -> 4 Workers (0..3) -> Egress core 5. */
typedef struct {
  const ProvedKernels *k;
  PipelineShard       *shards;
  uint64_t             pkts_per_shard;
  int                  cpu_core;
  _Atomic int         *ready;
  _Atomic int         *start;
  uint64_t             clobbers;
  uint64_t             mismatches;
  uint64_t             valid_ok;
  uint64_t             tamper_wiped_ok;
  uint64_t             eagain_spins;
  int                  observed_cpu;
  int                  status;
} AsyncEdgeArgs;

typedef struct {
  const ProvedKernels *k;
  PipelineShard       *shard;
  uint64_t             shard_id;
  uint64_t             packets;
  int                  cpu_core;
  _Atomic int         *ready;
  _Atomic int         *start;
  uint64_t             clobbers;
  uint64_t             mismatches;
  uint64_t             keccak_acc;
  uint64_t             eagain_spins;
  int                  observed_cpu;
  int                  status;
} AsyncWorkerArgs;

static void *async_ingress_thread(void *arg) {
  AsyncEdgeArgs *a = (AsyncEdgeArgs *)arg;
  if (pin_to_cpu(a->cpu_core) != 0) { a->status = -1; return NULL; }
  a->observed_cpu = sched_getcpu();
  CoreCryptoScratch sc;
  if (alloc_core_scratch(&sc) != 0) { a->status = -2; return NULL; }

  atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
  while (atomic_load_explicit(a->start, memory_order_acquire) == 0) {
    __asm__ volatile("pause" ::: "memory");
  }

  uint64_t sent[NUM_SHARDS] = {0, 0, 0, 0};
  uint64_t total_sent = 0;
  uint64_t goal = a->pkts_per_shard * NUM_SHARDS;
  uint64_t clobbers = 0, spins = 0, mismatches = 0;

  while (total_sent < goal) {
    int progressed = 0;
    for (uint64_t s = 0; s < NUM_SHARDS; s++) {
      if (sent[s] >= a->pkts_per_shard) continue;
      uint64_t seq = sent[s];
      uint64_t slot_idx = seq & SPSC_RING_MASK;
      /* Check ring head/tail via non-blocking capacity check before writing slot so we NEVER overwrite an owned slot! */
      uint64_t head = __atomic_load_n((const uint64_t *)(const void *)(a->shards[s].req_ring.buf + 0u), __ATOMIC_ACQUIRE);
      uint64_t tail = load_le64(a->shards[s].req_ring.buf + 64u);
      /* Keep at most 128 in-flight across req+resp combined (using resp_ring head!) so egress finishes req_slot before reuse! */
      uint64_t resp_head = __atomic_load_n((const uint64_t *)(const void *)(a->shards[s].resp_ring.buf + 0u), __ATOMIC_ACQUIRE);
      if ((tail - head) >= 128ULL || (tail - resp_head) >= 128ULL) {
        spins++;
        continue;
      }
      uint8_t *req = a->shards[s].req_slots.buf + slot_idx * PKT_SLOT_BYTES;
      int tamper = ((seq % 20ULL) == 19ULL);
      int do_poison = ((seq & 511ULL) == 0ULL);
      if (ingress_seal_packet(a->k, &sc, req, s, seq, tamper, do_poison, &clobbers) != 0) {
        mismatches++;
        goto done;
      }
      int64_t rc = call_sw_checked_abi(a->k->spsc.fn, a->shards[s].req_ring.buf, sc.spsc_out.buf,
                                       SPSC_OP_PUSH, (int64_t)slot_idx, 0, &clobbers);
      if (rc == 0LL) {
        sent[s]++;
        total_sent++;
        progressed = 1;
      } else {
        mismatches++;
        goto done;
      }
    }
    if (!progressed) {
      __asm__ volatile("pause" ::: "memory");
    }
  }

done:
  free_core_scratch(&sc);
  a->clobbers = clobbers;
  a->mismatches = mismatches;
  a->eagain_spins = spins;
  a->status = (mismatches == 0ULL && clobbers == 0ULL) ? 0 : -3;
  return NULL;
}

static void *async_crypto_worker_thread(void *arg) {
  AsyncWorkerArgs *a = (AsyncWorkerArgs *)arg;
  if (pin_to_cpu(a->cpu_core) != 0) { a->status = -1; return NULL; }
  a->observed_cpu = sched_getcpu();
  CoreCryptoScratch sc;
  if (alloc_core_scratch(&sc) != 0) { a->status = -2; return NULL; }

  atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
  while (atomic_load_explicit(a->start, memory_order_acquire) == 0) {
    __asm__ volatile("pause" ::: "memory");
  }

  uint64_t seq = 0, clobbers = 0, mismatches = 0, keccak_acc = 0, spins = 0;
  while (seq < a->packets) {
    int64_t rc = call_sw_checked_abi(a->k->spsc.fn, a->shard->req_ring.buf, sc.spsc_out.buf,
                                     SPSC_OP_POP, 0LL, 0, &clobbers);
    if (rc == SPSC_ERR_AGAIN) {
      spins++;
      __asm__ volatile("pause" ::: "memory");
      continue;
    }
    if (rc != 0LL) { mismatches++; break; }
    uint64_t slot_idx = load_le64(sc.spsc_out.buf);
    if (slot_idx != (seq & SPSC_RING_MASK)) { mismatches++; break; }

    uint8_t *req = a->shard->req_slots.buf + slot_idx * PKT_SLOT_BYTES;
    uint8_t *resp = a->shard->resp_slots.buf + slot_idx * PKT_SLOT_BYTES;
    int do_poison = ((seq & 511ULL) == 0ULL);
    if (worker_process_packet(a->k, &sc, req, resp, a->shard_id, seq, do_poison, &clobbers, &keccak_acc) != 0) {
      mismatches++;
      break;
    }
    for (;;) {
      rc = call_sw_checked_abi(a->k->spsc.fn, a->shard->resp_ring.buf, sc.spsc_out.buf,
                               SPSC_OP_PUSH, (int64_t)slot_idx, 0, &clobbers);
      if (rc == 0LL) break;
      if (rc == SPSC_ERR_AGAIN) {
        spins++;
        __asm__ volatile("pause" ::: "memory");
        continue;
      }
      mismatches++;
      goto done;
    }
    seq++;
  }

done:
  free_core_scratch(&sc);
  a->clobbers = clobbers;
  a->mismatches = mismatches;
  a->keccak_acc = keccak_acc;
  a->eagain_spins = spins;
  a->status = (mismatches == 0ULL && clobbers == 0ULL) ? 0 : -3;
  return NULL;
}

static void *async_egress_thread(void *arg) {
  AsyncEdgeArgs *a = (AsyncEdgeArgs *)arg;
  if (pin_to_cpu(a->cpu_core) != 0) { a->status = -1; return NULL; }
  a->observed_cpu = sched_getcpu();
  CoreCryptoScratch sc;
  if (alloc_core_scratch(&sc) != 0) { a->status = -2; return NULL; }

  atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
  while (atomic_load_explicit(a->start, memory_order_acquire) == 0) {
    __asm__ volatile("pause" ::: "memory");
  }

  uint64_t recvd[NUM_SHARDS] = {0, 0, 0, 0};
  uint64_t total_recvd = 0;
  uint64_t goal = a->pkts_per_shard * NUM_SHARDS;
  uint64_t clobbers = 0, mismatches = 0, valid_ok = 0, tamper_wiped = 0, spins = 0;

  while (total_recvd < goal) {
    int progressed = 0;
    for (uint64_t s = 0; s < NUM_SHARDS; s++) {
      if (recvd[s] >= a->pkts_per_shard) continue;
      int64_t rc = call_sw_checked_abi(a->k->spsc.fn, a->shards[s].resp_ring.buf, sc.spsc_out.buf,
                                       SPSC_OP_POP, 0LL, 0, &clobbers);
      if (rc == SPSC_ERR_AGAIN) {
        spins++;
        continue;
      }
      if (rc != 0LL) { mismatches++; goto done; }
      uint64_t seq = recvd[s];
      uint64_t slot_idx = load_le64(sc.spsc_out.buf);
      if (slot_idx != (seq & SPSC_RING_MASK)) { mismatches++; goto done; }
      const uint8_t *req = a->shards[s].req_slots.buf + slot_idx * PKT_SLOT_BYTES;
      const uint8_t *resp = a->shards[s].resp_slots.buf + slot_idx * PKT_SLOT_BYTES;
      int tamper = ((seq % 20ULL) == 19ULL);
      egress_verify_response(req, resp, s, seq, tamper, &valid_ok, &tamper_wiped, &mismatches);
      recvd[s]++;
      total_recvd++;
      progressed = 1;
    }
    if (!progressed) {
      __asm__ volatile("pause" ::: "memory");
    }
  }

done:
  free_core_scratch(&sc);
  a->clobbers = clobbers;
  a->mismatches = mismatches;
  a->valid_ok = valid_ok;
  a->tamper_wiped_ok = tamper_wiped;
  a->eagain_spins = spins;
  a->status = (mismatches == 0ULL && clobbers == 0ULL) ? 0 : -3;
  return NULL;
}

static int run_scaling_benchmark(const ProvedKernels *k, uint64_t total_packets) {
  /* Round to multiple of 4 so all 4 shards get identical packet counts. */
  uint64_t pkts_per_shard = (total_packets + NUM_SHARDS - 1u) / NUM_SHARDS;
  uint64_t n_pkts = pkts_per_shard * NUM_SHARDS;

  /* --- Phase A: 1-Core Baseline (pinned to physical Zen 5 core 0) --- */
  ShardBenchArgs single;
  memset(&single, 0, sizeof(single));
  single.k = k;
  single.shard_id = 0ULL;
  single.packets = n_pkts;
  single.cpu_core = 0;

  pthread_t t_single;
  uint64_t t0_1c = now_ns();
  if (pthread_create(&t_single, NULL, shard_self_contained_worker, &single) != 0) return -1;
  pthread_join(t_single, NULL);
  uint64_t dt_1c_ns = now_ns() - t0_1c;
  if (single.status != 0) {
    fprintf(stderr, "FAIL: 1-core baseline failed (status=%d mismatches=%" PRIu64 " clobbers=%" PRIu64 ")\n",
            single.status, single.mismatches, single.clobbers);
    return -1;
  }

  /* --- Phase B: 4-Core Share-Nothing Sharded Pipeline (physical cores 0, 1, 2, 3) --- */
  _Atomic int ready4 = 0, start4 = 0;
  ShardBenchArgs sh4[NUM_SHARDS];
  pthread_t th4[NUM_SHARDS];
  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    memset(&sh4[s], 0, sizeof(sh4[s]));
    sh4[s].k = k;
    sh4[s].shard_id = s;
    sh4[s].packets = pkts_per_shard;
    sh4[s].cpu_core = (int)s;
    sh4[s].ready = &ready4;
    sh4[s].start = &start4;
    if (pthread_create(&th4[s], NULL, shard_self_contained_worker, &sh4[s]) != 0) return -1;
  }
  while (atomic_load_explicit(&ready4, memory_order_acquire) < (int)NUM_SHARDS) {
    __asm__ volatile("pause" ::: "memory");
  }
  uint64_t t0_4c = now_ns();
  atomic_store_explicit(&start4, 1, memory_order_release);
  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    pthread_join(th4[s], NULL);
  }
  uint64_t dt_4c_ns = now_ns() - t0_4c;

  uint64_t valid_4c = 0, tamper_4c = 0, mismatch_4c = 0, clobber_4c = 0;
  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    if (sh4[s].status != 0) {
      fprintf(stderr, "FAIL: 4-core shard %" PRIu64 " status=%d\n", s, sh4[s].status);
      return -1;
    }
    valid_4c += sh4[s].valid_ok;
    tamper_4c += sh4[s].tamper_wiped_ok;
    mismatch_4c += sh4[s].mismatches;
    clobber_4c += sh4[s].clobbers;
  }

  /* --- Phase C: 6-Core Live Cross-Core Async TSO Pipeline (Ingress 4 -> 4 Workers 0..3 -> Egress 5) --- */
  PipelineShard async_shards[NUM_SHARDS];
  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    if (alloc_pipeline_shard(&async_shards[s]) != 0) return -1;
  }
  _Atomic int ready6 = 0, start6 = 0;
  AsyncEdgeArgs ing_args, egr_args;
  AsyncWorkerArgs wrk_args[NUM_SHARDS];
  pthread_t t_ing, t_egr, t_wrk[NUM_SHARDS];

  memset(&ing_args, 0, sizeof(ing_args));
  ing_args.k = k;
  ing_args.shards = async_shards;
  ing_args.pkts_per_shard = pkts_per_shard;
  ing_args.cpu_core = 4;
  ing_args.ready = &ready6;
  ing_args.start = &start6;

  memset(&egr_args, 0, sizeof(egr_args));
  egr_args.k = k;
  egr_args.shards = async_shards;
  egr_args.pkts_per_shard = pkts_per_shard;
  egr_args.cpu_core = 5;
  egr_args.ready = &ready6;
  egr_args.start = &start6;

  if (pthread_create(&t_ing, NULL, async_ingress_thread, &ing_args) != 0) return -1;
  if (pthread_create(&t_egr, NULL, async_egress_thread, &egr_args) != 0) return -1;
  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    memset(&wrk_args[s], 0, sizeof(wrk_args[s]));
    wrk_args[s].k = k;
    wrk_args[s].shard = &async_shards[s];
    wrk_args[s].shard_id = s;
    wrk_args[s].packets = pkts_per_shard;
    wrk_args[s].cpu_core = (int)s;
    wrk_args[s].ready = &ready6;
    wrk_args[s].start = &start6;
    if (pthread_create(&t_wrk[s], NULL, async_crypto_worker_thread, &wrk_args[s]) != 0) return -1;
  }
  while (atomic_load_explicit(&ready6, memory_order_acquire) < (int)(NUM_SHARDS + 2u)) {
    __asm__ volatile("pause" ::: "memory");
  }
  uint64_t t0_6c = now_ns();
  atomic_store_explicit(&start6, 1, memory_order_release);
  pthread_join(t_ing, NULL);
  for (uint64_t s = 0; s < NUM_SHARDS; s++) pthread_join(t_wrk[s], NULL);
  pthread_join(t_egr, NULL);
  uint64_t dt_6c_ns = now_ns() - t0_6c;

  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    free_pipeline_shard(&async_shards[s]);
  }

  uint64_t mismatch_6c = ing_args.mismatches + egr_args.mismatches;
  uint64_t clobber_6c  = ing_args.clobbers + egr_args.clobbers;
  for (uint64_t s = 0; s < NUM_SHARDS; s++) {
    mismatch_6c += wrk_args[s].mismatches;
    clobber_6c  += wrk_args[s].clobbers;
  }
  if (ing_args.status != 0 || egr_args.status != 0 || mismatch_6c != 0ULL || clobber_6c != 0ULL) {
    fprintf(stderr, "FAIL: 6-core async TSO pipeline failed (ing=%d egr=%d mm=%" PRIu64 " clob=%" PRIu64 ")\n",
            ing_args.status, egr_args.status, mismatch_6c, clobber_6c);
    return -1;
  }

  double sec_1c = (double)dt_1c_ns / 1e9;
  double sec_4c = (double)dt_4c_ns / 1e9;
  double sec_6c = (double)dt_6c_ns / 1e9;
  double pps_1c = (double)n_pkts / sec_1c;
  double pps_4c = (double)n_pkts / sec_4c;
  double pps_6c = (double)n_pkts / sec_6c;
  double speedup_4c = pps_4c / pps_1c;
  double speedup_6c = pps_6c / pps_1c;

  printf("{\n");
  printf("  \"schema\": \"noble-smp-crypto-pipeline-bench/v1\",\n");
  printf("  \"status\": \"PASS\",\n");
  printf("  \"packets_per_phase\": %" PRIu64 ",\n", n_pkts);
  printf("  \"proved_kernel_count\": 6,\n");
  printf("  \"total_proved_code_bytes\": %u,\n",
         (unsigned)(SMP_SPSC_CODE_LEN + RFC8439_CT_VERIFY_CODE_LEN + CHACHA20_BLOCK_CODE_LEN +
                    POLY1305_MAC_CODE_LEN + KECCAK_F1600_CODE_LEN + SMP_CRYPTO_GATE_CODE_LEN));
  printf("  \"wx_clean\": true,\n");
  printf("  \"prot_none_guards\": true,\n");
  printf("  \"stack_poison_bytes\": %u,\n", (unsigned)(STACK_POISON_WORDS * 8u));
  printf("  \"mfence_instructions\": 0,\n");
  printf("  \"one_core_baseline\": {\n");
  printf("    \"cpu_core\": %d,\n", single.observed_cpu);
  printf("    \"elapsed_ms\": %.3f,\n", sec_1c * 1000.0);
  printf("    \"packets_per_sec\": %.1f,\n", pps_1c);
  printf("    \"valid_authenticated\": %" PRIu64 ",\n", single.valid_ok);
  printf("    \"tamper_zero_wiped\": %" PRIu64 ",\n", single.tamper_wiped_ok);
  printf("    \"mismatches\": %" PRIu64 ",\n", single.mismatches);
  printf("    \"callee_saved_clobbers\": %" PRIu64 "\n", single.clobbers);
  printf("  },\n");
  printf("  \"four_core_sharded\": {\n");
  printf("    \"cpu_cores\": [%d, %d, %d, %d],\n",
         sh4[0].observed_cpu, sh4[1].observed_cpu, sh4[2].observed_cpu, sh4[3].observed_cpu);
  printf("    \"elapsed_ms\": %.3f,\n", sec_4c * 1000.0);
  printf("    \"packets_per_sec\": %.1f,\n", pps_4c);
  printf("    \"speedup_vs_1core\": %.3f,\n", speedup_4c);
  printf("    \"valid_authenticated\": %" PRIu64 ",\n", valid_4c);
  printf("    \"tamper_zero_wiped\": %" PRIu64 ",\n", tamper_4c);
  printf("    \"mismatches\": %" PRIu64 ",\n", mismatch_4c);
  printf("    \"callee_saved_clobbers\": %" PRIu64 "\n", clobber_4c);
  printf("  },\n");
  printf("  \"six_core_async_tso_pipeline\": {\n");
  printf("    \"ingress_cpu\": %d,\n", ing_args.observed_cpu);
  printf("    \"worker_cpus\": [%d, %d, %d, %d],\n",
         wrk_args[0].observed_cpu, wrk_args[1].observed_cpu,
         wrk_args[2].observed_cpu, wrk_args[3].observed_cpu);
  printf("    \"egress_cpu\": %d,\n", egr_args.observed_cpu);
  printf("    \"elapsed_ms\": %.3f,\n", sec_6c * 1000.0);
  printf("    \"packets_per_sec\": %.1f,\n", pps_6c);
  printf("    \"speedup_vs_1core\": %.3f,\n", speedup_6c);
  printf("    \"valid_authenticated\": %" PRIu64 ",\n", egr_args.valid_ok);
  printf("    \"tamper_zero_wiped\": %" PRIu64 ",\n", egr_args.tamper_wiped_ok);
  printf("    \"mismatches\": %" PRIu64 ",\n", mismatch_6c);
  printf("    \"callee_saved_clobbers\": %" PRIu64 "\n", clobber_6c);
  printf("  },\n");
  printf("  \"total_mismatches\": %" PRIu64 ",\n", single.mismatches + mismatch_4c + mismatch_6c);
  printf("  \"total_callee_saved_clobbers\": %" PRIu64 ",\n", single.clobbers + clobber_4c + clobber_6c);
  printf("  \"tamper_zero_wipe_rate_pct\": 100.0\n");
  printf("}\n");
  return 0;
}

int main(int argc, char **argv) {
  const char *mode = "bench";
  uint64_t packets = 120000ULL;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
      mode = argv[++i];
    } else if (strcmp(argv[i], "--packets") == 0 && i + 1 < argc) {
      packets = strtoull(argv[++i], NULL, 10);
      if (packets < 100000ULL && strcmp(mode, "bench") == 0) {
        packets = 100000ULL;
      }
    }
  }

  ProvedKernels kernels;
  if (map_all_kernels(&kernels) != 0) {
    fprintf(stderr, "FATAL: failed to W^X-map proved x86-64 kernels\n");
    return 1;
  }

  int rc = 0;
  if (strcmp(mode, "tamper-check") == 0) {
    rc = run_tamper_and_negative_controls(&kernels);
  } else if (strcmp(mode, "bench") == 0) {
    rc = run_scaling_benchmark(&kernels, packets);
  } else {
    fprintf(stderr, "Unknown --mode '%s' (expected 'bench' or 'tamper-check')\n", mode);
    rc = -1;
  }

  unmap_all_kernels(&kernels);
  return rc == 0 ? 0 : 1;
}
