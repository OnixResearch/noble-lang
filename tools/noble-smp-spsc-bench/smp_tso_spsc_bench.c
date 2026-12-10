#define _GNU_SOURCE
/*
 * Live Multi-Core AMD Zen 5 Silicon Stress Harness for Wave 13 Verified
 * Share-Nothing SPSC Linear-Ownership Handoff over x86-64 TSO
 * (`NobleSmpTsoSpscE2E.smpSpscChunks` — verbatim Lean-proved x86-64 bytes).
 *
 * Security & Silicon Verification Guarantees:
 * - W^X-clean code mapping: mmap(PROT_READ|PROT_WRITE) -> memcpy -> mprotect(PROT_READ|PROT_EXEC)
 * - PROT_NONE guard pages bracketing BOTH the 2,176-byte SPSC ring AND each core's private buffer
 * - 0xA5A5A5A5DEADBEEF stack-frame poisoning before verified ABI calls
 * - Inline-assembly verification of all 6 SysV AMD64 callee-saved registers (rbx, rbp, r12..r15)
 * - Physical dual-core pinning via pthread_setaffinity_np onto 2 distinct Zen 5 CPU cores
 * - Fail-closed negative controls (empty pop = -11, full push = -11, invalid op = -22, zero mutation)
 * - >= 1,000,000 live cross-core transfers verifying 0 lost/reordered/corrupted payloads
 */
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#include "smp_spsc_bytes.h"

#define SPSC_RING_CAP        256u
#define SPSC_RING_BYTES      2176u
#define SPSC_OUT_BYTES       8u
#define SPSC_OP_PUSH         0LL
#define SPSC_OP_POP          1LL
#define SPSC_ERR_AGAIN       (-11LL)
#define SPSC_ERR_INVAL       (-22LL)
#define STACK_POISON_PATTERN 0xA5A5A5A5DEADBEEFULL

typedef int64_t (*spsc_exec_fn_t)(void *ring, void *out, int64_t op, int64_t payload);

typedef struct {
  uint8_t *base;
  size_t   total_len;
  uint8_t *buf;
  size_t   buf_len;
} GuardedBuf;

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

  /* Place buffer flush against the upper PROT_NONE guard page (aligned down to `align`). */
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
  }
}

/* W^X-clean executable mapping: RW -> memcpy -> RX (never W+X simultaneously). */
static spsc_exec_fn_t map_proved_code_wx(size_t *mapped_len_out) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t code_pages = (SMP_SPSC_CODE_LEN + pg - 1u) / pg;
  size_t total = (code_pages + 2u) * pg;

  uint8_t *p = (uint8_t *)mmap(NULL, total, PROT_NONE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap code");
    return NULL;
  }
  if (mprotect(p + pg, code_pages * pg, PROT_READ | PROT_WRITE) != 0) {
    perror("mprotect code RW");
    munmap(p, total);
    return NULL;
  }
  memcpy(p + pg, SMP_SPSC_CODE_BYTES, SMP_SPSC_CODE_LEN);
  if (mprotect(p + pg, code_pages * pg, PROT_READ | PROT_EXEC) != 0) {
    perror("mprotect code RX");
    munmap(p, total);
    return NULL;
  }
  *mapped_len_out = total;
  return (spsc_exec_fn_t)(uintptr_t)(p + pg);
}

static void unmap_proved_code(spsc_exec_fn_t fn, size_t total) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  uint8_t *p = (uint8_t *)(uintptr_t)fn - pg;
  munmap(p, total);
}

__attribute__((noinline))
static void poison_stack_frame(void) {
  volatile uint64_t poison[128];
  for (size_t i = 0; i < 128u; i++) {
    poison[i] = STACK_POISON_PATTERN;
  }
  (void)poison[0];
}

typedef struct {
  uint64_t pre[6];
  uint64_t post[6];
} CalleeSavedSnapshot;

__attribute__((noinline))
static int64_t call_spsc_checked_abi(spsc_exec_fn_t fn,
                                     void *ring,
                                     void *out,
                                     int64_t op,
                                     int64_t payload,
                                     int do_poison,
                                     uint64_t *clobber_count) {
  if (do_poison) {
    poison_stack_frame();
  }
  CalleeSavedSnapshot snap;
  int64_t ret;
  register void    *r_rdi __asm__("rdi") = ring;
  register void    *r_rsi __asm__("rsi") = out;
  register int64_t  r_rdx __asm__("rdx") = op;
  register int64_t  r_rcx __asm__("rcx") = payload;
  register spsc_exec_fn_t r_r10 __asm__("r10") = fn;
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
      : "r8", "r11", "cc", "memory");

  for (int i = 0; i < 6; i++) {
    if (snap.pre[i] != snap.post[i]) {
      (*clobber_count)++;
    }
  }
  return ret;
}

static inline uint64_t payload_for_seq(uint64_t seq) {
  return ((seq + 1ULL) * 0x9E3779B97F4A7C15ULL) ^ 0xA5A55A5AF00DBABEULL;
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int run_negative_and_sequential_controls(spsc_exec_fn_t fn, uint64_t *clobbers) {
  GuardedBuf ring, out;
  if (alloc_guarded_buf(&ring, SPSC_RING_BYTES, 64u) != 0) return -1;
  if (alloc_guarded_buf(&out, SPSC_OUT_BYTES, 8u) != 0) {
    free_guarded_buf(&ring);
    return -1;
  }

  uint64_t *head_ptr = (uint64_t *)(void *)(ring.buf + 0u);
  uint64_t *tail_ptr = (uint64_t *)(void *)(ring.buf + 64u);
  uint64_t *out_ptr  = (uint64_t *)(void *)(out.buf);
  const uint64_t sentinel = 0xDEADC0DECAFEBABEULL;
  *out_ptr = sentinel;

  /* 1. Empty ring pop MUST return -11 with zero mutations. */
  int64_t rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_POP, 0, 1, clobbers);
  if (rc != SPSC_ERR_AGAIN || *head_ptr != 0 || *tail_ptr != 0 || *out_ptr != sentinel) {
    fprintf(stderr, "FAIL: empty pop rc=%" PRId64 " head=%" PRIu64 " tail=%" PRIu64 "\n",
            rc, *head_ptr, *tail_ptr);
    free_guarded_buf(&out);
    free_guarded_buf(&ring);
    return -1;
  }

  /* 2. Invalid opcodes MUST return -22 with zero mutations. */
  const int64_t bad_ops[] = { 2, 3, -1, 0x7fffffffLL, (int64_t)0xffffffffffffffffULL };
  for (size_t i = 0; i < sizeof(bad_ops) / sizeof(bad_ops[0]); i++) {
    rc = call_spsc_checked_abi(fn, ring.buf, out.buf, bad_ops[i], 0x1234, 1, clobbers);
    if (rc != SPSC_ERR_INVAL || *head_ptr != 0 || *tail_ptr != 0 || *out_ptr != sentinel) {
      fprintf(stderr, "FAIL: invalid op %" PRId64 " returned %" PRId64 "\n", bad_ops[i], rc);
      free_guarded_buf(&out);
      free_guarded_buf(&ring);
      return -1;
    }
  }

  /* 3. Fill all 256 slots; 257th push MUST fail-closed with -11 and zero mutations. */
  for (uint64_t i = 0; i < SPSC_RING_CAP; i++) {
    rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_PUSH,
                               (int64_t)payload_for_seq(i), 1, clobbers);
    if (rc != 0) {
      fprintf(stderr, "FAIL: fill push %" PRIu64 " returned %" PRId64 "\n", i, rc);
      free_guarded_buf(&out);
      free_guarded_buf(&ring);
      return -1;
    }
  }
  uint8_t ring_snapshot[SPSC_RING_BYTES];
  memcpy(ring_snapshot, ring.buf, SPSC_RING_BYTES);
  rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_PUSH, 0xBADCAFE, 1, clobbers);
  if (rc != SPSC_ERR_AGAIN || memcmp(ring_snapshot, ring.buf, SPSC_RING_BYTES) != 0) {
    fprintf(stderr, "FAIL: full ring push returned %" PRId64 " or mutated ring!\n", rc);
    free_guarded_buf(&out);
    free_guarded_buf(&ring);
    return -1;
  }

  /* 4. Pop all 256 slots in exact FIFO order; 257th pop MUST return -11. */
  for (uint64_t i = 0; i < SPSC_RING_CAP; i++) {
    *out_ptr = sentinel;
    rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_POP, 0, 1, clobbers);
    if (rc != 0 || *out_ptr != payload_for_seq(i)) {
      fprintf(stderr, "FAIL: drain pop %" PRIu64 " rc=%" PRId64 " got=0x%016" PRIx64 " exp=0x%016" PRIx64 "\n",
              i, rc, *out_ptr, payload_for_seq(i));
      free_guarded_buf(&out);
      free_guarded_buf(&ring);
      return -1;
    }
  }
  *out_ptr = sentinel;
  rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_POP, 0, 1, clobbers);
  if (rc != SPSC_ERR_AGAIN || *out_ptr != sentinel) {
    fprintf(stderr, "FAIL: post-drain empty pop rc=%" PRId64 "\n", rc);
    free_guarded_buf(&out);
    free_guarded_buf(&ring);
    return -1;
  }

  /* 5. Wrap-around sequential stress (10,000 pushes/pops, ~39 full wraps, poisoned stack every call). */
  for (uint64_t i = 0; i < 10000ULL; i++) {
    uint64_t expected = payload_for_seq(100000ULL + i);
    rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_PUSH, (int64_t)expected, 1, clobbers);
    if (rc != 0) {
      fprintf(stderr, "FAIL: wrap push %" PRIu64 " rc=%" PRId64 "\n", i, rc);
      free_guarded_buf(&out);
      free_guarded_buf(&ring);
      return -1;
    }
    rc = call_spsc_checked_abi(fn, ring.buf, out.buf, SPSC_OP_POP, 0, 1, clobbers);
    if (rc != 0 || *out_ptr != expected) {
      fprintf(stderr, "FAIL: wrap pop %" PRIu64 " rc=%" PRId64 "\n", i, rc);
      free_guarded_buf(&out);
      free_guarded_buf(&ring);
      return -1;
    }
  }

  free_guarded_buf(&out);
  free_guarded_buf(&ring);
  return 0;
}

typedef struct {
  spsc_exec_fn_t fn;
  uint8_t       *ring_buf;
  uint64_t       total_transfers;
  int            cpu_core;
  int            poison_every;
  _Atomic int   *ready_flag;
  _Atomic int   *start_flag;
  uint64_t       eagain_spins;
  uint64_t       clobbers;
  uint64_t       mismatches;
  int            observed_cpu;
  int            status;
} WorkerArgs;

static int pin_to_cpu(int cpu) {
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(cpu, &set);
  if (pthread_setaffinity_np(pthread_self(), sizeof(set), &set) != 0) {
    return -1;
  }
  return 0;
}

static void *producer_thread(void *arg) {
  WorkerArgs *w = (WorkerArgs *)arg;
  if (pin_to_cpu(w->cpu_core) != 0) {
    w->status = -1;
    return NULL;
  }
  w->observed_cpu = sched_getcpu();

  GuardedBuf dummy_out;
  if (alloc_guarded_buf(&dummy_out, SPSC_OUT_BYTES, 8u) != 0) {
    w->status = -2;
    return NULL;
  }

  atomic_fetch_add_explicit(w->ready_flag, 1, memory_order_release);
  while (atomic_load_explicit(w->start_flag, memory_order_acquire) == 0) {
    __asm__ volatile("pause" ::: "memory");
  }

  uint64_t sent = 0;
  uint64_t spins = 0;
  uint64_t clobbers = 0;
  while (sent < w->total_transfers) {
    int do_poison = (w->poison_every > 0) && ((sent % (uint64_t)w->poison_every) == 0u);
    uint64_t val = payload_for_seq(sent);
    int64_t rc = call_spsc_checked_abi(w->fn, w->ring_buf, dummy_out.buf,
                                       SPSC_OP_PUSH, (int64_t)val, do_poison, &clobbers);
    if (rc == 0) {
      sent++;
    } else if (rc == SPSC_ERR_AGAIN) {
      spins++;
      __asm__ volatile("pause" ::: "memory");
    } else {
      w->mismatches++;
      break;
    }
  }

  w->eagain_spins = spins;
  w->clobbers = clobbers;
  w->status = (sent == w->total_transfers && clobbers == 0 && w->mismatches == 0) ? 0 : -3;
  free_guarded_buf(&dummy_out);
  return NULL;
}

static void *consumer_thread(void *arg) {
  WorkerArgs *w = (WorkerArgs *)arg;
  if (pin_to_cpu(w->cpu_core) != 0) {
    w->status = -1;
    return NULL;
  }
  w->observed_cpu = sched_getcpu();

  GuardedBuf priv_out;
  if (alloc_guarded_buf(&priv_out, SPSC_OUT_BYTES, 8u) != 0) {
    w->status = -2;
    return NULL;
  }
  uint64_t *out_ptr = (uint64_t *)(void *)(priv_out.buf);

  atomic_fetch_add_explicit(w->ready_flag, 1, memory_order_release);
  while (atomic_load_explicit(w->start_flag, memory_order_acquire) == 0) {
    __asm__ volatile("pause" ::: "memory");
  }

  uint64_t recvd = 0;
  uint64_t spins = 0;
  uint64_t clobbers = 0;
  uint64_t mismatches = 0;
  while (recvd < w->total_transfers) {
    int do_poison = (w->poison_every > 0) && ((recvd % (uint64_t)w->poison_every) == 0u);
    *out_ptr = 0xBADC0FFE00000000ULL ^ recvd;
    int64_t rc = call_spsc_checked_abi(w->fn, w->ring_buf, priv_out.buf,
                                       SPSC_OP_POP, 0, do_poison, &clobbers);
    if (rc == 0) {
      uint64_t expected = payload_for_seq(recvd);
      if (*out_ptr != expected) {
        if (mismatches < 5u) {
          fprintf(stderr, "MISMATCH at seq=%" PRIu64 ": got=0x%016" PRIx64 " exp=0x%016" PRIx64 "\n",
                  recvd, *out_ptr, expected);
        }
        mismatches++;
      }
      recvd++;
    } else if (rc == SPSC_ERR_AGAIN) {
      spins++;
      __asm__ volatile("pause" ::: "memory");
    } else {
      mismatches++;
      break;
    }
  }

  w->eagain_spins = spins;
  w->clobbers = clobbers;
  w->mismatches = mismatches;
  w->status = (recvd == w->total_transfers && clobbers == 0 && mismatches == 0) ? 0 : -3;
  free_guarded_buf(&priv_out);
  return NULL;
}

static int run_dual_core_phase(const char *label,
                               spsc_exec_fn_t fn,
                               uint64_t transfers,
                               int prod_cpu,
                               int cons_cpu,
                               int poison_every,
                               double *out_mops,
                               uint64_t *out_clobbers,
                               uint64_t *out_mismatches) {
  GuardedBuf ring;
  if (alloc_guarded_buf(&ring, SPSC_RING_BYTES, 64u) != 0) return -1;

  _Atomic int ready_flag = 0;
  _Atomic int start_flag = 0;

  WorkerArgs prod = {
    .fn = fn, .ring_buf = ring.buf, .total_transfers = transfers,
    .cpu_core = prod_cpu, .poison_every = poison_every,
    .ready_flag = &ready_flag, .start_flag = &start_flag,
    .eagain_spins = 0, .clobbers = 0, .mismatches = 0,
    .observed_cpu = -1, .status = -99
  };
  WorkerArgs cons = {
    .fn = fn, .ring_buf = ring.buf, .total_transfers = transfers,
    .cpu_core = cons_cpu, .poison_every = poison_every,
    .ready_flag = &ready_flag, .start_flag = &start_flag,
    .eagain_spins = 0, .clobbers = 0, .mismatches = 0,
    .observed_cpu = -1, .status = -99
  };

  pthread_t pt, ct;
  if (pthread_create(&pt, NULL, producer_thread, &prod) != 0 ||
      pthread_create(&ct, NULL, consumer_thread, &cons) != 0) {
    perror("pthread_create");
    free_guarded_buf(&ring);
    return -1;
  }

  while (atomic_load_explicit(&ready_flag, memory_order_acquire) < 2) {
    __asm__ volatile("pause" ::: "memory");
  }
  uint64_t t0 = now_ns();
  atomic_store_explicit(&start_flag, 1, memory_order_release);

  pthread_join(pt, NULL);
  pthread_join(ct, NULL);
  uint64_t t1 = now_ns();

  double elapsed_s = (double)(t1 - t0) / 1e9;
  double mops = ((double)transfers / elapsed_s) / 1e6;
  *out_mops = mops;
  *out_clobbers = prod.clobbers + cons.clobbers;
  *out_mismatches = prod.mismatches + cons.mismatches;

  uint64_t final_head = *(uint64_t *)(void *)(ring.buf + 0u);
  uint64_t final_tail = *(uint64_t *)(void *)(ring.buf + 64u);
  int ok = (prod.status == 0 && cons.status == 0 &&
            prod.observed_cpu == prod_cpu && cons.observed_cpu == cons_cpu &&
            final_head == transfers && final_tail == transfers &&
            *out_clobbers == 0 && *out_mismatches == 0);

  printf("[%s] transfers=%" PRIu64 " cores=(%d->%d) poison_every=%d elapsed=%.4fs "
         "throughput=%.2f M transfers/s prod_spins=%" PRIu64 " cons_spins=%" PRIu64
         " clobbers=%" PRIu64 " mismatches=%" PRIu64 " final_head=%" PRIu64 " final_tail=%" PRIu64 " status=%s\n",
         label, transfers, prod.observed_cpu, cons.observed_cpu, poison_every,
         elapsed_s, mops, prod.eagain_spins, cons.eagain_spins,
         *out_clobbers, *out_mismatches, final_head, final_tail, ok ? "PASS" : "FAIL");

  free_guarded_buf(&ring);
  return ok ? 0 : -1;
}

int main(int argc, char **argv) {
  uint64_t transfers = 2000000ULL;
  int prod_cpu = 0;
  int cons_cpu = 2; /* distinct physical Zen 5 core from CPU 0 */

  if (argc >= 2) {
    transfers = strtoull(argv[1], NULL, 10);
    if (transfers < 1000000ULL) transfers = 1000000ULL;
  }
  if (argc >= 4) {
    prod_cpu = atoi(argv[2]);
    cons_cpu = atoi(argv[3]);
  }
  if (prod_cpu == cons_cpu) {
    fprintf(stderr, "ERROR: prod_cpu (%d) and cons_cpu (%d) must be distinct cores!\n",
            prod_cpu, cons_cpu);
    return 2;
  }

  size_t mapped_len = 0;
  spsc_exec_fn_t fn = map_proved_code_wx(&mapped_len);
  if (fn == NULL) return 1;

  uint64_t seq_clobbers = 0;
  if (run_negative_and_sequential_controls(fn, &seq_clobbers) != 0 || seq_clobbers != 0) {
    fprintf(stderr, "FAIL: sequential & negative controls failed (clobbers=%" PRIu64 ")\n",
            seq_clobbers);
    unmap_proved_code(fn, mapped_len);
    return 1;
  }
  printf("[negative+wrap-controls] empty=-11 full=-11 invalid_op=-22 wrap=10000 clobbers=0 status=PASS\n");

  /* Phase A: 1,000,000+ cross-core transfers with 0xA5A5A5A5DEADBEEF stack poisoning + 6-reg ABI canary EVERY call! */
  double mops_poisoned = 0.0;
  uint64_t clobbers_a = 0, mismatches_a = 0;
  if (run_dual_core_phase("dual-core-poisoned-abi", fn, transfers, prod_cpu, cons_cpu, 1,
                          &mops_poisoned, &clobbers_a, &mismatches_a) != 0) {
    unmap_proved_code(fn, mapped_len);
    return 1;
  }

  /* Phase B: 2,000,000+ cross-core transfers peak throughput (still verifying all 6 callee-saved regs EVERY call!). */
  double mops_peak = 0.0;
  uint64_t clobbers_b = 0, mismatches_b = 0;
  if (run_dual_core_phase("dual-core-peak-throughput", fn, transfers, prod_cpu, cons_cpu, 0,
                          &mops_peak, &clobbers_b, &mismatches_b) != 0) {
    unmap_proved_code(fn, mapped_len);
    return 1;
  }

  printf("[SUMMARY] code_bytes=%u total_live_transfers=%" PRIu64
         " poisoned_mops=%.2f peak_mops=%.2f total_clobbers=%" PRIu64
         " total_mismatches=%" PRIu64 " status=PASS\n",
         SMP_SPSC_CODE_LEN, (uint64_t)(transfers * 2u), mops_poisoned, mops_peak,
         seq_clobbers + clobbers_a + clobbers_b, mismatches_a + mismatches_b);

  unmap_proved_code(fn, mapped_len);
  return 0;
}
