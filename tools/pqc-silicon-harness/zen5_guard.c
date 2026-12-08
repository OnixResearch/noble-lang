#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*sw_fn_t)(uint8_t *ctx, uint8_t *io, int64_t op, int64_t arg);

typedef struct {
  uint8_t *base;
  size_t total_len;
  uint8_t *buf;
  size_t buf_len;
} GuardBuf;

static int alloc_guard_buf(GuardBuf *g, size_t len) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t data_pages = (len + pg - 1) / pg;
  if (data_pages == 0) data_pages = 1;
  size_t total = (data_pages + 2) * pg;
  uint8_t *p = (uint8_t *)mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) return -1;
  if (mprotect(p + pg, data_pages * pg, PROT_READ | PROT_WRITE) != 0) {
    munmap(p, total);
    return -1;
  }
  /* Place buffer right against the upper PROT_NONE guard page (16-byte aligned). */
  size_t data_bytes = data_pages * pg;
  size_t offset = (data_bytes - len) & ~(size_t)15;
  g->base = p;
  g->total_len = total;
  g->buf = p + pg + offset;
  g->buf_len = len;
  return 0;
}

static void free_guard_buf(GuardBuf *g) {
  if (g->base) {
    munmap(g->base, g->total_len);
    g->base = NULL;
  }
}

/* Assembly-checked callee-saved register & poisoned-stack trampoline. */
__attribute__((noinline))
static void poison_stack_8k(void) {
  volatile uint8_t pad[8192];
  for (size_t i = 0; i < sizeof(pad); i++) pad[i] = 0xA5;
}

typedef struct {
  uint64_t pre[6];
  uint64_t post[6];
  sw_fn_t fn;
  uint8_t *ctx;
  uint8_t *io;
  int64_t op;
  int64_t arg;
  int64_t ret;
} AbiCallFrame;

__attribute__((noinline))
static int64_t call_with_abi_check(sw_fn_t fn, uint8_t *ctx, uint8_t *io,
                                   int64_t op, int64_t arg, int *clobber_out) {
  poison_stack_8k();
  AbiCallFrame f;
  memset(&f, 0, sizeof(f));
  f.fn = fn;
  f.ctx = ctx;
  f.io = io;
  f.op = op;
  f.arg = arg;
  AbiCallFrame *fp = &f;
  __asm__ volatile(
      "movq %[fp], %%r10\n\t"
      "subq $8, %%rsp\n\t"
      "pushq %%r10\n\t"
      "movq %%rbx, 0(%%r10)\n\t"
      "movq %%rbp, 8(%%r10)\n\t"
      "movq %%r12, 16(%%r10)\n\t"
      "movq %%r13, 24(%%r10)\n\t"
      "movq %%r14, 32(%%r10)\n\t"
      "movq %%r15, 40(%%r10)\n\t"
      "movq 104(%%r10), %%rdi\n\t"
      "movq 112(%%r10), %%rsi\n\t"
      "movq 120(%%r10), %%rdx\n\t"
      "movq 128(%%r10), %%rcx\n\t"
      "call *96(%%r10)\n\t"
      "popq %%r11\n\t"
      "addq $8, %%rsp\n\t"
      "movq %%rax, 136(%%r11)\n\t"
      "movq %%rbx, 48(%%r11)\n\t"
      "movq %%rbp, 56(%%r11)\n\t"
      "movq %%r12, 64(%%r11)\n\t"
      "movq %%r13, 72(%%r11)\n\t"
      "movq %%r14, 80(%%r11)\n\t"
      "movq %%r15, 88(%%r11)\n\t"
      :
      : [fp] "r"(fp)
      : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "memory", "cc");
  int clobber = 0;
  for (int i = 0; i < 6; i++) {
    if (f.pre[i] != f.post[i]) clobber |= (1 << i);
  }
  *clobber_out = clobber;
  return f.ret;
}

typedef struct {
  void *handle;
  sw_fn_t fn;
  GuardBuf ctx;
  GuardBuf io;
} KernelRunner;

void *runner_open(const char *so_path, const char *sym, size_t ctx_len, size_t io_len) {
  KernelRunner *kr = (KernelRunner *)calloc(1, sizeof(KernelRunner));
  if (!kr) return NULL;
  kr->handle = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
  if (!kr->handle) {
    fprintf(stderr, "dlopen(%s) failed: %s\n", so_path, dlerror());
    free(kr);
    return NULL;
  }
  kr->fn = (sw_fn_t)dlsym(kr->handle, sym);
  if (!kr->fn) {
    fprintf(stderr, "dlsym(%s) failed: %s\n", sym, dlerror());
    dlclose(kr->handle);
    free(kr);
    return NULL;
  }
  if (alloc_guard_buf(&kr->ctx, ctx_len) != 0 || alloc_guard_buf(&kr->io, io_len) != 0) {
    free_guard_buf(&kr->ctx);
    free_guard_buf(&kr->io);
    dlclose(kr->handle);
    free(kr);
    return NULL;
  }
  return kr;
}

int64_t runner_exec(void *ptr, const uint8_t *ctx_in, uint8_t *ctx_out,
                    const uint8_t *io_in, uint8_t *io_out,
                    int64_t op, int64_t arg, int *clobber_out) {
  KernelRunner *kr = (KernelRunner *)ptr;
  if (ctx_in) memcpy(kr->ctx.buf, ctx_in, kr->ctx.buf_len);
  else memset(kr->ctx.buf, 0x5A, kr->ctx.buf_len);
  if (io_in) memcpy(kr->io.buf, io_in, kr->io.buf_len);
  else memset(kr->io.buf, 0x3C, kr->io.buf_len);

  int64_t rc = call_with_abi_check(kr->fn, kr->ctx.buf, kr->io.buf, op, arg, clobber_out);

  if (ctx_out) memcpy(ctx_out, kr->ctx.buf, kr->ctx.buf_len);
  if (io_out) memcpy(io_out, kr->io.buf, kr->io.buf_len);
  return rc;
}

void runner_close(void *ptr) {
  KernelRunner *kr = (KernelRunner *)ptr;
  if (!kr) return;
  free_guard_buf(&kr->ctx);
  free_guard_buf(&kr->io);
  if (kr->handle) dlclose(kr->handle);
  free(kr);
}
