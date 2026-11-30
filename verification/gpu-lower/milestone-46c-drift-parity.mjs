#!/usr/bin/env bun
/**
 * GPU-HW-46C Live Verification Harness:
 * Multi-Step Recurrent Numerical Drift Audit, Long-Prefix STATE_FORK Exact Replay Audit,
 * and Real Synchronized Latency & Peak Memory Measurements on NVIDIA GB10 (`spark-e442`).
 *
 * Closes ALL GPU-HW-46A audit findings from Fable 5.2 & Astra 6.2:
 * 1. Multi-Step Teacher-Forced Recurrent Drift Audit (T=256 on 1.5B, 2.9B, 7.2B; plus T=512 on 1.5B):
 *    - B=1 BF16x8 GPU PTX vs multi-threaded NEON FP32 CPU reference across ALL T steps.
 *    - B=64 BF16 Tensor-Core MMA GPU PTX across 4 distinct lanes (0, 17, 42, 63), each fed
 *      a different real BPE-tokenized prompt (with distinct background prompts in the other 60 lanes),
 *      compared against BOTH serial B=1 GPU AND multi-threaded FP32 CPU reference.
 *    - Reports checkpoints t in {0, 16, 64, 128, 255} (+ 511 on 1.5B T=512) and full-rollout
 *      top1_agreement_rate, top5_overlap_rate, kl_divergence(p_ref || p_gpu) in nats,
 *      cosine_sim, max_abs_err, mean_abs_err, and nonfinite_count.
 * 2. Long-Prefix STATE_FORK Sibling Independence & Exact Replay Audit (1.5B, 2.9B, 7.2B):
 *    - Prefills a shared 128-token Noble-SSA prompt -> STATE_FORK into 4 sibling streams ->
 *      feeds 4 different 32-token continuations -> verifies 100% bit-exact logit match
 *      (max_abs_err === 0.0, 0/65536 differing float bits) for EVERY sibling against a fresh
 *      un-forked serial replay from token 0, in BOTH B=16 MMA concurrent batching and B=1 BF16x8,
 *      plus confirms genuine sibling divergence across all 6 sibling pairs.
 * 3. Real Synchronized Latency & Peak Memory Measurements on NVIDIA GB10:
 *    - Warmup-excluded per-step synchronized p50 / p95 / p99 inter-token latency (ms),
 *      128-token prefill vs decode breakdown, aggregate & per-stream tok/s at B=1, 16, 64.
 *    - Actual measured peak RSS/VRAM (VmHWM, VmRSS, ru_maxrss, exact cuMemAlloc breakdown,
 *      and /proc/meminfo MemAvailable delta on GB10 unified memory) for 1.5B, 2.9B, 7.2B.
 * 4. Honest Tiering & Scope:
 *    - 13.3B is strictly labeled `jit_only` (no local checkpoint on spark-e442; PTX 8.0 + JIT only).
 *    - All live GPU PTX runs are labeled `Tier C (Empirically Validated on Pinned GB10/Driver)`.
 * 5. Writes receipt to `verification/gpu-lower/receipts/hw46c-drift-parity-receipt.json`.
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const DEFAULT_RECEIPT_PATH = path.join(
  WORKSPACE,
  'verification/gpu-lower/receipts/hw46c-drift-parity-receipt.json'
);

const SPARK_HOST = 'spark-e442';
const SPARK_GCC = '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const REMOTE_DIR = '/tmp/noble_hw46c_drift_audit';
const HF_ROOT = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub';
const VOCAB_SIZE = 65536;
const VALIDATION_TIER = 'Tier C (Empirically Validated on Pinned GB10/Driver)';

const ALL_PRESETS = ['1.5b', '2.9b', '7.2b', '13.3b'];
const LIVE_MODELS = [
  {
    scale: '1.5B',
    preset: '1.5b',
    dirName: 'RWKV7-G1j-1.5B-20260831',
    rolloutSteps: [256, 512],
  },
  {
    scale: '2.9B',
    preset: '2.9b',
    dirName: 'RWKV7-G1j-2.9B-20260831',
    rolloutSteps: [256],
  },
  {
    scale: '7.2B',
    preset: '7.2b',
    dirName: 'RWKV7-G1j-7.2B-20260831',
    rolloutSteps: [256],
  },
];

function resolveLowerBin() {
  const candidates = [
    process.env.NOBLE_GPU_LOWER_BIN,
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release/noble-gpu-lower') : null,
    '/home/brittonr/.cargo-target/release/noble-gpu-lower',
    '/home/brittonr/.cargo-target-rwkv-scale/release/noble-gpu-lower',
    path.join(WORKSPACE, 'target/release/noble-gpu-lower'),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`noble-gpu-lower binary not found in any candidate path: ${candidates.join(', ')}`);
}

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error,
  };
}

function runStreamingCmd(cmd, args, logPrefix = '    ') {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { stdio: ['ignore', 'pipe', 'pipe'] });
    const outChunks = [];
    const errChunks = [];
    let errBuf = '';
    child.stdout.on('data', (d) => outChunks.push(d.toString('utf8')));
    child.stderr.on('data', (d) => {
      const s = d.toString('utf8');
      errChunks.push(s);
      errBuf += s;
      const lines = errBuf.split('\n');
      errBuf = lines.pop() ?? '';
      for (const line of lines) {
        if (line.trim()) console.log(`${logPrefix}${line}`);
      }
    });
    child.on('error', reject);
    child.on('close', (code) => {
      if (errBuf.trim()) console.log(`${logPrefix}${errBuf}`);
      resolve({
        status: code ?? -1,
        stdout: outChunks.join(''),
        stderr: errChunks.join(''),
      });
    });
  });
}

function sha256File(filePath) {
  const hash = crypto.createHash('sha256');
  const buf = fs.readFileSync(filePath);
  hash.update(buf);
  return { sha256: hash.digest('hex'), bytes: buf.length };
}

function sha256String(str) {
  return crypto.createHash('sha256').update(str, 'utf8').digest('hex');
}

function versionLine(cmd, args) {
  const r = runCmd(cmd, args);
  const lines = (r.stdout || r.stderr || '')
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean);
  return lines.find((l) => /version/i.test(l)) || lines[0] || 'unknown';
}

// ---------------------------------------------------------------------------
// Exact ByteLevel BPE Tokenizer for RWKV7-G1j 65,536-vocab tokenizer.json
// ---------------------------------------------------------------------------
function buildByteUnicodeMaps() {
  const bs = [];
  for (let b = 33; b <= 126; ++b) bs.push(b);
  for (let b = 161; b <= 172; ++b) bs.push(b);
  for (let b = 174; b <= 255; ++b) bs.push(b);
  const cs = bs.slice();
  let n = 0;
  for (let b = 0; b < 256; ++b) {
    if (!bs.includes(b)) {
      bs.push(b);
      cs.push(256 + n);
      n += 1;
    }
  }
  const b2u = new Array(256);
  const u2b = new Map();
  for (let i = 0; i < bs.length; ++i) {
    const ch = String.fromCodePoint(cs[i]);
    b2u[bs[i]] = ch;
    u2b.set(ch, bs[i]);
  }
  return { b2u, u2b };
}

function loadTokenizer(tokenizerJsonPath) {
  const raw = JSON.parse(fs.readFileSync(tokenizerJsonPath, 'utf8'));
  const vocabObj = raw.model.vocab;
  const vocab = new Map();
  const id2tok = new Array(VOCAB_SIZE).fill('');
  let maxTokLen = 0;
  for (const [k, v] of Object.entries(vocabObj)) {
    vocab.set(k, v);
    if (v >= 0 && v < VOCAB_SIZE) id2tok[v] = k;
    if (k.length > maxTokLen) maxTokLen = k.length;
  }
  const { b2u, u2b } = buildByteUnicodeMaps();

  function encodeText(text) {
    const bytes = Buffer.from(text, 'utf8');
    let u = '';
    for (let i = 0; i < bytes.length; ++i) u += b2u[bytes[i]];
    const ids = [];
    let i = 0;
    const cap = Math.min(24, maxTokLen);
    while (i < u.length) {
      let matchedId = -1;
      let matchedLen = 0;
      for (let L = Math.min(cap, u.length - i); L >= 1; --L) {
        const sub = u.slice(i, i + L);
        const id = vocab.get(sub);
        if (id !== undefined) {
          matchedId = id;
          matchedLen = L;
          break;
        }
      }
      if (matchedId < 0) {
        throw new Error(`unmatched byte-unicode char at ${i}: ${JSON.stringify(u[i])}`);
      }
      ids.push(matchedId);
      i += matchedLen;
    }
    return ids;
  }

  function decodeIds(ids) {
    const bytes = [];
    for (const tid of ids) {
      const s = id2tok[tid] || '';
      if (s === '<|endoftext|>') continue;
      for (const ch of s) {
        const b = u2b.get(ch);
        if (b !== undefined) bytes.push(b);
      }
    }
    return Buffer.from(bytes).toString('utf8');
  }

  return { vocabSize: vocab.size, encodeText, decodeIds };
}

// ---------------------------------------------------------------------------
// Deterministic Real-World Multi-Domain Token Corpora (>= 512 tokens each)
// + 128-token Noble-SSA Shared Prefix & 4 Distinct 32-token Continuations
// ---------------------------------------------------------------------------
const LANE_TEXTS = {
  lane0: `Noble SSA Compiler Architecture and Formal Verification Specification

module noble.kernel.wkv7_recurrence {
  // Region-typed SSA lowering for fused RWKV-7 recurrent state updates on SM80+ Tensor Cores.
  // Every intermediate value is immutable in static single assignment form with explicit
  // memory effects and statically checked alignment invariants.
  fn wkv7_step_head(
    %r: ptr<global, f32, align(16)>,
    %k: ptr<global, f32, align(16)>,
    %v: ptr<global, f32, align(16)>,
    %w: ptr<global, f32, align(16)>,
    %a: ptr<global, f32, align(16)>,
    %g: ptr<global, f32, align(16)>,
    %H: ptr<global, f32, align(16)>,
    %head_dim: u32
  ) -> unit {
    %tid = gpu.thread_id.x : u32
    %h = gpu.block_id.x : u32
    %b = gpu.block_id.y : u32
    %r_val = load.global.f32 %r[%b, %h, %tid]
    %k_val = load.global.f32 %k[%b, %h, %tid]
    %v_val = load.global.f32 %v[%b, %h, %tid]
    %w_val = load.global.f32 %w[%b, %h, %tid]
    %a_val = load.global.f32 %a[%b, %h, %tid]
    %g_val = load.global.f32 %g[%b, %h, %tid]
    %decay = math.exp.f32 %w_val
    %norm = warp.l2_norm.f32 %k_val, eps=1.0e-12
    %kk = arith.div.f32 %k_val, %norm
    %sa = loop.reduce.sum (%key in 0..%head_dim) init(0.0f32) {
      %h_cur = load.global.f32 %H[%b, %h, %key, %tid]
      %kk_key = shmem.load.f32 %s_kk[%key]
      %neg_kk = arith.neg.f32 %kk_key
      yield arith.fma.f32 %neg_kk, %h_cur, %acc
    }
    %out = loop.reduce.sum (%key in 0..%head_dim) init(0.0f32) {
      %h0 = load.global.f32 %H[%b, %h, %key, %tid]
      %dec_k = shmem.load.f32 %s_dec[%key]
      %r1_k = shmem.load.f32 %s_r1[%key]
      %keff_k = shmem.load.f32 %s_keff[%key]
      %h1 = arith.mul.f32 %h0, %dec_k
      %h2 = arith.fma.f32 %r1_k, %sa, %h1
      %h3 = arith.fma.f32 %keff_k, %v_val, %h2
      store.global.f32 %H[%b, %h, %key, %tid], %h3
      %r_k = shmem.load.f32 %s_r[%key]
      yield arith.fma.f32 %h3, %r_k, %acc
    }
    return
  }
}

In a deterministic lowering pipeline, translation validation verifies that every optimization pass preserves observable semantics across finite floating-point domains. When lowering linear projections to BF16 hardware tensor cores, activations are rounded from IEEE-754 binary32 to bfloat16 before executing mma.sync.aligned.m16n8k16 instructions while accumulating products in full FP32 precision. Over long recurrent rollouts spanning hundreds of tokens, small rounding perturbations in early layers propagate through LayerNorm, GroupNorm, sigmoid gates, and rank-one state transitions. Measuring multi-step teacher-forced drift against an exact FP32 CPU reference quantifies how tightly the hardware kernel tracks the mathematical specification across time. Specifically, inspecting top-1 agreement, top-5 overlap, softmax Kullback-Leibler divergence in nats, cosine similarity, and maximum absolute logit error at checkpoints t=0, 16, 64, 128, 255, and 511 exposes whether error remains bounded or amplifies exponentially across recurrent transitions. Furthermore, cloning recurrent state across sibling streams via GPU device-to-device memory copies must preserve bit-exact determinism so speculative decoding and beam search yield identical logits to serial un-forked evaluation from token zero.`,

  lane17: `Modern GPU Memory Hierarchies, Unified Memory Systems, and Tensor Core Microarchitecture

High-throughput inference engines on unified-memory accelerators such as NVIDIA Grace-Blackwell GB10 operate under fundamentally different bandwidth and capacity constraints than discrete PCIe cards. Rather than maintaining separate host DRAM and GDDR or HBM pools linked across a narrow interconnect, the CPU cores and GPU streaming multiprocessors share a single coherent LPDDR5X memory fabric delivering roughly 273 gigabytes per second of aggregate bandwidth. Consequently, single-stream autoregressive decoding (B=1) for a 7.2-billion-parameter bfloat16 model requires reading approximately 14.4 gigabytes of weights per generated token, imposing a strict roofline ceiling near 15 to 19 tokens per second regardless of peak matrix arithmetic throughput.

To escape the memory-bandwidth wall, serving runtimes batch multiple independent request streams together so each weight tile loaded from main memory is amortized across B=16 or B=64 activation vectors simultaneously. On Ampere, Ada, Hopper, and Blackwell architectures, hardware Tensor Cores execute warp-level matrix multiply-accumulate instructions such as mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 in a handful of cycles. Structuring shared memory tiles with bank-conflict-free strides (for example, padding 16-word rows to 20 words so adjacent warp lanes hit distinct shared-memory banks) prevents serialization stalls during matrix fragment loads. Meanwhile, vectorized 128-bit streaming global loads (ld.global.cs.v4.u32) keep L2 cache pollution low during single-batch GEMV so recurrent state matrices remain hot in cache across layers.

Equally critical for production serving is honest tail-latency accounting. Reporting only pipelined aggregate throughput hides queueing jitter, host-to-device launch overhead, and synchronization stalls. By warming up the GPU clocks and instruction caches first, then inserting explicit cuCtxSynchronize barriers around every individual decode step, a benchmark captures true inter-token latency distributions including median p50, tail p95, and worst-case p99 milliseconds alongside separate prefill time-to-first-token measurements. Memory accounting on unified-memory Linux hosts also requires care: nvidia-smi may report Memory-Usage as Not Supported because allocations draw from system RAM via kernel DMA drivers, so process VmHWM, VmRSS, getrusage maxrss, exact cuMemAlloc byte totals, and /proc/meminfo MemAvailable deltas must all be recorded together to establish true peak memory consumption without undercounting.`,

  lane42: `Mathematical Foundations of Linear Recurrent State-Space Models and Kullback-Leibler Divergence

Consider a discrete-time state-space recurrence operating over a sequence of token embeddings x_0, x_1, ..., x_{T-1} in R^C partitioned across H attention heads of dimension D = C / H. At each time step t, the RWKV-7 generalized delta rule updates a matrix-valued associative memory state S_t in R^{D x D} for each head h according to:

  S_t = S_{t-1} * diag(exp(w_t)) + (a_t * k_hat_t) ( -k_hat_t^T S_{t-1} ) + k_eff_t v_t^T

where w_t in (-exp(-0.5), 0)^D is a strictly negative channel-wise log-decay vector, k_hat_t is the L2-normalized removal key, a_t in (0, 1)^D is the in-context learning rate controlling state erasure and replacement, and k_eff_t is the effective write key modulated by the learned parameter k_a. Because exp(w_t) lies strictly inside (0, 1) and the Householder-like rank-one contraction I - a_t k_hat_t k_hat_t^T has spectral radius bounded by unity whenever 0 <= a_t <= 2 and ||k_hat_t||_2 = 1, the homogeneous transition operator is contractive in Frobenius and operator norms. This spectral stability explains why small floating-point perturbations introduced by BF16 activation rounding or fast hardware ex2.approx transcendental instructions tend to remain damped over hundreds of steps rather than diverging catastrophically.

To evaluate distributional fidelity between a full-precision FP32 reference logit vector z^(ref) in R^V and a GPU-computed logit vector z^(gpu) in R^V over vocabulary size V = 65536, we define the numerically stable log-softmax probabilities:

  log p(i) = z_i - m - log( sum_{j=1}^V exp(z_j - m) ),   where m = max_j z_j.

The forward Kullback-Leibler divergence D_KL(p_ref || p_gpu) = sum_{i=1}^V p_ref(i) * (log p_ref(i) - log p_gpu(i)) is non-negative by Gibbs' inequality and equals zero if and only if the two probability distributions are identical everywhere. Unlike raw L-infinity logit error, which can be dominated by irrelevant tail tokens with probability 10^{-15}, KL divergence weights each logit discrepancy by its true reference probability mass. Pairing KL divergence in nats with top-1 argmax agreement rate, top-5 set overlap rate, cosine similarity, and maximum absolute error provides a complete geometric and information-theoretic portrait of numerical drift across every checkpoint of a long recurrent sequence.`,

  lane63: `Historical Perspectives on Precision Instrumentation, Navigation, and Scientific Measurement

Throughout the history of empirical science, progress in engineering has repeatedly hinged on the ability to measure tiny cumulative errors before they compound into macroscopic failure. In the eighteenth century, maritime navigation across open oceans suffered from the longitude problem: an error of just four seconds per day in a marine chronometer translated into one nautical mile of positional drift at the equator every single day, accumulating over a three-month voyage into nearly a hundred miles of uncertainty near hazardous coastlines. John Harrison solved this problem not merely by inventing a clever escapement, but by systematically isolating thermal expansion, friction, and pitch-and-roll perturbations through bimetallic temperature compensation and rigorous sea trials checked against astronomical reference tables.

A similar discipline governed the rise of digital scientific computing in the mid-twentieth century. When James Wilkinson analyzed floating-point Gaussian elimination and iterative eigenvalue solvers at the National Physical Laboratory, numerical analysts initially feared that rounding errors over thousands of matrix operations would inevitably destroy accuracy. Wilkinson demonstrated through backward error analysis that well-conditioned algorithms keep computed solutions equivalent to the exact answer of a slightly perturbed input, whereas unstable recurrences amplify rounding noise exponentially until every significant digit is lost. His work established the modern distinction between single-step local truncation error and multi-step global stability.

In contemporary machine learning systems, recurrent neural sequence models face the exact same distinction between local step-0 accuracy and global multi-step trajectory stability. Checking only the first token output against a reference implementation verifies static weight loading and single-layer arithmetic, yet leaves recurrent state transitions completely untested because the initial hidden state is identically zero at step zero. Only by driving the recurrence across hundreds of real tokens, inspecting multiple independent batch lanes simultaneously, and verifying bit-exact state branching after long prefixes can engineers claim that a compiled hardware kernel faithfully implements its mathematical specification under realistic serving workloads.`,
};

const FORK_PREFIX_TEXT = `// Noble-SSA Shared Prefix (128-token State Fork Benchmark)
module noble.verify.state_fork {
  // Deterministic recurrent state checkpointing for speculative tree decoding.
  // Parent stream processes shared IR context before cuMemcpyDtoD forks
  // att_shift, ffn_shift, and per-head H[D,D] state across 4 independent siblings.
  struct StateTensor {
    num_layers: u32,
    hidden_size: u32,
    num_heads: u32,
    head_dim: u32,
    att_shift: ptr<global, f32>,
    ffn_shift: ptr<global, f32>,
    wkv_matrix: ptr<global, f32>,
  }
  fn verify_isolation(%parent: StateTensor, %sib: u32) -> bool {
    %ok = arith.cmp.lt.u32 %sib, 4u32
    %aligned = mem.check_align %parent.wkv_matrix, 16u32
    return arith.and.bool %ok, %aligned
  }
}
// Shared prompt verification clause: every sibling continuation below must match
// an un-forked fresh serial replay from token zero with max_abs_err equal to 0.0.`;

const FORK_CONTINUATION_TEXTS = [
  `Sibling branch alpha: lower matmul to sm_80 mma.sync.aligned.m16n8k16 with double-buffered shared memory tiles, bank-conflict-free 80-byte stride, and exact FP32 accumulation across all K tiles without cross-lane leakage.`,
  `Sibling branch beta: evaluate polynomial approximation error of ex2.approx.f32 inside WKV7 decay gates across 32 recurrent layers, logging maximum absolute error, KL divergence in nats, and top-5 token overlap.`,
  `Sibling branch gamma: serialize SafeTensors shard offsets from model.safetensors.index.json, validate BF16 tensor byte lengths against inferred hidden_size and ffn_hidden_size, and verify zero NaN logits.`,
  `Sibling branch delta: measure warmup-excluded synchronized p50, p95, and p99 decode latency in milliseconds on NVIDIA GB10 unified memory alongside VmHWM, VmRSS, and exact cuMemAlloc VRAM footprints.`,
];

// ---------------------------------------------------------------------------
// Standalone C Audit Driver Source (runs on spark-e442 against Noble PTX 8.0)
// ---------------------------------------------------------------------------
const AUDIT_RUNNER_C = String.raw`// GPU-HW-46C Drift Parity, Long-Prefix STATE_FORK Exact Replay, and Synchronized Latency/Memory Audit Driver
// Executes the EXACT 21-kernel Noble-emitted PTX 8.0 module on live NVIDIA GB10.
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#ifdef __aarch64__
#include <arm_neon.h>
#endif

typedef int CUresult;
typedef int CUdevice;
typedef void* CUcontext;
typedef void* CUmodule;
typedef void* CUfunction;
typedef uint64_t CUdeviceptr;

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuDriverGetVersion)(int*);
typedef CUresult (*fn_cuDeviceGet)(CUdevice*, int);
typedef CUresult (*fn_cuDeviceGetName)(char*, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate)(CUcontext*, unsigned int, CUdevice);
typedef CUresult (*fn_cuModuleLoadDataEx)(CUmodule*, const void*, unsigned int, int*, void**);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction*, CUmodule, const char*);
typedef CUresult (*fn_cuFuncGetAttribute)(int*, int, CUfunction);
typedef CUresult (*fn_cuMemAlloc)(CUdeviceptr*, size_t);
typedef CUresult (*fn_cuMemFree)(CUdeviceptr);
typedef CUresult (*fn_cuMemGetInfo)(size_t*, size_t*);
typedef CUresult (*fn_cuMemsetD8)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemcpyHtoD)(CUdeviceptr, const void*, size_t);
typedef CUresult (*fn_cuMemcpyDtoH)(void*, CUdeviceptr, size_t);
typedef CUresult (*fn_cuMemcpyDtoD)(CUdeviceptr, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**);
typedef CUresult (*fn_cuCtxSynchronize)(void);

#define CHECK_CU(call) do { \
    CUresult _r = (call); \
    if (_r != 0) { fprintf(stderr, "CUDA error %d at %s:%d\n", _r, __FILE__, __LINE__); exit(2); } \
} while (0)

#define MAX_SHARDS 64
#define MAX_B 64
#define MAX_SEQ 1024
#define NUM_AUDIT_LANES 4
#define CPU_POOL_THREADS 16
#define WARMUP_STEPS 8
#define MEASURED_DECODE_STEPS 64
#define PIPELINED_DECODE_STEPS 32

static const int AUDIT_LANE_IDS[NUM_AUDIT_LANES] = { 0, 17, 42, 63 };

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static inline float bf16_to_f32(uint16_t u) {
    uint32_t bits = ((uint32_t)u) << 16;
    float f;
    memcpy(&f, &bits, 4);
    return f;
}

// ---------------------------------------------------------------------------
// Memory Telemetry (Linux /proc/self/status, getrusage, /proc/meminfo, CUDA)
// ---------------------------------------------------------------------------
typedef struct {
    long vm_hwm_kb;
    long vm_rss_kb;
    long vm_size_kb;
    long rss_anon_kb;
    long rss_file_kb;
    long ru_maxrss_kb;
    long mem_total_kb;
    long mem_available_kb;
    long mem_free_kb;
    size_t cuda_free_bytes;
    size_t cuda_total_bytes;
} MemSnapshot;

static long read_proc_kv_kb(const char* path, const char* key) {
    FILE* f = fopen(path, "r");
    if (!f) return -1;
    char line[256];
    size_t kl = strlen(key);
    long val = -1;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, key, kl) == 0) {
            val = strtol(line + kl, NULL, 10);
            break;
        }
    }
    fclose(f);
    return val;
}

static MemSnapshot capture_mem_snapshot(fn_cuMemGetInfo p_cuMemGetInfo) {
    MemSnapshot m;
    memset(&m, 0, sizeof(m));
    m.vm_hwm_kb = read_proc_kv_kb("/proc/self/status", "VmHWM:");
    m.vm_rss_kb = read_proc_kv_kb("/proc/self/status", "VmRSS:");
    m.vm_size_kb = read_proc_kv_kb("/proc/self/status", "VmSize:");
    m.rss_anon_kb = read_proc_kv_kb("/proc/self/status", "RssAnon:");
    m.rss_file_kb = read_proc_kv_kb("/proc/self/status", "RssFile:");
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0) m.ru_maxrss_kb = ru.ru_maxrss;
    m.mem_total_kb = read_proc_kv_kb("/proc/meminfo", "MemTotal:");
    m.mem_available_kb = read_proc_kv_kb("/proc/meminfo", "MemAvailable:");
    m.mem_free_kb = read_proc_kv_kb("/proc/meminfo", "MemFree:");
    if (p_cuMemGetInfo) {
        size_t cf = 0, ct = 0;
        if (p_cuMemGetInfo(&cf, &ct) == 0) {
            m.cuda_free_bytes = cf;
            m.cuda_total_bytes = ct;
        }
    }
    return m;
}

static void print_mem_snapshot_json(const MemSnapshot* m) {
    printf("{\"vm_hwm_kb\":%ld,\"vm_hwm_mb\":%.2f,\"vm_rss_kb\":%ld,\"vm_rss_mb\":%.2f,"
           "\"vm_size_kb\":%ld,\"rss_anon_kb\":%ld,\"rss_file_kb\":%ld,"
           "\"ru_maxrss_kb\":%ld,\"ru_maxrss_mb\":%.2f,"
           "\"sys_mem_total_kb\":%ld,\"sys_mem_available_kb\":%ld,\"sys_mem_free_kb\":%ld,"
           "\"cuda_free_bytes\":%zu,\"cuda_total_bytes\":%zu}",
           m->vm_hwm_kb, (double)m->vm_hwm_kb / 1024.0,
           m->vm_rss_kb, (double)m->vm_rss_kb / 1024.0,
           m->vm_size_kb, m->rss_anon_kb, m->rss_file_kb,
           m->ru_maxrss_kb, (double)m->ru_maxrss_kb / 1024.0,
           m->mem_total_kb, m->mem_available_kb, m->mem_free_kb,
           m->cuda_free_bytes, m->cuda_total_bytes);
}

// ---------------------------------------------------------------------------
// SafeTensors Loader & ModelConfig Inference (mirrors lower_rwkv7_scaled.rs)
// ---------------------------------------------------------------------------
typedef struct {
    int num_layers;
    int hidden_size;
    int num_heads;
    int head_dim;
    int ffn_hidden_size;
    int vocab_size;
    int w_low_rank_dim;
    int a_low_rank_dim;
    int v_low_rank_dim;
    int g_low_rank_dim;
    int max_lora_dim;
    float norm_eps;
} ModelConfig;

typedef struct {
    char path[1024];
    int fd;
    size_t file_size;
    const uint8_t* mapped;
    char* hdr;
    size_t hdr_len;
    size_t data_file_offset;
    const uint8_t* data_base;
    size_t weights_bytes;
    CUdeviceptr d_weights;
} ShardFile;

typedef struct {
    int num_shards;
    int is_sharded;
    ShardFile shards[MAX_SHARDS];
    size_t total_weights_bytes;
} SafeTensorsStore;

static int file_exists(const char* path) {
    struct stat sb;
    return stat(path, &sb) == 0 && S_ISREG(sb.st_mode);
}

static int is_directory(const char* path) {
    struct stat sb;
    return stat(path, &sb) == 0 && S_ISDIR(sb.st_mode);
}

static void open_one_shard(ShardFile* sf, const char* path) {
    memset(sf, 0, sizeof(*sf));
    snprintf(sf->path, sizeof(sf->path), "%s", path);
    sf->fd = open(path, O_RDONLY);
    if (sf->fd < 0) { fprintf(stderr, "failed to open shard %s\n", path); exit(2); }
    struct stat sb;
    if (fstat(sf->fd, &sb) != 0) { perror("fstat"); exit(2); }
    sf->file_size = (size_t)sb.st_size;
    if (sf->file_size < 16) { fprintf(stderr, "safetensors file too small: %s\n", path); exit(2); }
    uint64_t hdr_len = 0;
    if (pread(sf->fd, &hdr_len, 8, 0) != 8) { perror("pread hdr_len"); exit(2); }
    if (8 + hdr_len > sf->file_size) { fprintf(stderr, "corrupt safetensors header in %s\n", path); exit(2); }
    sf->hdr_len = (size_t)hdr_len;
    sf->hdr = (char*)malloc(sf->hdr_len + 1);
    if (pread(sf->fd, sf->hdr, sf->hdr_len, 8) != (ssize_t)sf->hdr_len) { perror("pread hdr"); exit(2); }
    sf->hdr[sf->hdr_len] = '\0';
    sf->data_file_offset = 8 + sf->hdr_len;
    sf->weights_bytes = sf->file_size - sf->data_file_offset;
    sf->mapped = NULL;
    sf->data_base = NULL;
}

static void mmap_store_for_cpu(SafeTensorsStore* store) {
    for (int s = 0; s < store->num_shards; ++s) {
        ShardFile* sf = &store->shards[s];
        if (!sf->mapped) {
            sf->mapped = (const uint8_t*)mmap(NULL, sf->file_size, PROT_READ, MAP_PRIVATE, sf->fd, 0);
            if (sf->mapped == MAP_FAILED) { perror("mmap"); exit(2); }
            sf->data_base = sf->mapped + sf->data_file_offset;
        }
    }
}

static void release_store_cpu_pages(SafeTensorsStore* store) {
    for (int s = 0; s < store->num_shards; ++s) {
        ShardFile* sf = &store->shards[s];
        if (sf->mapped) {
            (void)posix_madvise((void*)sf->mapped, sf->file_size, POSIX_MADV_DONTNEED);
            munmap((void*)sf->mapped, sf->file_size);
            sf->mapped = NULL;
            sf->data_base = NULL;
        }
        (void)posix_fadvise(sf->fd, 0, 0, POSIX_FADV_DONTNEED);
    }
}

static int cmp_cstr(const void* a, const void* b) {
    return strcmp((const char*)a, (const char*)b);
}

static void load_sharded_index(SafeTensorsStore* store, const char* dir_path, const char* index_path) {
    FILE* fp = fopen(index_path, "rb");
    if (!fp) { fprintf(stderr, "failed to open index %s\n", index_path); exit(2); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char* buf = (char*)malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "short read on %s\n", index_path); exit(2); }
    buf[sz] = '\0';
    fclose(fp);

    const char* wm = strstr(buf, "\"weight_map\"");
    if (!wm) { fprintf(stderr, "index json missing weight_map: %s\n", index_path); exit(2); }
    const char* brace = strchr(wm, '{');
    if (!brace) { fprintf(stderr, "malformed weight_map in %s\n", index_path); exit(2); }

    char shard_names[MAX_SHARDS][256];
    int n_names = 0;
    const char* p = brace + 1;
    while (*p && *p != '}') {
        while (*p && *p != '"' && *p != '}') p++;
        if (*p != '"') break;
        p++;
        while (*p && *p != '"') { if (*p == '\\' && *(p + 1)) p += 2; else p++; }
        if (*p != '"') break;
        p++;
        while (*p && *p != ':') p++;
        if (*p != ':') break;
        p++;
        while (*p && *p != '"') p++;
        if (*p != '"') break;
        p++;
        const char* val_start = p;
        while (*p && *p != '"') p++;
        size_t vlen = (size_t)(p - val_start);
        if (*p == '"') p++;
        if (vlen > 0 && vlen < 255) {
            char name[256];
            memcpy(name, val_start, vlen);
            name[vlen] = '\0';
            int found = 0;
            for (int i = 0; i < n_names; ++i) {
                if (strcmp(shard_names[i], name) == 0) { found = 1; break; }
            }
            if (!found) {
                if (n_names >= MAX_SHARDS) { fprintf(stderr, "too many shards\n"); exit(2); }
                snprintf(shard_names[n_names++], 256, "%s", name);
            }
        }
    }
    free(buf);
    if (n_names == 0) { fprintf(stderr, "no shards in index\n"); exit(2); }
    qsort(shard_names, (size_t)n_names, 256, cmp_cstr);
    store->is_sharded = 1;
    store->num_shards = n_names;
    store->total_weights_bytes = 0;
    for (int i = 0; i < n_names; ++i) {
        char full[1024];
        snprintf(full, sizeof(full), "%s/%s", dir_path, shard_names[i]);
        open_one_shard(&store->shards[i], full);
        store->total_weights_bytes += store->shards[i].weights_bytes;
    }
}

static void open_safetensors_store(SafeTensorsStore* store, const char* input_path, char* model_dir_out, size_t model_dir_sz) {
    memset(store, 0, sizeof(*store));
    if (is_directory(input_path)) {
        snprintf(model_dir_out, model_dir_sz, "%s", input_path);
        char idx_path[1024], single_path[1024];
        snprintf(idx_path, sizeof(idx_path), "%s/model.safetensors.index.json", input_path);
        snprintf(single_path, sizeof(single_path), "%s/model.safetensors", input_path);
        if (file_exists(idx_path)) {
            load_sharded_index(store, input_path, idx_path);
        } else if (file_exists(single_path)) {
            store->is_sharded = 0;
            store->num_shards = 1;
            open_one_shard(&store->shards[0], single_path);
            store->total_weights_bytes = store->shards[0].weights_bytes;
        } else {
            fprintf(stderr, "no safetensors in %s\n", input_path);
            exit(2);
        }
    } else {
        fprintf(stderr, "expected model directory: %s\n", input_path);
        exit(2);
    }
}

static int find_tensor_in_hdr(const char* hdr, const char* name, size_t* s0_out, size_t* s1_out, size_t shape_out[4], int* ndim_out) {
    char pat[256];
    snprintf(pat, sizeof(pat), "\"%s\"", name);
    size_t pat_len = strlen(pat);
    const char* p = hdr;
    while ((p = strstr(p, pat)) != NULL) {
        const char* q = p + pat_len;
        while (*q && isspace((unsigned char)*q)) q++;
        if (*q != ':') { p += pat_len; continue; }
        q++;
        while (*q && isspace((unsigned char)*q)) q++;
        if (*q != '{') { p += pat_len; continue; }
        const char* obj_end = strchr(q, '}');
        if (!obj_end) return 0;

        const char* doff = strstr(q, "\"data_offsets\"");
        if (!doff || doff > obj_end) return 0;
        const char* lb = strchr(doff, '[');
        if (!lb || lb > obj_end) return 0;
        char* end1 = NULL;
        unsigned long long s0 = strtoull(lb + 1, &end1, 10);
        if (!end1) return 0;
        while (*end1 && isspace((unsigned char)*end1)) end1++;
        if (*end1 != ',') return 0;
        unsigned long long s1 = strtoull(end1 + 1, NULL, 10);
        *s0_out = (size_t)s0;
        *s1_out = (size_t)s1;

        if (shape_out && ndim_out) {
            int nd = 0;
            const char* sh = strstr(q, "\"shape\"");
            if (sh && sh < obj_end) {
                const char* slb = strchr(sh, '[');
                const char* srb = slb ? strchr(slb, ']') : NULL;
                if (slb && srb && srb < obj_end) {
                    const char* sp = slb + 1;
                    while (sp < srb && nd < 4) {
                        while (sp < srb && (isspace((unsigned char)*sp) || *sp == ',')) sp++;
                        if (sp >= srb || !isdigit((unsigned char)*sp)) break;
                        char* ep = NULL;
                        unsigned long long dim = strtoull(sp, &ep, 10);
                        shape_out[nd++] = (size_t)dim;
                        sp = ep;
                    }
                }
            }
            *ndim_out = nd;
        }
        return 1;
    }
    return 0;
}

static int find_tensor(const SafeTensorsStore* store, const char* name, int* shard_out, size_t* s0_out, size_t* s1_out, size_t shape_out[4], int* ndim_out) {
    for (int s = 0; s < store->num_shards; ++s) {
        if (find_tensor_in_hdr(store->shards[s].hdr, name, s0_out, s1_out, shape_out, ndim_out)) {
            if (shard_out) *shard_out = s;
            return 1;
        }
    }
    return 0;
}

static CUdeviceptr dev_tensor(const SafeTensorsStore* store, const char* name, size_t expected_elems) {
    int sidx = 0;
    size_t s0 = 0, s1 = 0;
    if (!find_tensor(store, name, &sidx, &s0, &s1, NULL, NULL)) {
        fprintf(stderr, "missing tensor: %s\n", name);
        exit(3);
    }
    if (s1 - s0 != expected_elems * 2) {
        fprintf(stderr, "shape mismatch for %s: got %zu, expected %zu\n", name, s1 - s0, expected_elems * 2);
        exit(3);
    }
    return store->shards[sidx].d_weights + (CUdeviceptr)s0;
}

static const uint16_t* host_tensor(const SafeTensorsStore* store, const char* name) {
    int sidx = 0;
    size_t s0 = 0, s1 = 0;
    if (!find_tensor(store, name, &sidx, &s0, &s1, NULL, NULL)) {
        fprintf(stderr, "missing host tensor: %s\n", name);
        exit(3);
    }
    return (const uint16_t*)(store->shards[sidx].data_base + s0);
}

static double parse_json_number_field(const char* json, const char* key, double default_val) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char* p = strstr(json, pat);
    if (!p) return default_val;
    p += strlen(pat);
    while (*p && (isspace((unsigned char)*p) || *p == ':')) p++;
    char* ep = NULL;
    double v = strtod(p, &ep);
    return (ep != p) ? v : default_val;
}

static void infer_model_config(const SafeTensorsStore* store, const char* model_dir, ModelConfig* cfg) {
    memset(cfg, 0, sizeof(*cfg));
    cfg->norm_eps = 1e-5f;
    cfg->head_dim = 64;

    char cfg_path[1024];
    snprintf(cfg_path, sizeof(cfg_path), "%s/config.json", model_dir);
    if (file_exists(cfg_path)) {
        FILE* fp = fopen(cfg_path, "rb");
        if (fp) {
            fseek(fp, 0, SEEK_END);
            long sz = ftell(fp);
            fseek(fp, 0, SEEK_SET);
            char* buf = (char*)malloc((size_t)sz + 1);
            if (fread(buf, 1, (size_t)sz, fp) == (size_t)sz) {
                buf[sz] = '\0';
                cfg->norm_eps = (float)parse_json_number_field(buf, "norm_eps", 1e-5);
                cfg->head_dim = (int)parse_json_number_field(buf, "head_dim", 64.0);
                cfg->num_layers = (int)parse_json_number_field(buf, "num_hidden_layers", 0.0);
                cfg->hidden_size = (int)parse_json_number_field(buf, "hidden_size", 0.0);
                cfg->vocab_size = (int)parse_json_number_field(buf, "vocab_size", 65536.0);
                cfg->ffn_hidden_size = (int)parse_json_number_field(buf, "intermediate_size", 0.0);
                cfg->w_low_rank_dim = (int)parse_json_number_field(buf, "decay_low_rank_dim", 0.0);
                cfg->a_low_rank_dim = (int)parse_json_number_field(buf, "a_low_rank_dim", 0.0);
                cfg->v_low_rank_dim = (int)parse_json_number_field(buf, "v_low_rank_dim", 0.0);
                cfg->g_low_rank_dim = (int)parse_json_number_field(buf, "gate_low_rank_dim", 0.0);
            }
            free(buf);
            fclose(fp);
        }
    }

    size_t s0, s1, sh[4] = {0};
    int nd = 0;
    if (find_tensor(store, "model.embeddings.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->vocab_size = (int)sh[0];
        cfg->hidden_size = (int)sh[1];
    }
    if (find_tensor(store, "model.layers.0.attn.r_k", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->num_heads = (int)sh[0];
        cfg->head_dim = (int)sh[1];
    }
    if (find_tensor(store, "model.layers.0.ffn.key.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->ffn_hidden_size = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.0.attn.w_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->w_low_rank_dim = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.0.attn.a_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->a_low_rank_dim = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.0.attn.g_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->g_low_rank_dim = (int)sh[0];
    }
    if (find_tensor(store, "model.layers.1.attn.v_lora.lora.0.weight", NULL, &s0, &s1, sh, &nd) && nd == 2) {
        cfg->v_low_rank_dim = (int)sh[0];
    }
    int nl = 0;
    for (;;) {
        char nm[128];
        snprintf(nm, sizeof(nm), "model.layers.%d.attn.r_proj.weight", nl);
        if (!find_tensor(store, nm, NULL, &s0, &s1, NULL, NULL)) break;
        nl++;
    }
    if (nl > 0) cfg->num_layers = nl;
    if (cfg->head_dim > 0) cfg->num_heads = cfg->hidden_size / cfg->head_dim;

    int ml = cfg->w_low_rank_dim;
    if (cfg->a_low_rank_dim > ml) ml = cfg->a_low_rank_dim;
    if (cfg->v_low_rank_dim > ml) ml = cfg->v_low_rank_dim;
    if (cfg->g_low_rank_dim > ml) ml = cfg->g_low_rank_dim;
    if (ml < 64) ml = 64;
    cfg->max_lora_dim = ml;
}

// ---------------------------------------------------------------------------
// GPU Engine (invokes exact Noble-emitted PTX 8.0 kernels)
// ---------------------------------------------------------------------------
typedef struct {
    CUdeviceptr attn_norm_w, attn_norm_b;
    CUdeviceptr x_r, x_w, x_k, x_v, x_a, x_g;
    CUdeviceptr r_proj, k_proj, v_proj, o_proj;
    CUdeviceptr w_l0, w_l2, w_b2;
    CUdeviceptr a_l0, a_l2, a_b2;
    CUdeviceptr g_l0, g_l2;
    CUdeviceptr v_l0, v_l2, v_b2;
    CUdeviceptr k_k, k_a, r_k;
    CUdeviceptr gn_w, gn_b;
    CUdeviceptr ffn_norm_w, ffn_norm_b, ffn_xk, ffn_key, ffn_val;
} LayerPtrs;

typedef struct {
    ModelConfig cfg;

    fn_cuMemAlloc cuMemAlloc;
    fn_cuMemFree cuMemFree;
    fn_cuMemGetInfo cuMemGetInfo;
    fn_cuMemsetD8 cuMemsetD8;
    fn_cuMemcpyHtoD cuMemcpyHtoD;
    fn_cuMemcpyDtoH cuMemcpyDtoH;
    fn_cuMemcpyDtoD cuMemcpyDtoD;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuCtxSynchronize cuCtxSynchronize;

    CUfunction k_emb, k_ln, k_mv_scalar, k_mv_vec8, k_mv_b16, k_mv_b64, k_mma_b16, k_mma_b64;
    CUfunction k_mix, k_wkv7, k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp;
    CUfunction k_mask_batched, k_argmax, k_argmax_batched;

    CUdeviceptr d_emb, d_pre_w, d_pre_b, d_norm_w, d_norm_b, d_lm_head;
    LayerPtrs* layers;

    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu;
    CUdeviceptr d_logits, d_mask_bits, d_tok_hist, d_val_hist;
    CUdeviceptr d_att_shift, d_ffn_shift, d_H;

    size_t alloc_weights_bytes;
    size_t alloc_activations_bytes;
    size_t alloc_state_bytes;
} GpuEngine;

static void alloc_tracked(GpuEngine* e, CUdeviceptr* ptr, size_t bytes, size_t* counter) {
    CHECK_CU(e->cuMemAlloc(ptr, bytes));
    *counter += bytes;
}

static void launch_matmul(const GpuEngine* e, int mode, int B, CUdeviceptr W, CUdeviceptr X, CUdeviceptr Y, uint32_t rows, uint32_t cols) {
    if (mode == 0 || (mode == 1 && ((cols & 7u) != 0 || (W & 15ULL) != 0))) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_scalar, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 1) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_vec8, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 2) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 16);
        unsigned gy = (rows + 15u) / 16u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b16, gx, gy, 1, 64, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 3) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 5) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 16);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b16, gx, gy, 1, 128, 1, 1, 0, NULL, a, NULL));
    } else {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
}

static void run_step_gpu(const GpuEngine* e, int mode, int B, CUdeviceptr d_in_toks, int compute_logits, int run_argmax, CUdeviceptr d_out_toks, CUdeviceptr d_out_vals) {
    const ModelConfig* cfg = &e->cfg;
    uint32_t uC = (uint32_t)cfg->hidden_size;
    uint32_t uF = (uint32_t)cfg->ffn_hidden_size;
    uint32_t uV = (uint32_t)cfg->vocab_size;
    uint32_t uH = (uint32_t)cfg->num_heads;
    uint32_t uW = (uint32_t)cfg->w_low_rank_dim;
    uint32_t uA = (uint32_t)cfg->a_low_rank_dim;
    uint32_t uVL = (uint32_t)cfg->v_low_rank_dim;
    uint32_t uG = (uint32_t)cfg->g_low_rank_dim;
    uint32_t uB = (uint32_t)B;

    uint32_t nBC = (uint32_t)(B * cfg->hidden_size);
    uint32_t nBF = (uint32_t)(B * cfg->ffn_hidden_size);
    uint32_t nBW = (uint32_t)(B * cfg->w_low_rank_dim);
    uint32_t nBG = (uint32_t)(B * cfg->g_low_rank_dim);
    float eps = cfg->norm_eps;

    unsigned gC = (uC + 255u) / 256u;
    unsigned gBC = (nBC + 255u) / 256u;
    unsigned gBF = (nBF + 255u) / 256u;
    unsigned gBW = (nBW + 255u) / 256u;
    unsigned gBG = (nBG + 255u) / 256u;
    unsigned uBu = (unsigned)B;

    {
        CUdeviceptr d_emb = e->d_emb, d_x = e->d_x;
        void* a[] = { &d_emb, &d_in_toks, &d_x, &uC };
        CHECK_CU(e->cuLaunchKernel(e->k_emb, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
    {
        CUdeviceptr d_x = e->d_x, pw = e->d_pre_w, pb = e->d_pre_b;
        void* a[] = { &d_x, &pw, &pb, &d_x, &uC, &eps };
        CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    }

    size_t shift_layer_bytes = (size_t)B * (size_t)cfg->hidden_size * 4;
    size_t H_layer_bytes = (size_t)B * (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4;

    for (int L = 0; L < cfg->num_layers; ++L) {
        const LayerPtrs* lp = &e->layers[L];
        CUdeviceptr d_ash = e->d_att_shift + (CUdeviceptr)((size_t)L * shift_layer_bytes);
        CUdeviceptr d_fsh = e->d_ffn_shift + (CUdeviceptr)((size_t)L * shift_layer_bytes);
        CUdeviceptr d_HL  = e->d_H + (CUdeviceptr)((size_t)L * H_layer_bytes);
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, d_xm = e->d_xm, d_vf = e->d_vf;
        CUdeviceptr d_r = e->d_r, d_k = e->d_k, d_v = e->d_v, d_w = e->d_w;
        CUdeviceptr d_a = e->d_a, d_g = e->d_g, d_o = e->d_o, d_out = e->d_out;
        CUdeviceptr d_lora = e->d_lora, d_ffnu = e->d_ffnu;

        { CUdeviceptr nw = lp->attn_norm_w, nb = lp->attn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->x_r; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->r_proj, d_xm, d_r, uC, uC);

        { CUdeviceptr xm = lp->x_k; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->k_proj, d_xm, d_k, uC, uC);

        { CUdeviceptr xm = lp->x_v; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->v_proj, d_xm, d_v, uC, uC);
        if (L == 0) {
            void* a[] = { &d_vf, &d_v, &nBC };
            CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        } else {
            launch_matmul(e, mode, B, lp->v_l0, d_xm, d_lora, uVL, uC);
            launch_matmul(e, mode, B, lp->v_l2, d_lora, d_o, uC, uVL);
            { CUdeviceptr vb = lp->v_b2; void* a[] = { &d_o, &vb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
            { void* a[] = { &d_v, &d_vf, &d_o, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_lv, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        }

        { CUdeviceptr xm = lp->x_w; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l0, d_xm, d_lora, uW, uC);
        { void* a[] = { &d_lora, &nBW }; CHECK_CU(e->cuLaunchKernel(e->k_tanh, gBW, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l2, d_lora, d_w, uC, uW);
        { CUdeviceptr wb = lp->w_b2; void* a[] = { &d_w, &wb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_wd, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_a; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->a_l0, d_xm, d_lora, uA, uC);
        launch_matmul(e, mode, B, lp->a_l2, d_lora, d_a, uC, uA);
        { CUdeviceptr ab = lp->a_b2; void* a[] = { &d_a, &ab, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_g; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l0, d_xm, d_lora, uG, uC);
        { void* a[] = { &d_lora, &nBG }; CHECK_CU(e->cuLaunchKernel(e->k_sig, gBG, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l2, d_lora, d_g, uC, uG);

        { void* a[] = { &d_ash, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        {
            CUdeviceptr kk = lp->k_k, ka = lp->k_a, rk = lp->r_k, gnw = lp->gn_w, gnb = lp->gn_b;
            void* a[] = { &d_r, &d_k, &d_v, &d_w, &d_a, &d_g, &kk, &ka, &rk, &gnw, &gnb, &d_HL, &d_o, &uC, &uH };
            CHECK_CU(e->cuLaunchKernel(e->k_wkv7, (unsigned)cfg->num_heads, uBu, 1, (unsigned)cfg->head_dim, 1, 1, 0, NULL, a, NULL));
        }

        launch_matmul(e, mode, B, lp->o_proj, d_o, d_out, uC, uC);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr nw = lp->ffn_norm_w, nb = lp->ffn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->ffn_xk; void* a[] = { &d_xn, &d_fsh, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { void* a[] = { &d_fsh, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_key, d_xm, d_ffnu, uF, uC);
        { void* a[] = { &d_ffnu, &nBF }; CHECK_CU(e->cuLaunchKernel(e->k_sqrelu, gBF, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_val, d_ffnu, d_out, uC, uF);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
    }

    if (compute_logits) {
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, nw = e->d_norm_w, nb = e->d_norm_b, d_l = e->d_logits;
        { void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, e->d_lm_head, d_xn, d_l, uV, uC);
        if (run_argmax) {
            void* a[] = { &d_l, &uB, &uV, &d_out_toks, &d_out_vals };
            CHECK_CU(e->cuLaunchKernel(e->k_argmax_batched, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
    }
}

static void reset_state(const GpuEngine* e, int B) {
    const ModelConfig* cfg = &e->cfg;
    CHECK_CU(e->cuMemsetD8(e->d_att_shift, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->hidden_size * 4));
    CHECK_CU(e->cuMemsetD8(e->d_ffn_shift, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->hidden_size * 4));
    CHECK_CU(e->cuMemsetD8(e->d_H, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4));
}

static double state_fork_gpu(const GpuEngine* e, int B, int src, int dst_start, int dst_count) {
    const ModelConfig* cfg = &e->cfg;
    size_t shift_elem = (size_t)cfg->hidden_size * 4;
    size_t shift_layer = (size_t)B * shift_elem;
    size_t H_elem = (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4;
    size_t H_layer = (size_t)B * H_elem;
    size_t logits_elem = (size_t)cfg->vocab_size * 4;

    double t0 = now_ms();
    for (int L = 0; L < cfg->num_layers; ++L) {
        CUdeviceptr ash_base = e->d_att_shift + (CUdeviceptr)((size_t)L * shift_layer);
        CUdeviceptr fsh_base = e->d_ffn_shift + (CUdeviceptr)((size_t)L * shift_layer);
        CUdeviceptr H_base   = e->d_H         + (CUdeviceptr)((size_t)L * H_layer);

        CUdeviceptr ash_src = ash_base + (CUdeviceptr)((size_t)src * shift_elem);
        CUdeviceptr fsh_src = fsh_base + (CUdeviceptr)((size_t)src * shift_elem);
        CUdeviceptr H_src   = H_base   + (CUdeviceptr)((size_t)src * H_elem);

        for (int k = 0; k < dst_count; ++k) {
            int dst = dst_start + k;
            if (dst == src || dst < 0 || dst >= B) continue;
            CHECK_CU(e->cuMemcpyDtoD(ash_base + (CUdeviceptr)((size_t)dst * shift_elem), ash_src, shift_elem));
            CHECK_CU(e->cuMemcpyDtoD(fsh_base + (CUdeviceptr)((size_t)dst * shift_elem), fsh_src, shift_elem));
            CHECK_CU(e->cuMemcpyDtoD(H_base   + (CUdeviceptr)((size_t)dst * H_elem),     H_src,   H_elem));
        }
    }
    CUdeviceptr l_src = e->d_logits + (CUdeviceptr)((size_t)src * logits_elem);
    for (int k = 0; k < dst_count; ++k) {
        int dst = dst_start + k;
        if (dst == src || dst < 0 || dst >= B) continue;
        CHECK_CU(e->cuMemcpyDtoD(e->d_logits + (CUdeviceptr)((size_t)dst * logits_elem), l_src, logits_elem));
    }
    CHECK_CU(e->cuCtxSynchronize());
    return now_ms() - t0;
}

// ---------------------------------------------------------------------------
// Persistent 16-Thread ARM64 NEON Multi-Step FP32 CPU Reference Engine
// ---------------------------------------------------------------------------
typedef struct {
    const uint16_t* attn_norm_w; const uint16_t* attn_norm_b;
    const uint16_t* x_r; const uint16_t* x_w; const uint16_t* x_k;
    const uint16_t* x_v; const uint16_t* x_a; const uint16_t* x_g;
    const uint16_t* r_proj; const uint16_t* k_proj; const uint16_t* v_proj; const uint16_t* o_proj;
    const uint16_t* w_l0; const uint16_t* w_l2; const uint16_t* w_b2;
    const uint16_t* a_l0; const uint16_t* a_l2; const uint16_t* a_b2;
    const uint16_t* g_l0; const uint16_t* g_l2;
    const uint16_t* v_l0; const uint16_t* v_l2; const uint16_t* v_b2;
    const uint16_t* k_k; const uint16_t* k_a; const uint16_t* r_k;
    const uint16_t* gn_w; const uint16_t* gn_b;
    const uint16_t* ffn_norm_w; const uint16_t* ffn_norm_b;
    const uint16_t* ffn_xk; const uint16_t* ffn_key; const uint16_t* ffn_val;
} HostLayerPtrs;

typedef struct {
    const uint16_t* emb;
    const uint16_t* pre_w;
    const uint16_t* pre_b;
    const uint16_t* norm_w;
    const uint16_t* norm_b;
    const uint16_t* lm_head;
    HostLayerPtrs* layers;
} HostModelPtrs;

static void resolve_host_ptrs(const SafeTensorsStore* store, const ModelConfig* cfg, HostModelPtrs* hm) {
    hm->emb = host_tensor(store, "model.embeddings.weight");
    hm->pre_w = host_tensor(store, "model.layers.0.pre_norm.weight");
    hm->pre_b = host_tensor(store, "model.layers.0.pre_norm.bias");
    hm->norm_w = host_tensor(store, "model.norm.weight");
    hm->norm_b = host_tensor(store, "model.norm.bias");
    hm->lm_head = host_tensor(store, "lm_head.weight");
    hm->layers = (HostLayerPtrs*)calloc((size_t)cfg->num_layers, sizeof(HostLayerPtrs));
    for (int L = 0; L < cfg->num_layers; ++L) {
        char n[128];
        HostLayerPtrs* lp = &hm->layers[L];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); lp->attn_norm_w = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   lp->attn_norm_b = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); lp->x_r = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); lp->x_w = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); lp->x_k = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); lp->x_v = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); lp->x_a = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); lp->x_g = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); lp->r_proj = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); lp->k_proj = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); lp->v_proj = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); lp->o_proj = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); lp->w_l0 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); lp->w_l2 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   lp->w_b2 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); lp->a_l0 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); lp->a_l2 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   lp->a_b2 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); lp->g_l0 = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); lp->g_l2 = host_tensor(store, n);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); lp->v_l0 = host_tensor(store, n);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); lp->v_l2 = host_tensor(store, n);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   lp->v_b2 = host_tensor(store, n);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); lp->k_k = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); lp->k_a = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); lp->r_k = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); lp->gn_w = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   lp->gn_b = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); lp->ffn_norm_w = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   lp->ffn_norm_b = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         lp->ffn_xk = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  lp->ffn_key = host_tensor(store, n);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); lp->ffn_val = host_tensor(store, n);
    }
}

typedef struct {
    const uint16_t* W;
    const float* x[NUM_AUDIT_LANES];
    float* y[NUM_AUDIT_LANES];
    int rows;
    int cols;
    int stop;
    pthread_barrier_t bar_start;
    pthread_barrier_t bar_end;
    pthread_t workers[CPU_POOL_THREADS - 1];
    int worker_ids[CPU_POOL_THREADS];
} CpuPool;

static void cpu_mv4_slice(const CpuPool* p, int tid) {
    int chunk = (p->rows + CPU_POOL_THREADS - 1) / CPU_POOL_THREADS;
    int r0 = tid * chunk;
    int r1 = r0 + chunk;
    if (r0 >= p->rows) return;
    if (r1 > p->rows) r1 = p->rows;

    const float* x0 = p->x[0];
    const float* x1 = p->x[1];
    const float* x2 = p->x[2];
    const float* x3 = p->x[3];
    float* y0 = p->y[0];
    float* y1 = p->y[1];
    float* y2 = p->y[2];
    float* y3 = p->y[3];
    int cols = p->cols;

    for (int r = r0; r < r1; ++r) {
        const uint16_t* row = p->W + (size_t)r * (size_t)cols;
        int c = 0;
#ifdef __aarch64__
        float32x4_t a0 = vdupq_n_f32(0.0f);
        float32x4_t a1 = vdupq_n_f32(0.0f);
        float32x4_t a2 = vdupq_n_f32(0.0f);
        float32x4_t a3 = vdupq_n_f32(0.0f);
        for (; c + 8 <= cols; c += 8) {
            uint16x8_t w16 = vld1q_u16(row + c);
            float32x4_t w_lo = vreinterpretq_f32_u32(vshll_n_u16(vget_low_u16(w16), 16));
            float32x4_t w_hi = vreinterpretq_f32_u32(vshll_n_u16(vget_high_u16(w16), 16));
            a0 = vfmaq_f32(a0, w_lo, vld1q_f32(x0 + c));
            a0 = vfmaq_f32(a0, w_hi, vld1q_f32(x0 + c + 4));
            a1 = vfmaq_f32(a1, w_lo, vld1q_f32(x1 + c));
            a1 = vfmaq_f32(a1, w_hi, vld1q_f32(x1 + c + 4));
            a2 = vfmaq_f32(a2, w_lo, vld1q_f32(x2 + c));
            a2 = vfmaq_f32(a2, w_hi, vld1q_f32(x2 + c + 4));
            a3 = vfmaq_f32(a3, w_lo, vld1q_f32(x3 + c));
            a3 = vfmaq_f32(a3, w_hi, vld1q_f32(x3 + c + 4));
        }
        float s0 = vaddvq_f32(a0);
        float s1 = vaddvq_f32(a1);
        float s2 = vaddvq_f32(a2);
        float s3 = vaddvq_f32(a3);
#else
        float s0 = 0.0f, s1 = 0.0f, s2 = 0.0f, s3 = 0.0f;
#endif
        for (; c < cols; ++c) {
            float fw = bf16_to_f32(row[c]);
            s0 += fw * x0[c];
            s1 += fw * x1[c];
            s2 += fw * x2[c];
            s3 += fw * x3[c];
        }
        y0[r] = s0; y1[r] = s1; y2[r] = s2; y3[r] = s3;
    }
}

typedef struct {
    CpuPool* pool;
    int tid;
} PoolWorkerArg;

static void* cpu_pool_worker(void* arg) {
    PoolWorkerArg* wa = (PoolWorkerArg*)arg;
    CpuPool* p = wa->pool;
    int tid = wa->tid;
    for (;;) {
        pthread_barrier_wait(&p->bar_start);
        if (p->stop) break;
        cpu_mv4_slice(p, tid);
        pthread_barrier_wait(&p->bar_end);
    }
    return NULL;
}

static void cpu_pool_init(CpuPool* p, PoolWorkerArg* args) {
    memset(p, 0, sizeof(*p));
    pthread_barrier_init(&p->bar_start, NULL, CPU_POOL_THREADS);
    pthread_barrier_init(&p->bar_end, NULL, CPU_POOL_THREADS);
    for (int i = 1; i < CPU_POOL_THREADS; ++i) {
        args[i].pool = p;
        args[i].tid = i;
        pthread_create(&p->workers[i - 1], NULL, cpu_pool_worker, &args[i]);
    }
}

static void cpu_pool_destroy(CpuPool* p) {
    p->stop = 1;
    pthread_barrier_wait(&p->bar_start);
    for (int i = 0; i < CPU_POOL_THREADS - 1; ++i) pthread_join(p->workers[i], NULL);
    pthread_barrier_destroy(&p->bar_start);
    pthread_barrier_destroy(&p->bar_end);
}

static void cpu_matvec4(CpuPool* p, const uint16_t* W, float* const x[NUM_AUDIT_LANES], float* const y[NUM_AUDIT_LANES], int rows, int cols) {
    p->W = W;
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) { p->x[s] = x[s]; p->y[s] = y[s]; }
    p->rows = rows;
    p->cols = cols;
    pthread_barrier_wait(&p->bar_start);
    cpu_mv4_slice(p, 0);
    pthread_barrier_wait(&p->bar_end);
}

static void cpu_layernorm(const float* x, const uint16_t* w, const uint16_t* b, float* out, int C, float eps) {
    double sum = 0.0;
    for (int i = 0; i < C; ++i) sum += (double)x[i];
    double mean = sum / (double)C;
    double var = 0.0;
    for (int i = 0; i < C; ++i) { double d = (double)x[i] - mean; var += d * d; }
    double inv = 1.0 / sqrt(var / (double)C + (double)eps);
    for (int i = 0; i < C; ++i) {
        out[i] = (float)(((double)x[i] - mean) * inv * (double)bf16_to_f32(w[i]) + (double)bf16_to_f32(b[i]));
    }
}

static void cpu_mix(const float* xn, const float* sh, const uint16_t* xm, float* out, int C) {
    for (int i = 0; i < C; ++i) out[i] = xn[i] + (sh[i] - xn[i]) * bf16_to_f32(xm[i]);
}

typedef struct {
    float* att_shift[NUM_AUDIT_LANES];
    float* ffn_shift[NUM_AUDIT_LANES];
    float* H[NUM_AUDIT_LANES];
    float* x[NUM_AUDIT_LANES];
    float* xn[NUM_AUDIT_LANES];
    float* xm[NUM_AUDIT_LANES];
    float* vf[NUM_AUDIT_LANES];
    float* r[NUM_AUDIT_LANES];
    float* k[NUM_AUDIT_LANES];
    float* v[NUM_AUDIT_LANES];
    float* w[NUM_AUDIT_LANES];
    float* a[NUM_AUDIT_LANES];
    float* g[NUM_AUDIT_LANES];
    float* o[NUM_AUDIT_LANES];
    float* out_vec[NUM_AUDIT_LANES];
    float* lora[NUM_AUDIT_LANES];
    float* ffn_u[NUM_AUDIT_LANES];
    float* logits[NUM_AUDIT_LANES];
} CpuState4;

static void cpu_state4_alloc(CpuState4* st, const ModelConfig* cfg) {
    size_t C = (size_t)cfg->hidden_size;
    size_t F = (size_t)cfg->ffn_hidden_size;
    size_t V = (size_t)cfg->vocab_size;
    size_t L = (size_t)cfg->num_layers;
    size_t HD2 = (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim;
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        st->att_shift[s] = (float*)calloc(L * C, 4);
        st->ffn_shift[s] = (float*)calloc(L * C, 4);
        st->H[s] = (float*)calloc(L * HD2, 4);
        st->x[s] = (float*)malloc(C * 4);
        st->xn[s] = (float*)malloc(C * 4);
        st->xm[s] = (float*)malloc(C * 4);
        st->vf[s] = (float*)malloc(C * 4);
        st->r[s] = (float*)malloc(C * 4);
        st->k[s] = (float*)malloc(C * 4);
        st->v[s] = (float*)malloc(C * 4);
        st->w[s] = (float*)malloc(C * 4);
        st->a[s] = (float*)malloc(C * 4);
        st->g[s] = (float*)malloc(C * 4);
        st->o[s] = (float*)malloc(C * 4);
        st->out_vec[s] = (float*)malloc(C * 4);
        st->lora[s] = (float*)malloc((size_t)cfg->max_lora_dim * 4);
        st->ffn_u[s] = (float*)malloc(F * 4);
        st->logits[s] = (float*)malloc(V * 4);
    }
}

static void cpu_state4_reset(CpuState4* st, const ModelConfig* cfg) {
    size_t C = (size_t)cfg->hidden_size;
    size_t L = (size_t)cfg->num_layers;
    size_t HD2 = (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim;
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        memset(st->att_shift[s], 0, L * C * 4);
        memset(st->ffn_shift[s], 0, L * C * 4);
        memset(st->H[s], 0, L * HD2 * 4);
    }
}

static void cpu_state4_free(CpuState4* st) {
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        free(st->att_shift[s]); free(st->ffn_shift[s]); free(st->H[s]);
        free(st->x[s]); free(st->xn[s]); free(st->xm[s]); free(st->vf[s]);
        free(st->r[s]); free(st->k[s]); free(st->v[s]); free(st->w[s]);
        free(st->a[s]); free(st->g[s]); free(st->o[s]); free(st->out_vec[s]);
        free(st->lora[s]); free(st->ffn_u[s]); free(st->logits[s]);
    }
}

static void cpu_step_4lanes(CpuPool* pool, const HostModelPtrs* hm, const ModelConfig* cfg, CpuState4* st, const uint32_t toks[NUM_AUDIT_LANES]) {
    int C = cfg->hidden_size, F = cfg->ffn_hidden_size, H_heads = cfg->num_heads, D = cfg->head_dim;
    double gn_eps = (double)D * (double)cfg->norm_eps;

    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        const uint16_t* erow = hm->emb + (size_t)toks[s] * (size_t)C;
        for (int i = 0; i < C; ++i) st->x[s][i] = bf16_to_f32(erow[i]);
        cpu_layernorm(st->x[s], hm->pre_w, hm->pre_b, st->x[s], C, cfg->norm_eps);
    }

    size_t HD2 = (size_t)H_heads * (size_t)D * (size_t)D;
    for (int L = 0; L < cfg->num_layers; ++L) {
        const HostLayerPtrs* lp = &hm->layers[L];

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
            cpu_layernorm(st->x[s], lp->attn_norm_w, lp->attn_norm_b, st->xn[s], C, cfg->norm_eps);
            cpu_mix(st->xn[s], st->att_shift[s] + (size_t)L * C, lp->x_r, st->xm[s], C);
        }
        cpu_matvec4(pool, lp->r_proj, st->xm, st->r, C, C);

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) cpu_mix(st->xn[s], st->att_shift[s] + (size_t)L * C, lp->x_k, st->xm[s], C);
        cpu_matvec4(pool, lp->k_proj, st->xm, st->k, C, C);

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) cpu_mix(st->xn[s], st->att_shift[s] + (size_t)L * C, lp->x_v, st->xm[s], C);
        cpu_matvec4(pool, lp->v_proj, st->xm, st->v, C, C);
        if (L == 0) {
            for (int s = 0; s < NUM_AUDIT_LANES; ++s) memcpy(st->vf[s], st->v[s], (size_t)C * 4);
        } else {
            cpu_matvec4(pool, lp->v_l0, st->xm, st->lora, cfg->v_low_rank_dim, C);
            cpu_matvec4(pool, lp->v_l2, st->lora, st->o, C, cfg->v_low_rank_dim);
            for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
                for (int i = 0; i < C; ++i) {
                    float vg = 1.0f / (1.0f + expf(-(st->o[s][i] + bf16_to_f32(lp->v_b2[i]))));
                    st->v[s][i] = st->v[s][i] + (st->vf[s][i] - st->v[s][i]) * vg;
                }
            }
        }

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) cpu_mix(st->xn[s], st->att_shift[s] + (size_t)L * C, lp->x_w, st->xm[s], C);
        cpu_matvec4(pool, lp->w_l0, st->xm, st->lora, cfg->w_low_rank_dim, C);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < cfg->w_low_rank_dim; ++i) st->lora[s][i] = tanhf(st->lora[s][i]);
        cpu_matvec4(pool, lp->w_l2, st->lora, st->w, C, cfg->w_low_rank_dim);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < C; ++i) st->w[s][i] = -0.60653067f / (1.0f + expf(-(st->w[s][i] + bf16_to_f32(lp->w_b2[i]))));

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) cpu_mix(st->xn[s], st->att_shift[s] + (size_t)L * C, lp->x_a, st->xm[s], C);
        cpu_matvec4(pool, lp->a_l0, st->xm, st->lora, cfg->a_low_rank_dim, C);
        cpu_matvec4(pool, lp->a_l2, st->lora, st->a, C, cfg->a_low_rank_dim);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < C; ++i) st->a[s][i] = 1.0f / (1.0f + expf(-(st->a[s][i] + bf16_to_f32(lp->a_b2[i]))));

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) cpu_mix(st->xn[s], st->att_shift[s] + (size_t)L * C, lp->x_g, st->xm[s], C);
        cpu_matvec4(pool, lp->g_l0, st->xm, st->lora, cfg->g_low_rank_dim, C);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < cfg->g_low_rank_dim; ++i) st->lora[s][i] = 1.0f / (1.0f + expf(-st->lora[s][i]));
        cpu_matvec4(pool, lp->g_l2, st->lora, st->g, C, cfg->g_low_rank_dim);

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
            memcpy(st->att_shift[s] + (size_t)L * C, st->xn[s], (size_t)C * 4);
            float* H_L = st->H[s] + (size_t)L * HD2;
            for (int h = 0; h < H_heads; ++h) {
                int base = h * D;
                float kk[256], keff[256], dec[256], r1[256], sa[256], y_h[256];
                float norm2 = 0.0f;
                for (int i = 0; i < D; ++i) {
                    float kr = st->k[s][base + i] * bf16_to_f32(lp->k_k[base + i]);
                    kk[i] = kr;
                    norm2 += kr * kr;
                }
                float norm = sqrtf(norm2);
                if (norm < 1e-12f) norm = 1e-12f;
                float alpha = 0.0f;
                for (int i = 0; i < D; ++i) {
                    kk[i] /= norm;
                    keff[i] = st->k[s][base + i] * (1.0f + (st->a[s][base + i] - 1.0f) * bf16_to_f32(lp->k_a[base + i]));
                    dec[i] = expf(st->w[s][base + i]);
                    r1[i] = kk[i] * st->a[s][base + i];
                    alpha += st->r[s][base + i] * keff[i] * bf16_to_f32(lp->r_k[base + i]);
                    sa[i] = 0.0f;
                    y_h[i] = 0.0f;
                }
                float* H_h = H_L + (size_t)h * (size_t)D * (size_t)D;
                for (int key = 0; key < D; ++key) {
                    float nkk = -kk[key];
                    const float* hrow = H_h + (size_t)key * (size_t)D;
                    int val = 0;
#ifdef __aarch64__
                    float32x4_t vnkk = vdupq_n_f32(nkk);
                    for (; val + 4 <= D; val += 4) {
                        float32x4_t vsa = vld1q_f32(sa + val);
                        vsa = vfmaq_f32(vsa, vnkk, vld1q_f32(hrow + val));
                        vst1q_f32(sa + val, vsa);
                    }
#endif
                    for (; val < D; ++val) sa[val] += nkk * hrow[val];
                }
                const float* v_head = st->v[s] + base;
                for (int key = 0; key < D; ++key) {
                    float dk = dec[key], r1k = r1[key], kek = keff[key], rk = st->r[s][base + key];
                    float* hrow = H_h + (size_t)key * (size_t)D;
                    int val = 0;
#ifdef __aarch64__
                    float32x4_t vdk = vdupq_n_f32(dk);
                    float32x4_t vr1k = vdupq_n_f32(r1k);
                    float32x4_t vkek = vdupq_n_f32(kek);
                    float32x4_t vrk = vdupq_n_f32(rk);
                    for (; val + 4 <= D; val += 4) {
                        float32x4_t vh = vmulq_f32(vld1q_f32(hrow + val), vdk);
                        vh = vfmaq_f32(vh, vr1k, vld1q_f32(sa + val));
                        vh = vfmaq_f32(vh, vkek, vld1q_f32(v_head + val));
                        vst1q_f32(hrow + val, vh);
                        float32x4_t vy = vld1q_f32(y_h + val);
                        vy = vfmaq_f32(vy, vh, vrk);
                        vst1q_f32(y_h + val, vy);
                    }
#endif
                    for (; val < D; ++val) {
                        float hv = hrow[val] * dk + r1k * sa[val] + kek * v_head[val];
                        hrow[val] = hv;
                        y_h[val] += hv * rk;
                    }
                }
                double mean = 0.0;
                for (int i = 0; i < D; ++i) mean += (double)y_h[i];
                mean /= (double)D;
                double var = 0.0;
                for (int i = 0; i < D; ++i) { double d = (double)y_h[i] - mean; var += d * d; }
                double inv = 1.0 / sqrt(var / (double)D + gn_eps);
                for (int i = 0; i < D; ++i) {
                    float gn = (float)(((double)y_h[i] - mean) * inv * (double)bf16_to_f32(lp->gn_w[base + i]) + (double)bf16_to_f32(lp->gn_b[base + i]));
                    st->o[s][base + i] = (gn + alpha * st->v[s][base + i]) * st->g[s][base + i];
                }
            }
        }

        cpu_matvec4(pool, lp->o_proj, st->o, st->out_vec, C, C);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < C; ++i) st->x[s][i] += st->out_vec[s][i];

        for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
            cpu_layernorm(st->x[s], lp->ffn_norm_w, lp->ffn_norm_b, st->xn[s], C, cfg->norm_eps);
            cpu_mix(st->xn[s], st->ffn_shift[s] + (size_t)L * C, lp->ffn_xk, st->xm[s], C);
            memcpy(st->ffn_shift[s] + (size_t)L * C, st->xn[s], (size_t)C * 4);
        }
        cpu_matvec4(pool, lp->ffn_key, st->xm, st->ffn_u, F, C);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < F; ++i) { float u = st->ffn_u[s][i] > 0.0f ? st->ffn_u[s][i] : 0.0f; st->ffn_u[s][i] = u * u; }
        cpu_matvec4(pool, lp->ffn_val, st->ffn_u, st->out_vec, C, F);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s)
            for (int i = 0; i < C; ++i) st->x[s][i] += st->out_vec[s][i];
    }

    for (int s = 0; s < NUM_AUDIT_LANES; ++s)
        cpu_layernorm(st->x[s], hm->norm_w, hm->norm_b, st->xn[s], C, cfg->norm_eps);
    cpu_matvec4(pool, hm->lm_head, st->xn, st->logits, cfg->vocab_size, C);
}

// ---------------------------------------------------------------------------
// Exact Logit Comparison Metrics (Top-1, Top-5 Overlap, Softmax KL in nats, Cos, MaxAbsErr)
// ---------------------------------------------------------------------------
typedef struct {
    int top1_match;
    uint32_t ref_top1;
    uint32_t cand_top1;
    double top5_overlap;
    double kl_div_nats;
    double cosine_sim;
    double max_abs_err;
    double mean_abs_err;
    int nonfinite_count;
    int bit_mismatch_count;
} StepMetrics;

static void find_top5(const float* v, int n, uint32_t idx[5]) {
    float val[5];
    for (int k = 0; k < 5; ++k) { val[k] = -1e38f; idx[k] = 0; }
    for (int i = 0; i < n; ++i) {
        float x = v[i];
        if (x > val[4]) {
            int pos = 4;
            while (pos > 0 && x > val[pos - 1]) {
                val[pos] = val[pos - 1];
                idx[pos] = idx[pos - 1];
                pos--;
            }
            val[pos] = x;
            idx[pos] = (uint32_t)i;
        }
    }
}

static StepMetrics compute_step_metrics(const float* ref, const float* cand, int V) {
    StepMetrics m;
    memset(&m, 0, sizeof(m));

    double max_r = -1e300, max_c = -1e300;
    double dot = 0.0, nr = 0.0, nc = 0.0, sum_err = 0.0;

    for (int i = 0; i < V; ++i) {
        uint32_t br = 0, bc = 0;
        memcpy(&br, &ref[i], 4);
        memcpy(&bc, &cand[i], 4);
        if (br != bc) m.bit_mismatch_count++;

        double rv = (double)ref[i], cv = (double)cand[i];
        if (!isfinite(rv) || !isfinite(cv)) {
            m.nonfinite_count++;
            continue;
        }
        double err = fabs(cv - rv);
        if (err > m.max_abs_err) m.max_abs_err = err;
        sum_err += err;
        dot += rv * cv;
        nr += rv * rv;
        nc += cv * cv;
        if (rv > max_r) max_r = rv;
        if (cv > max_c) max_c = cv;
    }

    m.mean_abs_err = sum_err / (double)V;
    m.cosine_sim = (nr > 0.0 && nc > 0.0) ? (dot / (sqrt(nr) * sqrt(nc))) : 0.0;

    uint32_t rt5[5], ct5[5];
    find_top5(ref, V, rt5);
    find_top5(cand, V, ct5);
    m.ref_top1 = rt5[0];
    m.cand_top1 = ct5[0];
    m.top1_match = (rt5[0] == ct5[0]) ? 1 : 0;

    int overlap = 0;
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            if (rt5[i] == ct5[j]) { overlap++; break; }
        }
    }
    m.top5_overlap = (double)overlap / 5.0;

    // Numerically stable KL(p_ref || p_cand) in nats using FP64 log-sum-exp
    double sum_er = 0.0, sum_ec = 0.0;
    for (int i = 0; i < V; ++i) {
        sum_er += exp((double)ref[i] - max_r);
        sum_ec += exp((double)cand[i] - max_c);
    }
    double lse_r = max_r + log(sum_er);
    double lse_c = max_c + log(sum_ec);
    double kl = 0.0;
    for (int i = 0; i < V; ++i) {
        double log_pr = (double)ref[i] - lse_r;
        double log_pc = (double)cand[i] - lse_c;
        double pr = exp(log_pr);
        kl += pr * (log_pr - log_pc);
    }
    if (kl < 0.0 && kl > -1e-11) kl = 0.0;
    m.kl_div_nats = kl;
    return m;
}

typedef struct {
    int total_steps;
    int top1_matches;
    double sum_top5_overlap;
    double sum_kl_nats;
    double max_kl_nats;
    double min_cosine_sim;
    double sum_cosine_sim;
    double max_abs_err;
    double sum_max_abs_err;
    int nonfinite_total;
    StepMetrics checkpoints[8];
    int ckpt_steps[8];
    int num_ckpts;
} SeriesSummary;

static void series_init(SeriesSummary* s, const int* ckpt_steps, int num_ckpts) {
    memset(s, 0, sizeof(*s));
    s->min_cosine_sim = 1.0;
    s->num_ckpts = num_ckpts;
    for (int i = 0; i < num_ckpts; ++i) s->ckpt_steps[i] = ckpt_steps[i];
}

static void series_record(SeriesSummary* s, int t, const StepMetrics* m) {
    s->total_steps++;
    s->top1_matches += m->top1_match;
    s->sum_top5_overlap += m->top5_overlap;
    s->sum_kl_nats += m->kl_div_nats;
    if (m->kl_div_nats > s->max_kl_nats) s->max_kl_nats = m->kl_div_nats;
    if (m->cosine_sim < s->min_cosine_sim) s->min_cosine_sim = m->cosine_sim;
    s->sum_cosine_sim += m->cosine_sim;
    if (m->max_abs_err > s->max_abs_err) s->max_abs_err = m->max_abs_err;
    s->sum_max_abs_err += m->max_abs_err;
    s->nonfinite_total += m->nonfinite_count;
    for (int i = 0; i < s->num_ckpts; ++i) {
        if (s->ckpt_steps[i] == t) s->checkpoints[i] = *m;
    }
}

static void print_series_json(const SeriesSummary* s) {
    double T = (double)(s->total_steps > 0 ? s->total_steps : 1);
    printf("{\"steps\":%d,\"top1_agreement_rate\":%.6f,\"top1_matches\":%d,\"top5_overlap_rate\":%.6f,"
           "\"mean_kl_divergence_nats\":%.8e,\"max_kl_divergence_nats\":%.8e,"
           "\"mean_cosine_sim\":%.9f,\"min_cosine_sim\":%.9f,"
           "\"mean_step_max_abs_err\":%.6e,\"peak_max_abs_err\":%.6e,\"nonfinite_count\":%d,\"checkpoints\":{",
           s->total_steps, (double)s->top1_matches / T, s->top1_matches, s->sum_top5_overlap / T,
           s->sum_kl_nats / T, s->max_kl_nats,
           s->sum_cosine_sim / T, s->min_cosine_sim,
           s->sum_max_abs_err / T, s->max_abs_err, s->nonfinite_total);
    for (int i = 0; i < s->num_ckpts; ++i) {
        const StepMetrics* c = &s->checkpoints[i];
        if (i) putchar(',');
        printf("\"t_%d\":{\"step\":%d,\"top1_match\":%s,\"ref_top1\":%u,\"cand_top1\":%u,"
               "\"top5_overlap\":%.4f,\"kl_divergence_nats\":%.8e,\"cosine_sim\":%.9f,"
               "\"max_abs_err\":%.6e,\"mean_abs_err\":%.6e,\"nonfinite_count\":%d}",
               s->ckpt_steps[i], s->ckpt_steps[i],
               c->top1_match ? "true" : "false", c->ref_top1, c->cand_top1,
               c->top5_overlap, c->kl_div_nats, c->cosine_sim,
               c->max_abs_err, c->mean_abs_err, c->nonfinite_count);
    }
    printf("}}");
}

// ---------------------------------------------------------------------------
// Prompt File Parser
// ---------------------------------------------------------------------------
typedef struct {
    uint32_t lanes[NUM_AUDIT_LANES][MAX_SEQ];
    int lane_len[NUM_AUDIT_LANES];
    uint32_t fork_prefix[256];
    int fork_prefix_len;
    uint32_t fork_cont[4][64];
    int fork_cont_len[4];
} PromptPack;

static int parse_csv_u32(const char* s, uint32_t* out, int max_n) {
    int n = 0;
    const char* p = s;
    while (*p && n < max_n) {
        char* end = NULL;
        unsigned long v = strtoul(p, &end, 10);
        if (end == p) break;
        out[n++] = (uint32_t)v;
        if (*end == ',') p = end + 1;
        else break;
    }
    return n;
}

static void load_prompt_pack(const char* path, PromptPack* pp) {
    memset(pp, 0, sizeof(*pp));
    FILE* f = fopen(path, "r");
    if (!f) { perror("open prompts"); exit(2); }
    char* line = NULL;
    size_t cap = 0;
    ssize_t nr;
    while ((nr = getline(&line, &cap, f)) != -1) {
        while (nr > 0 && (line[nr - 1] == '\n' || line[nr - 1] == '\r')) line[--nr] = '\0';
        if (strncmp(line, "LANE0 ", 6) == 0) pp->lane_len[0] = parse_csv_u32(line + 6, pp->lanes[0], MAX_SEQ);
        else if (strncmp(line, "LANE17 ", 7) == 0) pp->lane_len[1] = parse_csv_u32(line + 7, pp->lanes[1], MAX_SEQ);
        else if (strncmp(line, "LANE42 ", 7) == 0) pp->lane_len[2] = parse_csv_u32(line + 7, pp->lanes[2], MAX_SEQ);
        else if (strncmp(line, "LANE63 ", 7) == 0) pp->lane_len[3] = parse_csv_u32(line + 7, pp->lanes[3], MAX_SEQ);
        else if (strncmp(line, "FORK_PREFIX ", 12) == 0) pp->fork_prefix_len = parse_csv_u32(line + 12, pp->fork_prefix, 256);
        else if (strncmp(line, "FORK_CONT0 ", 11) == 0) pp->fork_cont_len[0] = parse_csv_u32(line + 11, pp->fork_cont[0], 64);
        else if (strncmp(line, "FORK_CONT1 ", 11) == 0) pp->fork_cont_len[1] = parse_csv_u32(line + 11, pp->fork_cont[1], 64);
        else if (strncmp(line, "FORK_CONT2 ", 11) == 0) pp->fork_cont_len[2] = parse_csv_u32(line + 11, pp->fork_cont[2], 64);
        else if (strncmp(line, "FORK_CONT3 ", 11) == 0) pp->fork_cont_len[3] = parse_csv_u32(line + 11, pp->fork_cont[3], 64);
    }
    free(line);
    fclose(f);
}

// ---------------------------------------------------------------------------
// Quantile & Latency Helper
// ---------------------------------------------------------------------------
static int cmp_double(const void* a, const void* b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da < db) ? -1 : (da > db) ? 1 : 0;
}

static double quantile_sorted(const double* arr, int n, double q) {
    if (n <= 0) return 0.0;
    if (n == 1) return arr[0];
    double pos = q * (double)(n - 1);
    int lo = (int)floor(pos);
    int hi = (int)ceil(pos);
    if (lo < 0) lo = 0;
    if (hi >= n) hi = n - 1;
    double frac = pos - (double)lo;
    return arr[lo] * (1.0 - frac) + arr[hi] * frac;
}

typedef struct {
    int B;
    int mode;
    int prefill_len;
    double prefill_ms;
    double prefill_ms_per_step;
    double prefill_agg_tok_s;
    double prefill_per_stream_tok_s;
    int warmup_steps;
    int measured_decode_steps;
    double sync_decode_total_ms;
    double p50_ms;
    double p95_ms;
    double p99_ms;
    double mean_ms;
    double min_ms;
    double max_ms;
    double stddev_ms;
    double sync_agg_tok_s;
    double sync_per_stream_tok_s;
    int pipelined_decode_steps;
    double pipelined_decode_ms;
    double pipelined_agg_tok_s;
    double pipelined_per_stream_tok_s;
} LatencyBenchResult;

static LatencyBenchResult run_latency_bench(const GpuEngine* eng, int mode, int B, const uint32_t* prefill_toks, int prefill_len) {
    LatencyBenchResult r;
    memset(&r, 0, sizeof(r));
    r.B = B;
    r.mode = mode;
    r.prefill_len = prefill_len;
    r.warmup_steps = WARMUP_STEPS;
    r.measured_decode_steps = MEASURED_DECODE_STEPS;
    r.pipelined_decode_steps = PIPELINED_DECODE_STEPS;

    uint32_t toks[MAX_B];

    // 1. Warmup (excluded from all timing)
    reset_state(eng, B);
    for (int w = 0; w < WARMUP_STEPS; ++w) {
        for (int b = 0; b < B; ++b) toks[b] = prefill_toks[(w + b) % prefill_len];
        CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, toks, (size_t)B * 4));
        run_step_gpu(eng, mode, B, eng->d_tok_hist, 1, 1,
                     eng->d_tok_hist + (CUdeviceptr)((size_t)B * 4),
                     eng->d_val_hist + (CUdeviceptr)((size_t)B * 4));
    }
    CHECK_CU(eng->cuCtxSynchronize());

    // 2. Prefill measurement (128-token Noble-SSA prompt; logits on final step -> TTFT)
    reset_state(eng, B);
    uint32_t* pref_batch = (uint32_t*)malloc((size_t)prefill_len * (size_t)B * 4);
    for (int step = 0; step < prefill_len; ++step) {
        for (int b = 0; b < B; ++b) pref_batch[step * B + b] = prefill_toks[step];
    }
    CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, pref_batch, (size_t)prefill_len * (size_t)B * 4));
    free(pref_batch);
    CHECK_CU(eng->cuCtxSynchronize());

    double tp0 = now_ms();
    for (int step = 0; step < prefill_len; ++step) {
        CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)step * (size_t)B * 4);
        CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)(prefill_len) * (size_t)B * 4);
        CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)(prefill_len) * (size_t)B * 4);
        int is_last = (step == prefill_len - 1);
        run_step_gpu(eng, mode, B, d_in, is_last, is_last, d_oi, d_ov);
    }
    CHECK_CU(eng->cuCtxSynchronize());
    r.prefill_ms = now_ms() - tp0;
    r.prefill_ms_per_step = r.prefill_ms / (double)prefill_len;
    r.prefill_agg_tok_s = ((double)(prefill_len * B) * 1000.0) / r.prefill_ms;
    r.prefill_per_stream_tok_s = ((double)prefill_len * 1000.0) / r.prefill_ms;

    // 3. Warmup decode steps (excluded from inter-token latency distribution)
    for (int w = 0; w < WARMUP_STEPS; ++w) {
        CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)(prefill_len + w) * (size_t)B * 4);
        CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)(prefill_len + w + 1) * (size_t)B * 4);
        CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)(prefill_len + w + 1) * (size_t)B * 4);
        run_step_gpu(eng, mode, B, d_in, 1, 1, d_oi, d_ov);
    }
    CHECK_CU(eng->cuCtxSynchronize());

    // 4. Synchronized per-step inter-token decode latency (MEASURED_DECODE_STEPS = 64)
    double lats[MEASURED_DECODE_STEPS];
    double sum_lat = 0.0;
    for (int g = 0; g < MEASURED_DECODE_STEPS; ++g) {
        int base_step = prefill_len + WARMUP_STEPS + g;
        CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)base_step * (size_t)B * 4);
        CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)(base_step + 1) * (size_t)B * 4);
        CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)(base_step + 1) * (size_t)B * 4);
        CHECK_CU(eng->cuCtxSynchronize());
        double ts0 = now_ms();
        run_step_gpu(eng, mode, B, d_in, 1, 1, d_oi, d_ov);
        CHECK_CU(eng->cuCtxSynchronize());
        double dt = now_ms() - ts0;
        lats[g] = dt;
        sum_lat += dt;
    }
    double sorted[MEASURED_DECODE_STEPS];
    memcpy(sorted, lats, sizeof(lats));
    qsort(sorted, MEASURED_DECODE_STEPS, sizeof(double), cmp_double);

    r.sync_decode_total_ms = sum_lat;
    r.mean_ms = sum_lat / (double)MEASURED_DECODE_STEPS;
    r.min_ms = sorted[0];
    r.max_ms = sorted[MEASURED_DECODE_STEPS - 1];
    r.p50_ms = quantile_sorted(sorted, MEASURED_DECODE_STEPS, 0.50);
    r.p95_ms = quantile_sorted(sorted, MEASURED_DECODE_STEPS, 0.95);
    r.p99_ms = quantile_sorted(sorted, MEASURED_DECODE_STEPS, 0.99);
    double var_lat = 0.0;
    for (int g = 0; g < MEASURED_DECODE_STEPS; ++g) {
        double d = lats[g] - r.mean_ms;
        var_lat += d * d;
    }
    r.stddev_ms = sqrt(var_lat / (double)MEASURED_DECODE_STEPS);
    r.sync_agg_tok_s = ((double)(MEASURED_DECODE_STEPS * B) * 1000.0) / r.sync_decode_total_ms;
    r.sync_per_stream_tok_s = r.sync_agg_tok_s / (double)B;

    // 5. Pipelined decode (single sync after PIPELINED_DECODE_STEPS = 32 steps)
    int pipe_base = prefill_len + WARMUP_STEPS + MEASURED_DECODE_STEPS;
    CHECK_CU(eng->cuCtxSynchronize());
    double tp_dec0 = now_ms();
    for (int g = 0; g < PIPELINED_DECODE_STEPS; ++g) {
        CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)(pipe_base + g) * (size_t)B * 4);
        CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)(pipe_base + g + 1) * (size_t)B * 4);
        CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)(pipe_base + g + 1) * (size_t)B * 4);
        run_step_gpu(eng, mode, B, d_in, 1, 1, d_oi, d_ov);
    }
    CHECK_CU(eng->cuCtxSynchronize());
    r.pipelined_decode_ms = now_ms() - tp_dec0;
    r.pipelined_agg_tok_s = ((double)(PIPELINED_DECODE_STEPS * B) * 1000.0) / r.pipelined_decode_ms;
    r.pipelined_per_stream_tok_s = r.pipelined_agg_tok_s / (double)B;

    return r;
}

static void print_latency_json(const LatencyBenchResult* r) {
    printf("{\"batch_size\":%d,\"mode\":%d,\"prefill_len\":%d,"
           "\"prefill_ms\":%.3f,\"prefill_ms_per_step\":%.4f,\"prefill_aggregate_tok_s\":%.2f,\"prefill_per_stream_tok_s\":%.2f,"
           "\"warmup_steps_excluded\":%d,\"measured_decode_steps\":%d,"
           "\"sync_decode_total_ms\":%.3f,\"inter_token_latency_ms\":{\"p50\":%.4f,\"p95\":%.4f,\"p99\":%.4f,\"mean\":%.4f,\"min\":%.4f,\"max\":%.4f,\"stddev\":%.4f},"
           "\"sync_aggregate_tok_s\":%.2f,\"sync_per_stream_tok_s\":%.2f,"
           "\"pipelined_decode_steps\":%d,\"pipelined_decode_ms\":%.3f,\"pipelined_aggregate_tok_s\":%.2f,\"pipelined_per_stream_tok_s\":%.2f}",
           r->B, r->mode, r->prefill_len,
           r->prefill_ms, r->prefill_ms_per_step, r->prefill_agg_tok_s, r->prefill_per_stream_tok_s,
           r->warmup_steps, r->measured_decode_steps,
           r->sync_decode_total_ms, r->p50_ms, r->p95_ms, r->p99_ms, r->mean_ms, r->min_ms, r->max_ms, r->stddev_ms,
           r->sync_agg_tok_s, r->sync_per_stream_tok_s,
           r->pipelined_decode_steps, r->pipelined_decode_ms, r->pipelined_agg_tok_s, r->pipelined_per_stream_tok_s);
}

// ---------------------------------------------------------------------------
// Long-Prefix (128-token) STATE_FORK Sibling Independence & Exact Replay Audit
// ---------------------------------------------------------------------------
typedef struct {
    int sibling_id;
    int lane_id;
    int cont_len;
    int step_argmax_matches;
    int exact_bit_mismatch_count;
    int nonfinite_count;
    double max_abs_err;
    double cosine_sim;
    double kl_div_nats;
    uint32_t forked_final_top1;
    uint32_t replay_final_top1;
} ForkSiblingAudit;

typedef struct {
    double fork_b16_ms;
    double fork_b1_ms;
    ForkSiblingAudit b16_siblings[4];
    ForkSiblingAudit b1_siblings[4];
    StepMetrics b16_vs_b1_cross[4];
    double min_sibling_pairwise_max_abs_err;
    double max_sibling_pairwise_max_abs_err;
    int distinct_sibling_top1_count;
    int all_b16_bit_exact;
    int all_b1_bit_exact;
} StateForkAuditResult;

static StateForkAuditResult run_state_fork_audit(const GpuEngine* eng, const PromptPack* pp) {
    StateForkAuditResult res;
    memset(&res, 0, sizeof(res));
    int V = eng->cfg.vocab_size;
    int P = pp->fork_prefix_len;
    int K = pp->fork_cont_len[0];

    float* b16_forked_logits[4];
    float* b16_replay_logits[4];
    float* b1_forked_logits[4];
    float* b1_replay_logits[4];
    for (int s = 0; s < 4; ++s) {
        b16_forked_logits[s] = (float*)malloc((size_t)V * 4);
        b16_replay_logits[s] = (float*)malloc((size_t)V * 4);
        b1_forked_logits[s]  = (float*)malloc((size_t)V * 4);
        b1_replay_logits[s]  = (float*)malloc((size_t)V * 4);
    }

    // ---- Part A: B=16 Tensor-Core MMA Concurrent 4-Sibling STATE_FORK ----
    {
        const int B = 16;
        uint32_t toks[16];
        uint32_t forked_argmax[4][64];
        memset(forked_argmax, 0, sizeof(forked_argmax));

        // 1. Prefill 128-token shared Noble-SSA prompt on lane 0 (noise on lanes 1..15)
        reset_state(eng, B);
        for (int step = 0; step < P; ++step) {
            toks[0] = pp->fork_prefix[step];
            for (int b = 1; b < B; ++b) toks[b] = (uint32_t)((step * 31 + b * 97 + 13) % (V - 10) + 5);
            CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, toks, (size_t)B * 4));
            run_step_gpu(eng, 5, B, eng->d_tok_hist, 0, 0,
                         eng->d_tok_hist + (CUdeviceptr)((size_t)B * 4),
                         eng->d_val_hist + (CUdeviceptr)((size_t)B * 4));
        }
        CHECK_CU(eng->cuCtxSynchronize());

        // 2. STATE_FORK stream 0 -> sibling streams 1, 2, 3 via cuMemcpyDtoD
        res.fork_b16_ms = state_fork_gpu(eng, B, 0, 1, 3);

        // 3. Feed 4 DIFFERENT 32-token continuations concurrently to lanes 0,1,2,3 (noise on 4..15)
        for (int c = 0; c < K; ++c) {
            for (int s = 0; s < 4; ++s) toks[s] = pp->fork_cont[s][c];
            for (int b = 4; b < B; ++b) toks[b] = (uint32_t)((c * 43 + b * 131 + 7) % (V - 10) + 5);
            CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, toks, (size_t)B * 4));
            CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)B * 4);
            CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)B * 4);
            run_step_gpu(eng, 5, B, eng->d_tok_hist, 1, 1, d_oi, d_ov);
            CHECK_CU(eng->cuCtxSynchronize());
            uint32_t step_out[16];
            CHECK_CU(eng->cuMemcpyDtoH(step_out, d_oi, (size_t)B * 4));
            for (int s = 0; s < 4; ++s) forked_argmax[s][c] = step_out[s];
        }
        for (int s = 0; s < 4; ++s) {
            CHECK_CU(eng->cuMemcpyDtoH(b16_forked_logits[s],
                eng->d_logits + (CUdeviceptr)((size_t)s * (size_t)V * 4), (size_t)V * 4));
        }

        // 4. Fresh un-forked serial replay from token 0 for EACH of the 4 siblings
        res.all_b16_bit_exact = 1;
        for (int s = 0; s < 4; ++s) {
            reset_state(eng, B);
            for (int step = 0; step < P; ++step) {
                toks[0] = pp->fork_prefix[step];
                for (int b = 1; b < B; ++b) toks[b] = 1u;
                CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, toks, (size_t)B * 4));
                run_step_gpu(eng, 5, B, eng->d_tok_hist, 0, 0,
                             eng->d_tok_hist + (CUdeviceptr)((size_t)B * 4),
                             eng->d_val_hist + (CUdeviceptr)((size_t)B * 4));
            }
            int am_matches = 0;
            for (int c = 0; c < K; ++c) {
                toks[0] = pp->fork_cont[s][c];
                for (int b = 1; b < B; ++b) toks[b] = 1u;
                CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, toks, (size_t)B * 4));
                CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)B * 4);
                CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)B * 4);
                run_step_gpu(eng, 5, B, eng->d_tok_hist, 1, 1, d_oi, d_ov);
                CHECK_CU(eng->cuCtxSynchronize());
                uint32_t out0 = 0;
                CHECK_CU(eng->cuMemcpyDtoH(&out0, d_oi, 4));
                if (out0 == forked_argmax[s][c]) am_matches++;
            }
            CHECK_CU(eng->cuMemcpyDtoH(b16_replay_logits[s], eng->d_logits, (size_t)V * 4));

            StepMetrics sm = compute_step_metrics(b16_replay_logits[s], b16_forked_logits[s], V);
            ForkSiblingAudit* a = &res.b16_siblings[s];
            a->sibling_id = s;
            a->lane_id = s;
            a->cont_len = K;
            a->step_argmax_matches = am_matches;
            a->exact_bit_mismatch_count = sm.bit_mismatch_count;
            a->nonfinite_count = sm.nonfinite_count;
            a->max_abs_err = sm.max_abs_err;
            a->cosine_sim = sm.cosine_sim;
            a->kl_div_nats = sm.kl_div_nats;
            a->forked_final_top1 = sm.cand_top1;
            a->replay_final_top1 = sm.ref_top1;
            if (sm.bit_mismatch_count != 0 || sm.max_abs_err != 0.0 || am_matches != K) {
                res.all_b16_bit_exact = 0;
            }
        }
    }

    // ---- Part B: B=1 BF16x8 Snapshot STATE_FORK Exact Replay ----
    {
        size_t ash_sz = (size_t)eng->cfg.num_layers * (size_t)eng->cfg.hidden_size * 4;
        size_t H_sz   = (size_t)eng->cfg.num_layers * (size_t)eng->cfg.num_heads * (size_t)eng->cfg.head_dim * (size_t)eng->cfg.head_dim * 4;
        CUdeviceptr d_snap_ash = 0, d_snap_fsh = 0, d_snap_H = 0;
        CHECK_CU(eng->cuMemAlloc(&d_snap_ash, ash_sz));
        CHECK_CU(eng->cuMemAlloc(&d_snap_fsh, ash_sz));
        CHECK_CU(eng->cuMemAlloc(&d_snap_H, H_sz));

        // 1. Prefill 128-token shared Noble-SSA prompt at B=1
        reset_state(eng, 1);
        CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, pp->fork_prefix, (size_t)P * 4));
        for (int step = 0; step < P; ++step) {
            CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
            run_step_gpu(eng, 1, 1, d_in, 0, 0, eng->d_tok_hist + 1024, eng->d_val_hist + 1024);
        }
        CHECK_CU(eng->cuCtxSynchronize());

        // 2. Snapshot parent state via cuMemcpyDtoD
        double tf0 = now_ms();
        CHECK_CU(eng->cuMemcpyDtoD(d_snap_ash, eng->d_att_shift, ash_sz));
        CHECK_CU(eng->cuMemcpyDtoD(d_snap_fsh, eng->d_ffn_shift, ash_sz));
        CHECK_CU(eng->cuMemcpyDtoD(d_snap_H,   eng->d_H,         H_sz));
        CHECK_CU(eng->cuCtxSynchronize());
        res.fork_b1_ms = now_ms() - tf0;

        // 3. For each sibling, restore snapshot via cuMemcpyDtoD and run 32-token continuation
        uint32_t forked_am[4][64];
        for (int s = 0; s < 4; ++s) {
            CHECK_CU(eng->cuMemcpyDtoD(eng->d_att_shift, d_snap_ash, ash_sz));
            CHECK_CU(eng->cuMemcpyDtoD(eng->d_ffn_shift, d_snap_fsh, ash_sz));
            CHECK_CU(eng->cuMemcpyDtoD(eng->d_H,         d_snap_H,   H_sz));
            CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, pp->fork_cont[s], (size_t)K * 4));
            for (int c = 0; c < K; ++c) {
                CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)c * 4);
                CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)(K + 2) * 4);
                CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)(K + 2) * 4);
                run_step_gpu(eng, 1, 1, d_in, 1, 1, d_oi, d_ov);
                CHECK_CU(eng->cuCtxSynchronize());
                CHECK_CU(eng->cuMemcpyDtoH(&forked_am[s][c], d_oi, 4));
            }
            CHECK_CU(eng->cuMemcpyDtoH(b1_forked_logits[s], eng->d_logits, (size_t)V * 4));
        }

        // 4. Fresh un-forked B=1 serial replay from token 0 for each sibling
        res.all_b1_bit_exact = 1;
        for (int s = 0; s < 4; ++s) {
            reset_state(eng, 1);
            CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, pp->fork_prefix, (size_t)P * 4));
            CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist + (CUdeviceptr)((size_t)P * 4), pp->fork_cont[s], (size_t)K * 4));
            for (int step = 0; step < P; ++step) {
                CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)step * 4);
                run_step_gpu(eng, 1, 1, d_in, 0, 0, eng->d_tok_hist + 1024, eng->d_val_hist + 1024);
            }
            int am_matches = 0;
            for (int c = 0; c < K; ++c) {
                CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)(P + c) * 4);
                CUdeviceptr d_oi = eng->d_tok_hist + (CUdeviceptr)((size_t)(P + K + 2) * 4);
                CUdeviceptr d_ov = eng->d_val_hist + (CUdeviceptr)((size_t)(P + K + 2) * 4);
                run_step_gpu(eng, 1, 1, d_in, 1, 1, d_oi, d_ov);
                CHECK_CU(eng->cuCtxSynchronize());
                uint32_t out0 = 0;
                CHECK_CU(eng->cuMemcpyDtoH(&out0, d_oi, 4));
                if (out0 == forked_am[s][c]) am_matches++;
            }
            CHECK_CU(eng->cuMemcpyDtoH(b1_replay_logits[s], eng->d_logits, (size_t)V * 4));

            StepMetrics sm = compute_step_metrics(b1_replay_logits[s], b1_forked_logits[s], V);
            ForkSiblingAudit* a = &res.b1_siblings[s];
            a->sibling_id = s;
            a->lane_id = 0;
            a->cont_len = K;
            a->step_argmax_matches = am_matches;
            a->exact_bit_mismatch_count = sm.bit_mismatch_count;
            a->nonfinite_count = sm.nonfinite_count;
            a->max_abs_err = sm.max_abs_err;
            a->cosine_sim = sm.cosine_sim;
            a->kl_div_nats = sm.kl_div_nats;
            a->forked_final_top1 = sm.cand_top1;
            a->replay_final_top1 = sm.ref_top1;
            if (sm.bit_mismatch_count != 0 || sm.max_abs_err != 0.0 || am_matches != K) {
                res.all_b1_bit_exact = 0;
            }
            res.b16_vs_b1_cross[s] = compute_step_metrics(b1_replay_logits[s], b16_forked_logits[s], V);
        }

        CHECK_CU(eng->cuMemFree(d_snap_ash));
        CHECK_CU(eng->cuMemFree(d_snap_fsh));
        CHECK_CU(eng->cuMemFree(d_snap_H));
    }

    // Sibling pairwise divergence check (proving siblings genuinely diverged after fork)
    res.min_sibling_pairwise_max_abs_err = 1e300;
    res.max_sibling_pairwise_max_abs_err = 0.0;
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            double mx = 0.0;
            for (int v = 0; v < V; ++v) {
                double d = fabs((double)b16_forked_logits[i][v] - (double)b16_forked_logits[j][v]);
                if (d > mx) mx = d;
            }
            if (mx < res.min_sibling_pairwise_max_abs_err) res.min_sibling_pairwise_max_abs_err = mx;
            if (mx > res.max_sibling_pairwise_max_abs_err) res.max_sibling_pairwise_max_abs_err = mx;
        }
    }
    int uniq = 0;
    for (int i = 0; i < 4; ++i) {
        int seen = 0;
        for (int j = 0; j < i; ++j) {
            if (res.b16_siblings[j].forked_final_top1 == res.b16_siblings[i].forked_final_top1) seen = 1;
        }
        if (!seen) uniq++;
    }
    res.distinct_sibling_top1_count = uniq;

    for (int s = 0; s < 4; ++s) {
        free(b16_forked_logits[s]); free(b16_replay_logits[s]);
        free(b1_forked_logits[s]);  free(b1_replay_logits[s]);
    }
    return res;
}

static void print_fork_siblings_json(const ForkSiblingAudit sibs[4]) {
    putchar('[');
    for (int s = 0; s < 4; ++s) {
        if (s) putchar(',');
        const ForkSiblingAudit* a = &sibs[s];
        printf("{\"sibling\":%d,\"lane\":%d,\"continuation_tokens\":%d,\"step_argmax_matches\":%d,"
               "\"bit_exact\":%s,\"exact_bit_mismatch_count\":%d,\"max_abs_err\":%.6e,"
               "\"cosine_sim\":%.9f,\"kl_divergence_nats\":%.8e,\"nonfinite_count\":%d,"
               "\"forked_final_top1\":%u,\"replay_final_top1\":%u}",
               a->sibling_id, a->lane_id, a->cont_len, a->step_argmax_matches,
               (a->exact_bit_mismatch_count == 0 && a->max_abs_err == 0.0) ? "true" : "false",
               a->exact_bit_mismatch_count, a->max_abs_err, a->cosine_sim, a->kl_div_nats,
               a->nonfinite_count, a->forked_final_top1, a->replay_final_top1);
    }
    putchar(']');
}

// ---------------------------------------------------------------------------
// Multi-Step Teacher-Forced Recurrent Drift Audit (T = 256 or 512)
// ---------------------------------------------------------------------------
static void run_drift_rollout_json(
    const GpuEngine* eng,
    CpuPool* pool,
    const HostModelPtrs* hm,
    CpuState4* cpu_st,
    const PromptPack* pp,
    int T
) {
    int V = eng->cfg.vocab_size;
    int ckpts[8];
    int n_ckpts = 0;
    int cand_ckpts[] = { 0, 16, 64, 128, 255, 511 };
    for (int i = 0; i < 6; ++i) {
        if (cand_ckpts[i] < T) ckpts[n_ckpts++] = cand_ckpts[i];
    }

    // Allocate host buffers for B=64 audited lanes (4 * T * V floats) and B=1 audited lanes
    size_t lane_buf_elems = (size_t)T * (size_t)V;
    float* b64_logits[NUM_AUDIT_LANES];
    float* b1_logits[NUM_AUDIT_LANES];
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        b64_logits[s] = (float*)malloc(lane_buf_elems * 4);
        b1_logits[s]  = (float*)malloc(lane_buf_elems * 4);
        if (!b64_logits[s] || !b1_logits[s]) { fprintf(stderr, "OOM allocating logit buffers\n"); exit(4); }
    }

    // 1. Run B=64 BF16 Tensor-Core MMA rollout for T steps (distinct prompts in all 64 lanes!)
    fprintf(stderr, "  [T=%d] Running B=64 Tensor-Core MMA GPU rollout...\n", T);
    double t_b64_0 = now_ms();
    reset_state(eng, 64);
    uint32_t batch64[64];
    for (int t = 0; t < T; ++t) {
        for (int b = 0; b < 64; ++b) {
            batch64[b] = pp->lanes[b % NUM_AUDIT_LANES][(t + b * 7) % T];
        }
        for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
            batch64[AUDIT_LANE_IDS[s]] = pp->lanes[s][t];
        }
        CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, batch64, 64 * 4));
        run_step_gpu(eng, 4, 64, eng->d_tok_hist, 1, 0,
                     eng->d_tok_hist + 64 * 4, eng->d_val_hist + 64 * 4);
        CHECK_CU(eng->cuCtxSynchronize());
        for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
            int lane = AUDIT_LANE_IDS[s];
            CHECK_CU(eng->cuMemcpyDtoH(
                b64_logits[s] + (size_t)t * (size_t)V,
                eng->d_logits + (CUdeviceptr)((size_t)lane * (size_t)V * 4),
                (size_t)V * 4
            ));
        }
    }
    double b64_rollout_ms = now_ms() - t_b64_0;

    // 2. Run serial B=1 BF16x8 GPU rollout independently for each of the 4 audited lanes
    fprintf(stderr, "  [T=%d] Running serial B=1 BF16x8 GPU rollouts (4 lanes)...\n", T);
    double t_b1_0 = now_ms();
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        reset_state(eng, 1);
        CHECK_CU(eng->cuMemcpyHtoD(eng->d_tok_hist, pp->lanes[s], (size_t)T * 4));
        for (int t = 0; t < T; ++t) {
            CUdeviceptr d_in = eng->d_tok_hist + (CUdeviceptr)((size_t)t * 4);
            run_step_gpu(eng, 1, 1, d_in, 1, 0,
                         eng->d_tok_hist + (CUdeviceptr)((size_t)(T + 2) * 4),
                         eng->d_val_hist + (CUdeviceptr)((size_t)(T + 2) * 4));
            CHECK_CU(eng->cuCtxSynchronize());
            CHECK_CU(eng->cuMemcpyDtoH(b1_logits[s] + (size_t)t * (size_t)V, eng->d_logits, (size_t)V * 4));
        }
    }
    double b1_rollout_ms = now_ms() - t_b1_0;

    // 3. Run multi-threaded ARM64 NEON FP32 CPU reference across all 4 lanes simultaneously for T steps
    fprintf(stderr, "  [T=%d] Running %d-thread NEON FP32 CPU reference (4 lanes x %d steps)...\n", T, CPU_POOL_THREADS, T);
    double t_cpu_0 = now_ms();
    cpu_state4_reset(cpu_st, &eng->cfg);

    SeriesSummary b1_vs_fp32[NUM_AUDIT_LANES];
    SeriesSummary b64_vs_b1[NUM_AUDIT_LANES];
    SeriesSummary b64_vs_fp32[NUM_AUDIT_LANES];
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        series_init(&b1_vs_fp32[s], ckpts, n_ckpts);
        series_init(&b64_vs_b1[s], ckpts, n_ckpts);
        series_init(&b64_vs_fp32[s], ckpts, n_ckpts);
    }

    for (int t = 0; t < T; ++t) {
        uint32_t toks4[NUM_AUDIT_LANES];
        for (int s = 0; s < NUM_AUDIT_LANES; ++s) toks4[s] = pp->lanes[s][t];
        cpu_step_4lanes(pool, hm, &eng->cfg, cpu_st, toks4);
        for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
            const float* ref_fp32 = cpu_st->logits[s];
            const float* gpu_b1   = b1_logits[s] + (size_t)t * (size_t)V;
            const float* gpu_b64  = b64_logits[s] + (size_t)t * (size_t)V;

            StepMetrics m_b1_fp32  = compute_step_metrics(ref_fp32, gpu_b1, V);
            StepMetrics m_b64_b1   = compute_step_metrics(gpu_b1,   gpu_b64, V);
            StepMetrics m_b64_fp32 = compute_step_metrics(ref_fp32, gpu_b64, V);

            series_record(&b1_vs_fp32[s],  t, &m_b1_fp32);
            series_record(&b64_vs_b1[s],   t, &m_b64_b1);
            series_record(&b64_vs_fp32[s], t, &m_b64_fp32);
        }
        if ((t + 1) % 64 == 0 || t == T - 1) {
            double el = now_ms() - t_cpu_0;
            fprintf(stderr, "    CPU FP32 progress: %d/%d steps (%.1f s, %.1f ms/4-lane-step)\n",
                    t + 1, T, el / 1000.0, el / (double)(t + 1));
        }
    }
    double cpu_rollout_ms = now_ms() - t_cpu_0;

    // Emit JSON for this rollout T
    printf("{\"T\":%d,\"audited_lanes\":[0,17,42,63],\"timing_ms\":{\"b64_mma_rollout_ms\":%.2f,\"b1_bf16x8_4lanes_ms\":%.2f,\"cpu_fp32_4lanes_ms\":%.2f},",
           T, b64_rollout_ms, b1_rollout_ms, cpu_rollout_ms);

    printf("\"b1_vs_fp32_by_lane\":{");
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        if (s) putchar(',');
        printf("\"lane_%d\":", AUDIT_LANE_IDS[s]);
        print_series_json(&b1_vs_fp32[s]);
    }
    printf("},\"b64_vs_b1_by_lane\":{");
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        if (s) putchar(',');
        printf("\"lane_%d\":", AUDIT_LANE_IDS[s]);
        print_series_json(&b64_vs_b1[s]);
    }
    printf("},\"b64_vs_fp32_by_lane\":{");
    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        if (s) putchar(',');
        printf("\"lane_%d\":", AUDIT_LANE_IDS[s]);
        print_series_json(&b64_vs_fp32[s]);
    }
    printf("}}");

    for (int s = 0; s < NUM_AUDIT_LANES; ++s) {
        free(b64_logits[s]);
        free(b1_logits[s]);
    }
}

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <ptx_path> <model_dir> <prompts_file> <rollout_T_csv>\n", argv[0]);
        return 2;
    }
    const char* ptx_path = argv[1];
    const char* model_input = argv[2];
    const char* prompts_file = argv[3];
    uint32_t rollout_Ts[8];
    int n_rollouts = parse_csv_u32(argv[4], rollout_Ts, 8);
    if (n_rollouts <= 0) { fprintf(stderr, "invalid rollout_T_csv\n"); return 2; }

    PromptPack pp;
    load_prompt_pack(prompts_file, &pp);

    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END); long ptx_sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0'; fclose(fp);

    void* lib = dlopen("/run/opengl-driver/lib/libcuda.so", RTLD_LAZY);
    if (!lib) lib = dlopen("libcuda.so.1", RTLD_LAZY);
    if (!lib) { fprintf(stderr, "dlopen libcuda failed: %s\n", dlerror()); return 2; }

    fn_cuInit p_cuInit = (fn_cuInit)dlsym(lib, "cuInit");
    fn_cuDriverGetVersion p_cuDriverGetVersion = (fn_cuDriverGetVersion)dlsym(lib, "cuDriverGetVersion");
    fn_cuDeviceGet p_cuDeviceGet = (fn_cuDeviceGet)dlsym(lib, "cuDeviceGet");
    fn_cuDeviceGetName p_cuDeviceGetName = (fn_cuDeviceGetName)dlsym(lib, "cuDeviceGetName");
    fn_cuCtxCreate p_cuCtxCreate = (fn_cuCtxCreate)dlsym(lib, "cuCtxCreate_v2");
    if (!p_cuCtxCreate) p_cuCtxCreate = (fn_cuCtxCreate)dlsym(lib, "cuCtxCreate");
    fn_cuModuleLoadDataEx p_cuModuleLoadDataEx = (fn_cuModuleLoadDataEx)dlsym(lib, "cuModuleLoadDataEx");
    fn_cuModuleGetFunction p_cuModuleGetFunction = (fn_cuModuleGetFunction)dlsym(lib, "cuModuleGetFunction");

    GpuEngine eng;
    memset(&eng, 0, sizeof(eng));
    eng.cuMemAlloc = (fn_cuMemAlloc)dlsym(lib, "cuMemAlloc_v2");
    eng.cuMemFree = (fn_cuMemFree)dlsym(lib, "cuMemFree_v2");
    eng.cuMemGetInfo = (fn_cuMemGetInfo)dlsym(lib, "cuMemGetInfo_v2");
    if (!eng.cuMemGetInfo) eng.cuMemGetInfo = (fn_cuMemGetInfo)dlsym(lib, "cuMemGetInfo");
    eng.cuMemsetD8 = (fn_cuMemsetD8)dlsym(lib, "cuMemsetD8_v2");
    eng.cuMemcpyHtoD = (fn_cuMemcpyHtoD)dlsym(lib, "cuMemcpyHtoD_v2");
    eng.cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");
    eng.cuMemcpyDtoD = (fn_cuMemcpyDtoD)dlsym(lib, "cuMemcpyDtoD_v2");
    eng.cuLaunchKernel = (fn_cuLaunchKernel)dlsym(lib, "cuLaunchKernel");
    eng.cuCtxSynchronize = (fn_cuCtxSynchronize)dlsym(lib, "cuCtxSynchronize");

    CHECK_CU(p_cuInit(0));
    int cuda_driver_ver = 0;
    if (p_cuDriverGetVersion) (void)p_cuDriverGetVersion(&cuda_driver_ver);
    CUdevice dev = 0; CHECK_CU(p_cuDeviceGet(&dev, 0));
    char dev_name[128] = {0}; CHECK_CU(p_cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    CUcontext ctx = NULL; CHECK_CU(p_cuCtxCreate(&ctx, 0, dev));

    // Snapshot 1: Baseline pre-load
    MemSnapshot mem_pre = capture_mem_snapshot(eng.cuMemGetInfo);

    double t_load0 = now_ms();
    SafeTensorsStore store;
    char model_dir[1024];
    open_safetensors_store(&store, model_input, model_dir, sizeof(model_dir));
    ModelConfig cfg;
    infer_model_config(&store, model_dir, &cfg);
    eng.cfg = cfg;

    CUmodule mod = NULL;
    char err_log[8192] = {0};
    int opts[2] = { 5, 6 };
    void* opt_vals[2] = { err_log, (void*)(uintptr_t)sizeof(err_log) };
    CUresult mrc = p_cuModuleLoadDataEx(&mod, ptx_src, 2, opts, opt_vals);
    if (mrc != 0) { fprintf(stderr, "PTX JIT load failed (%d): %s\n", mrc, err_log); return 3; }

    CHECK_CU(p_cuModuleGetFunction(&eng.k_emb, mod, "noble_bf16_embed_lookup_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_ln, mod, "noble_layernorm_f32_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_scalar, mod, "noble_bf16_matvec_scalar"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_vec8, mod, "noble_bf16x8_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b16, mod, "noble_bf16_matvec_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b64, mod, "noble_bf16_gemm_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b16, mod, "noble_bf16_mma_b16"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b64, mod, "noble_bf16_mma_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mix, mod, "noble_token_shift_mix_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wkv7, mod, "noble_wkv7_g1j_step_scaled"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_tanh, mod, "noble_tanh_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sig, mod, "noble_sigmoid_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wd, mod, "noble_w_decay_from_raw_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_absig, mod, "noble_add_bias_sigmoid_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_lv, mod, "noble_lerp_v_first"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sqrelu, mod, "noble_sqrelu_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_add, mod, "noble_add_inplace_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_cp, mod, "noble_copy_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mask_batched, mod, "noble_apply_logit_mask_batched_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax, mod, "noble_argmax_f32_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax_batched, mod, "noble_argmax_batched_f32"));

    // Upload SafeTensors weights via 64 MiB streaming pread buffer (avoids inflating host VmHWM during GPU serving)
    const size_t CHUNK = 64ULL * 1024 * 1024;
    uint8_t* stage = (uint8_t*)malloc(CHUNK);
    for (int s = 0; s < store.num_shards; ++s) {
        ShardFile* sf = &store.shards[s];
        alloc_tracked(&eng, &sf->d_weights, sf->weights_bytes, &eng.alloc_weights_bytes);
        size_t done = 0;
        while (done < sf->weights_bytes) {
            size_t n = sf->weights_bytes - done;
            if (n > CHUNK) n = CHUNK;
            ssize_t got = pread(sf->fd, stage, n, (off_t)(sf->data_file_offset + done));
            if (got != (ssize_t)n) { perror("pread weights chunk"); exit(2); }
            CHECK_CU(eng.cuMemcpyHtoD(sf->d_weights + (CUdeviceptr)done, stage, n));
            done += n;
        }
        (void)posix_fadvise(sf->fd, 0, 0, POSIX_FADV_DONTNEED);
    }
    free(stage);

    size_t C = (size_t)cfg.hidden_size;
    size_t F = (size_t)cfg.ffn_hidden_size;
    size_t V = (size_t)cfg.vocab_size;

    eng.d_emb = dev_tensor(&store, "model.embeddings.weight", V * C);
    eng.d_pre_w = dev_tensor(&store, "model.layers.0.pre_norm.weight", C);
    eng.d_pre_b = dev_tensor(&store, "model.layers.0.pre_norm.bias", C);
    eng.d_norm_w = dev_tensor(&store, "model.norm.weight", C);
    eng.d_norm_b = dev_tensor(&store, "model.norm.bias", C);
    eng.d_lm_head = dev_tensor(&store, "lm_head.weight", V * C);

    eng.layers = (LayerPtrs*)calloc((size_t)cfg.num_layers, sizeof(LayerPtrs));
    for (int L = 0; L < cfg.num_layers; ++L) {
        char n[128];
        LayerPtrs* lp = &eng.layers[L];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); lp->attn_norm_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   lp->attn_norm_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); lp->x_r = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); lp->x_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); lp->x_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); lp->x_v = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); lp->x_a = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); lp->x_g = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); lp->r_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); lp->k_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); lp->v_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); lp->o_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); lp->w_l0 = dev_tensor(&store, n, (size_t)cfg.w_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); lp->w_l2 = dev_tensor(&store, n, C * (size_t)cfg.w_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   lp->w_b2 = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); lp->a_l0 = dev_tensor(&store, n, (size_t)cfg.a_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); lp->a_l2 = dev_tensor(&store, n, C * (size_t)cfg.a_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   lp->a_b2 = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); lp->g_l0 = dev_tensor(&store, n, (size_t)cfg.g_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); lp->g_l2 = dev_tensor(&store, n, C * (size_t)cfg.g_low_rank_dim);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); lp->v_l0 = dev_tensor(&store, n, (size_t)cfg.v_low_rank_dim * C);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); lp->v_l2 = dev_tensor(&store, n, C * (size_t)cfg.v_low_rank_dim);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   lp->v_b2 = dev_tensor(&store, n, C);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); lp->k_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); lp->k_a = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); lp->r_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); lp->gn_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   lp->gn_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); lp->ffn_norm_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   lp->ffn_norm_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         lp->ffn_xk = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  lp->ffn_key = dev_tensor(&store, n, F * C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); lp->ffn_val = dev_tensor(&store, n, C * F);
    }

    size_t mask_words = (V + 31) / 32;
    alloc_tracked(&eng, &eng.d_x,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_xn,   (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_xm,   (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_vf,   (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_r,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_k,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_v,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_w,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_a,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_g,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_o,    (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_out,  (size_t)MAX_B * C * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_lora, (size_t)MAX_B * (size_t)cfg.max_lora_dim * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_ffnu, (size_t)MAX_B * F * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_logits, (size_t)MAX_B * V * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_mask_bits, (size_t)MAX_B * mask_words * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_tok_hist, (size_t)MAX_SEQ * MAX_B * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_val_hist, (size_t)MAX_SEQ * MAX_B * 4, &eng.alloc_activations_bytes);
    alloc_tracked(&eng, &eng.d_att_shift, (size_t)cfg.num_layers * MAX_B * C * 4, &eng.alloc_state_bytes);
    alloc_tracked(&eng, &eng.d_ffn_shift, (size_t)cfg.num_layers * MAX_B * C * 4, &eng.alloc_state_bytes);
    alloc_tracked(&eng, &eng.d_H, (size_t)cfg.num_layers * MAX_B * (size_t)cfg.num_heads * (size_t)cfg.head_dim * (size_t)cfg.head_dim * 4, &eng.alloc_state_bytes);

    double load_ms = now_ms() - t_load0;
    fprintf(stderr, "Loaded %.2f GB weights on %s in %.0f ms (L=%d, C=%d, H=%d, FFN=%d)\n",
            (double)store.total_weights_bytes / 1e9, dev_name, load_ms,
            cfg.num_layers, cfg.hidden_size, cfg.num_heads, cfg.ffn_hidden_size);

    // Phase 1: Real Synchronized Latency & Prefill/Decode Breakdown (B=1, B=16, B=64)
    fprintf(stderr, "Phase 1: Synchronized latency & prefill/decode benchmarks (B=1, 16, 64)...\n");
    LatencyBenchResult lat_b1  = run_latency_bench(&eng, 1, 1,  pp.fork_prefix, pp.fork_prefix_len);
    LatencyBenchResult lat_b16 = run_latency_bench(&eng, 5, 16, pp.fork_prefix, pp.fork_prefix_len);
    LatencyBenchResult lat_b64 = run_latency_bench(&eng, 4, 64, pp.fork_prefix, pp.fork_prefix_len);

    // Snapshot 2: GPU-only serving steady-state / peak memory (BEFORE CPU FP32 mmap)
    MemSnapshot mem_gpu_serving = capture_mem_snapshot(eng.cuMemGetInfo);

    // Phase 2: Long-Prefix (128-token) STATE_FORK Sibling Independence & Exact Replay Audit
    fprintf(stderr, "Phase 2: 128-token Noble-SSA STATE_FORK 4-sibling bit-exact replay audit...\n");
    StateForkAuditResult fork_res = run_state_fork_audit(&eng, &pp);
    fprintf(stderr, "  STATE_FORK done: B=16 bit_exact=%d (fork=%.3f ms), B=1 bit_exact=%d (fork=%.3f ms), min_sib_div=%.3f\n",
            fork_res.all_b16_bit_exact, fork_res.fork_b16_ms,
            fork_res.all_b1_bit_exact, fork_res.fork_b1_ms,
            fork_res.min_sibling_pairwise_max_abs_err);

    // Phase 3: Multi-Step Teacher-Forced Recurrent Drift Audit (T=256, and T=512 on 1.5B)
    fprintf(stderr, "Phase 3: Multi-step teacher-forced recurrent drift audit...\n");
    mmap_store_for_cpu(&store);
    HostModelPtrs hm;
    resolve_host_ptrs(&store, &cfg, &hm);
    CpuPool pool;
    PoolWorkerArg worker_args[CPU_POOL_THREADS];
    cpu_pool_init(&pool, worker_args);
    CpuState4 cpu_st;
    cpu_state4_alloc(&cpu_st, &cfg);

    // Emit unified JSON document to stdout
    printf("{\"device\":\"%s\",\"cuda_driver_version\":%d,\"load_ms\":%.2f,\"weights_bytes\":%zu,",
           dev_name, cuda_driver_ver, load_ms, store.total_weights_bytes);
    printf("\"inferred_config\":{\"num_layers\":%d,\"hidden_size\":%d,\"num_heads\":%d,\"head_dim\":%d,"
           "\"ffn_hidden_size\":%d,\"vocab_size\":%d,\"w_low_rank_dim\":%d,\"a_low_rank_dim\":%d,"
           "\"v_low_rank_dim\":%d,\"g_low_rank_dim\":%d,\"norm_eps\":%.6e},",
           cfg.num_layers, cfg.hidden_size, cfg.num_heads, cfg.head_dim,
           cfg.ffn_hidden_size, cfg.vocab_size, cfg.w_low_rank_dim, cfg.a_low_rank_dim,
           cfg.v_low_rank_dim, cfg.g_low_rank_dim, (double)cfg.norm_eps);

    printf("\"latency_and_throughput\":{\"b1_bf16x8\":");
    print_latency_json(&lat_b1);
    printf(",\"b16_mma_bf16\":");
    print_latency_json(&lat_b16);
    printf(",\"b64_mma_bf16\":");
    print_latency_json(&lat_b64);
    printf("},");

    printf("\"state_fork_audit\":{\"prefix_tokens\":%d,\"continuation_tokens\":%d,\"num_siblings\":4,"
           "\"b16_mma_concurrent\":{\"fork_ms\":%.3f,\"all_siblings_bit_exact\":%s,\"siblings\":",
           pp.fork_prefix_len, pp.fork_cont_len[0], fork_res.fork_b16_ms,
           fork_res.all_b16_bit_exact ? "true" : "false");
    print_fork_siblings_json(fork_res.b16_siblings);
    printf("},\"b1_bf16x8_snapshot\":{\"fork_ms\":%.3f,\"all_siblings_bit_exact\":%s,\"siblings\":",
           fork_res.fork_b1_ms, fork_res.all_b1_bit_exact ? "true" : "false");
    print_fork_siblings_json(fork_res.b1_siblings);
    printf("},\"sibling_divergence\":{\"min_pairwise_max_abs_err\":%.6e,\"max_pairwise_max_abs_err\":%.6e,\"distinct_final_top1_count\":%d},",
           fork_res.min_sibling_pairwise_max_abs_err, fork_res.max_sibling_pairwise_max_abs_err,
           fork_res.distinct_sibling_top1_count);
    printf("\"b16_forked_vs_b1_serial_cross_mode\":[");
    for (int s = 0; s < 4; ++s) {
        if (s) putchar(',');
        const StepMetrics* cm = &fork_res.b16_vs_b1_cross[s];
        printf("{\"sibling\":%d,\"top1_match\":%s,\"top5_overlap\":%.4f,\"kl_divergence_nats\":%.8e,\"cosine_sim\":%.9f,\"max_abs_err\":%.6e}",
               s, cm->top1_match ? "true" : "false", cm->top5_overlap, cm->kl_div_nats, cm->cosine_sim, cm->max_abs_err);
    }
    printf("]},");

    printf("\"drift_rollouts\":[");
    for (int r = 0; r < n_rollouts; ++r) {
        if (r) putchar(',');
        run_drift_rollout_json(&eng, &pool, &hm, &cpu_st, &pp, (int)rollout_Ts[r]);
    }
    printf("],");

    // Snapshot 3: Overall peak memory (after CPU FP32 reference)
    MemSnapshot mem_post_cpu = capture_mem_snapshot(eng.cuMemGetInfo);
    size_t total_gpu_alloc = eng.alloc_weights_bytes + eng.alloc_activations_bytes + eng.alloc_state_bytes;
    double gpu_sys_delta_mb = (double)(mem_pre.mem_available_kb - mem_gpu_serving.mem_available_kb) / 1024.0;
    double overall_sys_delta_mb = (double)(mem_pre.mem_available_kb - mem_post_cpu.mem_available_kb) / 1024.0;

    printf("\"memory_telemetry\":{"
           "\"cuda_alloc_breakdown_bytes\":{\"weights_bytes\":%zu,\"state_max_b64_bytes\":%zu,\"activations_max_b64_bytes\":%zu,\"total_gpu_alloc_bytes\":%zu,\"total_gpu_alloc_gb\":%.3f},"
           "\"sys_mem_available_delta_gpu_serving_mb\":%.2f,"
           "\"sys_mem_available_delta_post_cpu_ref_mb\":%.2f,"
           "\"baseline_pre_load\":",
           eng.alloc_weights_bytes, eng.alloc_state_bytes, eng.alloc_activations_bytes,
           total_gpu_alloc, (double)total_gpu_alloc / 1e9,
           gpu_sys_delta_mb, overall_sys_delta_mb);
    print_mem_snapshot_json(&mem_pre);
    printf(",\"gpu_serving_steady_state\":");
    print_mem_snapshot_json(&mem_gpu_serving);
    printf(",\"overall_peak_post_cpu_ref\":");
    print_mem_snapshot_json(&mem_post_cpu);
    printf("}}\n");
    fflush(stdout);

    cpu_state4_free(&cpu_st);
    cpu_pool_destroy(&pool);
    free(hm.layers);
    release_store_cpu_pages(&store);
    free(eng.layers);
    free(ptx_src);
    return 0;
}
`;

function collectRemoteHostMetadata() {
  const cmd = `python3 -c '
import json, subprocess, platform
def sh(c):
    r = subprocess.run(c, shell=True, capture_output=True, text=True)
    return r.stdout.strip()
print(json.dumps({
    "hostname": platform.node(),
    "uname": sh("uname -a"),
    "cpu_cores": int(sh("nproc") or "0"),
    "nvidia_smi_query": sh("nvidia-smi --query-gpu=name,driver_version,vbios_version,pstate --format=csv,noheader"),
    "cuda_version_line": [l.strip() for l in sh("nvidia-smi").splitlines() if "CUDA Version" in l][:1],
    "gcc_version": sh("${SPARK_GCC} --version").splitlines()[:1]
}))
'`;
  const r = runCmd('ssh', [SPARK_HOST, cmd]);
  assert(r.status === 0, `failed to collect remote host metadata: ${r.stderr}`);
  return JSON.parse(r.stdout.trim());
}

function collectRemoteModelDigest(modelDir) {
  const py = `python3 -c '
import hashlib, json, os, struct
md = "${modelDir}"
cfg_p = os.path.join(md, "config.json")
st_p = os.path.join(md, "model.safetensors")
st_stat = os.stat(st_p)
with open(st_p, "rb") as f:
    hl = struct.unpack("<Q", f.read(8))[0]
    hdr_bytes = f.read(hl)
hdr_sha = hashlib.sha256(hdr_bytes).hexdigest()
cfg_sha = hashlib.sha256(open(cfg_p, "rb").read()).hexdigest()
tok_p = os.path.join(md, "tokenizer.json")
tok_sha = hashlib.sha256(open(tok_p, "rb").read()).hexdigest() if os.path.exists(tok_p) else None
print(json.dumps({
    "safetensors_bytes": st_stat.st_size,
    "safetensors_header_bytes": hl,
    "safetensors_header_sha256": hdr_sha,
    "config_sha256": cfg_sha,
    "tokenizer_sha256": tok_sha
}))
'`;
  const r = runCmd('ssh', [SPARK_HOST, py]);
  assert(r.status === 0, `remote digest failed for ${modelDir}: ${r.stderr}`);
  return JSON.parse(r.stdout.trim());
}

function aggregateFourLaneSeries(byLaneObj) {
  const lanes = Object.values(byLaneObj);
  const n = lanes.length;
  assert(n === 4, `expected 4 audited lanes, got ${n}`);
  const avg = (fn) => lanes.reduce((s, x) => s + fn(x), 0) / n;
  const min = (fn) => Math.min(...lanes.map(fn));
  const max = (fn) => Math.max(...lanes.map(fn));
  const sum = (fn) => lanes.reduce((s, x) => s + fn(x), 0);
  const ckptKeys = Object.keys(lanes[0].checkpoints);
  const checkpoints = {};
  for (const k of ckptKeys) {
    checkpoints[k] = {
      step: lanes[0].checkpoints[k].step,
      top1_match_lanes: lanes.filter((l) => l.checkpoints[k].top1_match).length,
      mean_top5_overlap: Number(avg((l) => l.checkpoints[k].top5_overlap).toFixed(4)),
      mean_kl_divergence_nats: Number(avg((l) => l.checkpoints[k].kl_divergence_nats).toExponential(6)),
      max_kl_divergence_nats: Number(max((l) => l.checkpoints[k].kl_divergence_nats).toExponential(6)),
      mean_cosine_sim: Number(avg((l) => l.checkpoints[k].cosine_sim).toFixed(9)),
      min_cosine_sim: Number(min((l) => l.checkpoints[k].cosine_sim).toFixed(9)),
      max_abs_err: Number(max((l) => l.checkpoints[k].max_abs_err).toExponential(6)),
    };
  }
  return {
    lanes_audited: n,
    steps_per_lane: lanes[0].steps,
    mean_top1_agreement_rate: Number(avg((l) => l.top1_agreement_rate).toFixed(6)),
    min_lane_top1_agreement_rate: Number(min((l) => l.top1_agreement_rate).toFixed(6)),
    mean_top5_overlap_rate: Number(avg((l) => l.top5_overlap_rate).toFixed(6)),
    min_lane_top5_overlap_rate: Number(min((l) => l.top5_overlap_rate).toFixed(6)),
    mean_kl_divergence_nats: Number(avg((l) => l.mean_kl_divergence_nats).toExponential(6)),
    max_kl_divergence_nats: Number(max((l) => l.max_kl_divergence_nats).toExponential(6)),
    mean_cosine_sim: Number(avg((l) => l.mean_cosine_sim).toFixed(9)),
    min_cosine_sim: Number(min((l) => l.min_cosine_sim).toFixed(9)),
    peak_max_abs_err: Number(max((l) => l.peak_max_abs_err).toExponential(6)),
    total_nonfinite_count: sum((l) => l.nonfinite_count),
    checkpoints,
  };
}

function validateModelAudit(scale, audit) {
  // 1. Validate latency & throughput
  for (const key of ['b1_bf16x8', 'b16_mma_bf16', 'b64_mma_bf16']) {
    const m = audit.latency_and_throughput[key];
    const lat = m.inter_token_latency_ms;
    assert(m.prefill_ms > 0 && Number.isFinite(m.prefill_ms), `${scale} ${key} invalid prefill_ms`);
    assert(lat.min > 0 && lat.min <= lat.p50 && lat.p50 <= lat.p95 && lat.p95 <= lat.p99 && lat.p99 <= lat.max,
      `${scale} ${key} invalid latency quantiles: ${JSON.stringify(lat)}`);
    assert(m.sync_aggregate_tok_s > 0 && m.sync_per_stream_tok_s > 0, `${scale} ${key} invalid tok/s`);
  }

  // 2. Validate memory telemetry
  const mem = audit.memory_telemetry;
  assert(mem.cuda_alloc_breakdown_bytes.total_gpu_alloc_bytes > 1e9, `${scale} invalid GPU alloc bytes`);
  assert(mem.gpu_serving_steady_state.vm_hwm_kb > 0, `${scale} VmHWM not recorded`);
  assert(mem.overall_peak_post_cpu_ref.vm_hwm_kb > 0, `${scale} post-CPU VmHWM not recorded`);

  // 3. Validate 128-token STATE_FORK 100% bit-exact replay (max_abs_err === 0.0)
  const sf = audit.state_fork_audit;
  assert(sf.prefix_tokens === 128, `${scale} expected 128 prefix tokens, got ${sf.prefix_tokens}`);
  assert(sf.continuation_tokens === 32, `${scale} expected 32 continuation tokens, got ${sf.continuation_tokens}`);
  assert(sf.b16_mma_concurrent.all_siblings_bit_exact === true,
    `${scale} B=16 MMA STATE_FORK NOT bit-exact: ${JSON.stringify(sf.b16_mma_concurrent)}`);
  assert(sf.b1_bf16x8_snapshot.all_siblings_bit_exact === true,
    `${scale} B=1 BF16x8 STATE_FORK NOT bit-exact: ${JSON.stringify(sf.b1_bf16x8_snapshot)}`);
  for (const s of sf.b16_mma_concurrent.siblings) {
    assert(s.max_abs_err === 0 && s.exact_bit_mismatch_count === 0 && s.step_argmax_matches === 32,
      `${scale} B=16 sibling ${s.sibling} mismatch: ${JSON.stringify(s)}`);
  }
  for (const s of sf.b1_bf16x8_snapshot.siblings) {
    assert(s.max_abs_err === 0 && s.exact_bit_mismatch_count === 0 && s.step_argmax_matches === 32,
      `${scale} B=1 sibling ${s.sibling} mismatch: ${JSON.stringify(s)}`);
  }
  assert(sf.sibling_divergence.min_pairwise_max_abs_err > 1.0,
    `${scale} siblings did not genuinely diverge after fork: ${JSON.stringify(sf.sibling_divergence)}`);

  // 4. Validate multi-step recurrent drift rollouts
  assert(audit.drift_rollouts.length >= 1, `${scale} missing drift rollouts`);
  for (const dr of audit.drift_rollouts) {
    for (const group of ['b1_vs_fp32_by_lane', 'b64_vs_b1_by_lane', 'b64_vs_fp32_by_lane']) {
      for (const [laneName, series] of Object.entries(dr[group])) {
        assert(series.nonfinite_count === 0, `${scale} T=${dr.T} ${group} ${laneName} had non-finite outputs`);
        assert(series.steps === dr.T, `${scale} T=${dr.T} ${group} ${laneName} step count mismatch`);
      }
    }
    // Hard numerical stability gates on B=1 vs FP32 reference across all T steps
    const b1Agg = aggregateFourLaneSeries(dr.b1_vs_fp32_by_lane);
    assert(b1Agg.min_cosine_sim > 0.999,
      `${scale} T=${dr.T} B=1 vs FP32 min_cosine_sim too low: ${b1Agg.min_cosine_sim}`);
    assert(b1Agg.mean_top1_agreement_rate >= 0.95,
      `${scale} T=${dr.T} B=1 vs FP32 top1_agreement_rate too low: ${b1Agg.mean_top1_agreement_rate}`);
    assert(b1Agg.mean_kl_divergence_nats < 0.01,
      `${scale} T=${dr.T} B=1 vs FP32 mean KL too high: ${b1Agg.mean_kl_divergence_nats}`);

    // Hard numerical stability gates on B=64 Tensor-Core MMA vs FP32 & B=1 across all 4 distinct lanes
    const b64Fp32Agg = aggregateFourLaneSeries(dr.b64_vs_fp32_by_lane);
    const b64B1Agg = aggregateFourLaneSeries(dr.b64_vs_b1_by_lane);
    assert(b64Fp32Agg.min_cosine_sim > 0.99,
      `${scale} T=${dr.T} B=64 MMA vs FP32 min_cosine_sim too low: ${b64Fp32Agg.min_cosine_sim}`);
    assert(b64B1Agg.min_cosine_sim > 0.99,
      `${scale} T=${dr.T} B=64 MMA vs B=1 min_cosine_sim too low: ${b64B1Agg.min_cosine_sim}`);
    assert(b64Fp32Agg.mean_top5_overlap_rate >= 0.85,
      `${scale} T=${dr.T} B=64 MMA vs FP32 top5_overlap_rate too low: ${b64Fp32Agg.mean_top5_overlap_rate}`);
  }
}

async function main() {
  const args = process.argv.slice(2);
  let outPath = DEFAULT_RECEIPT_PATH;
  const outIdx = args.indexOf('--out');
  if (outIdx >= 0 && args[outIdx + 1]) {
    outPath = path.resolve(args[outIdx + 1]);
  }

  const lowerBin = resolveLowerBin();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw46c_'));

  try {
    console.log('=== GPU-HW-46C: Multi-Step Recurrent Drift, 128-Token STATE_FORK Exact Replay & GB10 Serving Audit ===');
    console.log(`  Using noble-gpu-lower: ${lowerBin}`);

    // 1. Emit parameterized Noble PTX 8.0 for all 4 presets (1.5B, 2.9B, 7.2B, 13.3B)
    const emittedPresets = {};
    let hw46aRunnerCPath = null;
    for (const preset of ALL_PRESETS) {
      const presetDir = path.join(tmpDir, `emit_${preset.replace('.', '_')}`);
      const emitRes = runCmd(lowerBin, [
        'emit-rwkv7-scaled',
        '--preset',
        preset,
        '--out-dir',
        presetDir,
      ]);
      assert(emitRes.status === 0, `emit-rwkv7-scaled --preset ${preset} failed:\n${emitRes.stderr}`);
      const emitJson = JSON.parse(emitRes.stdout);
      assert(emitJson.kernel_names.length === 21, `expected 21 kernels for ${preset}`);
      emittedPresets[preset] = emitJson;
      hw46aRunnerCPath = emitJson.runner_c_path;
    }
    console.log(`  [1/5] Emitted 21-kernel Noble PTX 8.0 artifacts for ${ALL_PRESETS.join(', ')}`);

    // 2. Collect remote host metadata, deploy PTX + audit C driver, compile on spark-e442
    const remoteHostMeta = collectRemoteHostMetadata();
    assert(runCmd('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0, 'ssh mkdir failed');

    const localAuditCPath = path.join(tmpDir, 'rwkv7_drift_audit_runner.c');
    fs.writeFileSync(localAuditCPath, AUDIT_RUNNER_C, 'utf8');

    const scpFiles = [localAuditCPath, hw46aRunnerCPath];
    const remotePtxByPreset = {};
    for (const preset of ALL_PRESETS) {
      const tag = preset.replace('.', '_');
      const localTagged = path.join(tmpDir, `rwkv7_scaled_${tag}.ptx`);
      fs.copyFileSync(emittedPresets[preset].ptx_path, localTagged);
      scpFiles.push(localTagged);
      remotePtxByPreset[preset] = `${REMOTE_DIR}/rwkv7_scaled_${tag}.ptx`;
    }
    assert(runCmd('scp', ['-q', ...scpFiles, `${SPARK_HOST}:${REMOTE_DIR}/`]).status === 0, 'scp failed');

    const compileAudit = runCmd('ssh', [
      SPARK_HOST,
      `${SPARK_GCC} -O3 -march=native -Wall -Wextra -o ${REMOTE_DIR}/rwkv7_drift_audit_runner ${REMOTE_DIR}/rwkv7_drift_audit_runner.c -ldl -lm -lpthread && ` +
        `${SPARK_GCC} -O3 -o ${REMOTE_DIR}/rwkv7_ptx_verifier ${REMOTE_DIR}/rwkv7_scaled_runner.c -ldl -lm -lpthread`,
    ]);
    assert(
      compileAudit.status === 0,
      `remote compile failed:\n${compileAudit.stdout}\n${compileAudit.stderr}`
    );
    console.log(`  [2/5] Compiled ARM64 NEON + CUDA Driver API audit runner on ${SPARK_HOST} (${remoteHostMeta.nvidia_smi_query})`);

    // 3. Verify PTX JIT on GB10 for all 4 presets; strictly label 13.3B as `jit_only`
    const ptxVerification = {};
    for (const preset of ALL_PRESETS) {
      const jitRes = runCmd('ssh', [
        SPARK_HOST,
        `${REMOTE_DIR}/rwkv7_ptx_verifier --verify-ptx ${remotePtxByPreset[preset]}`,
      ]);
      assert(jitRes.status === 0, `PTX JIT verify failed on ${preset}:\n${jitRes.stderr}`);
      const jitJson = JSON.parse(jitRes.stdout.trim());
      assert(jitJson.status === 'ok' && jitJson.kernels_verified === 21, `bad JIT verify on ${preset}`);
      const isJitOnly = preset === '13.3b';
      ptxVerification[preset] = {
        ptx_blake3: emittedPresets[preset].ptx_blake3,
        estimated_params: emittedPresets[preset].estimated_params,
        execution_status: isJitOnly ? 'jit_only' : 'live_executed',
        validation_tier: isJitOnly
          ? 'jit_only (PTX 8.0 + libnvidia-ptxjitcompiler.so verified on GB10; no local weights on spark-e442)'
          : VALIDATION_TIER,
        device: jitJson.device,
        ptx_bytes: jitJson.ptx_bytes,
        jit_ms: jitJson.jit_ms,
        kernels_verified: jitJson.kernels_verified,
      };
    }
    console.log('  [3/5] Verified 21/21 Noble PTX 8.0 kernels via libnvidia-ptxjitcompiler.so (13.3B strictly labeled jit_only)');

    // 4. Load real RWKV7-G1j tokenizer, build deterministic 512-token lane corpora + 128-token Noble-SSA fork prefix
    const localTokPath = path.join(tmpDir, 'tokenizer.json');
    assert(
      runCmd('scp', [
        '-q',
        `${SPARK_HOST}:${HF_ROOT}/RWKV7-G1j-1.5B-20260831/tokenizer.json`,
        localTokPath,
      ]).status === 0,
      'failed to fetch tokenizer.json'
    );
    const tokenizer = loadTokenizer(localTokPath);
    assert(tokenizer.vocabSize === VOCAB_SIZE, `expected vocab ${VOCAB_SIZE}, got ${tokenizer.vocabSize}`);

    function encodeAtLeast(text, targetLen, label) {
      let ids = tokenizer.encodeText(text);
      let rep = 1;
      while (ids.length < targetLen) {
        ids = ids.concat(tokenizer.encodeText(`\n[Continuation ${rep++}] ${text}`));
      }
      assert(ids.length >= targetLen, `${label} too short: ${ids.length}`);
      return ids.slice(0, targetLen);
    }

    const lane0Ids  = encodeAtLeast(LANE_TEXTS.lane0,  512, 'lane0');
    const lane17Ids = encodeAtLeast(LANE_TEXTS.lane17, 512, 'lane17');
    const lane42Ids = encodeAtLeast(LANE_TEXTS.lane42, 512, 'lane42');
    const lane63Ids = encodeAtLeast(LANE_TEXTS.lane63, 512, 'lane63');

    const forkPrefixIds = encodeAtLeast(FORK_PREFIX_TEXT, 128, 'fork_prefix');
    const forkContIds = FORK_CONTINUATION_TEXTS.map((t, idx) => encodeAtLeast(t, 32, `fork_cont_${idx}`));

    const promptsTxt = [
      `LANE0 ${lane0Ids.join(',')}`,
      `LANE17 ${lane17Ids.join(',')}`,
      `LANE42 ${lane42Ids.join(',')}`,
      `LANE63 ${lane63Ids.join(',')}`,
      `FORK_PREFIX ${forkPrefixIds.join(',')}`,
      `FORK_CONT0 ${forkContIds[0].join(',')}`,
      `FORK_CONT1 ${forkContIds[1].join(',')}`,
      `FORK_CONT2 ${forkContIds[2].join(',')}`,
      `FORK_CONT3 ${forkContIds[3].join(',')}`,
    ].join('\n') + '\n';

    const localPromptsPath = path.join(tmpDir, 'prompts.txt');
    fs.writeFileSync(localPromptsPath, promptsTxt, 'utf8');
    const remotePromptsPath = `${REMOTE_DIR}/prompts.txt`;
    assert(runCmd('scp', ['-q', localPromptsPath, `${SPARK_HOST}:${remotePromptsPath}`]).status === 0, 'scp prompts failed');
    console.log('  [4/5] Prepared BPE-tokenized 512-token multi-lane prompts & 128-token Noble-SSA STATE_FORK prompt');

    // 5. Execute live audits strictly SEQUENTIALLY (1.5B -> 2.9B -> 7.2B; never concurrent!)
    const liveAudits = [];
    for (const spec of LIVE_MODELS) {
      const modelDir = `${HF_ROOT}/${spec.dirName}`;
      console.log(`\n  --- Live GB10 Audit: ${spec.scale} (${spec.dirName}, T=${spec.rolloutSteps.join(',')}) ---`);
      const digest = collectRemoteModelDigest(modelDir);

      const cmdStr = `${REMOTE_DIR}/rwkv7_drift_audit_runner ${remotePtxByPreset[spec.preset]} ${modelDir} ${remotePromptsPath} ${spec.rolloutSteps.join(',')}`;
      const runRes = await runStreamingCmd('ssh', [SPARK_HOST, cmdStr], '    ');
      assert(runRes.status === 0, `audit runner failed for ${spec.scale} (exit ${runRes.status}):\n${runRes.stderr}`);

      const parsed = JSON.parse(runRes.stdout.trim());
      validateModelAudit(spec.scale, parsed);

      // Build concise per-rollout 4-lane aggregate summaries alongside full per-lane data
      const rolloutSummaries = parsed.drift_rollouts.map((dr) => ({
        T: dr.T,
        audited_lanes: dr.audited_lanes,
        timing_ms: dr.timing_ms,
        b1_vs_fp32_4lane_summary: aggregateFourLaneSeries(dr.b1_vs_fp32_by_lane),
        b64_vs_b1_4lane_summary: aggregateFourLaneSeries(dr.b64_vs_b1_by_lane),
        b64_vs_fp32_4lane_summary: aggregateFourLaneSeries(dr.b64_vs_fp32_by_lane),
      }));

      for (const rs of rolloutSummaries) {
        console.log(
          `    [T=${rs.T}] B=1 vs FP32:  top1=${(rs.b1_vs_fp32_4lane_summary.mean_top1_agreement_rate * 100).toFixed(2)}%, ` +
            `top5=${(rs.b1_vs_fp32_4lane_summary.mean_top5_overlap_rate * 100).toFixed(2)}%, ` +
            `KL=${rs.b1_vs_fp32_4lane_summary.mean_kl_divergence_nats.toExponential(2)} nats (max ${rs.b1_vs_fp32_4lane_summary.max_kl_divergence_nats.toExponential(2)}), ` +
            `min_cos=${rs.b1_vs_fp32_4lane_summary.min_cosine_sim.toFixed(6)}, peak_err=${rs.b1_vs_fp32_4lane_summary.peak_max_abs_err.toExponential(2)}`
        );
        console.log(
          `    [T=${rs.T}] B=64 vs B=1:  top1=${(rs.b64_vs_b1_4lane_summary.mean_top1_agreement_rate * 100).toFixed(2)}%, ` +
            `top5=${(rs.b64_vs_b1_4lane_summary.mean_top5_overlap_rate * 100).toFixed(2)}%, ` +
            `KL=${rs.b64_vs_b1_4lane_summary.mean_kl_divergence_nats.toExponential(2)} nats (max ${rs.b64_vs_b1_4lane_summary.max_kl_divergence_nats.toExponential(2)}), ` +
            `min_cos=${rs.b64_vs_b1_4lane_summary.min_cosine_sim.toFixed(6)}, peak_err=${rs.b64_vs_b1_4lane_summary.peak_max_abs_err.toExponential(2)}`
        );
        console.log(
          `    [T=${rs.T}] B=64 vs FP32: top1=${(rs.b64_vs_fp32_4lane_summary.mean_top1_agreement_rate * 100).toFixed(2)}%, ` +
            `top5=${(rs.b64_vs_fp32_4lane_summary.mean_top5_overlap_rate * 100).toFixed(2)}%, ` +
            `KL=${rs.b64_vs_fp32_4lane_summary.mean_kl_divergence_nats.toExponential(2)} nats (max ${rs.b64_vs_fp32_4lane_summary.max_kl_divergence_nats.toExponential(2)}), ` +
            `min_cos=${rs.b64_vs_fp32_4lane_summary.min_cosine_sim.toFixed(6)}, peak_err=${rs.b64_vs_fp32_4lane_summary.peak_max_abs_err.toExponential(2)}`
        );
      }
      const lt = parsed.latency_and_throughput;
      const mt = parsed.memory_telemetry;
      console.log(
        `    Latency (sync p50/p95/p99 ms): B=1 ${lt.b1_bf16x8.inter_token_latency_ms.p50.toFixed(2)}/${lt.b1_bf16x8.inter_token_latency_ms.p95.toFixed(2)}/${lt.b1_bf16x8.inter_token_latency_ms.p99.toFixed(2)} (${lt.b1_bf16x8.sync_per_stream_tok_s.toFixed(1)} tok/s), ` +
          `B=16 ${lt.b16_mma_bf16.inter_token_latency_ms.p50.toFixed(2)}/${lt.b16_mma_bf16.inter_token_latency_ms.p95.toFixed(2)}/${lt.b16_mma_bf16.inter_token_latency_ms.p99.toFixed(2)} (${lt.b16_mma_bf16.sync_aggregate_tok_s.toFixed(1)} agg), ` +
          `B=64 ${lt.b64_mma_bf16.inter_token_latency_ms.p50.toFixed(2)}/${lt.b64_mma_bf16.inter_token_latency_ms.p95.toFixed(2)}/${lt.b64_mma_bf16.inter_token_latency_ms.p99.toFixed(2)} (${lt.b64_mma_bf16.sync_aggregate_tok_s.toFixed(1)} agg)`
      );
      console.log(
        `    Memory: GPU cuMemAlloc=${mt.cuda_alloc_breakdown_bytes.total_gpu_alloc_gb.toFixed(3)} GB, ` +
          `GB10 unified MemAvail delta(GPU)=${mt.sys_mem_available_delta_gpu_serving_mb.toFixed(1)} MB, ` +
          `VmHWM(GPU-only)=${mt.gpu_serving_steady_state.vm_hwm_mb.toFixed(1)} MB, ` +
          `VmHWM(post-CPU-ref)=${mt.overall_peak_post_cpu_ref.vm_hwm_mb.toFixed(1)} MB`
      );

      liveAudits.push({
        scale: spec.scale,
        preset: spec.preset,
        model_name: spec.dirName,
        model_dir: modelDir,
        execution_status: 'live_executed',
        validation_tier: VALIDATION_TIER,
        ptx_blake3: emittedPresets[spec.preset].ptx_blake3,
        provenance: digest,
        rollout_summaries: rolloutSummaries,
        audit: parsed,
      });
    }

    const executiveSummary = liveAudits.map((entry) => {
      const r256 = entry.rollout_summaries.find((r) => r.T === 256);
      const lt = entry.audit.latency_and_throughput;
      const sf = entry.audit.state_fork_audit;
      const mt = entry.audit.memory_telemetry;
      return {
        scale: entry.scale,
        execution_status: entry.execution_status,
        validation_tier: entry.validation_tier,
        t256_b1_vs_fp32_top1: r256.b1_vs_fp32_4lane_summary.mean_top1_agreement_rate,
        t256_b1_vs_fp32_top5: r256.b1_vs_fp32_4lane_summary.mean_top5_overlap_rate,
        t256_b1_vs_fp32_kl_nats: r256.b1_vs_fp32_4lane_summary.mean_kl_divergence_nats,
        t256_b64_vs_fp32_top1: r256.b64_vs_fp32_4lane_summary.mean_top1_agreement_rate,
        t256_b64_vs_fp32_top5: r256.b64_vs_fp32_4lane_summary.mean_top5_overlap_rate,
        t256_b64_vs_fp32_kl_nats: r256.b64_vs_fp32_4lane_summary.mean_kl_divergence_nats,
        t256_b64_vs_b1_top1: r256.b64_vs_b1_4lane_summary.mean_top1_agreement_rate,
        state_fork_128p_32c_bit_exact: sf.b16_mma_concurrent.all_siblings_bit_exact && sf.b1_bf16x8_snapshot.all_siblings_bit_exact,
        state_fork_b16_ms: sf.b16_mma_concurrent.fork_ms,
        b1_sync_p50_ms: lt.b1_bf16x8.inter_token_latency_ms.p50,
        b1_sync_p95_ms: lt.b1_bf16x8.inter_token_latency_ms.p95,
        b1_sync_p99_ms: lt.b1_bf16x8.inter_token_latency_ms.p99,
        b1_sync_tok_s: lt.b1_bf16x8.sync_per_stream_tok_s,
        b16_sync_p95_ms: lt.b16_mma_bf16.inter_token_latency_ms.p95,
        b16_sync_agg_tok_s: lt.b16_mma_bf16.sync_aggregate_tok_s,
        b64_sync_p95_ms: lt.b64_mma_bf16.inter_token_latency_ms.p95,
        b64_sync_agg_tok_s: lt.b64_mma_bf16.sync_aggregate_tok_s,
        gpu_vram_alloc_gb: mt.cuda_alloc_breakdown_bytes.total_gpu_alloc_gb,
        sys_mem_avail_delta_gpu_mb: mt.sys_mem_available_delta_gpu_serving_mb,
        vm_hwm_gpu_only_mb: mt.gpu_serving_steady_state.vm_hwm_mb,
        vm_hwm_overall_mb: mt.overall_peak_post_cpu_ref.vm_hwm_mb,
      };
    });

    const receipt = {
      schema: 'noble-milestone-46c-drift-parity/v1',
      status: 'pass',
      validation_tier: VALIDATION_TIER,
      scale_13_3b_status: 'jit_only',
      provenance: {
        recorded_at_utc: new Date().toISOString(),
        git_commit: versionLine('git', ['-C', WORKSPACE, 'rev-parse', 'HEAD']),
        coordinator_host_cpu: os.cpus()[0]?.model || 'unknown',
        coordinator_host_arch: `${os.platform()}-${os.arch()}`,
        gpu_host: SPARK_HOST,
        remote_host_metadata: remoteHostMeta,
        tokenizer_json: sha256File(localTokPath),
        prompt_corpus_sha256: sha256String(promptsTxt),
        audit_driver_c_sha256: sha256String(AUDIT_RUNNER_C),
        tools: {
          noble_gpu_lower: { path: lowerBin, ...sha256File(lowerBin) },
          ptx_jit_backend: 'libnvidia-ptxjitcompiler.so (cuModuleLoadDataEx)',
          cpu_reference_backend: '16-thread ARM64 NEON exact FP32 WKV7 multi-step C reference',
        },
      },
      ptx_verification_all_4_scales: ptxVerification,
      scale_13_3b_jit_only: {
        scale: '13.3B',
        preset: '13.3b',
        model_name: 'RWKV7-G1j-13.3B-20260831',
        execution_status: 'jit_only',
        note: 'Checkpoint weights are not present locally on spark-e442; ONLY Noble PTX 8.0 emission and libnvidia-ptxjitcompiler.so JIT compilation (21/21 kernels) are verified. No live drift, latency, or VRAM claims are made for 13.3B.',
        ptx_verification: ptxVerification['13.3b'],
      },
      executive_summary: executiveSummary,
      live_scale_audits: liveAudits,
    };

    fs.mkdirSync(path.dirname(outPath), { recursive: true });
    fs.writeFileSync(outPath, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
    console.log(`\n  [5/5] PASS! Wrote GPU-HW-46C drift & serving receipt -> ${outPath}`);
    console.table(
      executiveSummary.map((r) => ({
        scale: r.scale,
        b1_top1: r.t256_b1_vs_fp32_top1,
        b1_kl: r.t256_b1_vs_fp32_kl_nats,
        b64_top1: r.t256_b64_vs_fp32_top1,
        b64_kl: r.t256_b64_vs_fp32_kl_nats,
        fork_exact: r.state_fork_128p_32c_bit_exact,
        b1_p95_ms: r.b1_sync_p95_ms,
        b64_p95_ms: r.b64_sync_p95_ms,
        b64_tok_s: r.b64_sync_agg_tok_s,
        vram_gb: r.gpu_vram_alloc_gb,
        vm_hwm_mb: r.vm_hwm_overall_mb,
      }))
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
