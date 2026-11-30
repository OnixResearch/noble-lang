#!/usr/bin/env bun
/**
 * GPU-HW-43C: Live Pre-Registered 100-Task 4-Arm Enumeration Crossover Experiment
 *
 * Strictly fair, zero-cheating, publication-grade evaluation on the frozen pre-registered
 * 100-task stratified corpus (`verification/gpu-lower/crossover-corpus-100.json`, 20 tasks x 5 tiers):
 *
 *   Arm 1  (`unguided_enum`):
 *     Shared Rust OE best-first enumerator (`noble-gpu-lower crossover-search`), uniform cost 1.0,
 *     12-op grammar, 17-constant shared pool, budget 2000ms, max_nodes 300000, max_depth 9.
 *
 *   Arm 2  (`masked_rwkv_1b5_forced_ret`):
 *     Live 3.05 GB BF16 RWKV7-G1j-1.5B-20260831 on NVIDIA GB10 (`spark-e442`) via Noble PTX 8.0,
 *     single persistent runner session, `SSA-MASK-01` (`noble-stepper mask-ssa-batch`) WITH
 *     `force_ret_before_budget: true` and normalized grammar step budget
 *     `max_steps = clamp(ref_op_count * 6 + 6, 12, 60)`. Pure mathematical `spec_english` prompt ONLY.
 *
 *   Arm 3a (`rwkv_1b5_prior_guided_enum`):
 *     EXACT SAME live 1.5B RWKV-7 on NVIDIA GB10 computing a pure neural prior (zero regex/heuristics!)
 *     over the 12 ops + 17 constants + task params via single-prefill + GPU state-fork logit probing.
 *     Converts softmax probabilities to `-log(p)` costs clamped to `[0.1, 6.0]`, charges exact GB10
 *     inference latency out of the 2000ms budget (`search_budget_ms = max(50, 2000 - infer_ms)`),
 *     and runs the EXACT SAME `noble-gpu-lower crossover-search` (`mode: "prior_guided"`).
 *
 *   Arm 3b (`frontier_prior_guided_enum`):
 *     `underclass/gpt-6.2-astra` via `omp -p --no-session --no-tools --no-lsp --thinking=low`
 *     (concurrency 8), predicting ONLY flat symbol relevance weights in `[0.01, 1.0]` over the fixed
 *     12 ops + 17 constants + params (NO code generation, NO expression trees). Converts weights to
 *     `-log(w)` costs clamped to `[0.05, 6.0]` and runs the EXACT SAME `crossover-search`
 *     (`mode: "prior_guided"`, `budget_ms: 2000`), transparently reporting BOTH `search_ms` and
 *     `total_ms_with_infer`.
 *
 * Independent Formal + Native Verification (identical across all 4 arms):
 *   1. `noble-gpu-lower` (`lower-noble-ssa`)
 *   2. LLVM 21 `opt -passes=default<O3>` on both reference and candidate
 *   3. Alive2 v21.0 (`alive-tv --disable-poison-input --disable-undef-input ref.o3.ll cand.o3.ll`)
 *   4. LLVM 21 `llc -O2` + Clang 21 `-O2` -> native x86_64 execution on ALL 12 test vectors bit-exact.
 *
 * Flags:
 *   --quick-smoke   Run 10 tasks (2/tier) locally for Arm 1 + fast prior verification (<5s CI sanity).
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import readline from 'node:readline';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const CORPUS_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');
const RECEIPT_PATH = path.join(
  WORKSPACE,
  'verification/gpu-lower/receipts/hw43-crossover-100-receipt.json'
);
const EXPECTED_CORPUS_SHA256 = 'f26b61bc28e5a3f92e923da46afe0f3779112070c437f3862ff457688bda964e';

const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const LOWER_BIN = process.env.NOBLE_GPU_LOWER_BIN || `${TARGET_DIR}/release/noble-gpu-lower`;
const STEPPER_BIN = process.env.NOBLE_STEPPER_BIN || `${TARGET_DIR}/release/noble-stepper`;

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const SPARK_HOST = 'spark-e442';
const SPARK_GCC = '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const REMOTE_DIR = '/tmp/noble_hw43_crossover';
const MODEL_DIR = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831';
const VOCAB_SIZE = 65536;

const FRONTIER_MODEL = 'underclass/gpt-6.2-astra';
const SEARCH_BUDGET_MS = 2000;
const SEARCH_MAX_NODES = 300_000;
const SEARCH_MAX_DEPTH = 9;
const SEARCH_CONCURRENCY = 4;
const VERIFY_CONCURRENCY = 8;
const OMP_CONCURRENCY = 8;

const SHARED_OPS = [
  'i64.add',
  'i64.sub',
  'i64.mul',
  'i64.neg',
  'i64.xor',
  'i64.and',
  'i64.or',
  'i64.shl',
  'i64.shr',
  'i64.lt',
  'i64.eq',
  'if',
];
const STRAIGHT_LINE_OPS = SHARED_OPS.filter((op) => op !== 'if');
const SHARED_CONSTANTS = [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536];
const SHARED_CONST_STRS = SHARED_CONSTANTS.map(String);

// Prefix-free temp variable pool (16 names: max_steps <= 60 can emit at most 14 unary stmts before forced ret)
const ARM2_TEMP_VARS = [
  '%t0',
  '%t1',
  '%t2',
  '%t3',
  '%t4',
  '%t5',
  '%t6',
  '%t7',
  '%t8',
  '%t9',
  '%u0',
  '%u1',
  '%u2',
  '%u3',
  '%u4',
  '%out',
];

// Canonical single-token space-prefixed operator symbols in RWKV7-G1j-1.5B vocab
const OP_PROBE_SYMBOLS = {
  'i64.add': ' +',
  'i64.sub': ' -',
  'i64.mul': ' *',
  'i64.neg': ' neg',
  'i64.xor': ' ^',
  'i64.and': ' &',
  'i64.or': ' |',
  'i64.shl': ' <<',
  'i64.shr': ' >>',
  'i64.lt': ' <',
  'i64.eq': ' ==',
  if: ' if',
};

const QUICK_SMOKE = process.argv.includes('--quick-smoke');

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function clamp(v, lo, hi) {
  if (!Number.isFinite(v)) return hi;
  return Math.max(lo, Math.min(hi, v));
}

function round2(v) {
  return v === null || v === undefined || !Number.isFinite(v) ? null : Number(v.toFixed(2));
}

function round4(v) {
  return v === null || v === undefined || !Number.isFinite(v) ? null : Number(v.toFixed(4));
}

function runCmdSync(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error,
  };
}

function runJsonSync(bin, payload) {
  const r = runCmdSync(bin, [], { input: JSON.stringify(payload) });
  if (r.status !== 0) {
    throw new Error(`${bin} failed (${r.status}): ${r.stdout}\n${r.stderr}`);
  }
  return JSON.parse(r.stdout);
}

function runCmdAsync(cmd, args, { input = null, timeoutMs = 60_000 } = {}) {
  return new Promise((resolve) => {
    const child = spawn(cmd, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, timeoutMs);

    child.stdout.on('data', (d) => outChunks.push(d));
    child.stderr.on('data', (d) => errChunks.push(d));
    child.on('error', (err) => {
      clearTimeout(timer);
      resolve({ status: -1, stdout: '', stderr: String(err), timedOut });
    });
    child.on('close', (code) => {
      clearTimeout(timer);
      resolve({
        status: timedOut ? -2 : (code ?? -1),
        stdout: Buffer.concat(outChunks).toString('utf8'),
        stderr: Buffer.concat(errChunks).toString('utf8'),
        timedOut,
      });
    });
    if (input !== null) {
      child.stdin.write(input);
    }
    child.stdin.end();
  });
}

async function mapPool(items, concurrency, fn) {
  const results = new Array(items.length);
  let nextIdx = 0;
  async function worker() {
    while (true) {
      const idx = nextIdx++;
      if (idx >= items.length) return;
      results[idx] = await fn(items[idx], idx);
    }
  }
  const workers = [];
  const k = Math.max(1, Math.min(concurrency, items.length));
  for (let i = 0; i < k; ++i) workers.push(worker());
  await Promise.all(workers);
  return results;
}

// ---------------------------------------------------------------------------
// Exact GPT-2 ByteLevel Tokenizer over RWKV7-G1j-1.5B 65,536-vocab tokenizer.json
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
// Extended C Driver Patch (adds SAVE_STATE, RESTORE_STATE, FEED_LOGITS to emitted runner)
// Uses the EXACT emitted 15-kernel Noble PTX 8.0 module without modifying Rust code.
// ---------------------------------------------------------------------------
function buildExtendedRunnerC(baseRunnerC) {
  let src = baseRunnerC;

  const anchorTypedef = 'typedef CUresult (*fn_cuMemcpyDtoH)(void*, CUdeviceptr, size_t);';
  assert(src.includes(anchorTypedef), 'missing fn_cuMemcpyDtoH anchor in emitted runner');
  src = src.replace(
    anchorTypedef,
    `${anchorTypedef}\ntypedef CUresult (*fn_cuMemcpyDtoD)(CUdeviceptr, CUdeviceptr, size_t);`
  );

  const anchorStruct = '    CUdeviceptr d_att_shift, d_ffn_shift, d_H;';
  assert(src.includes(anchorStruct), 'missing RwkvCtx state anchor');
  src = src.replace(
    anchorStruct,
    `${anchorStruct}\n    fn_cuMemcpyDtoD dtod;\n    CUdeviceptr d_att_shift_save, d_ffn_shift_save, d_H_save;\n    float* h_logits_buf;`
  );

  const anchorDlsym = '    fn_cuMemcpyDtoH p_cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");';
  assert(src.includes(anchorDlsym), 'missing dlsym anchor');
  src = src.replace(
    anchorDlsym,
    `${anchorDlsym}\n    fn_cuMemcpyDtoD p_cuMemcpyDtoD = (fn_cuMemcpyDtoD)dlsym(lib, "cuMemcpyDtoD_v2");\n    if (!p_cuMemcpyDtoD) p_cuMemcpyDtoD = (fn_cuMemcpyDtoD)dlsym(lib, "cuMemcpyDtoD");`
  );

  const anchorAssign = '    r.dtoh = p_cuMemcpyDtoH;';
  assert(src.includes(anchorAssign), 'missing r.dtoh assign anchor');
  src = src.replace(anchorAssign, `${anchorAssign}\n    r.dtod = p_cuMemcpyDtoD;`);

  const anchorAlloc =
    '    CHECK_CU(p_cuMemAlloc(&r.d_H, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));';
  assert(src.includes(anchorAlloc), 'missing d_H alloc anchor');
  src = src.replace(
    anchorAlloc,
    `${anchorAlloc}
    CHECK_CU(p_cuMemAlloc(&r.d_att_shift_save, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_ffn_shift_save, (size_t)NUM_LAYERS * C_DIM * 4));
    CHECK_CU(p_cuMemAlloc(&r.d_H_save, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
    r.h_logits_buf = (float*)malloc((size_t)VOCAB_SIZE * sizeof(float));`
  );

  const anchorUnknown = '        } else {\n            printf("{\\"event\\":\\"error\\",\\"error\\":\\"unknown command\\"}\\n");';
  assert(src.includes(anchorUnknown), 'missing unknown command anchor');
  const extraCommands = `        } else if (strcmp(line, "SAVE_STATE") == 0) {
            double t0 = now_ms();
            CHECK_CU(r.dtod(r.d_att_shift_save, r.d_att_shift, (size_t)NUM_LAYERS * C_DIM * 4));
            CHECK_CU(r.dtod(r.d_ffn_shift_save, r.d_ffn_shift, (size_t)NUM_LAYERS * C_DIM * 4));
            CHECK_CU(r.dtod(r.d_H_save, r.d_H, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
            CHECK_CU(r.sync());
            printf("{\\"event\\":\\"save_state\\",\\"ms\\":%.3f}\\n", now_ms() - t0);
            fflush(stdout);
        } else if (strcmp(line, "RESTORE_STATE") == 0) {
            double t0 = now_ms();
            CHECK_CU(r.dtod(r.d_att_shift, r.d_att_shift_save, (size_t)NUM_LAYERS * C_DIM * 4));
            CHECK_CU(r.dtod(r.d_ffn_shift, r.d_ffn_shift_save, (size_t)NUM_LAYERS * C_DIM * 4));
            CHECK_CU(r.dtod(r.d_H, r.d_H_save, (size_t)NUM_LAYERS * N_HEADS * HEAD_DIM * HEAD_DIM * 4));
            CHECK_CU(r.sync());
            printf("{\\"event\\":\\"restore_state\\",\\"ms\\":%.3f}\\n", now_ms() - t0);
            fflush(stdout);
        } else if (strncmp(line, "FEED_LOGITS ", 12) == 0) {
            const char* p = line + 12;
            char* endp = NULL;
            long n_feed = strtol(p, &endp, 10);
            p = endp;
            double t0 = now_ms();
            for (long i = 0; i < n_feed; ++i) {
                unsigned long tok = strtoul(p, &endp, 10);
                if (endp == p || tok >= VOCAB_SIZE) {
                    fprintf(stderr, "invalid FEED_LOGITS feed token at %ld\\n", i);
                    return 4;
                }
                p = endp;
                rwkv_forward_token(&r, (uint32_t)tok, (i == n_feed - 1) ? 1 : 0);
            }
            while (*p == ' ' || *p == '|') ++p;
            long n_query = strtol(p, &endp, 10);
            p = endp;
            CHECK_CU(r.sync());
            CHECK_CU(r.dtoh(r.h_logits_buf, r.d_logits, (size_t)VOCAB_SIZE * sizeof(float)));
            double elapsed_ms = now_ms() - t0;
            printf("{\\"event\\":\\"feed_logits\\",\\"n_feed\\":%ld,\\"ms\\":%.3f,\\"logits\\":[", n_feed, elapsed_ms);
            for (long i = 0; i < n_query; ++i) {
                unsigned long qid = strtoul(p, &endp, 10);
                if (endp == p || qid >= VOCAB_SIZE) {
                    fprintf(stderr, "invalid FEED_LOGITS query id at %ld\\n", i);
                    return 4;
                }
                p = endp;
                if (i > 0) printf(",");
                printf("%.6f", r.h_logits_buf[qid]);
            }
            printf("]}\\n");
            fflush(stdout);
${anchorUnknown}`;
  src = src.replace(anchorUnknown, extraCommands);
  return src;
}

// ---------------------------------------------------------------------------
// Persistent Interactive GB10 Session over SSH stdio
// ---------------------------------------------------------------------------
class Gb10RunnerSession {
  constructor(child) {
    this.child = child;
    this.stderrChunks = [];
    child.stderr.on('data', (d) => this.stderrChunks.push(d.toString('utf8')));
    this.rl = readline.createInterface({ input: child.stdout });
    this.queue = [];
    this.waiters = [];
    this.closed = false;

    this.rl.on('line', (line) => {
      const trimmed = line.trim();
      if (!trimmed) return;
      if (this.waiters.length > 0) {
        const { resolve } = this.waiters.shift();
        resolve(trimmed);
      } else {
        this.queue.push(trimmed);
      }
    });
    this.child.on('exit', (code) => {
      this.closed = true;
      while (this.waiters.length > 0) {
        const { reject } = this.waiters.shift();
        reject(
          new Error(`GB10 runner exited unexpectedly (code=${code}): ${this.stderrChunks.join('')}`)
        );
      }
    });
  }

  nextJson() {
    if (this.queue.length > 0) {
      return Promise.resolve(JSON.parse(this.queue.shift()));
    }
    if (this.closed) {
      return Promise.reject(
        new Error(`GB10 runner already closed: ${this.stderrChunks.join('')}`)
      );
    }
    return new Promise((resolve, reject) => {
      this.waiters.push({
        resolve: (line) => {
          try {
            resolve(JSON.parse(line));
          } catch (e) {
            reject(new Error(`invalid JSON from GB10 runner: ${line}\n${e}`));
          }
        },
        reject,
      });
    });
  }

  async send(cmdLine) {
    this.child.stdin.write(`${cmdLine}\n`);
    const resp = await this.nextJson();
    if (resp.event === 'error') {
      throw new Error(`GB10 runner error: ${resp.error}`);
    }
    return resp;
  }

  async close() {
    if (!this.closed) {
      try {
        await this.send('QUIT');
      } catch {
        // ignore
      }
    }
    this.rl.close();
    this.child.kill();
  }
}

// ---------------------------------------------------------------------------
// Surface Formatting & BPE Prefix-Trie for Arm 2 (`SSA-MASK-01` + forced ret)
// ---------------------------------------------------------------------------
function surfaceForGrammarToken(phase, tok) {
  if (phase === 'ExpectStmtStart') {
    if (tok === 'ret') return '  ret';
    return `  ${tok}`;
  }
  if (typeof phase === 'object' && phase.ExpectEq) {
    return ' =';
  }
  if (typeof phase === 'object' && phase.ExpectOp) {
    return ` ${tok}`;
  }
  if (typeof phase === 'object' && phase.ExpectArg) {
    const { expected, chosen } = phase.ExpectArg;
    const isLast = chosen.length + 1 === expected.length;
    return isLast ? ` ${tok}\n` : ` ${tok},`;
  }
  if (phase === 'ExpectRetArg') {
    return ` ${tok}\n}`;
  }
  throw new Error(`unexpected SSA phase: ${JSON.stringify(phase)}`);
}

function buildBpePrefixTrie(phase, legalTokens, tokenizer) {
  const root = { children: new Map(), leaf: null };
  for (const gtok of legalTokens) {
    const surface = surfaceForGrammarToken(phase, gtok);
    const ids = tokenizer.encodeText(surface);
    assert(ids.length > 0, `empty BPE encoding for ${JSON.stringify(surface)}`);
    let cur = root;
    for (const id of ids) {
      assert(
        cur.leaf === null,
        `prefix collision in BPE trie on ${gtok} (${JSON.stringify(surface)})`
      );
      if (!cur.children.has(id)) {
        cur.children.set(id, { children: new Map(), leaf: null });
      }
      cur = cur.children.get(id);
    }
    assert(
      cur.children.size === 0 && cur.leaf === null,
      `non-prefix-free BPE trie collision on ${gtok} (${JSON.stringify(surface)})`
    );
    cur.leaf = { grammarToken: gtok, surface, ids };
  }
  return root;
}

// ---------------------------------------------------------------------------
// Independent Verification Pipeline (Identical across ALL 4 Arms)
//   lower-noble-ssa -> opt -O3 -> Alive2 v21.0 (ref.o3.ll vs cand.o3.ll)
//   -> llc -O2 + clang -O2 -> native x86_64 execution on ALL 12 test vectors
// ---------------------------------------------------------------------------
function formatCInt64(bigVal) {
  const v = BigInt.asIntN(64, bigVal);
  if (v === -9223372036854775808n) return 'INT64_MIN';
  return `INT64_C(${v.toString()})`;
}

function buildNativeHarnessC(task) {
  const arity = task.params.length;
  const sigArgs = new Array(arity).fill('int64_t').join(', ');
  const fields = task.params.map((_, i) => `a${i}`).join(', ');
  const callArgs = task.params.map((_, i) => `vs[i].a${i}`).join(', ');
  const rows = task.test_inputs
    .map((inp, idx) => {
      const vals = inp.map((x) => formatCInt64(BigInt(x)));
      const exp = formatCInt64(BigInt(task.expected_outputs[idx]));
      return `    {${vals.join(', ')}, ${exp}}`;
    })
    .join(',\n');

  return `#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>

extern int64_t ${task.fn_name}(${sigArgs});

int main(void) {
  struct { int64_t ${fields}, exp; } vs[${task.test_inputs.length}] = {
${rows}
  };
  for (int i = 0; i < ${task.test_inputs.length}; ++i) {
    int64_t got = ${task.fn_name}(${callArgs});
    if (got != vs[i].exp) {
      fprintf(stderr, "${task.id} vector %d mismatch: got=%" PRId64 " exp=%" PRId64 "\\n", i, got, vs[i].exp);
      return 3;
    }
  }
  return 0;
}
`;
}

async function prepareReferenceCache(tasks, workDir) {
  const cache = new Map();
  await mapPool(tasks, VERIFY_CONCURRENCY, async (task) => {
    const lowRes = await runCmdAsync(LOWER_BIN, [], {
      input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: task.reference_ssa }),
    });
    assert(
      lowRes.status === 0,
      `ref lower failed on ${task.id}: ${lowRes.stdout} ${lowRes.stderr}`
    );
    const art = JSON.parse(lowRes.stdout);
    assert(art.fn_name === task.fn_name, `ref fn_name mismatch on ${task.id}`);
    const refRaw = path.join(workDir, `ref_${task.id}_raw.ll`);
    const refO3 = path.join(workDir, `ref_${task.id}_o3.ll`);
    const harnessC = path.join(workDir, `harness_${task.id}.c`);
    fs.writeFileSync(refRaw, art.llvm_x86_64_ir);
    fs.writeFileSync(harnessC, buildNativeHarnessC(task));

    const optRes = await runCmdAsync(`${LLVM21_BIN}/opt`, [
      '-passes=default<O3>',
      '-S',
      refRaw,
      '-o',
      refO3,
    ]);
    assert(optRes.status === 0, `ref opt -O3 failed on ${task.id}: ${optRes.stderr}`);
    cache.set(task.id, { refO3, harnessC });
  });
  return cache;
}

function classifyVerifyError(lowerError, affineOk, aliveOk, nativeOk) {
  if (lowerError) {
    const e = lowerError.toLowerCase();
    if (e.includes('e_ssa_redef') || e.includes('already defined')) return 'E_SSA_REDEF';
    if (e.includes('e_ssa_undef') || e.includes('undefined ssa')) return 'E_SSA_UNDEF';
    if (e.includes('type mismatch') || e.includes('expected i64')) return 'E_TYPE_MISMATCH';
    if (e.includes('unexpected end') || e.includes('expected ')) return 'E_PARSE_SYNTAX';
    return 'E_LOWER_FAILED';
  }
  if (!affineOk) return 'E_AUDIT_FAILED';
  if (!aliveOk && nativeOk) return 'E_SPURIOUS_OVERFIT_ALIVE2_REJECTED';
  if (!aliveOk || !nativeOk) return 'E_SEMANTIC_MISMATCH';
  return 'NONE';
}

async function verifyCandidate(workDir, tag, task, refEntry, ssaSource) {
  if (!ssaSource) {
    return {
      verify_ms: 0,
      compiled_ok: false,
      lower_error: 'no_candidate_produced',
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'not_run_no_candidate',
      native_12_of_12: false,
      native_error: null,
      verified: false,
      error_class: 'E_SEARCH_TIMEOUT',
    };
  }
  const t0 = performance.now();
  const lowRes = await runCmdAsync(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
  });

  if (lowRes.status !== 0) {
    let errText = lowRes.stderr || lowRes.stdout || 'lower-noble-ssa failed';
    try {
      const parsed = JSON.parse(lowRes.stdout);
      if (parsed.error) errText = parsed.error;
    } catch {
      // keep raw
    }
    errText = errText.trim().slice(0, 240);
    return {
      verify_ms: round2(performance.now() - t0),
      compiled_ok: false,
      lower_error: errText,
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'not_run_compile_failed',
      native_12_of_12: false,
      native_error: null,
      verified: false,
      error_class: classifyVerifyError(errText, false, false, false),
    };
  }

  const art = JSON.parse(lowRes.stdout);
  const affineOk = art.affine_cert?.proven_disjoint_buffers === true;
  const auditOk = art.llvm_audit?.passed === true;
  const fnNameOk = art.fn_name === task.fn_name;

  const candRaw = path.join(workDir, `${tag}_raw.ll`);
  const candO3 = path.join(workDir, `${tag}_o3.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const binPath = path.join(workDir, `${tag}_bin`);
  fs.writeFileSync(candRaw, art.llvm_x86_64_ir);

  // 2. opt -passes=default<O3>
  const optRes = await runCmdAsync(`${LLVM21_BIN}/opt`, [
    '-passes=default<O3>',
    '-S',
    candRaw,
    '-o',
    candO3,
  ]);
  if (optRes.status !== 0) {
    return {
      verify_ms: round2(performance.now() - t0),
      compiled_ok: false,
      lower_error: `opt -O3 failed: ${optRes.stderr.trim().slice(0, 200)}`,
      affine_ok: affineOk,
      llvm_audit_ok: auditOk,
      alive2_sound: false,
      alive2_verdict: 'opt_failed',
      native_12_of_12: false,
      native_error: null,
      verified: false,
      error_class: 'E_OPT_FAILED',
    };
  }

  // 3. Pinned Alive2 v21.0: ref.o3.ll vs cand.o3.ll
  let aliveSound = false;
  let aliveVerdict = 'skipped';
  if (fnNameOk && affineOk && auditOk) {
    const aliveRes = await runCmdAsync(
      ALIVE2_BIN,
      ['--disable-poison-input', '--disable-undef-input', refEntry.refO3, candO3],
      { timeoutMs: 30_000 }
    );
    if (
      aliveRes.status === 0 &&
      aliveRes.stdout.includes('Transformation seems to be correct!') &&
      aliveRes.stdout.includes('0 incorrect transformations') &&
      aliveRes.stdout.includes('0 failed-to-prove transformations')
    ) {
      aliveSound = true;
      aliveVerdict = 'sound';
    } else if (
      aliveRes.stdout.includes("Transformation doesn't verify!") ||
      aliveRes.stdout.includes('ERROR: Value mismatch') ||
      aliveRes.stdout.includes('ERROR: Target is more poisonous') ||
      aliveRes.stdout.includes('ERROR: Target is more undefined')
    ) {
      aliveVerdict = 'counterexample_found';
    } else {
      aliveVerdict = `failed_or_timeout: ${(aliveRes.stdout || aliveRes.stderr).trim().slice(0, 120)}`;
    }
  } else {
    aliveVerdict = `metadata_mismatch(fn=${art.fn_name},affine=${affineOk},audit=${auditOk})`;
  }

  // 4. Native x86_64 execution via llc -O2 + clang -O2 on ALL 12 test vectors
  let nativeOk = false;
  let nativeErr = null;
  if (fnNameOk) {
    const llcRes = await runCmdAsync(`${LLVM21_BIN}/llc`, [
      '-O2',
      '-filetype=obj',
      candO3,
      '-o',
      objPath,
    ]);
    if (llcRes.status === 0) {
      const clangRes = await runCmdAsync(CLANG_BIN, [
        '-O2',
        refEntry.harnessC,
        objPath,
        '-o',
        binPath,
      ]);
      if (clangRes.status === 0) {
        const execRes = await runCmdAsync(binPath, [], { timeoutMs: 10_000 });
        if (execRes.status === 0) {
          nativeOk = true;
        } else {
          nativeErr = (execRes.stderr || `exit ${execRes.status}`).trim().slice(0, 160);
        }
      } else {
        nativeErr = clangRes.stderr.trim().slice(0, 160);
      }
    } else {
      nativeErr = llcRes.stderr.trim().slice(0, 160);
    }
  }

  const verified = affineOk && auditOk && fnNameOk && aliveSound && nativeOk;
  return {
    verify_ms: round2(performance.now() - t0),
    compiled_ok: true,
    lower_error: null,
    affine_ok: affineOk,
    llvm_audit_ok: auditOk,
    alive2_sound: aliveSound,
    alive2_verdict: aliveVerdict,
    native_12_of_12: nativeOk,
    native_error: nativeErr,
    verified,
    error_class: classifyVerifyError(null, affineOk && auditOk && fnNameOk, aliveSound, nativeOk),
  };
}

// ---------------------------------------------------------------------------
// Arm 1 & Arm 3 Shared Enumerator Call (`noble-gpu-lower crossover-search`)
// ---------------------------------------------------------------------------
async function runCrossoverSearch(task, { mode, budgetMs, prior = null }) {
  const req = {
    fn_name: task.fn_name,
    param_names: task.params,
    test_inputs: task.test_inputs,
    expected_outputs: task.expected_outputs,
    constants: SHARED_CONSTANTS,
    ops: SHARED_OPS,
    mode,
    budget_ms: budgetMs,
    max_nodes: SEARCH_MAX_NODES,
    max_depth: SEARCH_MAX_DEPTH,
    ...(prior ? { prior } : {}),
  };
  const t0 = performance.now();
  const res = await runCmdAsync(LOWER_BIN, ['crossover-search'], {
    input: JSON.stringify(req),
    timeoutMs: Math.max(15_000, budgetMs + 10_000),
  });
  const wallMs = performance.now() - t0;
  assert(
    res.status === 0,
    `crossover-search failed on ${task.id} (${mode}): ${res.stdout} ${res.stderr}`
  );
  const parsed = JSON.parse(res.stdout);
  assert(parsed.status === 'ok', `crossover-search error on ${task.id}: ${res.stdout}`);
  return { ...parsed, proc_wall_ms: round2(wallMs) };
}

// ---------------------------------------------------------------------------
// Arm 2: Live 1.5B RWKV-7 on GB10 with `SSA-MASK-01` + `force_ret_before_budget: true`
// ---------------------------------------------------------------------------
async function runArm2Task(session, task, tokenizer) {
  const fnHeader = `fn ${task.fn_name}(${task.params.map((p) => `${p}: i64`).join(', ')}) -> i64 {\n`;
  const prompt = `Language: noble-ssa/0\nSpecification: ${task.spec_english}\n${fnHeader}`;
  const promptIds = tokenizer.encodeText(prompt);
  const maxSteps = Math.max(12, Math.min(60, task.ref_op_count * 6 + 6));

  const stepperParams = task.params.map((p) => [p, 'i64']);
  const grammarVocab = [
    ...ARM2_TEMP_VARS,
    ...task.params,
    '=',
    ...STRAIGHT_LINE_OPS,
    ...SHARED_CONST_STRS,
    'ret',
    '<EOS>',
  ];

  const t0 = performance.now();
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);

  const grammarTokens = [];
  const bpeIds = [];
  let generatedBody = '';
  let gpuStepMs = 0;
  let hostStepperMs = 0;
  let totalMaskUs = 0;
  let overrides = 0;
  let completed = false;
  let forcedRetTriggered = false;
  const maxBpeSafety = 512;

  while (bpeIds.length < maxBpeSafety) {
    const stT0 = performance.now();
    const maskResp = runJsonSync(STEPPER_BIN, {
      mode: 'mask-ssa-batch',
      params: stepperParams,
      return_ty: 'i64',
      prefixes: [grammarTokens],
      vocab: grammarVocab,
      max_steps: maxSteps,
      force_ret_before_budget: true,
    });
    hostStepperMs += performance.now() - stT0;
    assert(
      maskResp.prefix_errors[0].error === null,
      `SSA-MASK-01 rejected prefix on ${task.id}: ${maskResp.prefix_errors[0].error}`
    );
    const phase = maskResp.phases[0];
    if (phase === 'Done') {
      completed = true;
      break;
    }
    const maskBools = maskResp.masks[0];
    const legalGrammar = grammarVocab.filter((_, idx) => maskBools[idx]);
    assert(legalGrammar.length > 0, `empty SSA-MASK-01 legal set on ${task.id}`);
    if (phase === 'ExpectStmtStart' && legalGrammar.length === 1 && legalGrammar[0] === 'ret') {
      forcedRetTriggered = true;
    }

    const trie = buildBpePrefixTrie(phase, legalGrammar, tokenizer);
    let node = trie;
    while (node.leaf === null) {
      assert(bpeIds.length < maxBpeSafety, `Arm 2 exceeded safety BPE cap on ${task.id}`);
      const allowedIds = Array.from(node.children.keys()).sort((a, b) => a - b);
      const stepResp = await session.send(
        `STEP_ALLOW ${allowedIds.length} ${allowedIds.join(' ')}`
      );
      assert(
        node.children.has(stepResp.chosen_id),
        `SSA-MASK-01 runner chose disallowed BPE id ${stepResp.chosen_id}`
      );
      bpeIds.push(stepResp.chosen_id);
      gpuStepMs += stepResp.step_ms;
      totalMaskUs += stepResp.mask_us;
      if (stepResp.mask_override) overrides += 1;
      node = node.children.get(stepResp.chosen_id);
    }
    grammarTokens.push(node.leaf.grammarToken);
    generatedBody += node.leaf.surface;
  }

  const wallMs = performance.now() - t0;
  assert(completed, `Arm 2 with force_ret_before_budget=true failed to terminate on ${task.id}`);
  assert(
    tokenizer.decodeIds(bpeIds) === generatedBody,
    `Arm 2 BPE decode mismatch on ${task.id}`
  );

  return {
    task_id: task.id,
    tier: task.tier,
    max_steps: maxSteps,
    prompt_bpe_tokens: promptIds.length,
    bpe_token_count: bpeIds.length,
    grammar_token_count: grammarTokens.length,
    completed_cleanly: completed,
    forced_ret_triggered: forcedRetTriggered,
    prefill_ms: round2(pre.prefill_ms),
    gpu_step_ms: round2(gpuStepMs),
    host_stepper_ms: round2(hostStepperMs),
    infer_ms: round2(wallMs),
    mask_overrides: overrides,
    avg_gpu_mask_us: round2(totalMaskUs / Math.max(1, bpeIds.length)),
    useful_code_tok_s: round2((bpeIds.length * 1000) / Math.max(1e-3, gpuStepMs)),
    ssa_source: `${fnHeader}${generatedBody}\n`,
  };
}

// ---------------------------------------------------------------------------
// Arm 3a: Live 1.5B RWKV-7 Pure Neural Prior Extraction on GB10
// Zero regex/heuristics! Single PREFILL of `Task: <spec_english>` + state-fork
// GPU logit probing over the 12 ops, 17 constants, and task variables.
// ---------------------------------------------------------------------------
function logitsToPriorCosts(keys, logits, minCost, maxCost) {
  assert(keys.length === logits.length, 'logits length mismatch');
  const maxLogit = Math.max(...logits);
  const exps = logits.map((z) => Math.exp(z - maxLogit));
  const sumExp = exps.reduce((a, b) => a + b, 0);
  const costs = {};
  const probs = {};
  for (let i = 0; i < keys.length; ++i) {
    const p = Math.max(1e-12, exps[i] / sumExp);
    probs[keys[i]] = round4(p);
    costs[keys[i]] = round4(clamp(-Math.log(p), minCost, maxCost));
  }
  return { costs, probs };
}

async function extractRwkvPriorOnGb10(session, task, tokenizer, probeMeta) {
  const promptIds = tokenizer.encodeText(`Task: ${task.spec_english}`);
  const varIds = task.params.map((p) => {
    const ids = tokenizer.encodeText(` ${p.slice(1)}`);
    assert(ids.length === 1, `expected single BPE token for param ${p}`);
    return ids[0];
  });

  const t0 = performance.now();
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);
  const sv = await session.send('SAVE_STATE');

  const opResp = await session.send(
    `FEED_LOGITS ${probeMeta.opSuffixIds.length} ${probeMeta.opSuffixIds.join(' ')} | ${probeMeta.opTokenIds.length} ${probeMeta.opTokenIds.join(' ')}`
  );

  const rs1 = await session.send('RESTORE_STATE');
  const constResp = await session.send(
    `FEED_LOGITS ${probeMeta.constSuffixIds.length} ${probeMeta.constSuffixIds.join(' ')} | ${probeMeta.constTokenIds.length} ${probeMeta.constTokenIds.join(' ')}`
  );

  const rs2 = await session.send('RESTORE_STATE');
  const varResp = await session.send(
    `FEED_LOGITS ${probeMeta.varSuffixIds.length} ${probeMeta.varSuffixIds.join(' ')} | ${varIds.length} ${varIds.join(' ')}`
  );

  const wallInferMs = performance.now() - t0;
  const gpuInferMs =
    pre.prefill_ms + sv.ms + opResp.ms + rs1.ms + constResp.ms + rs2.ms + varResp.ms;

  const opRes = logitsToPriorCosts(SHARED_OPS, opResp.logits, 0.1, 6.0);
  const constRes = logitsToPriorCosts(SHARED_CONST_STRS, constResp.logits, 0.1, 6.0);
  const varRes = logitsToPriorCosts(task.params, varResp.logits, 0.1, 6.0);

  return {
    prior: {
      op_costs: opRes.costs,
      const_costs: constRes.costs,
      var_costs: varRes.costs,
    },
    prompt_bpe_tokens: promptIds.length,
    gpu_infer_ms: round2(gpuInferMs),
    wall_infer_ms: round2(wallInferMs),
    top3_ops: Object.entries(opRes.probs)
      .sort((a, b) => b[1] - a[1])
      .slice(0, 3)
      .map(([k, v]) => `${k}:${v}`),
    top3_consts: Object.entries(constRes.probs)
      .sort((a, b) => b[1] - a[1])
      .slice(0, 3)
      .map(([k, v]) => `${k}:${v}`),
  };
}

// ---------------------------------------------------------------------------
// Arm 3b: Frontier Model (`underclass/gpt-6.2-astra`) Flat Symbol Prior via `omp`
// Strictly flat per-symbol weights ONLY (NO code generation, NO expression trees).
// ---------------------------------------------------------------------------
function buildFrontierPriorPrompt(task) {
  return [
    'Predict flat per-symbol relevance weights for a bottom-up enumerative program synthesizer.',
    'Do NOT write code, SSA, formulas, or expression trees.',
    'Output ONLY a single valid JSON object with keys "ops", "constants", and "vars". No markdown fences, no commentary.',
    '',
    `Specification: ${task.spec_english}`,
    `Parameters: ${JSON.stringify(task.params)}`,
    `Allowed ops: ${JSON.stringify(SHARED_OPS)}`,
    `Allowed constants: ${JSON.stringify(SHARED_CONST_STRS)}`,
    '',
    'For every symbol in ops, constants, and vars, assign a relevance weight in [0.01, 1.0] (1.0 = definitely needed, 0.01 = unlikely needed).',
  ].join('\n');
}

function extractJsonObject(text) {
  const cleaned = text
    .replace(/```json\s*/gi, '')
    .replace(/```\s*/g, '')
    .trim();
  const first = cleaned.indexOf('{');
  const last = cleaned.lastIndexOf('}');
  if (first < 0 || last <= first) {
    throw new Error(`no JSON object found in output: ${cleaned.slice(0, 200)}`);
  }
  return JSON.parse(cleaned.slice(first, last + 1));
}

function weightsToPrior(rawObj, taskParams) {
  const opsObj = rawObj.ops || rawObj.op_weights || {};
  const constsObj = rawObj.constants || rawObj.const_weights || {};
  const varsObj = rawObj.vars || rawObj.params || rawObj.var_weights || {};

  const toCost = (val) => {
    const num = typeof val === 'number' ? val : Number(val);
    const w = Number.isFinite(num) ? clamp(num, 0.01, 1.0) : 0.05;
    return round4(clamp(-Math.log(w), 0.05, 6.0));
  };

  const op_costs = {};
  for (const op of SHARED_OPS) op_costs[op] = toCost(opsObj[op]);

  const const_costs = {};
  for (const c of SHARED_CONST_STRS) const_costs[c] = toCost(constsObj[c]);

  const var_costs = {};
  for (const p of taskParams) {
    const v = varsObj[p] !== undefined ? varsObj[p] : varsObj[p.slice(1)];
    var_costs[p] = toCost(v);
  }
  return { op_costs, const_costs, var_costs };
}

async function fetchFrontierPrior(task) {
  const prompt = buildFrontierPriorPrompt(task);
  const t0 = performance.now();
  let lastErr = null;

  for (let attempt = 1; attempt <= 3; ++attempt) {
    const res = await runCmdAsync(
      'omp',
      [
        '-p',
        '--no-session',
        '--no-tools',
        '--no-lsp',
        '--thinking=low',
        `--model=${FRONTIER_MODEL}`,
        prompt,
      ],
      { input: '', timeoutMs: 90_000 }
    );
    if (res.status === 0) {
      try {
        const parsed = extractJsonObject(res.stdout);
        const prior = weightsToPrior(parsed, task.params);
        const inferMs = round2(performance.now() - t0);
        return {
          ok: true,
          attempts: attempt,
          infer_ms: inferMs,
          error: null,
          prior,
        };
      } catch (e) {
        lastErr = `parse error (attempt ${attempt}): ${e.message}`;
      }
    } else {
      lastErr = `omp exit=${res.status} (attempt ${attempt}): ${(res.stderr || res.stdout).trim().slice(0, 180)}`;
    }
  }

  // Honest fallback to uniform prior if all 3 attempts failed (never hides failures!)
  const uniformOp = Object.fromEntries(SHARED_OPS.map((o) => [o, 1.0]));
  const uniformConst = Object.fromEntries(SHARED_CONST_STRS.map((c) => [c, 1.0]));
  const uniformVar = Object.fromEntries(task.params.map((p) => [p, 1.0]));
  return {
    ok: false,
    attempts: 3,
    infer_ms: round2(performance.now() - t0),
    error: lastErr,
    prior: { op_costs: uniformOp, const_costs: uniformConst, var_costs: uniformVar },
  };
}

// ---------------------------------------------------------------------------
// Statistical Functions: Wilson 95% CI, Exact Two-Sided McNemar, Quantiles, PAR-2
// ---------------------------------------------------------------------------
function wilsonCI95(k, n) {
  if (n <= 0) return { lo: 0, hi: 0 };
  const z = 1.959963984540054;
  const z2 = z * z;
  const p = k / n;
  const denom = 1 + z2 / n;
  const center = (p + z2 / (2 * n)) / denom;
  const half = (z * Math.sqrt((p * (1 - p) + z2 / (4 * n)) / n)) / denom;
  return {
    lo: round4(Math.max(0, center - half)),
    hi: round4(Math.min(1, center + half)),
  };
}

const LOG_FACT_CACHE = [0];
function logFact(n) {
  while (LOG_FACT_CACHE.length <= n) {
    const k = LOG_FACT_CACHE.length;
    LOG_FACT_CACHE.push(LOG_FACT_CACHE[k - 1] + Math.log(k));
  }
  return LOG_FACT_CACHE[n];
}

function mcnemarExactTwoSided(aSolved, bSolved) {
  assert(aSolved.length === bSolved.length, 'McNemar arrays must match length');
  let b = 0; // A solved, B failed
  let c = 0; // A failed, B solved
  let bothSolved = 0;
  let bothFailed = 0;
  for (let i = 0; i < aSolved.length; ++i) {
    if (aSolved[i] && !bSolved[i]) b += 1;
    else if (!aSolved[i] && bSolved[i]) c += 1;
    else if (aSolved[i] && bSolved[i]) bothSolved += 1;
    else bothFailed += 1;
  }
  const m = b + c;
  let pValue = 1.0;
  if (m > 0) {
    const k = Math.min(b, c);
    const logHalfM = -m * Math.LN2;
    let tail = 0;
    for (let i = 0; i <= k; ++i) {
      const logPmf = logFact(m) - logFact(i) - logFact(m - i) + logHalfM;
      tail += Math.exp(logPmf);
    }
    pValue = Math.min(1.0, 2 * tail);
  }
  return {
    n: aSolved.length,
    both_solved: bothSolved,
    both_failed: bothFailed,
    b_only_arm_a: b,
    c_only_arm_b: c,
    discordant_total: m,
    exact_two_sided_p: Number(pValue.toPrecision(6)),
    significant_p05: pValue < 0.05,
  };
}

function median(arr) {
  if (arr.length === 0) return null;
  const s = [...arr].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid] : (s[mid - 1] + s[mid]) / 2;
}

function mean(arr) {
  if (arr.length === 0) return null;
  return arr.reduce((a, b) => a + b, 0) / arr.length;
}

function summarizeArmSlice(records, budgetMs = SEARCH_BUDGET_MS) {
  const n = records.length;
  const solvedRecs = records.filter((r) => r.verified);
  const k = solvedRecs.length;
  const ci = wilsonCI95(k, n);
  const par2Penalty = 2 * budgetMs;

  const compiledCount = records.filter((r) => r.verification?.compiled_ok).length;
  const aliveCount = records.filter((r) => r.verification?.alive2_sound).length;
  const nativeCount = records.filter((r) => r.verification?.native_12_of_12).length;
  const errorCounts = {};
  for (const r of records) {
    const ec = r.verification?.error_class || 'UNKNOWN';
    errorCounts[ec] = (errorCounts[ec] || 0) + 1;
  }

  const inferAll = records.map((r) => r.infer_ms || 0);
  const searchSolved = solvedRecs.map((r) => r.search_ms || 0);
  const verifySolved = solvedRecs.map((r) => r.verify_ms || 0);
  const totalSolved = solvedRecs.map((r) => r.total_ms || 0);
  const totalNoInferSolved = solvedRecs.map((r) => (r.search_ms || 0) + (r.verify_ms || 0));

  const par2Total = mean(records.map((r) => (r.verified ? r.total_ms : par2Penalty)));
  const par2Search = mean(records.map((r) => (r.verified ? r.search_ms || 0 : par2Penalty)));
  const par2SearchPlusVerify = mean(
    records.map((r) => (r.verified ? (r.search_ms || 0) + (r.verify_ms || 0) : par2Penalty))
  );

  const nodesAll = records.filter((r) => r.nodes_popped != null).map((r) => r.nodes_popped);
  const nodesSolved = solvedRecs.filter((r) => r.nodes_popped != null).map((r) => r.nodes_popped);

  const out = {
    tasks_total: n,
    verified_solved: k,
    verified_solve_rate: round4(k / Math.max(1, n)),
    verified_solve_pct: round2((k * 100) / Math.max(1, n)),
    wilson_95_ci: [ci.lo, ci.hi],
    compiled_ok_count: compiledCount,
    alive2_sound_count: aliveCount,
    native_12_of_12_count: nativeCount,
    error_class_counts: errorCounts,
    timing_ms: {
      infer_median_all: round2(median(inferAll)),
      infer_mean_all: round2(mean(inferAll)),
      search_median_solved: round2(median(searchSolved)),
      search_mean_solved: round2(mean(searchSolved)),
      verify_median_solved: round2(median(verifySolved)),
      total_median_solved: round2(median(totalSolved)),
      total_mean_solved: round2(mean(totalSolved)),
      search_plus_verify_median_solved: round2(median(totalNoInferSolved)),
      par2_total_ms: round2(par2Total),
      par2_search_ms: round2(par2Search),
      par2_search_plus_verify_ms: round2(par2SearchPlusVerify),
    },
    search_work: {
      median_nodes_popped_solved: round2(median(nodesSolved)),
      mean_nodes_popped_solved: round2(mean(nodesSolved)),
      median_nodes_popped_all: round2(median(nodesAll)),
    },
  };

  // Extra diagnostics for Arm 2 (forced ret)
  if (records.some((r) => r.completed_cleanly !== undefined)) {
    out.arm2_diagnostics = {
      clean_termination_count: records.filter((r) => r.completed_cleanly).length,
      forced_ret_triggered_count: records.filter((r) => r.forced_ret_triggered).length,
      natural_early_ret_count: records.filter((r) => r.completed_cleanly && !r.forced_ret_triggered)
        .length,
      mean_bpe_tokens: round2(mean(records.map((r) => r.bpe_token_count || 0))),
      mean_useful_tok_s: round2(mean(records.map((r) => r.useful_code_tok_s || 0))),
      total_mask_overrides: records.reduce((a, r) => a + (r.mask_overrides || 0), 0),
    };
  }

  return out;
}

function summarizeJointSpeedup(armXRecs, arm1Recs) {
  const byId1 = new Map(arm1Recs.map((r) => [r.task_id, r]));
  const jointNodes1 = [];
  const jointNodesX = [];
  const jointMs1 = [];
  const jointMsX = [];
  const perTaskNodeRatios = [];

  for (const rx of armXRecs) {
    const r1 = byId1.get(rx.task_id);
    if (rx.verified && r1 && r1.verified && rx.nodes_popped != null && r1.nodes_popped != null) {
      jointNodes1.push(r1.nodes_popped);
      jointNodesX.push(rx.nodes_popped);
      jointMs1.push(r1.search_ms);
      jointMsX.push(rx.search_ms);
      perTaskNodeRatios.push(r1.nodes_popped / Math.max(1, rx.nodes_popped));
    }
  }

  const total1 = jointNodes1.reduce((a, b) => a + b, 0);
  const totalX = jointNodesX.reduce((a, b) => a + b, 0);
  const med1 = median(jointNodes1);
  const medX = median(jointNodesX);
  const medMs1 = median(jointMs1);
  const medMsX = median(jointMsX);

  return {
    jointly_solved_count: jointNodes1.length,
    arm1_median_nodes_popped: round2(med1),
    armx_median_nodes_popped: round2(medX),
    median_of_ratios_nodes_speedup: round4(median(perTaskNodeRatios)),
    ratio_of_medians_nodes_speedup:
      med1 !== null && medX !== null && medX > 0 ? round4(med1 / medX) : null,
    total_nodes_speedup_ratio: totalX > 0 ? round4(total1 / totalX) : null,
    arm1_median_search_ms: round2(medMs1),
    armx_median_search_ms: round2(medMsX),
    ratio_of_medians_search_ms_speedup:
      medMs1 !== null && medMsX !== null && medMsX > 0 ? round4(medMs1 / medMsX) : null,
  };
}

// ---------------------------------------------------------------------------
// Immutable Provenance Collection
// ---------------------------------------------------------------------------
function sha256File(filePath) {
  const buf = fs.readFileSync(filePath);
  return {
    sha256: crypto.createHash('sha256').update(buf).digest('hex'),
    bytes: buf.length,
  };
}

function versionLine(cmd, args) {
  const r = runCmdSync(cmd, args);
  const lines = (r.stdout || r.stderr || '')
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean);
  return lines.find((l) => /version/i.test(l)) || lines[0] || 'unknown';
}

function collectProvenance(corpusSha256, localTokPath, emitJson, ready) {
  const tokDigest = sha256File(localTokPath);
  const lowerDigest = sha256File(LOWER_BIN);
  const stepperDigest = sha256File(STEPPER_BIN);
  const gitRev = versionLine('git', ['-C', WORKSPACE, 'rev-parse', 'HEAD']);

  const remoteScript = `python3 -c '
import hashlib, json, os, struct
p = "${MODEL_DIR}/model.safetensors"
st = os.stat(p)
with open(p, "rb") as f:
    hdr_len = struct.unpack("<Q", f.read(8))[0]
    hdr_bytes = f.read(hdr_len)
hdr_sha = hashlib.sha256(hdr_bytes).hexdigest()
h = hashlib.sha256()
with open(p, "rb") as f:
    for chunk in iter(lambda: f.read(8 * 1024 * 1024), b""):
        h.update(chunk)
print(json.dumps({"bytes": st.st_size, "header_bytes": hdr_len, "header_sha256": hdr_sha, "full_sha256": h.hexdigest()}))
'`;
  const remoteModelRes = runCmdSync('ssh', [SPARK_HOST, remoteScript]);
  assert(
    remoteModelRes.status === 0,
    `failed collecting remote model provenance: ${remoteModelRes.stderr}`
  );
  const modelDigest = JSON.parse(remoteModelRes.stdout.trim());
  const sparkGccVer = versionLine('ssh', [SPARK_HOST, `${SPARK_GCC} --version`]);

  return {
    recorded_at_utc: new Date().toISOString(),
    git_commit: gitRev,
    corpus_path: 'verification/gpu-lower/crossover-corpus-100.json',
    corpus_sha256: corpusSha256,
    host_cpu: os.cpus()[0]?.model || 'unknown',
    host_cpus: os.cpus().length,
    host_arch: `${os.platform()}-${os.arch()}`,
    gpu_host: SPARK_HOST,
    gpu_device: ready.device,
    model_dir: MODEL_DIR,
    model_name: emitJson.model_name,
    frontier_model: FRONTIER_MODEL,
    ptx_blake3: emitJson.ptx_blake3,
    tokenizer_json: tokDigest,
    model_safetensors: modelDigest,
    tools: {
      noble_gpu_lower: { path: LOWER_BIN, ...lowerDigest },
      noble_stepper: { path: STEPPER_BIN, ...stepperDigest },
      llvm_opt: versionLine(`${LLVM21_BIN}/opt`, ['--version']),
      llvm_llc: versionLine(`${LLVM21_BIN}/llc`, ['--version']),
      clang: versionLine(CLANG_BIN, ['--version']),
      alive_tv: `${path.basename(path.dirname(path.dirname(ALIVE2_BIN)))} (${versionLine(ALIVE2_BIN, ['--version'])})`,
      spark_gcc: sparkGccVer,
      omp: versionLine('omp', ['--version']),
    },
  };
}

// ---------------------------------------------------------------------------
// Quick-Smoke Mode (10 tasks = 2/tier, local only, <5s for CI sanity)
// ---------------------------------------------------------------------------
async function runQuickSmoke(corpus, corpusSha256) {
  const tStart = performance.now();
  const smokeTasks = [];
  for (let tier = 1; tier <= 5; ++tier) {
    smokeTasks.push(...corpus.tasks.filter((t) => t.tier === tier).slice(0, 2));
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw43_smoke_'));
  try {
    console.log(
      `=== GPU-HW-43C --quick-smoke (10 tasks = 2/tier, corpus_sha256=${corpusSha256.slice(0, 16)}...) ===`
    );
    const refCache = await prepareReferenceCache(smokeTasks, tmpDir);

    // Run Arm 1 (unguided, 250ms budget for fast CI smoke) + Arm 3 synthetic-prior sanity check
    const arm1 = await mapPool(smokeTasks, SEARCH_CONCURRENCY, async (task) => {
      const s = await runCrossoverSearch(task, { mode: 'unguided', budgetMs: 250 });
      const ver = await verifyCandidate(
        tmpDir,
        `smoke_a1_${task.id}`,
        task,
        refCache.get(task.id),
        s.solved ? s.ssa_source : null
      );
      return {
        task_id: task.id,
        tier: task.tier,
        verified: ver.verified,
        search_ms: round2(s.elapsed_ms),
        verify_ms: ver.verify_ms,
        total_ms: round2(s.elapsed_ms + ver.verify_ms),
        nodes_popped: s.nodes_popped,
        verification: ver,
      };
    });

    // Synthetic neutral prior sanity test (uniform costs 1.0 + slightly favoring add/sub/mul)
    const synPrior = {
      op_costs: Object.fromEntries(
        SHARED_OPS.map((op) => [op, ['i64.add', 'i64.sub', 'i64.mul'].includes(op) ? 0.5 : 2.0])
      ),
      const_costs: Object.fromEntries(SHARED_CONST_STRS.map((c) => [c, 1.0])),
      var_costs: { '%a': 0.5, '%b': 0.5, '%c': 0.5, '%d': 0.5, '%x': 0.5, '%y': 0.5, '%z': 0.5, '%w': 0.5 },
    };
    const arm3Syn = await mapPool(smokeTasks, SEARCH_CONCURRENCY, async (task) => {
      const s = await runCrossoverSearch(task, {
        mode: 'prior_guided',
        budgetMs: 250,
        prior: synPrior,
      });
      const ver = await verifyCandidate(
        tmpDir,
        `smoke_a3_${task.id}`,
        task,
        refCache.get(task.id),
        s.solved ? s.ssa_source : null
      );
      return {
        task_id: task.id,
        tier: task.tier,
        verified: ver.verified,
        search_ms: round2(s.elapsed_ms),
        verify_ms: ver.verify_ms,
        total_ms: round2(s.elapsed_ms + ver.verify_ms),
        nodes_popped: s.nodes_popped,
        verification: ver,
      };
    });

    // Verify forced-ret stepper works cleanly on a T1 and T5 task
    for (const sample of [smokeTasks[0], smokeTasks[smokeTasks.length - 1]]) {
      const resp = runJsonSync(STEPPER_BIN, {
        mode: 'mask-ssa-batch',
        params: sample.params.map((p) => [p, 'i64']),
        return_ty: 'i64',
        prefixes: [[]],
        vocab: [...ARM2_TEMP_VARS, ...sample.params, '=', ...STRAIGHT_LINE_OPS, ...SHARED_CONST_STRS, 'ret', '<EOS>'],
        max_steps: Math.max(12, Math.min(60, sample.ref_op_count * 6 + 6)),
        force_ret_before_budget: true,
      });
      assert(resp.prefix_errors[0].error === null, `stepper smoke failed on ${sample.id}`);
    }

    const s1 = summarizeArmSlice(arm1, 250);
    const s3 = summarizeArmSlice(arm3Syn, 250);
    assert(s1.verified_solved >= 2, `expected >= 2 smoke tasks solved by Arm 1, got ${s1.verified_solved}`);
    assert(s3.verified_solved >= 2, `expected >= 2 smoke tasks solved by Arm 3 smoke, got ${s3.verified_solved}`);
    const elapsedSec = ((performance.now() - tStart) / 1000).toFixed(2);
    console.log(
      `  PASS --quick-smoke in ${elapsedSec}s | arm1=${s1.verified_solved}/10 | arm3_smoke=${s3.verified_solved}/10`
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

// ---------------------------------------------------------------------------
// Main: Full 100-Task 4-Arm Live Experiment
// ---------------------------------------------------------------------------
async function main() {
  const tGlobalStart = performance.now();
  assert(fs.existsSync(CORPUS_PATH), `corpus not found: ${CORPUS_PATH}`);
  assert(fs.existsSync(LOWER_BIN), `noble-gpu-lower not found: ${LOWER_BIN}`);
  assert(fs.existsSync(STEPPER_BIN), `noble-stepper not found: ${STEPPER_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `opt not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `llc not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(CLANG_BIN), `clang not found: ${CLANG_BIN}`);
  assert(fs.existsSync(ALIVE2_BIN), `alive-tv not found: ${ALIVE2_BIN}`);

  const corpusBytes = fs.readFileSync(CORPUS_PATH);
  const corpusSha256 = crypto.createHash('sha256').update(corpusBytes).digest('hex');
  assert(
    corpusSha256 === EXPECTED_CORPUS_SHA256,
    `corpus_sha256 mismatch: got ${corpusSha256}, expected ${EXPECTED_CORPUS_SHA256}`
  );
  const corpus = JSON.parse(corpusBytes.toString('utf8'));
  assert(corpus.tasks.length === 100, `expected 100 tasks, got ${corpus.tasks.length}`);
  assert(
    JSON.stringify(corpus.grammar.ops) === JSON.stringify(SHARED_OPS),
    'corpus ops mismatch'
  );
  assert(
    JSON.stringify(corpus.grammar.constants) === JSON.stringify(SHARED_CONSTANTS),
    'corpus constants mismatch'
  );

  if (QUICK_SMOKE) {
    await runQuickSmoke(corpus, corpusSha256);
    return;
  }

  const tasks = corpus.tasks;
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw43_live_'));
  let session = null;

  try {
    console.log(
      '=== GPU-HW-43C: Live Pre-Registered 100-Task 4-Arm Enumeration Crossover Experiment ==='
    );
    console.log(`  Corpus SHA-256: ${corpusSha256} (100 tasks = 20 x 5 tiers)`);

    // 1. Cache ref.o3.ll and native test harnesses once for all 100 tasks
    const verifyDir = path.join(tmpDir, 'verify');
    fs.mkdirSync(verifyDir, { recursive: true });
    const tRef0 = performance.now();
    const refCache = await prepareReferenceCache(tasks, verifyDir);
    console.log(
      `  [1/7] Cached 100 reference ref.o3.ll + native harnesses in ${((performance.now() - tRef0) / 1000).toFixed(1)}s`
    );

    // 2. Arm 1: Unguided Enumeration (uncontended CPU, concurrency 4)
    const tA1 = performance.now();
    const arm1Records = await mapPool(tasks, SEARCH_CONCURRENCY, async (task) => {
      const s = await runCrossoverSearch(task, {
        mode: 'unguided',
        budgetMs: SEARCH_BUDGET_MS,
      });
      const ver = await verifyCandidate(
        verifyDir,
        `a1_${task.id}`,
        task,
        refCache.get(task.id),
        s.solved ? s.ssa_source : null
      );
      return {
        task_id: task.id,
        tier: task.tier,
        ref_op_count: task.ref_op_count,
        ref_depth: task.ref_depth,
        search_solved: s.solved,
        timeout: s.timeout,
        max_nodes_hit: s.max_nodes_hit,
        infer_ms: 0,
        search_ms: round2(s.elapsed_ms),
        verify_ms: ver.verify_ms,
        total_ms: round2(s.elapsed_ms + ver.verify_ms),
        nodes_popped: s.nodes_popped,
        nodes_generated: s.nodes_generated,
        oe_pruned: s.oe_pruned,
        bank_size: s.bank_size,
        ast_size: s.ast_size,
        depth: s.depth,
        verified: ver.verified,
        verification: ver,
        ssa_source: s.solved ? s.ssa_source : null,
      };
    });
    const arm1Solved = arm1Records.filter((r) => r.verified).length;
    console.log(
      `  [2/7] Arm 1 (unguided_enum) done in ${((performance.now() - tA1) / 1000).toFixed(1)}s: ${arm1Solved}/100 verified`
    );

    // 3. Emit Noble PTX 8.0 + build extended GB10 runner on spark-e442:/tmp/noble_hw43_crossover
    const emitDir = path.join(tmpDir, 'emit');
    const emitRes = runCmdSync(LOWER_BIN, ['emit-rwkv7-constrained', '--out-dir', emitDir]);
    assert(emitRes.status === 0, `emit-rwkv7-constrained failed: ${emitRes.stderr}`);
    const emitJson = JSON.parse(emitRes.stdout);

    const baseRunnerC = fs.readFileSync(emitJson.runner_c_path, 'utf8');
    const extRunnerCPath = path.join(emitDir, 'rwkv7_crossover_runner.c');
    fs.writeFileSync(extRunnerCPath, buildExtendedRunnerC(baseRunnerC));

    assert(
      runCmdSync('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0,
      `ssh mkdir ${REMOTE_DIR} failed`
    );
    assert(
      runCmdSync('scp', [
        '-q',
        emitJson.ptx_path,
        extRunnerCPath,
        `${SPARK_HOST}:${REMOTE_DIR}/`,
      ]).status === 0,
      'scp to spark-e442 failed'
    );
    const compileRes = runCmdSync('ssh', [
      SPARK_HOST,
      `${SPARK_GCC} -O3 ${REMOTE_DIR}/rwkv7_crossover_runner.c -lm -ldl -o ${REMOTE_DIR}/rwkv7_crossover_runner`,
    ]);
    assert(
      compileRes.status === 0,
      `gcc compile on spark-e442 failed:\n${compileRes.stdout}\n${compileRes.stderr}`
    );

    const localTokPath = path.join(tmpDir, 'tokenizer.json');
    assert(
      runCmdSync('scp', ['-q', `${SPARK_HOST}:${MODEL_DIR}/tokenizer.json`, localTokPath])
        .status === 0,
      'scp tokenizer.json failed'
    );
    const tokenizer = loadTokenizer(localTokPath);
    assert(tokenizer.vocabSize === VOCAB_SIZE, `expected ${VOCAB_SIZE} vocab`);

    // Launch ONE persistent GB10 runner session for both Arm 2 and Arm 3a
    const child = spawn(
      'ssh',
      [
        '-T',
        SPARK_HOST,
        `${REMOTE_DIR}/rwkv7_crossover_runner ${REMOTE_DIR}/rwkv7_constrained_noble.ptx ${MODEL_DIR}/model.safetensors`,
      ],
      { stdio: ['pipe', 'pipe', 'pipe'] }
    );
    session = new Gb10RunnerSession(child);
    const ready = await session.nextJson();
    assert(ready.event === 'ready', `bad ready event: ${JSON.stringify(ready)}`);
    const selftest = await session.send('SELFTEST_MASK');
    assert(selftest.passed === true, `SELFTEST_MASK failed: ${JSON.stringify(selftest)}`);
    console.log(
      `  [3/7] Live ${ready.device}: loaded ${(ready.weights_bytes / 1e9).toFixed(2)} GB BF16 in ${ready.load_ms}ms | SELFTEST_MASK PASS`
    );

    // Precompute Arm 3a single-token / distinct-first-token probe IDs
    const opTokenIds = SHARED_OPS.map((op) => {
      const ids = tokenizer.encodeText(OP_PROBE_SYMBOLS[op]);
      assert(ids.length === 1, `op symbol ${OP_PROBE_SYMBOLS[op]} not single token`);
      return ids[0];
    });
    const constTokenIds = SHARED_CONST_STRS.map((c) => {
      const ids = tokenizer.encodeText(` ${c}`);
      assert(ids.length >= 1, `const ${c} empty tokenization`);
      return ids[0];
    });
    assert(new Set(opTokenIds).size === SHARED_OPS.length, 'duplicate op probe token IDs');
    assert(
      new Set(constTokenIds).size === SHARED_CONST_STRS.length,
      'duplicate const first-token IDs'
    );
    const probeMeta = {
      opSuffixIds: tokenizer.encodeText('\nOperations:'),
      constSuffixIds: tokenizer.encodeText('\nConstants:'),
      varSuffixIds: tokenizer.encodeText('\nVariables:'),
      opTokenIds,
      constTokenIds,
    };

    // 4. Run GB10 tasks (Arm 2 + Arm 3a prior extraction) IN PARALLEL with Arm 3b API prior fetch!
    //    (Network-bound `omp` calls on aspen3 do not touch spark-e442 GB10 and do not overlap with CPU search!)
    console.log(
      `  [4/7] Running GB10 (Arm 2 forced-ret + Arm 3a pure neural priors) in parallel with Arm 3b (${FRONTIER_MODEL}, concurrency=${OMP_CONCURRENCY})...`
    );
    const tNetGpu0 = performance.now();

    const frontierPriorPromise = (async () => {
      const tF0 = performance.now();
      let done = 0;
      const priors = await mapPool(tasks, OMP_CONCURRENCY, async (task) => {
        const res = await fetchFrontierPrior(task);
        done += 1;
        if (done % 25 === 0 || done === tasks.length) {
          console.log(
            `        [Arm 3b priors] ${done}/100 fetched (${((performance.now() - tF0) / 1000).toFixed(1)}s)`
          );
        }
        return { task_id: task.id, ...res };
      });
      return priors;
    })();

    const gb10Promise = (async () => {
      const arm2Gen = [];
      const arm3aPriors = [];
      const tG0 = performance.now();
      for (let i = 0; i < tasks.length; ++i) {
        const task = tasks[i];
        const a2 = await runArm2Task(session, task, tokenizer);
        arm2Gen.push(a2);
        const a3p = await extractRwkvPriorOnGb10(session, task, tokenizer, probeMeta);
        arm3aPriors.push({ task_id: task.id, ...a3p });
        if ((i + 1) % 20 === 0 || i + 1 === tasks.length) {
          console.log(
            `        [GB10 Arm 2 + Arm 3a priors] ${i + 1}/100 done (${((performance.now() - tG0) / 1000).toFixed(1)}s)`
          );
        }
      }
      return { arm2Gen, arm3aPriors };
    })();

    const [frontierPriors, { arm2Gen, arm3aPriors }] = await Promise.all([
      frontierPriorPromise,
      gb10Promise,
    ]);

    await session.close();
    session = null;
    console.log(
      `        GB10 + Frontier prior extraction finished in ${((performance.now() - tNetGpu0) / 1000).toFixed(1)}s`
    );

    // 5. Verify all 100 Arm 2 candidates identically (lower -> opt -O3 -> Alive2 -> native 12/12)
    const tA2V = performance.now();
    const arm2Records = await mapPool(tasks, VERIFY_CONCURRENCY, async (task, idx) => {
      const g = arm2Gen[idx];
      const ver = await verifyCandidate(
        verifyDir,
        `a2_${task.id}`,
        task,
        refCache.get(task.id),
        g.ssa_source
      );
      return {
        ...g,
        ref_op_count: task.ref_op_count,
        ref_depth: task.ref_depth,
        search_ms: 0,
        verify_ms: ver.verify_ms,
        total_ms: round2(g.infer_ms + ver.verify_ms),
        nodes_popped: null,
        verified: ver.verified,
        verification: ver,
      };
    });
    const arm2Compiled = arm2Records.filter((r) => r.verification.compiled_ok).length;
    const arm2Verified = arm2Records.filter((r) => r.verified).length;
    console.log(
      `  [5/7] Arm 2 (masked_rwkv_1b5_forced_ret) verified in ${((performance.now() - tA2V) / 1000).toFixed(1)}s: compile=${arm2Compiled}/100, verified=${arm2Verified}/100`
    );

    // 6. Arm 3a: Prior-guided search with live 1.5B RWKV-7 prior, charging exact GB10 infer_ms out of 2000ms!
    const tA3a = performance.now();
    const arm3aRecords = await mapPool(tasks, SEARCH_CONCURRENCY, async (task, idx) => {
      const pInfo = arm3aPriors[idx];
      const chargedInferMs = pInfo.gpu_infer_ms;
      const searchBudgetMs = Math.max(50, Math.round(SEARCH_BUDGET_MS - chargedInferMs));
      const s = await runCrossoverSearch(task, {
        mode: 'prior_guided',
        budgetMs: searchBudgetMs,
        prior: pInfo.prior,
      });
      const ver = await verifyCandidate(
        verifyDir,
        `a3a_${task.id}`,
        task,
        refCache.get(task.id),
        s.solved ? s.ssa_source : null
      );
      return {
        task_id: task.id,
        tier: task.tier,
        ref_op_count: task.ref_op_count,
        ref_depth: task.ref_depth,
        search_solved: s.solved,
        timeout: s.timeout,
        max_nodes_hit: s.max_nodes_hit,
        charged_budget_ms: searchBudgetMs,
        infer_ms: chargedInferMs,
        infer_wall_ms: pInfo.wall_infer_ms,
        search_ms: round2(s.elapsed_ms),
        verify_ms: ver.verify_ms,
        total_ms: round2(chargedInferMs + s.elapsed_ms + ver.verify_ms),
        nodes_popped: s.nodes_popped,
        nodes_generated: s.nodes_generated,
        oe_pruned: s.oe_pruned,
        bank_size: s.bank_size,
        ast_size: s.ast_size,
        depth: s.depth,
        top3_ops: pInfo.top3_ops,
        top3_consts: pInfo.top3_consts,
        verified: ver.verified,
        verification: ver,
        ssa_source: s.solved ? s.ssa_source : null,
      };
    });
    const arm3aVerified = arm3aRecords.filter((r) => r.verified).length;
    console.log(
      `  [6/7] Arm 3a (rwkv_1b5_prior_guided_enum) done in ${((performance.now() - tA3a) / 1000).toFixed(1)}s: ${arm3aVerified}/100 verified`
    );

    // 7. Arm 3b: Prior-guided search with frontier model flat symbol prior (budget_ms = 2000)
    const tA3b = performance.now();
    const arm3bRecords = await mapPool(tasks, SEARCH_CONCURRENCY, async (task, idx) => {
      const pInfo = frontierPriors[idx];
      const s = await runCrossoverSearch(task, {
        mode: 'prior_guided',
        budgetMs: SEARCH_BUDGET_MS,
        prior: pInfo.prior,
      });
      const ver = await verifyCandidate(
        verifyDir,
        `a3b_${task.id}`,
        task,
        refCache.get(task.id),
        s.solved ? s.ssa_source : null
      );
      return {
        task_id: task.id,
        tier: task.tier,
        ref_op_count: task.ref_op_count,
        ref_depth: task.ref_depth,
        prior_fetch_ok: pInfo.ok,
        prior_fetch_attempts: pInfo.attempts,
        prior_fetch_error: pInfo.error,
        search_solved: s.solved,
        timeout: s.timeout,
        max_nodes_hit: s.max_nodes_hit,
        infer_ms: pInfo.infer_ms,
        search_ms: round2(s.elapsed_ms),
        verify_ms: ver.verify_ms,
        total_ms: round2(s.elapsed_ms + ver.verify_ms),
        total_ms_with_infer: round2(pInfo.infer_ms + s.elapsed_ms + ver.verify_ms),
        nodes_popped: s.nodes_popped,
        nodes_generated: s.nodes_generated,
        oe_pruned: s.oe_pruned,
        bank_size: s.bank_size,
        ast_size: s.ast_size,
        depth: s.depth,
        verified: ver.verified,
        verification: ver,
        ssa_source: s.solved ? s.ssa_source : null,
      };
    });
    const arm3bVerified = arm3bRecords.filter((r) => r.verified).length;
    console.log(
      `  [7/7] Arm 3b (frontier_prior_guided_enum) done in ${((performance.now() - tA3b) / 1000).toFixed(1)}s: ${arm3bVerified}/100 verified`
    );

    // Structural sanity invariant: Arm 2 with force_ret_before_budget=true MUST compile 100% cleanly!
    assert(
      arm2Compiled === 100,
      `Arm 2 forced-ret invariant violated: expected 100/100 compile, got ${arm2Compiled}/100`
    );

    // -----------------------------------------------------------------------
    // Aggregate Statistics: Per-Tier & Overall, Wilson CI, Exact McNemar, Speedup
    // -----------------------------------------------------------------------
    const armsMap = {
      arm1_unguided_enum: arm1Records,
      arm2_masked_rwkv_1b5_forced_ret: arm2Records,
      arm3a_rwkv_1b5_prior_guided_enum: arm3aRecords,
      arm3b_frontier_prior_guided_enum: arm3bRecords,
    };

    const overall = {};
    const perTier = {};
    for (const [armName, recs] of Object.entries(armsMap)) {
      overall[armName] = summarizeArmSlice(recs, SEARCH_BUDGET_MS);
      if (armName === 'arm3b_frontier_prior_guided_enum') {
        const solved3b = recs.filter((r) => r.verified);
        overall[armName].timing_ms.total_with_infer_median_solved = round2(
          median(solved3b.map((r) => r.total_ms_with_infer))
        );
        overall[armName].timing_ms.total_with_infer_mean_solved = round2(
          mean(solved3b.map((r) => r.total_ms_with_infer))
        );
        overall[armName].prior_fetch_ok_count = recs.filter((r) => r.prior_fetch_ok).length;
      }
      perTier[armName] = {};
      for (let tier = 1; tier <= 5; ++tier) {
        const tRecs = recs.filter((r) => r.tier === tier);
        perTier[armName][`T${tier}`] = summarizeArmSlice(tRecs, SEARCH_BUDGET_MS);
        if (armName === 'arm3b_frontier_prior_guided_enum') {
          const solved3b = tRecs.filter((r) => r.verified);
          perTier[armName][`T${tier}`].timing_ms.total_with_infer_median_solved = round2(
            median(solved3b.map((r) => r.total_ms_with_infer))
          );
        }
      }
    }

    const mcnemarOverall = {
      arm3a_vs_arm1: mcnemarExactTwoSided(
        arm3aRecords.map((r) => r.verified),
        arm1Records.map((r) => r.verified)
      ),
      arm3b_vs_arm1: mcnemarExactTwoSided(
        arm3bRecords.map((r) => r.verified),
        arm1Records.map((r) => r.verified)
      ),
      arm2_vs_arm1: mcnemarExactTwoSided(
        arm2Records.map((r) => r.verified),
        arm1Records.map((r) => r.verified)
      ),
      arm3b_vs_arm3a: mcnemarExactTwoSided(
        arm3bRecords.map((r) => r.verified),
        arm3aRecords.map((r) => r.verified)
      ),
    };

    const mcnemarByTier = {};
    for (let tier = 1; tier <= 5; ++tier) {
      const f = (arr) => arr.filter((r) => r.tier === tier).map((r) => r.verified);
      mcnemarByTier[`T${tier}`] = {
        arm3a_vs_arm1: mcnemarExactTwoSided(f(arm3aRecords), f(arm1Records)),
        arm3b_vs_arm1: mcnemarExactTwoSided(f(arm3bRecords), f(arm1Records)),
        arm2_vs_arm1: mcnemarExactTwoSided(f(arm2Records), f(arm1Records)),
      };
    }

    const jointSpeedup = {
      arm3a_vs_arm1: summarizeJointSpeedup(arm3aRecords, arm1Records),
      arm3b_vs_arm1: summarizeJointSpeedup(arm3bRecords, arm1Records),
    };

    // Determine exact Arm 1 timeout cliff tier & crossover verdict
    const tierRates = {};
    for (let tier = 1; tier <= 5; ++tier) {
      const k = `T${tier}`;
      tierRates[k] = {
        arm1_unguided: perTier.arm1_unguided_enum[k].verified_solved,
        arm2_rwkv_forced_ret: perTier.arm2_masked_rwkv_1b5_forced_ret[k].verified_solved,
        arm3a_rwkv_prior: perTier.arm3a_rwkv_1b5_prior_guided_enum[k].verified_solved,
        arm3b_frontier_prior: perTier.arm3b_frontier_prior_guided_enum[k].verified_solved,
      };
    }
    let cliffTier = null;
    for (let tier = 1; tier <= 5; ++tier) {
      if (tierRates[`T${tier}`].arm1_unguided < 10) {
        cliffTier = `T${tier}`;
        break;
      }
    }
    const arm3aGain = arm3aVerified - arm1Solved;
    const arm3bGain = arm3bVerified - arm1Solved;
    const crossoverSummary = {
      arm1_timeout_cliff_tier: cliffTier || 'none_below_50pct',
      per_tier_verified_out_of_20: tierRates,
      overall_verified_out_of_100: {
        arm1_unguided_enum: arm1Solved,
        arm2_masked_rwkv_1b5_forced_ret: arm2Verified,
        arm3a_rwkv_1b5_prior_guided_enum: arm3aVerified,
        arm3b_frontier_prior_guided_enum: arm3bVerified,
      },
      arm3a_delta_vs_arm1: arm3aGain,
      arm3a_pushes_crossover_wall:
        arm3aGain > 0 && mcnemarOverall.arm3a_vs_arm1.significant_p05,
      arm3b_delta_vs_arm1: arm3bGain,
      arm3b_pushes_crossover_wall:
        arm3bGain > 0 && mcnemarOverall.arm3b_vs_arm1.significant_p05,
      verdict_note:
        `Arm 1 (unguided_enum) solves ${arm1Solved}/100 and hits its <50% timeout cliff at ${cliffTier || 'none'}. ` +
        `Arm 2 (masked_rwkv_1b5_forced_ret) achieves ${arm2Compiled}/100 clean compilation (${arm2Records.filter((r) => r.forced_ret_triggered).length}/100 via forced ret) and ${arm2Verified}/100 verified semantic equivalence. ` +
        `Arm 3a (local 1.5B RWKV-7 pure neural prior, charging exact GB10 infer_ms) solves ${arm3aVerified}/100 (delta=${arm3aGain >= 0 ? '+' : ''}${arm3aGain}, McNemar p=${mcnemarOverall.arm3a_vs_arm1.exact_two_sided_p}, joint nodes speedup=${jointSpeedup.arm3a_vs_arm1.median_of_ratios_nodes_speedup}x). ` +
        `Arm 3b (${FRONTIER_MODEL} flat symbol prior) solves ${arm3bVerified}/100 (delta=${arm3bGain >= 0 ? '+' : ''}${arm3bGain}, McNemar p=${mcnemarOverall.arm3b_vs_arm1.exact_two_sided_p}, joint nodes speedup=${jointSpeedup.arm3b_vs_arm1.median_of_ratios_nodes_speedup}x).`,
    };

    const provenance = collectProvenance(corpusSha256, localTokPath, emitJson, ready);

    const receipt = {
      schema: 'noble-hw43-crossover-100/v1',
      status: 'complete',
      total_experiment_wall_s: round2((performance.now() - tGlobalStart) / 1000),
      provenance,
      selftest_mask: selftest,
      methodology: {
        corpus_frozen_sha256: corpusSha256,
        shared_grammar_ops: SHARED_OPS,
        shared_constant_pool: SHARED_CONSTANTS,
        shared_search_budget_ms: SEARCH_BUDGET_MS,
        shared_max_nodes: SEARCH_MAX_NODES,
        shared_max_depth: SEARCH_MAX_DEPTH,
        arm1_protocol:
          'noble-gpu-lower crossover-search mode=unguided (uniform cost 1.0), full 12-op grammar & 17-constant pool, concurrency=4 on aspen3.',
        arm2_protocol:
          'Live 1.5B RWKV-7 (RWKV7-G1j-1.5B-20260831) on NVIDIA GB10 with SSA-MASK-01 (noble-stepper mask-ssa-batch) and force_ret_before_budget=true; max_steps=clamp(ref_op_count*6+6, 12, 60). Straight-line 11-op SSA stepper (no structured `if` blocks in SsaPrefixStepper); pure mathematical spec_english prompt with zero hints.',
        arm3a_protocol:
          'EXACT SAME live 1.5B RWKV-7 on GB10 computing pure neural prior via single PREFILL of `Task: <spec_english>` + GPU state-fork logit probing (`\\nOperations:`, `\\nConstants:`, `\\nVariables:`). Softmax over each fixed symbol group -> -log(p) clamped to [0.1, 6.0]. Exact GB10 GPU inference latency charged out of 2000ms budget (`search_budget_ms = max(50, 2000 - infer_ms)`). Zero regex or heuristic peeking.',
        arm3b_protocol:
          `Flat per-symbol relevance weights in [0.01, 1.0] from ${FRONTIER_MODEL} via omp (--no-session --no-tools --no-lsp --thinking=low, concurrency=8), NO code generation and NO expression trees. Weights converted to -log(w) clamped to [0.05, 6.0] and passed to the exact same crossover-search (budget_ms=2000). Both pure search_ms and total_ms_with_infer are reported.`,
        verification_protocol:
          'Identical across all 4 arms: noble-gpu-lower (lower-noble-ssa) -> LLVM 21 opt -passes=default<O3> on both ref & cand -> Alive2 v21.0 (--disable-poison-input --disable-undef-input ref.o3.ll cand.o3.ll, requiring 0 incorrect and 0 failed-to-prove) -> LLVM 21 llc -O2 + Clang 21 -O2 native x86_64 execution matching all 12 test vectors bit-exact.',
      },
      evidence_classification: {
        proved: [
          'Alive2 v21.0 exact semantic equivalence (--disable-poison-input --disable-undef-input) between O3-optimized reference and O3-optimized candidate IR for every verified solution across all 4 arms',
          'Static affine disjointness certificate (affine_check) and LLVM UB provenance audit on every compiled candidate',
          'Deterministic budget-aware forced-ret termination in SsaPrefixStepper (force_ret_before_budget=true): 100/100 clean termination & compilation in Arm 2',
        ],
        empirically_checked: [
          'Live 100-task x 4-arm crossover execution on frozen corpus (sha256 f26b61bc...)',
          'On-GPU SELFTEST_MASK bitmask kernel check on NVIDIA GB10 (spark-e442)',
          'Live x86_64 native execution bit-exactness across all 12 test vectors per task for every compiled candidate',
          'Exact two-sided McNemar significance tests, 95% Wilson score CIs, PAR-2 penalized means, and jointly solved search-node speedups',
        ],
        assumed: [
          'Linux kernel, CUDA Driver API (libcuda.so), NVIDIA GB10 hardware/microcode, SSH transport, GCC 15.3 remote runner compilation, LLVM 21 / Clang 21 backend soundness outside Alive2 scope, and external frontier API availability for Arm 3b',
        ],
        untested: [
          'Task-finetuned or RL-trained local 1.5B RWKV-7 weights (Arm 2 & Arm 3a use zero-shot pretrained RWKV7-G1j-1.5B-20260831)',
          'Best-of-N / beam search / structured `if`-block masking in Arm 2 (Arm 2 runs greedy B=1 straight-line SSA-MASK-01)',
          'Longer search budgets (>2000ms) or multi-threaded parallel enumeration inside a single task',
        ],
      },
      crossover_summary: crossoverSummary,
      overall_summary: overall,
      per_tier_summary: perTier,
      mcnemar_overall: mcnemarOverall,
      mcnemar_by_tier: mcnemarByTier,
      joint_speedup_vs_arm1: jointSpeedup,
      per_task_results: {
        arm1_unguided_enum: arm1Records,
        arm2_masked_rwkv_1b5_forced_ret: arm2Records,
        arm3a_rwkv_1b5_prior_guided_enum: arm3aRecords,
        arm3b_frontier_prior_guided_enum: arm3bRecords,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);

    // Print clean summary table to stdout
    console.log('\n=== CROSSOVER SUMMARY TABLE (Verified Alive2 SOUND + 12/12 Native) ===');
    console.log(
      'Tier | Arm1 Unguided | Arm2 RWKV+Ret (Cmp) | Arm3a RWKV-Prior | Arm3b Frontier-Prior'
    );
    console.log(
      '-----|---------------|---------------------|------------------|---------------------'
    );
    for (let tier = 1; tier <= 5; ++tier) {
      const k = `T${tier}`;
      const r1 = perTier.arm1_unguided_enum[k];
      const r2 = perTier.arm2_masked_rwkv_1b5_forced_ret[k];
      const r3a = perTier.arm3a_rwkv_1b5_prior_guided_enum[k];
      const r3b = perTier.arm3b_frontier_prior_guided_enum[k];
      console.log(
        `${k.padEnd(4)} | ${String(r1.verified_solved).padStart(2)}/20 (${String(r1.verified_solve_pct).padStart(5)}%) | ${String(r2.verified_solved).padStart(2)}/20 (cmp=${String(r2.compiled_ok_count).padStart(2)}/20)    | ${String(r3a.verified_solved).padStart(2)}/20 (${String(r3a.verified_solve_pct).padStart(5)}%)    | ${String(r3b.verified_solved).padStart(2)}/20 (${String(r3b.verified_solve_pct).padStart(5)}%)`
      );
    }
    console.log(
      '-----|---------------|---------------------|------------------|---------------------'
    );
    const o1 = overall.arm1_unguided_enum;
    const o2 = overall.arm2_masked_rwkv_1b5_forced_ret;
    const o3a = overall.arm3a_rwkv_1b5_prior_guided_enum;
    const o3b = overall.arm3b_frontier_prior_guided_enum;
    console.log(
      `ALL  | ${String(o1.verified_solved).padStart(2)}/100 (${String(o1.verified_solve_pct).padStart(4)}%) | ${String(o2.verified_solved).padStart(2)}/100 (cmp=${String(o2.compiled_ok_count).padStart(3)}/100) | ${String(o3a.verified_solved).padStart(2)}/100 (${String(o3a.verified_solve_pct).padStart(4)}%)   | ${String(o3b.verified_solved).padStart(2)}/100 (${String(o3b.verified_solve_pct).padStart(4)}%)`
    );
    console.log('\nMcNemar Exact Two-Sided p-values (Overall 100 tasks):');
    console.log('  Arm 3a vs Arm 1:', JSON.stringify(mcnemarOverall.arm3a_vs_arm1));
    console.log('  Arm 3b vs Arm 1:', JSON.stringify(mcnemarOverall.arm3b_vs_arm1));
    console.log('  Arm 2  vs Arm 1:', JSON.stringify(mcnemarOverall.arm2_vs_arm1));
    console.log('\nJointly Solved Search-Work Speedup vs Arm 1:');
    console.log('  Arm 3a vs Arm 1:', JSON.stringify(jointSpeedup.arm3a_vs_arm1));
    console.log('  Arm 3b vs Arm 1:', JSON.stringify(jointSpeedup.arm3b_vs_arm1));
    console.log(`\nVerdict: ${crossoverSummary.verdict_note}`);
    console.log(`Receipt written to: ${RECEIPT_PATH}`);
  } finally {
    if (session) {
      await session.close();
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
