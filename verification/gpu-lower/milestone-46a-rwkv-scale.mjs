#!/usr/bin/env bun
/**
 * GPU-HW-46A Live Verification & Scaling Benchmark Harness:
 * Generalized Parameter-Driven Noble PTX 8.0 Tensor-Core RWKV-7 Runtime
 * (`1.5B`, `2.9B`, `7.2B`, `13.3B`) on live NVIDIA GB10 (`spark-e442`).
 *
 * Verifies:
 * 1. Parameterized PTX 8.0 emission (`emit-rwkv7-scaled` CLI + JSON mode) for 1.5B, 2.9B, 7.2B, 13.3B
 *    and native GB10 PTX compilation (`ptxas` if present + `libnvidia-ptxjitcompiler.so` via `cuModuleLoadDataEx`)
 *    verifying all 21 kernels resolve with register/shared-memory telemetry.
 * 2. Synthetic sharded SafeTensors (`model.safetensors.index.json` + 2 shards) loader self-test.
 * 3. Live NVIDIA GB10 benchmarks & step-0 65,536-logit GPU vs CPU FP32 parity on real Hugging Face weights:
 *    - `fla-hub/RWKV7-G1j-1.5B-20260831`
 *    - `fla-hub/RWKV7-G1j-2.9B-20260831`
 *    - `fla-hub/RWKV7-G1j-7.2B-20260831`
 *    measuring `B=1` BF16x8 decode tok/s, `B=16` & `B=64` Tensor-Core `mma.sync` aggregate & per-stream tok/s,
 *    `STATE_FORK` GPU `cuMemcpyDtoD` parity, and `top1_match = true` + `max_abs_err` + `cosine_sim`.
 * 4. Writes receipt to `verification/gpu-lower/receipts/hw46a-rwkv-scale-receipt.json`.
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-rwkv-scale';
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;
const DEFAULT_RECEIPT_PATH = path.join(
  WORKSPACE,
  'verification/gpu-lower/receipts/hw46a-rwkv-scale-receipt.json'
);

const SPARK_HOST = 'spark-e442';
const SPARK_GCC = '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const REMOTE_DIR = '/tmp/noble_hw46a_rwkv_scale';
const HF_ROOT = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub';

const PROMPT_0 = 'The capital of France is';
const PROMPT_1 = 'In mathematics, a prime number is';
const GEN_TOKENS = 20;
const VOCAB_SIZE = 65536;

const ALL_PRESETS = ['1.5b', '2.9b', '7.2b', '13.3b'];
const LIVE_MODELS = [
  { scale: '1.5B', preset: '1.5b', dirName: 'RWKV7-G1j-1.5B-20260831' },
  { scale: '2.9B', preset: '2.9b', dirName: 'RWKV7-G1j-2.9B-20260831' },
  { scale: '7.2B', preset: '7.2b', dirName: 'RWKV7-G1j-7.2B-20260831' },
];

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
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

function runJson(bin, payload) {
  const r = runCmd(bin, [], { input: JSON.stringify(payload) });
  if (r.status !== 0) {
    throw new Error(`${bin} failed (${r.status}): ${r.stdout}\n${r.stderr}`);
  }
  return JSON.parse(r.stdout);
}

function sha256File(filePath) {
  const hash = crypto.createHash('sha256');
  const buf = fs.readFileSync(filePath);
  hash.update(buf);
  return { sha256: hash.digest('hex'), bytes: buf.length };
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
// Interactive GB10 Runner Session over SSH stdio
// ---------------------------------------------------------------------------
class Gb10Session {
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
    await new Promise((r) => setTimeout(r, 200));
  }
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

async function runLiveScaleBenchmark(modelSpec, localTokPath, tokenizer, ptxRemotePath) {
  const modelDir = `${HF_ROOT}/${modelSpec.dirName}`;
  console.log(`\n  --- Live GB10 Benchmark: ${modelSpec.scale} (${modelSpec.dirName}) ---`);

  const digest = collectRemoteModelDigest(modelDir);
  const p0Ids = tokenizer.encodeText(PROMPT_0);
  const p1Ids = tokenizer.encodeText(PROMPT_1);

  const child = spawn('ssh', [
    SPARK_HOST,
    `${REMOTE_DIR}/rwkv7_scaled_runner ${ptxRemotePath} ${modelDir}`,
  ]);
  const session = new Gb10Session(child);
  try {
    const ready = await session.nextJson();
    assert(ready.event === 'ready', `expected ready event, got ${JSON.stringify(ready)}`);
    assert(ready.kernels === 21, `expected 21 kernels, got ${ready.kernels}`);
    console.log(
      `    Loaded ${(ready.weights_bytes / 1e9).toFixed(2)} GB on ${ready.device} in ${ready.load_ms.toFixed(0)} ms ` +
        `(L=${ready.inferred_config.num_layers}, C=${ready.inferred_config.hidden_size}, H=${ready.inferred_config.num_heads}, ` +
        `FFN=${ready.inferred_config.ffn_hidden_size}, g_lora=${ready.inferred_config.g_low_rank_dim})`
    );

    // 1. MMA B=16 + B=64 self-test
    const mmaTest = await session.send('SELFTEST_MMA');
    assert(mmaTest.passed === true, `SELFTEST_MMA failed on ${modelSpec.scale}: ${JSON.stringify(mmaTest)}`);
    console.log(
      `    SELFTEST_MMA PASS: B=16 err=${mmaTest.b16.max_abs_err.toExponential(2)}, B=64 err=${mmaTest.b64.max_abs_err.toExponential(2)}`
    );

    // 2. GPU STATE_FORK self-test
    const forkTest = await session.send(`SELFTEST_STATE_FORK ${p0Ids.join(',')}`);
    assert(
      forkTest.passed === true,
      `SELFTEST_STATE_FORK failed on ${modelSpec.scale}: ${JSON.stringify(forkTest)}`
    );
    console.log(
      `    SELFTEST_STATE_FORK PASS: B=${forkTest.B}, fork_ms=${forkTest.fork_ms.toFixed(3)} ms, ` +
        `clones_match=${forkTest.all_clones_match}, diverged_ok=${forkTest.diverged_branch_ok}`
    );

    // 3. Full scaling benchmark (B=1 vec128 + B=16 mma + B=64 fp32 + B=64 mma + step-0 CPU FP32 parity)
    const bench = await session.send(
      `BENCH_SCALE ${GEN_TOKENS} ${p0Ids.join(',')} ${p1Ids.join(',')}`
    );
    assert(bench.event === 'bench_scale', `unexpected bench event: ${JSON.stringify(bench)}`);

    // Hard correctness & parity gates
    assert(
      bench.b1_vec128.step0_verify.top1_match === true,
      `${modelSpec.scale} B=1 step-0 top1_match failed (gpu=${bench.b1_vec128.step0_verify.gpu_top1}, cpu=${bench.b1_vec128.step0_verify.cpu_top1})`
    );
    assert(
      bench.b1_vec128.step0_verify.cosine_sim > 0.9999,
      `${modelSpec.scale} B=1 step-0 cosine_sim too low: ${bench.b1_vec128.step0_verify.cosine_sim}`
    );
    assert(
      bench.b16_mma_bf16.step0_verify.top1_match === true,
      `${modelSpec.scale} B=16 MMA step-0 top1_match failed`
    );
    assert(
      bench.b64_mma_bf16.step0_verify.top1_match === true,
      `${modelSpec.scale} B=64 MMA step-0 top1_match failed (gpu=${bench.b64_mma_bf16.step0_verify.gpu_top1}, cpu=${bench.b64_mma_bf16.step0_verify.cpu_top1})`
    );
    assert(
      bench.b64_mma_bf16.step0_verify.cosine_sim > 0.999,
      `${modelSpec.scale} B=64 MMA step-0 cosine_sim too low: ${bench.b64_mma_bf16.step0_verify.cosine_sim}`
    );

    const p0Decoded = tokenizer.decodeIds(bench.b1_vec128.p0_ids);
    const p1Decoded = tokenizer.decodeIds(bench.b1_vec128.p1_ids);

    console.log(
      `    B=1 BF16x8:      ${bench.b1_vec128.p0_tok_s.toFixed(2)} tok/s (P0), ${bench.b1_vec128.p1_tok_s.toFixed(2)} tok/s (P1)`
    );
    console.log(
      `    B=16 MMA BF16:   ${bench.b16_mma_bf16.aggregate_tok_s.toFixed(2)} agg tok/s (${bench.b16_mma_bf16.per_stream_tok_s.toFixed(2)} tok/s/stream)`
    );
    console.log(
      `    B=64 MMA BF16:   ${bench.b64_mma_bf16.aggregate_tok_s.toFixed(2)} agg tok/s (${bench.b64_mma_bf16.per_stream_tok_s.toFixed(2)} tok/s/stream, ${bench.b64_mma_bf16.speedup_vs_fp32_b64.toFixed(2)}x vs FP32-unpacked B=64)`
    );
    console.log(
      `    Step-0 Parity (B=1 vs CPU FP32):    top1_match=${bench.b1_vec128.step0_verify.top1_match}, max_abs_err=${bench.b1_vec128.step0_verify.max_abs_err.toExponential(3)}, cos=${bench.b1_vec128.step0_verify.cosine_sim.toFixed(7)}`
    );
    console.log(
      `    Step-0 Parity (B=64 MMA vs CPU):    top1_match=${bench.b64_mma_bf16.step0_verify.top1_match}, max_abs_err=${bench.b64_mma_bf16.step0_verify.max_abs_err.toExponential(3)}, cos=${bench.b64_mma_bf16.step0_verify.cosine_sim.toFixed(7)}`
    );
    console.log(`    P0 completion:   ${JSON.stringify(PROMPT_0 + p0Decoded)}`);
    console.log(`    P1 completion:   ${JSON.stringify(PROMPT_1 + p1Decoded)}`);

    return {
      scale: modelSpec.scale,
      model_name: modelSpec.dirName,
      model_dir: modelDir,
      provenance: digest,
      ready,
      selftest_mma: mmaTest,
      selftest_state_fork: forkTest,
      benchmark: {
        ...bench,
        prompt0_text: PROMPT_0,
        prompt0_completion: p0Decoded,
        prompt1_text: PROMPT_1,
        prompt1_completion: p1Decoded,
      },
    };
  } finally {
    await session.close();
  }
}

async function main() {
  const args = process.argv.slice(2);
  let outPath = DEFAULT_RECEIPT_PATH;
  const outIdx = args.indexOf('--out');
  if (outIdx >= 0 && args[outIdx + 1]) {
    outPath = path.resolve(args[outIdx + 1]);
  }

  assert(fs.existsSync(LOWER_BIN), `noble-gpu-lower binary not found at ${LOWER_BIN}`);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw46a_'));

  try {
    console.log(
      '=== GPU-HW-46A: Generalized Parameter-Driven Noble PTX 8.0 Tensor-Core RWKV-7 (1.5B / 2.9B / 7.2B / 13.3B) ==='
    );

    // 1. Emit PTX + runner C for all 4 presets (1.5B, 2.9B, 7.2B, 13.3B) and check JSON mode parity
    const emittedPresets = {};
    let runnerCPath = null;
    for (const preset of ALL_PRESETS) {
      const presetDir = path.join(tmpDir, `emit_${preset.replace('.', '_')}`);
      const emitRes = runCmd(LOWER_BIN, [
        'emit-rwkv7-scaled',
        '--preset',
        preset,
        '--out-dir',
        presetDir,
      ]);
      assert(
        emitRes.status === 0,
        `emit-rwkv7-scaled --preset ${preset} failed:\n${emitRes.stdout}\n${emitRes.stderr}`
      );
      const emitJson = JSON.parse(emitRes.stdout);
      assert(emitJson.kernel_names.length === 21, `expected 21 kernels for ${preset}`);
      const jsonCheck = runJson(LOWER_BIN, { mode: 'emit-rwkv7-scaled', preset });
      assert(
        jsonCheck.ptx_blake3 === emitJson.ptx_blake3,
        `CLI vs JSON ptx_blake3 mismatch on ${preset}`
      );
      emittedPresets[preset] = emitJson;
      runnerCPath = emitJson.runner_c_path;
    }
    console.log(
      `  [1/5] Emitted & verified 21-kernel Noble PTX 8.0 artifacts for all 4 scales (${ALL_PRESETS.join(', ')})`
    );

    // 2. Deploy runner & all 4 PTX files to spark-e442, compile C runner
    assert(
      runCmd('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0,
      'ssh mkdir failed'
    );
    const scpFiles = [runnerCPath];
    const remotePtxByPreset = {};
    for (const preset of ALL_PRESETS) {
      const tag = preset.replace('.', '_');
      const localTagged = path.join(tmpDir, `rwkv7_scaled_${tag}.ptx`);
      fs.copyFileSync(emittedPresets[preset].ptx_path, localTagged);
      scpFiles.push(localTagged);
      remotePtxByPreset[preset] = `${REMOTE_DIR}/rwkv7_scaled_${tag}.ptx`;
    }
    assert(
      runCmd('scp', ['-q', ...scpFiles, `${SPARK_HOST}:${REMOTE_DIR}/`]).status === 0,
      'scp to spark-e442 failed'
    );
    const compileRes = runCmd('ssh', [
      SPARK_HOST,
      `${SPARK_GCC} -O3 -Wall -Wextra -o ${REMOTE_DIR}/rwkv7_scaled_runner ${REMOTE_DIR}/rwkv7_scaled_runner.c -ldl -lm -lpthread`,
    ]);
    assert(
      compileRes.status === 0,
      `C runner compile failed on ${SPARK_HOST}:\n${compileRes.stdout}\n${compileRes.stderr}`
    );
    console.log(`  [2/5] Compiled parameterized CUDA Driver API runner cleanly on ${SPARK_HOST}`);

    // 3. Verify PTX for all 4 configs (1.5B, 2.9B, 7.2B, 13.3B) via ptxas (if present) + libnvidia-ptxjitcompiler.so on GB10
    const ptxasCheck = runCmd('ssh', [SPARK_HOST, 'which ptxas 2>/dev/null || true']);
    const ptxasBin = ptxasCheck.stdout.trim();
    const ptxVerifications = {};
    for (const preset of ALL_PRESETS) {
      const rptx = remotePtxByPreset[preset];
      let ptxasOk = null;
      if (ptxasBin) {
        const pr = runCmd('ssh', [
          SPARK_HOST,
          `${ptxasBin} -arch=sm_80 -o /dev/null ${rptx}`,
        ]);
        assert(pr.status === 0, `ptxas failed on ${preset}: ${pr.stderr}`);
        ptxasOk = true;
      }
      const jitRes = runCmd('ssh', [
        SPARK_HOST,
        `${REMOTE_DIR}/rwkv7_scaled_runner --verify-ptx ${rptx}`,
      ]);
      assert(
        jitRes.status === 0,
        `PTX JIT verification failed on ${preset}:\n${jitRes.stdout}\n${jitRes.stderr}`
      );
      const jitJson = JSON.parse(jitRes.stdout.trim());
      assert(jitJson.status === 'ok' && jitJson.kernels_verified === 21, `bad PTX verify on ${preset}`);
      const mma64 = jitJson.kernels.find((k) => k.name === 'noble_bf16_mma_b64');
      const mma16 = jitJson.kernels.find((k) => k.name === 'noble_bf16_mma_b16');
      const wkv = jitJson.kernels.find((k) => k.name === 'noble_wkv7_g1j_step_scaled');
      ptxVerifications[preset] = {
        ptx_blake3: emittedPresets[preset].ptx_blake3,
        estimated_params: emittedPresets[preset].estimated_params,
        config: emittedPresets[preset].config,
        ptxas_cli_verified: ptxasOk,
        nvidia_ptxjit_verified: true,
        jit_compiler_backend: 'libnvidia-ptxjitcompiler.so (cuModuleLoadDataEx)',
        device: jitJson.device,
        ptx_bytes: jitJson.ptx_bytes,
        jit_ms: jitJson.jit_ms,
        kernels_verified: jitJson.kernels_verified,
        key_kernel_stats: {
          noble_bf16_mma_b16: mma16,
          noble_bf16_mma_b64: mma64,
          noble_wkv7_g1j_step_scaled: wkv,
        },
      };
      console.log(
        `    PTX verified [${preset.padEnd(5)}]: 21/21 kernels compiled on ${jitJson.device} ` +
          `(jit=${jitJson.jit_ms.toFixed(1)}ms, mma_b64=${mma64.num_regs}regs/${mma64.shared_bytes}B, ` +
          `mma_b16=${mma16.num_regs}regs/${mma16.shared_bytes}B, wkv7=${wkv.num_regs}regs/${wkv.shared_bytes}B)`
      );
    }
    console.log('  [3/5] Verified PTX 8.0 compilation for all 4 scales (1.5B, 2.9B, 7.2B, 13.3B)');

    // 4. Synthetic 2-shard SafeTensors loader self-test on spark-e442
    const shardedTestScript = `python3 -c '
import json, os, struct
d = "${REMOTE_DIR}/synth_sharded"
os.makedirs(d, exist_ok=True)
def write_st(path, tensors):
    hdr = {}
    off = 0
    blobs = []
    for name, shape, vals in tensors:
        raw = b"".join(struct.pack("<H", v) for v in vals)
        hdr[name] = {"dtype": "BF16", "shape": shape, "data_offsets": [off, off + len(raw)]}
        off += len(raw)
        blobs.append(raw)
    hb = json.dumps(hdr, separators=(",", ":")).encode("utf-8")
    with open(path, "wb") as f:
        f.write(struct.pack("<Q", len(hb)))
        f.write(hb)
        for b in blobs:
            f.write(b)
# BF16(1.5) = 0x3fc0, BF16(-2.25) = 0xc010
write_st(os.path.join(d, "model-00001-of-00002.safetensors"), [
    ("model.embeddings.weight", [64, 64], [0x3fc0] * (64 * 64)),
    ("model.layers.0.attn.r_k", [1, 64], [0x3f80] * 64),
    ("model.layers.0.attn.r_proj.weight", [64, 64], [0x3f80] * (64 * 64)),
    ("model.layers.0.attn.w_lora.lora.0.weight", [32, 64], [0x3f80] * (32 * 64)),
    ("model.layers.0.attn.a_lora.lora.0.weight", [32, 64], [0x3f80] * (32 * 64)),
    ("model.layers.0.attn.g_lora.lora.0.weight", [96, 64], [0x3f80] * (96 * 64)),
])
write_st(os.path.join(d, "model-00002-of-00002.safetensors"), [
    ("model.layers.0.ffn.key.weight", [256, 64], [0x3f80] * (256 * 64)),
    ("lm_head.weight", [64, 64], [0xc010] * (64 * 64)),
])
index = {
    "metadata": {"total_size": 0},
    "weight_map": {
        "model.embeddings.weight": "model-00001-of-00002.safetensors",
        "model.layers.0.attn.r_k": "model-00001-of-00002.safetensors",
        "model.layers.0.attn.r_proj.weight": "model-00001-of-00002.safetensors",
        "model.layers.0.attn.w_lora.lora.0.weight": "model-00001-of-00002.safetensors",
        "model.layers.0.attn.a_lora.lora.0.weight": "model-00001-of-00002.safetensors",
        "model.layers.0.attn.g_lora.lora.0.weight": "model-00001-of-00002.safetensors",
        "model.layers.0.ffn.key.weight": "model-00002-of-00002.safetensors",
        "lm_head.weight": "model-00002-of-00002.safetensors"
    }
}
with open(os.path.join(d, "model.safetensors.index.json"), "w") as f:
    json.dump(index, f)
' && ${REMOTE_DIR}/rwkv7_scaled_runner --selftest-sharded ${REMOTE_DIR}/synth_sharded`;
    const shardRes = runCmd('ssh', [SPARK_HOST, shardedTestScript]);
    assert(
      shardRes.status === 0,
      `sharded safetensors self-test failed:\n${shardRes.stdout}\n${shardRes.stderr}`
    );
    const shardedSelfTest = JSON.parse(shardRes.stdout.trim());
    assert(
      shardedSelfTest.status === 'ok' &&
        shardedSelfTest.is_sharded === true &&
        shardedSelfTest.num_shards === 2 &&
        shardedSelfTest.g_low_rank_dim === 96 &&
        shardedSelfTest.ffn_hidden_size === 256 &&
        Math.abs(shardedSelfTest.emb0 - 1.5) < 1e-3 &&
        Math.abs(shardedSelfTest.lm_head0 + 2.25) < 1e-3,
      `unexpected sharded self-test result: ${JSON.stringify(shardedSelfTest)}`
    );
    console.log(
      `  [4/5] Sharded SafeTensors self-test PASS (2 shards, inferred g_lora=${shardedSelfTest.g_low_rank_dim}, ffn=${shardedSelfTest.ffn_hidden_size}, emb0=${shardedSelfTest.emb0}, lm_head0=${shardedSelfTest.lm_head0})`
    );

    // 5. Fetch tokenizer.json from 1.5B (shared RWKV World 65,536 tokenizer across 1.5B/2.9B/7.2B)
    const localTokPath = path.join(tmpDir, 'tokenizer.json');
    assert(
      runCmd('scp', [
        '-q',
        `${SPARK_HOST}:${HF_ROOT}/RWKV7-G1j-1.5B-20260831/tokenizer.json`,
        localTokPath,
      ]).status === 0,
      'failed to scp tokenizer.json'
    );
    const tokenizer = loadTokenizer(localTokPath);
    assert(tokenizer.vocabSize === VOCAB_SIZE, `expected vocab ${VOCAB_SIZE}, got ${tokenizer.vocabSize}`);

    // Run live GB10 benchmarks on 1.5B, 2.9B, and 7.2B sequentially (clean memory release between scales)
    const liveResults = [];
    for (const spec of LIVE_MODELS) {
      const r = await runLiveScaleBenchmark(
        spec,
        localTokPath,
        tokenizer,
        remotePtxByPreset[spec.preset]
      );
      liveResults.push(r);
    }

    const summaryTable = liveResults.map((r) => ({
      scale: r.scale,
      model_name: r.model_name,
      weights_gb: Number((r.ready.weights_bytes / 1e9).toFixed(3)),
      num_layers: r.ready.inferred_config.num_layers,
      hidden_size: r.ready.inferred_config.hidden_size,
      num_heads: r.ready.inferred_config.num_heads,
      ffn_hidden_size: r.ready.inferred_config.ffn_hidden_size,
      g_low_rank_dim: r.ready.inferred_config.g_low_rank_dim,
      b1_decode_tok_s: r.benchmark.b1_vec128.p0_tok_s,
      b16_mma_agg_tok_s: r.benchmark.b16_mma_bf16.aggregate_tok_s,
      b16_mma_per_stream_tok_s: r.benchmark.b16_mma_bf16.per_stream_tok_s,
      b64_mma_agg_tok_s: r.benchmark.b64_mma_bf16.aggregate_tok_s,
      b64_mma_per_stream_tok_s: r.benchmark.b64_mma_bf16.per_stream_tok_s,
      b64_tc_speedup_vs_fp32: r.benchmark.b64_mma_bf16.speedup_vs_fp32_b64,
      b1_step0_top1_match: r.benchmark.b1_vec128.step0_verify.top1_match,
      b1_step0_max_abs_err: r.benchmark.b1_vec128.step0_verify.max_abs_err,
      b1_step0_cosine_sim: r.benchmark.b1_vec128.step0_verify.cosine_sim,
      b64_mma_step0_top1_match: r.benchmark.b64_mma_bf16.step0_verify.top1_match,
      b64_mma_step0_max_abs_err: r.benchmark.b64_mma_bf16.step0_verify.max_abs_err,
      b64_mma_step0_cosine_sim: r.benchmark.b64_mma_bf16.step0_verify.cosine_sim,
      state_fork_ms: r.selftest_state_fork.fork_ms,
      state_fork_passed: r.selftest_state_fork.passed,
    }));

    const receipt = {
      schema: 'noble-milestone-46a-rwkv-scale/v1',
      status: 'pass',
      provenance: {
        recorded_at_utc: new Date().toISOString(),
        git_commit: versionLine('git', ['-C', WORKSPACE, 'rev-parse', 'HEAD']),
        host_cpu: os.cpus()[0]?.model || 'unknown',
        host_arch: `${os.platform()}-${os.arch()}`,
        gpu_host: SPARK_HOST,
        gpu_device: liveResults[0]?.ready?.device || 'NVIDIA GB10',
        tokenizer_json: sha256File(localTokPath),
        tools: {
          noble_gpu_lower: { path: LOWER_BIN, ...sha256File(LOWER_BIN) },
          spark_gcc: versionLine('ssh', [SPARK_HOST, `${SPARK_GCC} --version`]),
          ptxas_cli: ptxasBin || null,
          ptx_jit_backend: 'libnvidia-ptxjitcompiler.so (cuModuleLoadDataEx)',
        },
      },
      ptx_verification_all_4_scales: ptxVerifications,
      sharded_safetensors_selftest: shardedSelfTest,
      scaling_summary: summaryTable,
      live_scale_benchmarks: liveResults,
    };

    fs.mkdirSync(path.dirname(outPath), { recursive: true });
    fs.writeFileSync(outPath, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
    console.log(`\n  [5/5] PASS! Wrote scaling receipt -> ${outPath}`);
    console.table(summaryTable);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
