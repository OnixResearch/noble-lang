#!/usr/bin/env bun
/**
 * GPU-HW-32 Live Verification Harness
 *
 * - Part A (NVIDIA GB10 `spark-e442`):
 *     * Pure Noble PTX 8.0 vectorized 128-bit (`ld.global.cs.v4.u32`, 8x BF16) `B=1` GEMV vs scalar baseline
 *     * CPU FP32 65,536-logit step-0 parity check (`max_abs_err < 1e-3`, `top1_match = true`)
 *     * Batched `B=16` (`noble_bf16_matvec_batched`) & `B=64` (`noble_bf16_gemm_b64`) concurrent streams
 *       measuring aggregate tok/s AND verifying stream 0 & stream 1 match `B=1` token-for-token!
 * - Part B (Apple M4 Metal `cproof-brittonr`):
 *     * Real 1.5B `RWKV7-G1j-1.5B-20260831` BF16 running live on Apple M4 Metal via Noble's custom
 *       MSL WKV7 kernel (`rwkv7_1b5_kernels.metal` via `mx.fast.metal_kernel`) + MLX BF16 matmul,
 *       measuring live M4 Metal tok/s and cross-checking parity with NVIDIA GB10!
 */

import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const WORKSPACE = path.resolve(import.meta.dir, '../..');

function resolveLowerBin() {
  const candidates = [
    process.env.NOBLE_GPU_LOWER_BIN,
    process.env.CARGO_TARGET_DIR && `${process.env.CARGO_TARGET_DIR}/release/noble-gpu-lower`,
    '/home/brittonr/.cargo-target-hw32/release/noble-gpu-lower',
    '/home/brittonr/.cargo-target/release/noble-gpu-lower',
    path.join(WORKSPACE, 'target/release/noble-gpu-lower'),
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error(`noble-gpu-lower binary not found; checked: ${candidates.join(', ')}`);
}

const LOWER_BIN = resolveLowerBin();
const SKIP_GB10 = process.argv.includes('--skip-gb10');
const SKIP_M4 = process.argv.includes('--skip-m4');
const GEN_TOKENS = 20;

const PROMPT_0 = 'The capital of France is';
const PROMPT_1 = 'In mathematics, a prime number is';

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

function runGb10Part(emitJson) {
  console.log('\n=== GPU-HW-32A: Vectorized 128-bit & Batched (B=16/64) 1.5B RWKV-7 on NVIDIA GB10 ===');
  const remoteDir = '/tmp/noble_hw32_fast';
  assert(
    runCmd('ssh', ['spark-e442', `mkdir -p ${remoteDir}`]).status === 0,
    'ssh mkdir on spark-e442 failed'
  );
  assert(
    runCmd('scp', [
      '-q',
      emitJson.ptx_path,
      emitJson.runner_c_path,
      `spark-e442:${remoteDir}/`,
    ]).status === 0,
    'scp to spark-e442 failed'
  );

  const remoteScript = `set -euo pipefail
GCC=/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc
"$GCC" -O3 ${remoteDir}/rwkv7_1b5_fast_runner.c -lm -ldl -o ${remoteDir}/rwkv7_1b5_fast_runner
python3 - <<'PY'
import json, subprocess

MODEL_DIR = "/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831"
tok_data = json.load(open(f"{MODEL_DIR}/tokenizer.json"))
vocab = tok_data["model"]["vocab"]
id2tok = {v: k for k, v in vocab.items()}

def bytes_to_unicode():
    bs = list(range(33, 127)) + list(range(161, 173)) + list(range(174, 256))
    cs = bs[:]
    n = 0
    for b in range(256):
        if b not in bs:
            bs.append(b)
            cs.append(256 + n)
            n += 1
    return dict(zip(bs, [chr(c) for c in cs]))

b2u = bytes_to_unicode()
u2b = {v: k for k, v in b2u.items()}

def encode_text(text):
    u = "".join(b2u[b] for b in text.encode("utf-8"))
    ids = []
    i = 0
    while i < len(u):
        matched = None
        for L in range(min(24, len(u) - i), 0, -1):
            sub = u[i:i+L]
            if sub in vocab:
                matched = (vocab[sub], L)
                break
        if matched is None:
            raise RuntimeError(f"unmatched char at {i}: {repr(u[i])}")
        ids.append(matched[0])
        i += matched[1]
    return ids

def decode_ids(ids):
    raw = bytearray()
    for tid in ids:
        s = id2tok.get(tid, "")
        if s == "<|endoftext|>":
            continue
        for ch in s:
            if ch in u2b:
                raw.append(u2b[ch])
    return raw.decode("utf-8", errors="replace")

p0_text = ${JSON.stringify(PROMPT_0)}
p1_text = ${JSON.stringify(PROMPT_1)}
p0_ids = encode_text(p0_text)
p1_ids = encode_text(p1_text)

cmd = [
    "${remoteDir}/rwkv7_1b5_fast_runner",
    "${remoteDir}/rwkv7_1b5_fast_noble.ptx",
    f"{MODEL_DIR}/model.safetensors",
    "${GEN_TOKENS}",
    ",".join(str(x) for x in p0_ids),
    ",".join(str(x) for x in p1_ids),
]
res = subprocess.run(cmd, check=True, capture_output=True, text=True)
j = json.loads(res.stdout.strip())
j["prompt0_text"] = p0_text
j["prompt1_text"] = p1_text
j["prompt0_ids"] = p0_ids
j["prompt1_ids"] = p1_ids
j["b1_vec128"]["prompt0_completion"] = decode_ids(j["b1_vec128"]["prompt0_ids"])
j["b1_vec128"]["prompt1_completion"] = decode_ids(j["b1_vec128"]["prompt1_ids"])
j["b16_batched"]["stream0_completion"] = decode_ids(j["b16_batched"]["stream0_ids"])
j["b16_batched"]["stream1_completion"] = decode_ids(j["b16_batched"]["stream1_ids"])
j["b64_batched"]["stream0_completion"] = decode_ids(j["b64_batched"]["stream0_ids"])
j["b64_batched"]["stream1_completion"] = decode_ids(j["b64_batched"]["stream1_ids"])
print(json.dumps(j))
PY
`;

  const r = runCmd('ssh', ['spark-e442', 'bash', '-s'], {
    input: remoteScript,
    timeout: 300_000,
  });
  assert(
    r.status === 0,
    `spark-e442 GPU-HW-32A failed (${r.status}):\n${r.stdout}\n${r.stderr}`
  );
  const j = JSON.parse(r.stdout.trim());
  assert(j.status === 'ok', `unexpected status: ${JSON.stringify(j)}`);
  assert(
    j.b1_vec128.step0_verify.top1_match === true,
    `step0 top1 mismatch: ${JSON.stringify(j.b1_vec128.step0_verify)}`
  );
  assert(
    j.b1_vec128.step0_verify.max_abs_err < 1e-3,
    `step0 max_abs_err >= 1e-3: ${j.b1_vec128.step0_verify.max_abs_err}`
  );
  assert(
    j.b1_vec128.matches_scalar_exact === true,
    'B=1 vectorized 128-bit did not match scalar baseline token-for-token'
  );
  assert(
    j.b1_vec128.prompt0_completion.includes('Paris'),
    `Prompt 0 completion missing Paris: ${JSON.stringify(j.b1_vec128.prompt0_completion)}`
  );
  assert(
    j.b1_vec128.prompt1_completion.includes('greater than 1'),
    `Prompt 1 completion unexpected: ${JSON.stringify(j.b1_vec128.prompt1_completion)}`
  );
  assert(
    j.b16_batched.stream0_exact_match === true && j.b16_batched.stream1_exact_match === true,
    `B=16 stream parity mismatch: s0=${j.b16_batched.stream0_exact_match} s1=${j.b16_batched.stream1_exact_match}`
  );
  assert(
    j.b64_batched.stream0_exact_match === true && j.b64_batched.stream1_exact_match === true,
    `B=64 stream parity mismatch: s0=${j.b64_batched.stream0_exact_match} s1=${j.b64_batched.stream1_exact_match}`
  );
  assert(
    j.b16_batched.aggregate_tok_s > j.b1_vec128.decode_tok_s * 4,
    `B=16 throughput too low: ${j.b16_batched.aggregate_tok_s} tok/s`
  );
  assert(
    j.b64_batched.aggregate_tok_s > j.b16_batched.aggregate_tok_s * 1.5,
    `B=64 throughput did not scale over B=16: B64=${j.b64_batched.aggregate_tok_s}, B16=${j.b16_batched.aggregate_tok_s}`
  );

  console.log(
    `  [PASS] GB10 (${j.device}, ${(j.weights_bytes / 1e9).toFixed(2)} GB BF16 loaded in ${j.load_ms}ms):`
  );
  console.log(
    `         B=1 scalar:  ${j.b1_scalar.decode_tok_s} tok/s | B=1 vec128 (v4.u32): ${j.b1_vec128.decode_tok_s} tok/s (${j.b1_vec128.speedup_vs_scalar}x)`
  );
  console.log(
    `         Step-0 65,536-logit GPU vs CPU FP32: top1_match=${j.b1_vec128.step0_verify.top1_match}, max_abs_err=${j.b1_vec128.step0_verify.max_abs_err}`
  );
  console.log(
    `         B=16 batched: ${j.b16_batched.aggregate_tok_s} tok/s (${j.b16_batched.per_stream_tok_s} tok/s/stream, ${j.b16_batched.speedup_vs_scalar}x vs scalar) [stream0 & stream1 exact=${j.b16_batched.stream0_exact_match && j.b16_batched.stream1_exact_match}]`
  );
  console.log(
    `         B=64 batched: ${j.b64_batched.aggregate_tok_s} tok/s (${j.b64_batched.per_stream_tok_s} tok/s/stream, ${j.b64_batched.speedup_vs_scalar}x vs scalar) [stream0 & stream1 exact=${j.b64_batched.stream0_exact_match && j.b64_batched.stream1_exact_match}]`
  );
  console.log(`         Prompt 0: "${PROMPT_0}${j.b1_vec128.prompt0_completion}"`);
  console.log(`         Prompt 1: "${PROMPT_1}${j.b1_vec128.prompt1_completion}"`);
  return j;
}

function runM4MetalPart(emitJson, gb10Result) {
  console.log('\n=== GPU-HW-32B: Real 1.5B RWKV-7 on Apple M4 Metal (cproof-brittonr) ===');
  const remoteDir = '/tmp/noble_hw32_m4';
  const modelDir = '/tmp/rwkv7_1b5_model';
  const pyBin = '/Users/brittonr/.local/share/laya-mlx/venv/bin/python';

  assert(
    runCmd('ssh', ['cproof-brittonr', `mkdir -p ${remoteDir}`]).status === 0,
    'ssh mkdir on cproof-brittonr failed'
  );
  assert(
    runCmd('scp', [
      '-q',
      emitJson.metal_kernel_path,
      emitJson.metal_py_path,
      `cproof-brittonr:${remoteDir}/`,
    ]).status === 0,
    'scp to cproof-brittonr failed'
  );

  const r = runCmd(
    'ssh',
    [
      'cproof-brittonr',
      `${pyBin} ${remoteDir}/rwkv7_1b5_metal.py ${remoteDir}/rwkv7_1b5_kernels.metal ${modelDir} ${GEN_TOKENS}`,
    ],
    { timeout: 240_000 }
  );
  assert(
    r.status === 0,
    `cproof-brittonr M4 Metal failed (${r.status}):\n${r.stdout}\n${r.stderr}`
  );
  const m4 = JSON.parse(r.stdout.trim());
  assert(m4.status === 'ok', `unexpected M4 status: ${JSON.stringify(m4)}`);
  assert(m4.runs.length === 2, 'expected 2 prompt runs on M4');
  assert(
    m4.runs[0].completion.includes('Paris'),
    `M4 Prompt 0 missing Paris: ${JSON.stringify(m4.runs[0].completion)}`
  );
  assert(
    m4.runs[1].completion.includes('greater than 1'),
    `M4 Prompt 1 unexpected: ${JSON.stringify(m4.runs[1].completion)}`
  );

  let parity = null;
  if (gb10Result && !gb10Result.skipped) {
    const g0 = gb10Result.b1_vec128.prompt0_ids;
    const g1 = gb10Result.b1_vec128.prompt1_ids;
    const m0 = m4.runs[0].generated_ids;
    const m1 = m4.runs[1].generated_ids;
    let match0 = 0;
    let match1 = 0;
    for (let i = 0; i < Math.min(g0.length, m0.length); i++) {
      if (g0[i] === m0[i]) match0++;
    }
    for (let i = 0; i < Math.min(g1.length, m1.length); i++) {
      if (g1[i] === m1[i]) match1++;
    }
    parity = {
      prompt0_first_token_match: g0[0] === m0[0],
      prompt0_token_matches: `${match0}/${GEN_TOKENS}`,
      prompt0_exact_match: match0 === GEN_TOKENS,
      prompt1_first_token_match: g1[0] === m1[0],
      prompt1_token_matches: `${match1}/${GEN_TOKENS}`,
      prompt1_exact_match: match1 === GEN_TOKENS,
    };
    assert(
      parity.prompt0_first_token_match && parity.prompt1_first_token_match,
      `M4 vs GB10 first-token mismatch: ${JSON.stringify(parity)}`
    );
  }

  console.log(
    `  [PASS] Apple M4 Metal (${m4.device}, MLX ${m4.mlx_version}, ${(m4.weights_bytes / 1e9).toFixed(2)} GB BF16 loaded in ${m4.load_ms}ms):`
  );
  console.log(
    `         Custom MSL kernel: ${m4.custom_metal_kernel}`
  );
  console.log(
    `         Prompt 0 (${m4.runs[0].decode_tok_s} tok/s): "${PROMPT_0}${m4.runs[0].completion}"`
  );
  console.log(
    `         Prompt 1 (${m4.runs[1].decode_tok_s} tok/s): "${PROMPT_1}${m4.runs[1].completion}"`
  );
  if (parity) {
    console.log(
      `         Cross-hardware parity (M4 Metal vs GB10 PTX): prompt0=${parity.prompt0_token_matches}, prompt1=${parity.prompt1_token_matches}`
    );
  }
  return { ...m4, parity_vs_gb10: parity };
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_m32_'));
try {
  const outDir = path.join(tmpDir, 'rwkv7_1b5_fast');
  fs.mkdirSync(outDir, { recursive: true });

  const emitRes = runCmd(LOWER_BIN, ['lower-rwkv7-1b5-fast', '--out-dir', outDir]);
  assert(
    emitRes.status === 0,
    `lower-rwkv7-1b5-fast failed:\n${emitRes.stdout}\n${emitRes.stderr}`
  );
  const emitJson = JSON.parse(emitRes.stdout);
  assert(emitJson.kernel_names.length === 17, `expected 17 PTX kernels, got ${emitJson.kernel_names.length}`);
  assert(emitJson.metal_kernel_names.length === 1, 'expected 1 custom MSL kernel');

  const gb10 = SKIP_GB10 ? { skipped: true } : runGb10Part(emitJson);
  const m4 = SKIP_M4 ? { skipped: true } : runM4MetalPart(emitJson, gb10);

  const report = {
    schema: 'noble-milestone-32/v1',
    status: 'pass',
    model_name: emitJson.model_name,
    ptx_blake3: emitJson.ptx_blake3,
    metal_blake3: emitJson.metal_blake3,
    ptx_kernel_count: emitJson.kernel_names.length,
    metal_kernel_count: emitJson.metal_kernel_names.length,
    gb10,
    apple_m4_metal: m4,
  };

  const outArgIdx = process.argv.indexOf('--out');
  if (outArgIdx >= 0 && process.argv[outArgIdx + 1]) {
    fs.writeFileSync(process.argv[outArgIdx + 1], JSON.stringify(report, null, 2));
  }
  console.log('\n=== MILESTONE GPU-HW-32 PASSED ===');
  console.log(JSON.stringify(report, null, 2));
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
