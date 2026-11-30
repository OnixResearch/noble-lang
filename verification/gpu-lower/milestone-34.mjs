#!/usr/bin/env bun
/**
 * GPU-HW-34 Live Verification Harness:
 * - Part A: Hardware Tensor-Core `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` BF16 GEMM
 *           (`noble_bf16_mma_b64`) for real 3.05 GB 1.5B RWKV-7 (`B=64`) on live NVIDIA GB10 (`spark-e442`),
 *           benchmarked head-to-head against FP32-unpacked `noble_bf16_gemm_b64`, with 20/20 exact token
 *           match on streams 0 & 1 vs `B=1` baseline and step-0 65,536-logit parity vs CPU FP32.
 * - Part B: Batched `B=16` Constrained `SSA-MASK-01` Neural Superoptimization on live NVIDIA GB10 using
 *           ONE-launch 2D GPU bitmasking (`noble_apply_logit_mask_batched_f32` + `noble_argmax_batched_f32`),
 *           16/16 1st-try compilation via `noble-gpu-lower` (`lower-noble-ssa`), formal equivalence proof
 *           via Alive2 v21.0, `opt -O3 -mcpu=native` + `llc -O3 -mcpu=native` + `llvm-mca` + live x86_64
 *           benchmarking, and automatic fastest verified winner selection.
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import readline from 'node:readline';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;
const STEPPER_BIN = `${TARGET_DIR}/release/noble-stepper`;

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
const REMOTE_DIR = '/tmp/noble_hw34_tensor_superopt';
const MODEL_DIR = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831';
const VOCAB_SIZE = 65536;
const GEN_TOKENS = 20;

const PROMPT_0 = 'The capital of France is';
const PROMPT_1 = 'In mathematics, a prime number is';

const REFERENCE_SPEC_SSA = `fn rwkv_poly(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %b, 26
  %t1 = i64.add %a, %t0
  %out = i64.mul %t1, 65536
  ret %out
}
`;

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

// ---------------------------------------------------------------------------
// Exact GPT-2 ByteLevel tokenizer over real RWKV7-G1j-1.5B 65,536-vocab tokenizer.json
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

  async sendLines(lines) {
    this.child.stdin.write(`${lines.join('\n')}\n`);
    const resp = await this.nextJson();
    if (resp.event === 'error') {
      throw new Error(`GB10 runner error: ${resp.error}`);
    }
    return resp;
  }

  async send(cmdLine) {
    return this.sendLines([cmdLine]);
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
// BPE Prefix-Trie over legal `SSA-MASK-01` grammar items
// ---------------------------------------------------------------------------
function surfaceForGrammarToken(phase, tok) {
  if (phase === 'ExpectStmtStart') {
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
      assert(cur.leaf === null, `prefix collision on ${gtok} (${surface})`);
      if (!cur.children.has(id)) {
        cur.children.set(id, { children: new Map(), leaf: null });
      }
      cur = cur.children.get(id);
    }
    assert(
      cur.children.size === 0 && cur.leaf === null,
      `non-prefix-free BPE trie collision on ${gtok} (${surface})`
    );
    cur.leaf = { grammarToken: gtok, surface, ids };
  }
  return root;
}

// ---------------------------------------------------------------------------
// 16 Diverse Neural Superoptimization Agent Strategies for `rwkv_poly`
// ---------------------------------------------------------------------------
function build16AgentPrompts(tokenizer) {
  const fnHeader = 'fn rwkv_poly(%a: i64, %b: i64) -> i64 {\n';
  const strategies = [
    {
      name: 'agent_00_factored_mul',
      hint: 'Implement rwkv_poly(%a, %b) = (%a + %b * 26) * 65536. Compute %t0 = i64.mul %b, 26; %t1 = i64.add %a, %t0; %out = i64.mul %t1, 65536; ret %out.',
    },
    {
      name: 'agent_01_factored_shl16',
      hint: 'Optimize rwkv_poly(%a, %b) = (%a + %b * 26) << 16 using shift. Compute %t0 = i64.mul %b, 26; %t1 = i64.add %a, %t0; %out = i64.shl %t1, 16; ret %out.',
    },
    {
      name: 'agent_02_distributed_mul',
      hint: 'Distribute rwkv_poly(%a, %b) = (%a * 65536) + (%b * 1703936). Compute %t0 = i64.mul %a, 65536; %t1 = i64.mul %b, 1703936; %out = i64.add %t0, %t1; ret %out.',
    },
    {
      name: 'agent_03_distributed_shl16_mul',
      hint: 'Distribute rwkv_poly(%a, %b) using shift: (%a << 16) + (%b * 1703936). Compute %t0 = i64.shl %a, 16; %t1 = i64.mul %b, 1703936; %out = i64.add %t0, %t1; ret %out.',
    },
    {
      name: 'agent_04_commuted_dist_shl16',
      hint: 'Compute rwkv_poly(%a, %b) = (%b * 1703936) + (%a << 16). Compute %t0 = i64.mul %b, 1703936; %t1 = i64.shl %a, 16; %out = i64.add %t0, %t1; ret %out.',
    },
    {
      name: 'agent_05_commuted_factored_shl16',
      hint: 'Compute rwkv_poly(%a, %b) = (%b * 26 + %a) << 16. Compute %t0 = i64.mul %b, 26; %t1 = i64.add %t0, %a; %out = i64.shl %t1, 16; ret %out.',
    },
    {
      name: 'agent_06_mul_sub_32_6_shl16',
      hint: 'Strength-reduce 26 = 32 - 6: %t0 = i64.mul %b, 32; %t1 = i64.mul %b, 6; %t2 = i64.sub %t0, %t1; %t3 = i64.add %a, %t2; %out = i64.shl %t3, 16; ret %out.',
    },
    {
      name: 'agent_07_zero_mul_shift_add',
      hint: 'Zero-multiply shift-add for 26 = 16 + 8 + 2: %t0 = i64.shl %b, 4; %t1 = i64.shl %b, 3; %t2 = i64.add %t0, %t1; %t3 = i64.shl %b, 1; %t4 = i64.add %t2, %t3; %t5 = i64.add %a, %t4; %out = i64.shl %t5, 16; ret %out.',
    },
    {
      name: 'agent_08_mul13_shl1_shl16',
      hint: 'Factor 26 = 13 * 2: %t0 = i64.mul %b, 13; %t1 = i64.shl %t0, 1; %t2 = i64.add %a, %t1; %out = i64.shl %t2, 16; ret %out.',
    },
    {
      name: 'agent_09_double_shl8',
      hint: 'Split shift 16 = 8 + 8: %t0 = i64.mul %b, 26; %t1 = i64.add %a, %t0; %t2 = i64.shl %t1, 8; %out = i64.shl %t2, 8; ret %out.',
    },
    {
      name: 'agent_10_dist_mul13_shl17',
      hint: 'Distribute 1703936 = 13 << 17: %t0 = i64.shl %a, 16; %t1 = i64.mul %b, 13; %t2 = i64.shl %t1, 17; %out = i64.add %t0, %t2; ret %out.',
    },
    {
      name: 'agent_11_two_stage_dist_mul',
      hint: 'Compute distributed muls: %t0 = i64.mul %b, 26; %t1 = i64.mul %t0, 65536; %t2 = i64.mul %a, 65536; %out = i64.add %t2, %t1; ret %out.',
    },
    {
      name: 'agent_12_commuted_factored_mul',
      hint: 'Compute commuted factored form: %t0 = i64.mul %b, 26; %t1 = i64.add %t0, %a; %out = i64.mul %t1, 65536; ret %out.',
    },
    {
      name: 'agent_13_commuted_mul13_shl17',
      hint: 'Compute %t0 = i64.mul %b, 13; %t1 = i64.shl %t0, 17; %t2 = i64.shl %a, 16; %out = i64.add %t1, %t2; ret %out.',
    },
    {
      name: 'agent_14_free_explore_shl',
      hint: 'Superoptimize rwkv_poly(%a, %b) = (%a + %b * 26) * 65536 in noble-ssa/0 using shifts and adds for minimal latency.',
    },
    {
      name: 'agent_15_free_explore_compact',
      hint: 'Synthesize a compact noble-ssa/0 body for rwkv_poly(%a, %b) = (%a + %b * 26) * 65536.',
    },
  ];

  const nlTokenIds = tokenizer.encodeText('\n');
  assert(nlTokenIds.length === 1, 'expected newline to be 1 BPE token');
  const padTok = nlTokenIds[0];

  const encoded = strategies.map((s) => {
    const promptText = `Task: ${s.hint}\n${fnHeader}`;
    const rawIds = tokenizer.encodeText(promptText);
    return { ...s, promptText, rawIds };
  });
  const maxLen = Math.max(...encoded.map((e) => e.rawIds.length));
  return {
    fnHeader,
    maxLen,
    agents: encoded.map((e, idx) => {
      const padCount = maxLen - e.rawIds.length;
      const paddedIds = new Array(padCount).fill(padTok).concat(e.rawIds);
      return {
        agent_id: idx,
        name: e.name,
        prompt_text: e.promptText,
        prompt_ids: paddedIds,
        raw_prompt_len: e.rawIds.length,
      };
    }),
  };
}

// ---------------------------------------------------------------------------
// Batched B=16 Constrained SSA-MASK-01 Synthesis Loop on Live GB10
// ---------------------------------------------------------------------------
async function runBatchedB16Superopt(session, tokenizer) {
  const { fnHeader, maxLen, agents } = build16AgentPrompts(tokenizer);
  const params = [
    ['%a', 'i64'],
    ['%b', 'i64'],
  ];
  const returnTy = 'i64';
  const grammarVocab = [
    '%t0',
    '%t1',
    '%t2',
    '%t3',
    '%t4',
    '%t5',
    '%out',
    '%a',
    '%b',
    '=',
    'i64.mul',
    'i64.add',
    'i64.sub',
    'i64.shl',
    'f64.add',
    'buf.load',
    'buf.store',
    '1',
    '3',
    '4',
    '6',
    '8',
    '13',
    '16',
    '17',
    '26',
    '32',
    '65536',
    '1703936',
    'ret',
    '<EOS>',
  ];
  const probeVocab = [...grammarVocab, '%ghost'];

  const b16WallStartMs = performance.now();

  // 1. ONE batched B=16 prefill on GB10
  const prefillLines = [`B16_PREFILL ${maxLen}`];
  for (const ag of agents) {
    prefillLines.push(ag.prompt_ids.join(' '));
  }
  const preResp = await session.sendLines(prefillLines);
  assert(
    preResp.event === 'b16_prefill' && preResp.batch_size === 16,
    `bad b16_prefill: ${JSON.stringify(preResp)}`
  );

  // 2. Per-agent SSA-MASK-01 + BPE Prefix-Trie state
  const states = agents.map((ag) => ({
    ...ag,
    grammarTokens: [],
    bpeIds: [],
    generatedBody: '',
    done: false,
    trieNode: null,
    overrides: 0,
  }));

  let totalBpeSteps = 0;
  let totalGpuMaskUs = 0;
  let totalStepMs = 0;
  let totalHostStepperMs = 0;
  let totalOverrides = 0;
  const maxBpeSteps = 128;

  for (let bpeStep = 0; bpeStep < maxBpeSteps; ++bpeStep) {
    const needStepper = [];
    for (const st of states) {
      if (!st.done && st.trieNode === null) needStepper.push(st);
    }
    if (needStepper.length > 0) {
      const hostT0 = performance.now();
      const maskResp = runJson(STEPPER_BIN, {
        mode: 'mask-ssa-batch',
        params,
        return_ty: returnTy,
        iterate_idx: null,
        prefixes: needStepper.map((s) => s.grammarTokens),
        vocab: probeVocab,
        max_steps: 64,
      });
      for (let i = 0; i < needStepper.length; ++i) {
        const st = needStepper[i];
        assert(
          maskResp.prefix_errors[i].error === null,
          `SSA-MASK-01 rejected agent ${st.agent_id}: ${maskResp.prefix_errors[i].error}`
        );
        const phase = maskResp.phases[i];
        const maskBools = maskResp.masks[i];
        const legalGrammar = grammarVocab.filter((_, idx) => maskBools[idx]);
        if (phase === 'Done') {
          st.done = true;
          st.trieNode = null;
        } else {
          assert(
            legalGrammar.length > 0,
            `empty legal grammar for agent ${st.agent_id} at phase ${JSON.stringify(phase)}`
          );
          st.trieNode = buildBpePrefixTrie(phase, legalGrammar, tokenizer);
        }
      }
      totalHostStepperMs += performance.now() - hostT0;
    }

    if (states.every((s) => s.done)) break;

    const cmdLines = ['B16_STEP_ALLOW'];
    const allowedPerAgent = new Array(16);
    for (let b = 0; b < 16; ++b) {
      const st = states[b];
      if (st.done) {
        allowedPerAgent[b] = [0];
      } else {
        allowedPerAgent[b] = Array.from(st.trieNode.children.keys()).sort((a, c) => a - c);
      }
      cmdLines.push(`${allowedPerAgent[b].length} ${allowedPerAgent[b].join(' ')}`);
    }

    const stepResp = await session.sendLines(cmdLines);
    assert(stepResp.event === 'b16_step', `bad b16_step: ${JSON.stringify(stepResp)}`);
    totalBpeSteps += 1;
    totalGpuMaskUs += stepResp.mask_us;
    totalStepMs += stepResp.step_ms;

    for (let b = 0; b < 16; ++b) {
      const st = states[b];
      if (st.done) continue;
      const cid = stepResp.chosen_ids[b];
      assert(
        st.trieNode.children.has(cid),
        `agent ${b} chose disallowed token ${cid}; allowed=${JSON.stringify(allowedPerAgent[b])}`
      );
      if (cid !== stepResp.unmasked_ids[b]) {
        st.overrides += 1;
        totalOverrides += 1;
      }
      st.bpeIds.push(cid);
      st.trieNode = st.trieNode.children.get(cid);
      if (st.trieNode.leaf !== null) {
        st.grammarTokens.push(st.trieNode.leaf.grammarToken);
        st.generatedBody += st.trieNode.leaf.surface;
        st.trieNode = null;
      }
    }
  }

  const decodeWallMs = performance.now() - b16WallStartMs;

  assert(
    states.every((s) => s.done),
    `not all 16 agents reached Done within ${maxBpeSteps} BPE steps`
  );

  for (const st of states) {
    const decoded = tokenizer.decodeIds(st.bpeIds);
    assert(
      decoded === st.generatedBody,
      `BPE decode mismatch on agent ${st.agent_id}: ${JSON.stringify(decoded)} vs ${JSON.stringify(st.generatedBody)}`
    );
  }

  const totalUsefulBpeTokens = states.reduce((acc, s) => acc + s.bpeIds.length, 0);
  const totalPaddedLaneSlots = totalBpeSteps * 16;
  const paddingSlots = totalPaddedLaneSlots - totalUsefulBpeTokens;
  const gpuLaneStepTokS = Number(
    ((totalPaddedLaneSlots * 1000) / Math.max(1e-3, totalStepMs)).toFixed(2)
  );
  const usefulCodeTokS = Number(
    ((totalUsefulBpeTokens * 1000) / Math.max(1e-3, totalStepMs)).toFixed(2)
  );
  const usefulCodeTokSWall = Number(
    ((totalUsefulBpeTokens * 1000) / Math.max(1e-3, decodeWallMs)).toFixed(2)
  );

  return {
    batch_size: 16,
    prompt_len_aligned: maxLen,
    prefill_ms: preResp.prefill_ms,
    gpu_decode_step_ms: Number(totalStepMs.toFixed(2)),
    host_stepper_and_trie_ms: Number(totalHostStepperMs.toFixed(2)),
    decode_wall_ms: Number(decodeWallMs.toFixed(2)),
    total_lockstep_bpe_steps: totalBpeSteps,
    total_padded_lane_slots: totalPaddedLaneSlots,
    total_generated_bpe_tokens: totalUsefulBpeTokens,
    padding_lane_slots: paddingSlots,
    lane_utilization_pct: Number(
      ((totalUsefulBpeTokens / Math.max(1, totalPaddedLaneSlots)) * 100).toFixed(2)
    ),
    total_mask_overrides: totalOverrides,
    avg_batched_gpu_mask_us: Number((totalGpuMaskUs / Math.max(1, totalBpeSteps)).toFixed(1)),
    gpu_lane_step_tok_s: gpuLaneStepTokS,
    gpu_lane_step_tok_s_note:
      'GPU kernel lockstep lane throughput (includes dummy padding tokens on finished lanes; excludes host masking/IPC and verification)',
    useful_code_tok_s: usefulCodeTokS,
    useful_code_tok_s_note:
      'Non-padding generated code BPE tokens divided by GPU decode step time only',
    useful_code_tok_s_wall: usefulCodeTokSWall,
    useful_code_tok_s_wall_note:
      'Non-padding generated code BPE tokens divided by full decode wall-clock time (prefill + host SSA-MASK-01 + SSH IPC + GPU decode)',
    candidates: states.map((st) => ({
      agent_id: st.agent_id,
      name: st.name,
      bpe_token_count: st.bpeIds.length,
      grammar_token_count: st.grammarTokens.length,
      mask_overrides: st.overrides,
      ssa_source: `${fnHeader}${st.generatedBody}\n`,
    })),
  };
}

// ---------------------------------------------------------------------------
// Downstream Alive2 v21.0 Formal Equivalence + LLVM 21 -O3 -mcpu=native +
// llvm-mca + Live x86_64 Superoptimization Winner Selection
// ---------------------------------------------------------------------------
function countLlvmIrOps(irText) {
  let count = 0;
  for (const line of irText.split('\n')) {
    const t = line.trim();
    if (
      t.includes(' = add ') ||
      t.includes(' = sub ') ||
      t.includes(' = mul ') ||
      t.includes(' = shl ') ||
      t.includes(' = and ') ||
      t.includes(' = or ') ||
      t.includes(' = xor ')
    ) {
      count += 1;
    }
  }
  return count;
}

function parseAsmAndMca(asmText, mcaStdout) {
  let asmInsts = 0;
  let inFn = false;
  const asmLines = [];
  for (const raw of asmText.split('\n')) {
    const t = raw.trim();
    if (t.startsWith('rwkv_poly:')) {
      inFn = true;
      continue;
    }
    if (inFn) {
      if (t.startsWith('.Lfunc_end') || t.startsWith('.size')) break;
      if (!t || t.startsWith('.') || t.startsWith('#')) continue;
      asmInsts += 1;
      asmLines.push(t);
    }
  }
  const rtpMatch = mcaStdout.match(/Block RThroughput:\s*([0-9.]+)/);
  const cycMatch = mcaStdout.match(/Total Cycles:\s*([0-9]+)/);
  const ipcMatch = mcaStdout.match(/IPC:\s*([0-9.]+)/);
  return {
    asm_inst_count: asmInsts,
    asm_instructions: asmLines,
    mca_block_rthroughput: rtpMatch ? Number(rtpMatch[1]) : null,
    mca_total_cycles_100_iters: cycMatch ? Number(cycMatch[1]) : null,
    mca_ipc: ipcMatch ? Number(ipcMatch[1]) : null,
  };
}

function verifyAndBenchmarkCandidates(tmpDir, b16Result) {
  const work = path.join(tmpDir, 'superopt_verify');
  fs.mkdirSync(work, { recursive: true });

  // Lower reference spec
  const refArt = runJson(LOWER_BIN, {
    mode: 'lower-noble-ssa',
    ssa_source: REFERENCE_SPEC_SSA,
  });
  const refLl = path.join(work, 'ref_spec.ll');
  fs.writeFileSync(refLl, refArt.llvm_x86_64_ir);

  const benchCache = new Map(); // alpha_normalized_blake3 -> benchmark metrics
  const evaluated = [];

  for (const cand of b16Result.candidates) {
    const lowRes = runCmd(LOWER_BIN, [], {
      input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: cand.ssa_source }),
    });
    const compiledOk = lowRes.status === 0;
    assert(
      compiledOk,
      `Candidate ${cand.agent_id} (${cand.name}) failed 1st-try lower-noble-ssa:\n${cand.ssa_source}\n${lowRes.stdout}\n${lowRes.stderr}`
    );
    const art = JSON.parse(lowRes.stdout);
    assert(art.fn_name === 'rwkv_poly', `unexpected fn_name: ${art.fn_name}`);
    assert(art.affine_cert.proven_disjoint_buffers === true, 'affine_check failed');
    assert(art.llvm_audit.passed === true, 'llvm_audit failed');

    const rawLl = path.join(work, `cand_${cand.agent_id}_raw.ll`);
    fs.writeFileSync(rawLl, art.llvm_x86_64_ir);
    const rawIrOps = countLlvmIrOps(art.llvm_x86_64_ir);

    // Formal Alive2 v21.0 equivalence check vs reference spec!
    const aliveRes = runCmd(
      ALIVE2_BIN,
      ['--disable-poison-input', '--disable-undef-input', refLl, rawLl],
      { timeout: 60_000 }
    );
    const aliveEquiv =
      aliveRes.status === 0 && aliveRes.stdout.includes('Transformation seems to be correct!');

    let bench = null;
    if (aliveEquiv) {
      if (benchCache.has(art.alpha_normalized_blake3)) {
        bench = benchCache.get(art.alpha_normalized_blake3);
      } else {
        const o3Ll = path.join(work, `cand_${cand.agent_id}_o3.ll`);
        const asmPath = path.join(work, `cand_${cand.agent_id}.s`);
        const objPath = path.join(work, `cand_${cand.agent_id}.o`);
        const cPath = path.join(work, `bench_${cand.agent_id}.c`);
        const binPath = path.join(work, `bench_${cand.agent_id}`);

        assert(
          runCmd(`${LLVM21_BIN}/opt`, [
            '-passes=default<O3>',
            '-mcpu=native',
            '-S',
            rawLl,
            '-o',
            o3Ll,
          ]).status === 0,
          `opt -O3 failed on cand ${cand.agent_id}`
        );
        assert(
          runCmd(`${LLVM21_BIN}/llc`, [
            '-O3',
            '-mcpu=native',
            '-filetype=asm',
            o3Ll,
            '-o',
            asmPath,
          ]).status === 0,
          `llc asm failed on cand ${cand.agent_id}`
        );
        assert(
          runCmd(`${LLVM21_BIN}/llc`, [
            '-O3',
            '-mcpu=native',
            '-filetype=obj',
            o3Ll,
            '-o',
            objPath,
          ]).status === 0,
          `llc obj failed on cand ${cand.agent_id}`
        );

        const asmText = fs.readFileSync(asmPath, 'utf8');
        const mcaRes = runCmd(`${LLVM21_BIN}/llvm-mca`, ['-mcpu=native', asmPath]);
        const mcaInfo = parseAsmAndMca(asmText, mcaRes.status === 0 ? mcaRes.stdout : '');

        // Live x86_64 execution timing (repeated trials for median + IQR) + exact vector parity
        fs.writeFileSync(
          cPath,
          `#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <time.h>

extern int64_t rwkv_poly(int64_t a, int64_t b);
typedef int64_t (*poly_fn_t)(int64_t, int64_t);

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
  volatile poly_fn_t fn = rwkv_poly;
  int64_t vs[5][2] = {{0,0},{1,2},{7,-3},{100,5},{-42,19}};
  for (int i = 0; i < 5; ++i) {
    int64_t got = fn(vs[i][0], vs[i][1]);
    int64_t exp = (int64_t)(((uint64_t)vs[i][0] + (uint64_t)vs[i][1] * 26ULL) * 65536ULL);
    if (got != exp) {
      fprintf(stderr, "mismatch at %d: got=%lld exp=%lld\\n", i, (long long)got, (long long)exp);
      return 3;
    }
  }
  const int TRIALS = 5;
  const int64_t ITERS = 20000000LL;
  int64_t acc = 0;
  // Warmup
  for (int64_t i = 0; i < 1000000LL; ++i) acc ^= fn(i, i + 3);
  double trial_ns[5];
  double total_ms = 0.0;
  for (int tr = 0; tr < TRIALS; ++tr) {
    uint64_t t0 = now_ns();
    for (int64_t i = 0; i < ITERS; ++i) {
      acc ^= fn(i, acc & 1023);
    }
    uint64_t dt_ns = now_ns() - t0;
    trial_ns[tr] = (double)dt_ns / (double)ITERS;
    total_ms += (double)dt_ns / 1e6;
  }
  printf("{\\"trials_ns_per_call\\":[%.4f,%.4f,%.4f,%.4f,%.4f],\\"total_ms\\":%.2f,\\"checksum\\":%lld}\\n",
         trial_ns[0], trial_ns[1], trial_ns[2], trial_ns[3], trial_ns[4],
         total_ms, (long long)acc);
  return 0;
}
`
        );
        assert(
          runCmd(CLANG_BIN, ['-O3', '-march=native', cPath, objPath, '-o', binPath]).status === 0,
          `clang link failed on cand ${cand.agent_id}`
        );
        const execRes = runCmd(binPath, []);
        assert(
          execRes.status === 0,
          `native benchmark failed on cand ${cand.agent_id}: ${execRes.stderr}`
        );
        const timing = JSON.parse(execRes.stdout.trim());
        const stats = computeTrialStats(timing.trials_ns_per_call);

        bench = {
          o3_ir_ops: countLlvmIrOps(fs.readFileSync(o3Ll, 'utf8')),
          elf_obj_bytes: fs.statSync(objPath).size,
          ...mcaInfo,
          trials_ns_per_call: timing.trials_ns_per_call,
          median_ns_per_call: stats.median,
          p25_ns_per_call: stats.p25,
          p75_ns_per_call: stats.p75,
          iqr_ns_per_call: stats.iqr,
          min_ns_per_call: stats.min,
          max_ns_per_call: stats.max,
          live_ns_per_call: stats.median,
          live_bench_ms: timing.total_ms,
          live_exec_verified: true,
        };
        benchCache.set(art.alpha_normalized_blake3, bench);
      }
    }

    evaluated.push({
      agent_id: cand.agent_id,
      name: cand.name,
      compiled_first_try: true,
      alpha_normalized_blake3: art.alpha_normalized_blake3,
      raw_ir_ops: rawIrOps,
      bpe_token_count: cand.bpe_token_count,
      mask_overrides: cand.mask_overrides,
      alive2_equivalent: aliveEquiv,
      ssa_source: cand.ssa_source.trim(),
      benchmark: bench,
    });
  }

  const verified = evaluated.filter((c) => c.alive2_equivalent);
  const rejected = evaluated.filter((c) => !c.alive2_equivalent);
  const uniqueVerifiedHashes = new Set(verified.map((c) => c.alpha_normalized_blake3));
  assert(verified.length >= 4, `expected >= 4 Alive2-verified candidates, got ${verified.length}`);
  assert(
    uniqueVerifiedHashes.size >= 3,
    `expected >= 3 distinct algebraic Alive2-verified forms, got ${uniqueVerifiedHashes.size}`
  );

  // Separate explicit winner selections:
  // 1. fastest_runtime_winner: strictly measured median ns/call first (1% noise tie-break by MCA -> asm insts -> raw IR ops)
  // 2. fewest_insts_winner: static x86_64 instruction count first
  // 3. best_mca_winner: static llvm-mca Block RThroughput first
  const fastestRuntime = selectFastestVerifiedCandidate(verified, 1.0);
  const fewestInsts = selectFewestInstsCandidate(verified);
  const bestMca = selectBestMcaCandidate(verified);

  const formatWinner = (w) => ({
    agent_id: w.agent_id,
    name: w.name,
    alpha_normalized_blake3: w.alpha_normalized_blake3,
    raw_ir_ops: w.raw_ir_ops,
    ssa_source: w.ssa_source,
    benchmark: w.benchmark,
  });

  const refCandidate = evaluated.find(
    (c) => c.alpha_normalized_blake3 === refArt.alpha_normalized_blake3
  );
  const baselineVsWinner = refCandidate?.benchmark
    ? {
        ref_asm_inst_count: refCandidate.benchmark.asm_inst_count,
        fastest_runtime_winner_asm_inst_count: fastestRuntime.benchmark.asm_inst_count,
        fewest_insts_winner_asm_inst_count: fewestInsts.benchmark.asm_inst_count,
        fewest_insts_reduction_pct: Number(
          (
            ((refCandidate.benchmark.asm_inst_count - fewestInsts.benchmark.asm_inst_count) /
              refCandidate.benchmark.asm_inst_count) *
            100
          ).toFixed(1)
        ),
        ref_mca_cycles_100: refCandidate.benchmark.mca_total_cycles_100_iters,
        fastest_runtime_winner_mca_cycles_100: fastestRuntime.benchmark.mca_total_cycles_100_iters,
        best_mca_winner_cycles_100: bestMca.benchmark.mca_total_cycles_100_iters,
        best_mca_cycle_speedup: Number(
          (
            refCandidate.benchmark.mca_total_cycles_100_iters /
            bestMca.benchmark.mca_total_cycles_100_iters
          ).toFixed(3)
        ),
        ref_median_ns_per_call: refCandidate.benchmark.median_ns_per_call,
        ref_iqr_ns_per_call: refCandidate.benchmark.iqr_ns_per_call,
        fastest_runtime_winner_median_ns_per_call: fastestRuntime.benchmark.median_ns_per_call,
        fastest_runtime_winner_iqr_ns_per_call: fastestRuntime.benchmark.iqr_ns_per_call,
        live_speedup_vs_ref_o3: Number(
          (
            refCandidate.benchmark.median_ns_per_call /
            fastestRuntime.benchmark.median_ns_per_call
          ).toFixed(3)
        ),
      }
    : null;
  if (baselineVsWinner) {
    assert(
      baselineVsWinner.fewest_insts_winner_asm_inst_count < baselineVsWinner.ref_asm_inst_count,
      `fewest_insts_winner (${baselineVsWinner.fewest_insts_winner_asm_inst_count} insts) did not beat reference spec (${baselineVsWinner.ref_asm_inst_count} insts)`
    );
  }
  return {
    reference_spec: REFERENCE_SPEC_SSA.trim(),
    total_candidates: evaluated.length,
    compiled_first_try_count: evaluated.filter((c) => c.compiled_first_try).length,
    alive2_verified_count: verified.length,
    alive2_rejected_count: rejected.length,
    unique_verified_algebraic_forms: uniqueVerifiedHashes.size,
    winner_selection_policy: {
      primary_metric: 'median_ns_per_call (5 repeated trials x 20M calls)',
      noise_tie_break_band_pct: 1.0,
      tie_breakers: ['mca_block_rthroughput', 'asm_inst_count', 'raw_ir_ops', 'median_ns_per_call'],
    },
    baseline_vs_winner: baselineVsWinner,
    fastest_runtime_winner: formatWinner(fastestRuntime),
    fewest_insts_winner: formatWinner(fewestInsts),
    best_mca_winner: formatWinner(bestMca),
    winner: formatWinner(fastestRuntime),
    candidates: evaluated,
  };
}

// ---------------------------------------------------------------------------
// Measured-Runtime Winner Ranking Helpers + Explicit Audit Self-Check
// ---------------------------------------------------------------------------
function computeTrialStats(trials) {
  const sorted = [...trials].sort((a, b) => a - b);
  const n = sorted.length;
  const median =
    n % 2 === 1 ? sorted[(n - 1) / 2] : (sorted[n / 2 - 1] + sorted[n / 2]) / 2;
  const p25 = sorted[Math.floor((n - 1) * 0.25)];
  const p75 = sorted[Math.ceil((n - 1) * 0.75)];
  return {
    median: Number(median.toFixed(4)),
    p25: Number(p25.toFixed(4)),
    p75: Number(p75.toFixed(4)),
    iqr: Number((p75 - p25).toFixed(4)),
    min: Number(sorted[0].toFixed(4)),
    max: Number(sorted[n - 1].toFixed(4)),
  };
}

function getMedianNs(cand) {
  const ns = cand?.benchmark?.median_ns_per_call ?? cand?.benchmark?.live_ns_per_call;
  assert(typeof ns === 'number' && Number.isFinite(ns) && ns > 0, `invalid median_ns_per_call on ${cand?.name}`);
  return ns;
}

function selectFastestVerifiedCandidate(candidates, noiseBandPct = 1.0) {
  assert(Array.isArray(candidates) && candidates.length > 0, 'selectFastestVerifiedCandidate requires >= 1 candidate');
  const minMedianNs = Math.min(...candidates.map(getMedianNs));
  const threshold = minMedianNs * (1 + noiseBandPct / 100);
  const withinNoiseBand = candidates.filter((c) => getMedianNs(c) <= threshold);
  const sorted = [...withinNoiseBand].sort((a, b) => {
    const ra = a.benchmark.mca_block_rthroughput ?? 999;
    const rb = b.benchmark.mca_block_rthroughput ?? 999;
    if (ra !== rb) return ra - rb;
    if (a.benchmark.asm_inst_count !== b.benchmark.asm_inst_count) {
      return a.benchmark.asm_inst_count - b.benchmark.asm_inst_count;
    }
    const rawA = a.raw_ir_ops ?? 999;
    const rawB = b.raw_ir_ops ?? 999;
    if (rawA !== rawB) return rawA - rawB;
    return getMedianNs(a) - getMedianNs(b);
  });
  return sorted[0];
}

function selectFewestInstsCandidate(candidates) {
  assert(Array.isArray(candidates) && candidates.length > 0, 'selectFewestInstsCandidate requires >= 1 candidate');
  return [...candidates].sort((a, b) => {
    if (a.benchmark.asm_inst_count !== b.benchmark.asm_inst_count) {
      return a.benchmark.asm_inst_count - b.benchmark.asm_inst_count;
    }
    const ra = a.benchmark.mca_block_rthroughput ?? 999;
    const rb = b.benchmark.mca_block_rthroughput ?? 999;
    if (ra !== rb) return ra - rb;
    const nsDiff = getMedianNs(a) - getMedianNs(b);
    if (nsDiff !== 0) return nsDiff;
    return (a.raw_ir_ops ?? 999) - (b.raw_ir_ops ?? 999);
  })[0];
}

function selectBestMcaCandidate(candidates) {
  assert(Array.isArray(candidates) && candidates.length > 0, 'selectBestMcaCandidate requires >= 1 candidate');
  return [...candidates].sort((a, b) => {
    const ra = a.benchmark.mca_block_rthroughput ?? 999;
    const rb = b.benchmark.mca_block_rthroughput ?? 999;
    if (ra !== rb) return ra - rb;
    const ca = a.benchmark.mca_total_cycles_100_iters ?? 999999;
    const cb = b.benchmark.mca_total_cycles_100_iters ?? 999999;
    if (ca !== cb) return ca - cb;
    const nsDiff = getMedianNs(a) - getMedianNs(b);
    if (nsDiff !== 0) return nsDiff;
    return a.benchmark.asm_inst_count - b.benchmark.asm_inst_count;
  })[0];
}

function verifyWinnerSelectorSelfCheck() {
  // Exact audit counterexample: A(4 insts, 10 ns) vs B(6 insts, 1 ns) -> B MUST win!
  const candA = {
    name: 'A_4insts_10ns',
    raw_ir_ops: 3,
    benchmark: { asm_inst_count: 4, mca_block_rthroughput: 1.0, median_ns_per_call: 10.0 },
  };
  const candB = {
    name: 'B_6insts_1ns',
    raw_ir_ops: 5,
    benchmark: { asm_inst_count: 6, mca_block_rthroughput: 2.0, median_ns_per_call: 1.0 },
  };
  const winAB = selectFastestVerifiedCandidate([candA, candB], 1.0);
  const winBA = selectFastestVerifiedCandidate([candB, candA], 1.0);
  assert(
    winAB.name === 'B_6insts_1ns' && winBA.name === 'B_6insts_1ns',
    `audit counterexample failed: expected B_6insts_1ns, got ${winAB.name} / ${winBA.name}`
  );

  // Within 1% noise band: tie-breaker prefers better MCA / fewer insts
  const candC = {
    name: 'C_6insts_1.000ns',
    raw_ir_ops: 5,
    benchmark: { asm_inst_count: 6, mca_block_rthroughput: 2.0, median_ns_per_call: 1.0 },
  };
  const candD = {
    name: 'D_4insts_1.005ns',
    raw_ir_ops: 3,
    benchmark: { asm_inst_count: 4, mca_block_rthroughput: 1.0, median_ns_per_call: 1.005 },
  };
  const winCD = selectFastestVerifiedCandidate([candC, candD], 1.0);
  assert(
    winCD.name === 'D_4insts_1.005ns',
    `1% noise-band tie-break failed: expected D_4insts_1.005ns, got ${winCD.name}`
  );

  // Outside 1% noise band: strictly faster runtime wins despite more insts
  const candE = {
    name: 'E_4insts_1.025ns',
    raw_ir_ops: 3,
    benchmark: { asm_inst_count: 4, mca_block_rthroughput: 1.0, median_ns_per_call: 1.025 },
  };
  const winCE = selectFastestVerifiedCandidate([candC, candE], 1.0);
  assert(
    winCE.name === 'C_6insts_1.000ns',
    `outside-noise runtime check failed: expected C_6insts_1.000ns, got ${winCE.name}`
  );

  return {
    passed: true,
    audit_counterexample_A_4inst_10ns_vs_B_6inst_1ns: winAB.name,
    within_1pct_tiebreak_winner: winCD.name,
    outside_1pct_faster_runtime_winner: winCE.name,
  };
}

// ---------------------------------------------------------------------------
// Immutable Provenance Collection (Local Tools + Remote GB10 Model Digests)
// ---------------------------------------------------------------------------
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

function collectProvenance(localTokPath, emitJson, ready) {
  const tokDigest = sha256File(localTokPath);
  const lowerDigest = sha256File(LOWER_BIN);
  const stepperDigest = sha256File(STEPPER_BIN);
  const gitRev = versionLine('git', ['-C', WORKSPACE, 'rev-parse', 'HEAD']);

  // Compute exact model.safetensors size, full SHA-256, safetensors JSON header SHA-256, and remote GCC version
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
  const remoteModelRes = runCmd('ssh', [SPARK_HOST, remoteScript]);
  assert(
    remoteModelRes.status === 0,
    `failed to collect remote model provenance on ${SPARK_HOST}: ${remoteModelRes.stderr}`
  );
  const modelDigest = JSON.parse(remoteModelRes.stdout.trim());
  const sparkGccVer = versionLine('ssh', [SPARK_HOST, `${SPARK_GCC} --version`]);

  return {
    recorded_at_utc: new Date().toISOString(),
    git_commit: gitRev,
    host_cpu: os.cpus()[0]?.model || 'unknown',
    host_arch: `${os.platform()}-${os.arch()}`,
    gpu_host: SPARK_HOST,
    gpu_device: ready.device,
    model_dir: MODEL_DIR,
    model_name: emitJson.model_name,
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
    },
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
async function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw34_'));
  let session = null;
  try {
    console.log(
      '=== GPU-HW-34: Hardware Tensor-Core BF16 mma.sync (B=64) + Batched B=16 Constrained Neural Superoptimization ==='
    );

    // 0. Audit self-check on measured-runtime winner selector (reproduces A(4 insts, 10 ns) vs B(6 insts, 1 ns))
    const winnerSelfCheck = verifyWinnerSelectorSelfCheck();
    console.log(
      `  [0/5] Winner-selector self-check PASS (A(4 insts, 10ns) vs B(6 insts, 1ns) -> ${winnerSelfCheck.audit_counterexample_A_4inst_10ns_vs_B_6inst_1ns})`
    );

    // 1. Emit 20 PTX kernels + unified C runner via CLI subcommand (and check JSON mode!)
    const emitDir = path.join(tmpDir, 'emit');
    const emitRes = runCmd(LOWER_BIN, ['emit-rwkv7-tensor-superopt', '--out-dir', emitDir]);
    assert(
      emitRes.status === 0,
      `emit-rwkv7-tensor-superopt CLI failed:\n${emitRes.stdout}\n${emitRes.stderr}`
    );
    const emitJson = JSON.parse(emitRes.stdout);
    assert(emitJson.kernel_names.length === 20, `expected 20 PTX kernels, got ${emitJson.kernel_names.length}`);
    assert(emitJson.kernel_names.includes('noble_bf16_mma_b64'), 'missing noble_bf16_mma_b64');
    assert(
      emitJson.kernel_names.includes('noble_apply_logit_mask_batched_f32'),
      'missing noble_apply_logit_mask_batched_f32'
    );
    assert(
      emitJson.kernel_names.includes('noble_argmax_batched_f32'),
      'missing noble_argmax_batched_f32'
    );
    const jsonModeCheck = runJson(LOWER_BIN, { mode: 'emit-rwkv7-tensor-superopt' });
    assert(
      jsonModeCheck.ptx_blake3 === emitJson.ptx_blake3,
      'JSON mode and CLI mode ptx_blake3 mismatch'
    );
    console.log(
      `  [1/5] Emitted 20 PTX 8.0 kernels (ptx_blake3=${emitJson.ptx_blake3.slice(0, 16)}...) + unified CUDA runner`
    );

    // 2. Deploy to spark-e442:/tmp/noble_hw34_tensor_superopt, compile C runner, fetch tokenizer.json
    assert(
      runCmd('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0,
      'ssh mkdir on spark-e442 failed'
    );
    assert(
      runCmd('scp', [
        '-q',
        emitJson.ptx_path,
        emitJson.runner_c_path,
        `${SPARK_HOST}:${REMOTE_DIR}/`,
      ]).status === 0,
      'scp to spark-e442 failed'
    );
    const compileRes = runCmd('ssh', [
      SPARK_HOST,
      `${SPARK_GCC} -O3 ${REMOTE_DIR}/rwkv7_tensor_superopt_runner.c -lm -ldl -o ${REMOTE_DIR}/rwkv7_tensor_superopt_runner`,
    ]);
    assert(
      compileRes.status === 0,
      `gcc compile on spark-e442 failed:\n${compileRes.stdout}\n${compileRes.stderr}`
    );

    const localTokPath = path.join(tmpDir, 'tokenizer.json');
    assert(
      runCmd('scp', ['-q', `${SPARK_HOST}:${MODEL_DIR}/tokenizer.json`, localTokPath]).status === 0,
      'scp tokenizer.json failed'
    );
    const tokenizer = loadTokenizer(localTokPath);
    assert(tokenizer.vocabSize === VOCAB_SIZE, `expected 65536 vocab, got ${tokenizer.vocabSize}`);
    console.log(
      `  [2/5] Compiled runner on ${SPARK_HOST}:${REMOTE_DIR} and loaded real ${tokenizer.vocabSize}-vocab tokenizer.json`
    );

    // 3. Launch live GB10 runner session once for selftests + Part A + Part B
    const child = spawn(
      'ssh',
      [
        '-T',
        SPARK_HOST,
        `${REMOTE_DIR}/rwkv7_tensor_superopt_runner ${REMOTE_DIR}/rwkv7_tensor_superopt_noble.ptx ${MODEL_DIR}/model.safetensors`,
      ],
      { stdio: ['pipe', 'pipe', 'pipe'] }
    );
    session = new Gb10Session(child);
    const ready = await session.nextJson();
    assert(ready.event === 'ready' && ready.kernels === 20, `bad ready: ${JSON.stringify(ready)}`);

    const mmaTest = await session.send('SELFTEST_MMA');
    assert(mmaTest.passed === true, `SELFTEST_MMA failed: ${JSON.stringify(mmaTest)}`);
    const maskTest = await session.send('SELFTEST_MASK_BATCH');
    assert(maskTest.passed === true, `SELFTEST_MASK_BATCH failed: ${JSON.stringify(maskTest)}`);
    console.log(
      `  [3/5] Live ${ready.device}: loaded ${(ready.weights_bytes / 1e9).toFixed(2)} GB BF16 in ${ready.load_ms}ms | SELFTEST_MMA PASS (max_err=${mmaTest.max_abs_err}) | SELFTEST_MASK_BATCH PASS (B=16x65536 in ${maskTest.elapsed_us}us)`
    );

    // 4. Part A: Head-to-head B=64 Hardware Tensor Core mma.sync BF16 vs FP32-unpacked B=64
    const p0Ids = tokenizer.encodeText(PROMPT_0);
    const p1Ids = tokenizer.encodeText(PROMPT_1);
    const partA = await session.send(
      `BENCH_PART_A ${GEN_TOKENS} ${p0Ids.join(',')} ${p1Ids.join(',')}`
    );
    assert(partA.event === 'bench_part_a', `bad bench_part_a: ${JSON.stringify(partA)}`);
    const p0Text = tokenizer.decodeIds(partA.b64_mma_bf16.stream0_ids);
    const p1Text = tokenizer.decodeIds(partA.b64_mma_bf16.stream1_ids);
    partA.b64_mma_bf16.stream0_completion = p0Text;
    partA.b64_mma_bf16.stream1_completion = p1Text;

    console.log(
      `  [4/5] Part A (B=64 1.5B RWKV-7 on GB10):`
    );
    console.log(
      `        FP32-unpacked B=64 (HW-32):   ${partA.b64_fp32_unpacked.aggregate_tok_s} tok/s (${partA.b64_fp32_unpacked.per_stream_tok_s} tok/s/stream)`
    );
    console.log(
      `        Tensor-Core mma.sync BF16:    ${partA.b64_mma_bf16.aggregate_tok_s} tok/s (${partA.b64_mma_bf16.per_stream_tok_s} tok/s/stream, ${partA.b64_mma_bf16.speedup_vs_fp32_b64}x vs FP32 B=64)`
    );
    console.log(
      `        Parity vs B=1 baseline:       stream0=${partA.b64_mma_bf16.stream0_matches}/${GEN_TOKENS} (exact=${partA.b64_mma_bf16.stream0_exact}), stream1=${partA.b64_mma_bf16.stream1_matches}/${GEN_TOKENS} (exact=${partA.b64_mma_bf16.stream1_exact})`
    );
    console.log(
      `        Step-0 65,536-logit vs CPU:   top1_match=${partA.b64_mma_bf16.step0_verify.top1_match}, cosine_sim=${partA.b64_mma_bf16.step0_verify.cosine_sim_vs_cpu_fp32}, mean_abs_err=${partA.b64_mma_bf16.step0_verify.mean_abs_err_vs_cpu_fp32}, max_abs_err=${partA.b64_mma_bf16.step0_verify.max_abs_err_vs_cpu_fp32}`
    );
    console.log(`        Prompt 0: "${PROMPT_0}${p0Text}"`);
    console.log(`        Prompt 1: "${PROMPT_1}${p1Text}"`);

    assert(
      partA.b64_mma_bf16.aggregate_tok_s > partA.b64_fp32_unpacked.aggregate_tok_s,
      `Tensor Core B=64 (${partA.b64_mma_bf16.aggregate_tok_s}) must beat FP32-unpacked B=64 (${partA.b64_fp32_unpacked.aggregate_tok_s})`
    );
    assert(
      partA.b64_mma_bf16.stream0_exact === true && partA.b64_mma_bf16.stream1_exact === true,
      `B=64 Tensor Core must match 20/20 tokens on streams 0 & 1 (got ${partA.b64_mma_bf16.stream0_matches}/20, ${partA.b64_mma_bf16.stream1_matches}/20)`
    );
    assert(
      partA.b64_mma_bf16.step0_verify.top1_match === true,
      `step0 top1 mismatch: ${JSON.stringify(partA.b64_mma_bf16.step0_verify)}`
    );
    assert(
      partA.b64_mma_bf16.step0_verify.cosine_sim_vs_cpu_fp32 > 0.9999,
      `step0 cosine_sim_vs_cpu_fp32 <= 0.9999: ${partA.b64_mma_bf16.step0_verify.cosine_sim_vs_cpu_fp32}`
    );
    assert(
      partA.b64_mma_bf16.step0_verify.max_abs_err_vs_cpu_fp32 < 0.25,
      `step0 max_abs_err_vs_cpu_fp32 >= 0.25: ${partA.b64_mma_bf16.step0_verify.max_abs_err_vs_cpu_fp32}`
    );

    // 5. Part B: Batched B=16 Constrained SSA-MASK-01 Neural Superoptimization on GB10
    const partBWallStartMs = performance.now();
    const b16Gen = await runBatchedB16Superopt(session, tokenizer);
    await session.close();
    session = null;

    const verifyStartMs = performance.now();
    const superopt = verifyAndBenchmarkCandidates(tmpDir, b16Gen);
    const verifyAndBenchMs = performance.now() - verifyStartMs;
    const e2ePartBWallMs = performance.now() - partBWallStartMs;
    const e2eVerifiedCandidatesPerSec = Number(
      ((superopt.alive2_verified_count * 1000) / Math.max(1e-3, e2ePartBWallMs)).toFixed(3)
    );

    const provenance = collectProvenance(localTokPath, emitJson, ready);

    console.log(
      `  [5/5] Part B (Batched B=16 Constrained SSA-MASK-01 Neural Superoptimization):`
    );
    console.log(
      `        GPU kernel padded lanes:      ${b16Gen.gpu_lane_step_tok_s} tok/s (${b16Gen.total_lockstep_bpe_steps} lockstep steps x 16 = ${b16Gen.total_padded_lane_slots} slots, ${b16Gen.padding_lane_slots} padding, ${b16Gen.lane_utilization_pct}% util, avg mask=${b16Gen.avg_batched_gpu_mask_us}us)`
    );
    console.log(
      `        Useful code tok/s:            ${b16Gen.useful_code_tok_s} tok/s (GPU step time only) | ${b16Gen.useful_code_tok_s_wall} tok/s (full decode wall=${b16Gen.decode_wall_ms}ms incl. host mask + SSH IPC)`
    );
    console.log(
      `        E2E verified candidates/sec:  ${e2eVerifiedCandidatesPerSec} cand/s (${superopt.alive2_verified_count} Alive2-verified / ${(e2ePartBWallMs / 1000).toFixed(2)}s total wall incl. lowering, Alive2, & benchmarking)`
    );
    console.log(
      `        1st-try compilation:          ${superopt.compiled_first_try_count}/${superopt.total_candidates} passed lower-noble-ssa (100%)`
    );
    console.log(
      `        Alive2 v21.0 formal equiv:    ${superopt.alive2_verified_count}/${superopt.total_candidates} PROVED equivalent (${superopt.unique_verified_algebraic_forms} distinct algebraic forms), ${superopt.alive2_rejected_count} rejected`
    );
    console.log(
      `        Fastest runtime winner:       ${superopt.fastest_runtime_winner.name} (median=${superopt.fastest_runtime_winner.benchmark.median_ns_per_call} ns/call, IQR=${superopt.fastest_runtime_winner.benchmark.iqr_ns_per_call} ns, ${superopt.fastest_runtime_winner.benchmark.asm_inst_count} insts, mca RThroughput=${superopt.fastest_runtime_winner.benchmark.mca_block_rthroughput})`
    );
    console.log(
      `        Fewest x86_64 insts winner:   ${superopt.fewest_insts_winner.name} (${superopt.fewest_insts_winner.benchmark.asm_inst_count} insts, median=${superopt.fewest_insts_winner.benchmark.median_ns_per_call} ns/call, mca RThroughput=${superopt.fewest_insts_winner.benchmark.mca_block_rthroughput})`
    );
    console.log(
      `        Best llvm-mca winner:         ${superopt.best_mca_winner.name} (mca RThroughput=${superopt.best_mca_winner.benchmark.mca_block_rthroughput}, cycles/100=${superopt.best_mca_winner.benchmark.mca_total_cycles_100_iters}, median=${superopt.best_mca_winner.benchmark.median_ns_per_call} ns/call)`
    );
    if (superopt.baseline_vs_winner) {
      const bv = superopt.baseline_vs_winner;
      console.log(
        `        Ref -O3 vs winners:           insts ${bv.ref_asm_inst_count}->${bv.fewest_insts_winner_asm_inst_count} (-${bv.fewest_insts_reduction_pct}% fewest-insts), mca cycles ${bv.ref_mca_cycles_100}->${bv.best_mca_winner_cycles_100} (${bv.best_mca_cycle_speedup}x best-mca), live median ${bv.ref_median_ns_per_call}->${bv.fastest_runtime_winner_median_ns_per_call} ns/call (${bv.live_speedup_vs_ref_o3}x fastest-runtime)`
      );
    }
    console.log(
      `        Fastest-runtime noble-ssa/0:\n${superopt.fastest_runtime_winner.ssa_source.split('\n').map((l) => '          ' + l).join('\n')}`
    );

    const report = {
      schema: 'noble-milestone-34/v2',
      status: 'pass',
      provenance,
      evidence_classification: {
        proved: [
          'Alive2 v21.0 bounded refinement (with --disable-poison-input --disable-undef-input) between lowered reference spec LLVM IR and each Alive2-verified acyclic candidate IR',
          'Static affine buffer disjointness certificate (affine_check) and LLVM provenance audit on every lowered candidate',
        ],
        empirically_checked: [
          'Winner-selector self-check reproducing A(4 insts, 10 ns) vs B(6 insts, 1 ns) -> selects B',
          'Live x86_64 execution on 5 test vectors + 5 repeated timing trials (20M calls/trial, median & IQR) per distinct verified algebraic form',
          'On-GPU SELFTEST_MMA and SELFTEST_MASK_BATCH unit checks on NVIDIA GB10',
          'Part A B=64 Tensor-Core BF16 mma.sync vs B=1 20/20 token parity on streams 0 & 1 and step-0 65,536-logit cosine similarity vs CPU FP32',
        ],
        assumed: [
          'Linux kernel, CUDA Driver API (libcuda.so), NVIDIA GB10 GPU microcode, and SSH transport integrity',
          'LLVM 21 opt/llc x86_64 codegen soundness, Clang 21 linking, GCC 15.3 remote runner compilation, and CLOCK_MONOTONIC stability',
        ],
        untested: [
          'Non-hinted zero-shot generalization (Part B prompts here explicitly suggest algebraic forms to test batched superopt ranking; see hw42c-neutral-ablation-receipt.json for strictly non-hinted unseen-task evaluation)',
          'Long-horizon thermal throttling or multi-socket NUMA variance on x86_64 host timing',
        ],
      },
      winner_selector_self_check: winnerSelfCheck,
      model_name: emitJson.model_name,
      device: ready.device,
      weights_bytes: ready.weights_bytes,
      load_ms: ready.load_ms,
      ptx_kernel_count: emitJson.kernel_names.length,
      ptx_blake3: emitJson.ptx_blake3,
      runner_c_blake3: emitJson.runner_c_blake3,
      selftests: {
        mma_b64: mmaTest,
        mask_batch_b16: maskTest,
      },
      part_a_tensor_core_b64: partA,
      part_b_batched_superopt: {
        prompting_disclosure:
          'Part B uses 14 strategy-guided prompts + 2 open prompts for rwkv_poly to stress-test batched B=16 constrained superopt diversity and winner ranking. For strictly non-hinted generalization, see hw42c-neutral-ablation-receipt.json.',
        gpu_generation: {
          batch_size: b16Gen.batch_size,
          prompt_len_aligned: b16Gen.prompt_len_aligned,
          prefill_ms: b16Gen.prefill_ms,
          gpu_decode_step_ms: b16Gen.gpu_decode_step_ms,
          host_stepper_and_trie_ms: b16Gen.host_stepper_and_trie_ms,
          decode_wall_ms: b16Gen.decode_wall_ms,
          total_lockstep_bpe_steps: b16Gen.total_lockstep_bpe_steps,
          total_padded_lane_slots: b16Gen.total_padded_lane_slots,
          total_generated_bpe_tokens: b16Gen.total_generated_bpe_tokens,
          padding_lane_slots: b16Gen.padding_lane_slots,
          lane_utilization_pct: b16Gen.lane_utilization_pct,
          total_mask_overrides: b16Gen.total_mask_overrides,
          avg_batched_gpu_mask_us: b16Gen.avg_batched_gpu_mask_us,
          gpu_lane_step_tok_s: b16Gen.gpu_lane_step_tok_s,
          gpu_lane_step_tok_s_note: b16Gen.gpu_lane_step_tok_s_note,
          useful_code_tok_s: b16Gen.useful_code_tok_s,
          useful_code_tok_s_note: b16Gen.useful_code_tok_s_note,
          useful_code_tok_s_wall: b16Gen.useful_code_tok_s_wall,
          useful_code_tok_s_wall_note: b16Gen.useful_code_tok_s_wall_note,
        },
        end_to_end_throughput: {
          verify_and_bench_ms: Number(verifyAndBenchMs.toFixed(2)),
          e2e_wall_ms: Number(e2ePartBWallMs.toFixed(2)),
          alive2_verified_candidates: superopt.alive2_verified_count,
          e2e_verified_candidates_per_sec: e2eVerifiedCandidatesPerSec,
          e2e_verified_candidates_per_sec_note:
            'Alive2-verified candidates divided by full wall-clock time (prefill + host SSA-MASK-01 + SSH IPC + GPU decode + lowering + Alive2 + opt/llc/mca + native x86_64 trials)',
        },
        superoptimization: superopt,
      },
    };

    const outArgIdx = process.argv.indexOf('--out');
    if (outArgIdx >= 0 && process.argv[outArgIdx + 1]) {
      const outPath = process.argv[outArgIdx + 1];
      fs.mkdirSync(path.dirname(outPath), { recursive: true });
      fs.writeFileSync(outPath, JSON.stringify(report, null, 2) + '\n');
    }
    console.log('\n=== MILESTONE GPU-HW-34 PASSED ===');
    console.log(JSON.stringify(report, null, 2));
  } finally {
    if (session) await session.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
