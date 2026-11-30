#!/usr/bin/env bun
/**
 * GPU-HW-45B: End-to-End Proof-Carrying ELF + Consumer-Reconstructed Binary Translation Validator
 *
 * Compiles 26 real tasks from `crossover-corpus-100.json` + `hw44-heldout-paraphrased-50.json`
 * (spanning T1-T3, including `lea`, `imul`, shifts, masks, bitwise, `lt`/`eq`, and `if`/`cmov`
 * tasks) through the real LLVM 21 pipeline (`noble-gpu-lower` -> `opt -passes=default<O3>` ->
 * `llc -O2 -relocation-model=pic -filetype=obj` -> `clang -shared` ELF64 `.so`), proves every
 * ELF with `prove-elf-btv` (embedding `.note.noble.proof`), independently verifies every ELF
 * from scratch with `verify-elf-pcc` (zero compiler / note trust), and executes 6 hostile
 * red-team adversarial attacks asserting 6/6 fail-closed rejections.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const TARGET_ROOT = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-pcc-elf';
const GPU_LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(TARGET_ROOT, 'release', 'noble-gpu-lower');
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OPT_BIN = path.join(LLVM21_BIN, 'opt');
const LLC_BIN = path.join(LLVM21_BIN, 'llc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const READELF_BIN =
  process.env.NOBLE_READELF_BIN ||
  '/etc/profiles/per-user/brittonr/bin/readelf';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

function resolveProofDir() {
  if (process.env.NOBLE_PROOF_DIR) {
    return path.resolve(process.env.NOBLE_PROOF_DIR);
  }
  const argIdx = process.argv.indexOf('--proof-dir');
  if (argIdx >= 0 && process.argv[argIdx + 1]) {
    return path.resolve(process.argv[argIdx + 1]);
  }
  const localProofs = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
  if (
    fs.existsSync(path.join(localProofs, 'NobleSsaSem.lean')) &&
    fs.existsSync(path.join(localProofs, 'X86_64Sem.lean'))
  ) {
    return localProofs;
  }
  const coordProofs = '/home/brittonr/git/noble/verification/gpu-lower/proofs';
  if (
    fs.existsSync(path.join(coordProofs, 'NobleSsaSem.lean')) &&
    fs.existsSync(path.join(coordProofs, 'X86_64Sem.lean'))
  ) {
    return coordProofs;
  }
  return localProofs;
}

const PROOF_DIR = resolveProofDir();
const FROZEN_CORPUS_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'crossover-corpus-100.json');
const HELDOUT_CORPUS_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'hw44-heldout-paraphrased-50.json');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw45-pcc-btv-receipt.json'
);

// 26 real tasks across T1-T3 from BOTH corpora covering lea, imul, shifts, masks, bitwise, lt/eq, and if/cmov
const SELECTED_FROZEN_IDS = [
  'T1_01', // add -> lea
  'T1_03', // mul -> imul r,r
  'T1_04', // mul 26 -> imul/lea
  'T1_05', // 3x+1 -> lea
  'T1_07', // shl + or
  'T1_15', // lt 0 -> shr 63
  'T2_04', // abs(x) -> neg + lt + if/cmov
  'T2_05', // |a-b| -> sub + lt + if/cmov
  'T2_07', // byte2 + b -> shr + and + add
  'T2_10', // clamp(0, 64) -> nested if/cmov
  'T2_11', // eq_select_add -> eq + if/cmov
  'T2_16', // bit_fold -> shl + shr + xor
  'T3_04', // xor_mul31_mask1024 -> mul + xor + and + add
  'T3_09', // max_minus_min_p7 -> lt + if + sub + add
  'T3_10', // bitfield_combine -> shl + shr + and + mul + add
  'T3_14', // abs_diff_scale -> sub + shl + lt + if + add
];

const SELECTED_HELDOUT_IDS = [
  'H1_01', // extract_octet1 -> shr + and
  'H1_03', // ones_complement -> neg + sub
  'H1_04', // fivefold_minus_three -> lea + sub
  'H1_09', // kronecker_origin -> eq/sete
  'H2_02', // clamp_unsigned_byte -> nested if/cmov
  'H2_03', // rectified_triple -> lt + if + mul
  'H2_07', // monus_excess -> sub + lt + if/cmov
  'H2_10', // byte_gray_code -> shr + xor + and
  'H3_01', // octet1_scale11_low5 -> shr + and + mul + add
  'H3_03', // three_way_signum -> neg + lt + eq + nested if
];

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function parseJsonOrThrow(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed parsing JSON from ${label}: ${err.message}\nRAW:\n${raw}`);
  }
}

/**
 * Independent JS ELF64 `.note.noble.proof` forger used by hostile red-team attacks
 * (Attacks 2, 3, 4, 5) to craft adversarial ELFs with arbitrary `.note.noble.proof` payloads
 * without touching `.text` or any loadable segment.
 */
function forgePccNoteInElf(elfBuf, noteObj) {
  const SHT_NOTE = 7;
  const PCC_NOTE_TYPE_PROOF = 0x4e424c50;
  const NOTE_SECTION = '.note.noble.proof';

  const alignUp = (n, a) => (n + a - 1) & ~(a - 1);

  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shdrs = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    shdrs.push(Buffer.from(elfBuf.subarray(off, off + shentsize)));
  }

  const shstrOff = Number(shdrs[shstrndx].readBigUInt64LE(24));
  const shstrSize = Number(shdrs[shstrndx].readBigUInt64LE(32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const readName = (nameOff) => {
    let end = nameOff;
    while (end < shstrBuf.length && shstrBuf[end] !== 0) end++;
    return shstrBuf.subarray(nameOff, end).toString('utf8');
  };

  // Encode Elf64_Nhdr payload
  const owner = Buffer.from('NOBLE\0', 'utf8');
  const desc = Buffer.from(JSON.stringify(noteObj) + '\0', 'utf8');
  const ownerPad = alignUp(owner.length, 4) - owner.length;
  const descPad = alignUp(desc.length, 4) - desc.length;
  const nhdr = Buffer.alloc(12);
  nhdr.writeUInt32LE(owner.length, 0);
  nhdr.writeUInt32LE(desc.length, 4);
  nhdr.writeUInt32LE(PCC_NOTE_TYPE_PROOF, 8);
  const notePayload = Buffer.concat([
    nhdr,
    owner,
    Buffer.alloc(ownerPad),
    desc,
    Buffer.alloc(descPad),
  ]);

  const chunks = [Buffer.from(elfBuf)];
  let curLen = elfBuf.length;

  const padTo8 = () => {
    const next = alignUp(curLen, 8);
    if (next > curLen) {
      chunks.push(Buffer.alloc(next - curLen));
      curLen = next;
    }
  };

  padTo8();
  const noteOff = curLen;
  chunks.push(notePayload);
  curLen += notePayload.length;

  let existingIdx = -1;
  for (let i = 0; i < shdrs.length; i++) {
    if (readName(shdrs[i].readUInt32LE(0)) === NOTE_SECTION) {
      existingIdx = i;
      break;
    }
  }

  if (existingIdx >= 0) {
    const s = shdrs[existingIdx];
    s.writeUInt32LE(SHT_NOTE, 4);
    s.writeBigUInt64LE(0n, 8);
    s.writeBigUInt64LE(0n, 16);
    s.writeBigUInt64LE(BigInt(noteOff), 24);
    s.writeBigUInt64LE(BigInt(notePayload.length), 32);
    s.writeBigUInt64LE(4n, 48);
    s.writeBigUInt64LE(0n, 56);
  } else {
    const nameOff = shstrBuf.length;
    const newShstr = Buffer.concat([shstrBuf, Buffer.from(NOTE_SECTION + '\0', 'utf8')]);
    padTo8();
    const newShstrOff = curLen;
    chunks.push(newShstr);
    curLen += newShstr.length;
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstrOff), 24);
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstr.length), 32);

    const newShdr = Buffer.alloc(shentsize);
    newShdr.writeUInt32LE(nameOff, 0);
    newShdr.writeUInt32LE(SHT_NOTE, 4);
    newShdr.writeBigUInt64LE(0n, 8);
    newShdr.writeBigUInt64LE(0n, 16);
    newShdr.writeBigUInt64LE(BigInt(noteOff), 24);
    newShdr.writeBigUInt64LE(BigInt(notePayload.length), 32);
    newShdr.writeBigUInt64LE(4n, 48);
    shdrs.push(newShdr);
  }

  padTo8();
  const newShoff = curLen;
  for (const s of shdrs) {
    chunks.push(s);
    curLen += s.length;
  }

  const out = Buffer.concat(chunks);
  out.writeBigUInt64LE(BigInt(newShoff), 40);
  out.writeUInt16LE(shdrs.length, 60);
  return out;
}

function compileSsaToElf(ssaSource, fnName, workDir, tag) {
  const ssaPath = path.join(workDir, `${tag}.nssa`);
  const llPath = path.join(workDir, `${tag}.ll`);
  const optLlPath = path.join(workDir, `${tag}.opt.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);

  fs.writeFileSync(ssaPath, ssaSource, 'utf8');

  const lowerRes = runCmd(GPU_LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
  });
  assert.equal(lowerRes.status, 0, `lower-noble-ssa failed for ${tag}: ${lowerRes.stdout} ${lowerRes.stderr}`);
  const lowerJson = parseJsonOrThrow(lowerRes.stdout, `lower-noble-ssa(${tag})`);
  fs.writeFileSync(llPath, lowerJson.llvm_x86_64_ir, 'utf8');

  const optRes = runCmd(OPT_BIN, ['-passes=default<O3>', '-S', llPath, '-o', optLlPath]);
  assert.equal(optRes.status, 0, `opt -O3 failed for ${tag}: ${optRes.stderr}`);

  const llcRes = runCmd(LLC_BIN, [
    '-O2',
    '-relocation-model=pic',
    '-filetype=obj',
    optLlPath,
    '-o',
    objPath,
  ]);
  assert.equal(llcRes.status, 0, `llc -O2 failed for ${tag}: ${llcRes.stderr}`);

  const linkRes = runCmd(CLANG_BIN, ['-shared', '-o', soPath, objPath]);
  assert.equal(linkRes.status, 0, `clang -shared failed for ${tag}: ${linkRes.stderr}`);

  const dumpRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
  assert.equal(dumpRes.status, 0, `llvm-objdump failed for ${tag}: ${dumpRes.stderr}`);

  // Extract instruction mnemonics from disassembly
  const mnemonics = [];
  for (const line of dumpRes.stdout.split('\n')) {
    const m = line.match(/^\s*[0-9a-f]+:\s+(?:[0-9a-f]{2}\s+)+\s*([a-z][a-z0-9]*)/i);
    if (m) mnemonics.push(m[1].toLowerCase());
  }

  return { ssaPath, llPath, optLlPath, objPath, soPath, mnemonics, disasm: dumpRes.stdout };
}

function main() {
  const startAll = Date.now();
  assert.ok(fs.existsSync(GPU_LOWER_BIN), `Missing noble-gpu-lower binary: ${GPU_LOWER_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing pinned Lean 4.35 binary: ${LEAN_BIN}`);
  assert.ok(
    fs.existsSync(path.join(PROOF_DIR, 'NobleSsaSem.lean')),
    `Missing NobleSsaSem.lean in ${PROOF_DIR}`
  );
  assert.ok(
    fs.existsSync(path.join(PROOF_DIR, 'X86_64Sem.lean')),
    `Missing X86_64Sem.lean in ${PROOF_DIR}`
  );

  const frozen = JSON.parse(fs.readFileSync(FROZEN_CORPUS_PATH, 'utf8'));
  const heldout = JSON.parse(fs.readFileSync(HELDOUT_CORPUS_PATH, 'utf8'));
  const frozenMap = new Map(frozen.tasks.map((t) => [t.id, { ...t, split: 'crossover-corpus-100' }]));
  const heldoutMap = new Map(
    heldout.tasks.map((t) => [t.id, { ...t, split: 'hw44-heldout-paraphrased-50' }])
  );

  const tasks = [
    ...SELECTED_FROZEN_IDS.map((id) => {
      const t = frozenMap.get(id);
      assert.ok(t, `Missing frozen task ${id}`);
      return t;
    }),
    ...SELECTED_HELDOUT_IDS.map((id) => {
      const t = heldoutMap.get(id);
      assert.ok(t, `Missing heldout task ${id}`);
      return t;
    }),
  ];
  assert.ok(tasks.length >= 20, `Expected >= 20 tasks, got ${tasks.length}`);

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw45-pcc-btv-'));
  console.log(`[HW-45B] Working dir: ${workDir}`);
  console.log(`[HW-45B] Proof dir:   ${PROOF_DIR}`);
  console.log(`[HW-45B] Tasks:       ${tasks.length} (${SELECTED_FROZEN_IDS.length} frozen + ${SELECTED_HELDOUT_IDS.length} heldout)`);

  const taskResults = [];
  const allMnemonics = new Set();
  let proveOk = 0;
  let verifyOk = 0;
  let totalProveLeanMs = 0;
  let totalVerifyLeanMs = 0;
  let leanVersion = '';
  let anchorTaskArtifacts = null;

  for (const task of tasks) {
    const compiled = compileSsaToElf(task.reference_ssa, task.fn_name, workDir, task.id);
    for (const mn of compiled.mnemonics) allMnemonics.add(mn);

    const pccSoPath = path.join(workDir, `${task.id}.pcc.so`);
    const proveRes = runCmd(GPU_LOWER_BIN, [
      'prove-elf-btv',
      '--elf',
      compiled.soPath,
      '--ssa',
      compiled.ssaPath,
      '--fn',
      task.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--out-elf',
      pccSoPath,
    ]);
    assert.equal(
      proveRes.status,
      0,
      `prove-elf-btv FAILED for ${task.id} (${task.fn_name}):\n${proveRes.stdout}\n${proveRes.stderr}`
    );
    const proveJson = parseJsonOrThrow(proveRes.stdout, `prove-elf-btv(${task.id})`);
    assert.equal(proveJson.proved, true);
    assert.equal(proveJson.btv_proved, true);
    assert.ok(!proveJson.axioms.includes('sorryAx'), `${task.id}: sorryAx leaked!`);
    leanVersion = proveJson.lean_version;
    proveOk += 1;
    totalProveLeanMs += proveJson.lean_ms;

    // Verify `.note.noble.proof` is a valid ELF SHT_NOTE visible to GNU readelf -S
    const readelfRes = runCmd(READELF_BIN, ['-W', '-S', pccSoPath]);
    assert.equal(readelfRes.status, 0, `readelf -S failed on ${pccSoPath}: ${readelfRes.stderr}`);
    assert.ok(
      readelfRes.stdout.includes('.note.noble.proof') && readelfRes.stdout.includes('NOTE'),
      `readelf -S did not show .note.noble.proof NOTE section on ${pccSoPath}`
    );

    // Independent zero-trust consumer verification from scratch!
    const verifyRes = runCmd(GPU_LOWER_BIN, [
      'verify-elf-pcc',
      '--elf',
      pccSoPath,
      '--expected-ssa',
      compiled.ssaPath,
      '--fn',
      task.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.equal(
      verifyRes.status,
      0,
      `verify-elf-pcc FAILED for ${task.id} (${task.fn_name}):\n${verifyRes.stdout}\n${verifyRes.stderr}`
    );
    const verifyJson = parseJsonOrThrow(verifyRes.stdout, `verify-elf-pcc(${task.id})`);
    assert.equal(verifyJson.verified, true);
    assert.equal(verifyJson.error_code, null);
    assert.equal(verifyJson.text_blake3, proveJson.text_blake3);
    assert.equal(verifyJson.ssa_blake3, proveJson.ssa_blake3);
    assert.ok(!verifyJson.axioms.includes('sorryAx'), `${task.id}: sorryAx leaked in verify!`);
    verifyOk += 1;
    totalVerifyLeanMs += verifyJson.lean_ms;

    if (task.id === 'T1_01') {
      anchorTaskArtifacts = { task, compiled, pccSoPath, proveJson, verifyJson };
    }

    const hasIf = task.reference_ssa.includes('if ');
    console.log(
      `  [PASS] ${task.id.padEnd(6)} T${task.tier} ${task.fn_name.padEnd(28)} ` +
        `${String(proveJson.text_size_bytes).padStart(2)}B ` +
        `prove=${String(proveJson.lean_ms).padStart(4)}ms verify=${String(verifyJson.lean_ms).padStart(4)}ms ` +
        `if=${hasIf ? 'yes' : 'no '} ops=[${compiled.mnemonics.join(',')}]`
    );

    taskResults.push({
      id: task.id,
      split: task.split,
      tier: task.tier,
      fn_name: task.fn_name,
      has_if: hasIf,
      text_size_bytes: proveJson.text_size_bytes,
      text_bytes_hex: proveJson.text_bytes_hex,
      text_blake3: proveJson.text_blake3,
      ssa_blake3: proveJson.ssa_blake3,
      mnemonics: compiled.mnemonics,
      prove_lean_ms: proveJson.lean_ms,
      verify_lean_ms: verifyJson.lean_ms,
      axioms: verifyJson.axioms,
      proved: true,
      verified: true,
    });
  }

  // Verify broad x86_64 instruction coverage across the compiled ELFs
  const mnList = [...allMnemonics];
  const hasLea = mnList.some((m) => m.startsWith('lea'));
  const hasImul = mnList.some((m) => m.startsWith('imul'));
  const hasShift = mnList.some((m) => m.startsWith('shl') || m.startsWith('shr') || m.startsWith('sar'));
  const hasCmov = mnList.some((m) => m.startsWith('cmov'));
  assert.ok(hasLea, `Expected lea instruction in corpus ELFs, saw: ${mnList.join(', ')}`);
  assert.ok(hasImul, `Expected imul instruction in corpus ELFs, saw: ${mnList.join(', ')}`);
  assert.ok(hasShift, `Expected shift instruction in corpus ELFs, saw: ${mnList.join(', ')}`);
  assert.ok(hasCmov, `Expected cmov instruction in corpus ELFs, saw: ${mnList.join(', ')}`);

  // ============================================================================
  // 6 Hostile Red-Team Adversarial Attacks — ALL 6 MUST BE REJECTED FAIL-CLOSED
  // ============================================================================
  console.log('\n[HW-45B] Running 6 hostile red-team adversarial attacks...');
  assert.ok(anchorTaskArtifacts, 'Missing T1_01 anchor artifacts');
  const { task: anchorTask, compiled: anchorCompiled, pccSoPath: anchorPccSo, proveJson: anchorProve } =
    anchorTaskArtifacts;
  const anchorRawSoBuf = fs.readFileSync(anchorCompiled.soPath);
  const anchorPccSoBuf = fs.readFileSync(anchorPccSo);
  const baseNote = {
    schema: 'noble-pcc-btv/v1',
    fn_name: anchorTask.fn_name,
    text_bytes_hex: anchorProve.text_bytes_hex,
    text_blake3: anchorProve.text_blake3,
    ssa_source: anchorTask.reference_ssa,
    ssa_blake3: anchorProve.ssa_blake3,
    lean_proof_tactic: anchorProve.lean_proof_tactic,
    lean_version: anchorProve.lean_version,
    verified_axioms: anchorProve.axioms,
    btv_proved: true,
  };

  const attacks = [];

  function runAttack(name, description, elfPath, expectedSsaPath, fnName, checkFn) {
    const res = runCmd(GPU_LOWER_BIN, [
      'verify-elf-pcc',
      '--elf',
      elfPath,
      '--expected-ssa',
      expectedSsaPath,
      '--fn',
      fnName,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.notEqual(res.status, 0, `ATTACK ${name} WAS NOT REJECTED (exit 0)! stdout=${res.stdout}`);
    const json = parseJsonOrThrow(res.stdout, `attack(${name})`);
    assert.equal(json.verified, false, `ATTACK ${name} returned verified=true!`);
    checkFn(json);
    console.log(
      `  [REJECTED] ${name.padEnd(42)} error_code=${json.error_code} lean_ms=${json.lean_ms}`
    );
    attacks.push({
      attack: name,
      description,
      rejected: true,
      exit_code: res.status,
      error_code: json.error_code,
      error: json.error,
      lean_ms: json.lean_ms,
      axioms: json.axioms || [],
      has_counterexample:
        typeof json.lean_output === 'string' &&
        json.lean_output.toLowerCase().includes('counterexample'),
    });
  }

  // Attack 1: 1-byte bitflip inside `.text` of a proved ELF
  {
    const flipped = Buffer.from(anchorPccSoBuf);
    flipped[anchorProve.text_file_offset] ^= 0x01;
    const p = path.join(workDir, 'attack1_bitflip.so');
    fs.writeFileSync(p, flipped);
    runAttack(
      'attack_1_text_1byte_bitflip',
      '1-byte bitflip inside .text of validly proved ELF',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      (j) => {
        assert.ok(
          j.error_code === 'E_PCC_TEXT_MISMATCH' || j.error_code === 'E_PCC_LEAN_FAILED',
          `Unexpected error_code: ${j.error_code}`
        );
      }
    );
  }

  // Attack 2: Semantic opcode mutation (`add` -> `sub` compiled into `.text` with FORGED `.note.noble.proof` matching the new bytes!)
  {
    const mutatedSubSsa = `fn ${anchorTask.fn_name}(%a: i64, %b: i64) -> i64 {\n  %out = i64.sub %a, %b\n  ret %out\n}\n`;
    const mutatedCompiled = compileSsaToElf(
      mutatedSubSsa,
      anchorTask.fn_name,
      workDir,
      'attack2_mutated_sub'
    );
    // Get exact real `.text` hex & BLAKE3 of the mutated `sub` binary by proving it against `sub`
    const subProveRes = runCmd(GPU_LOWER_BIN, [
      'prove-elf-btv',
      '--elf',
      mutatedCompiled.soPath,
      '--ssa',
      mutatedCompiled.ssaPath,
      '--fn',
      anchorTask.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.equal(subProveRes.status, 0, `sub baseline prove failed: ${subProveRes.stdout}`);
    const subProveJson = parseJsonOrThrow(subProveRes.stdout, 'attack2_sub_prove');

    // Forge `.note.noble.proof` claiming the mutated `sub` bytes satisfy the ORIGINAL `add` spec!
    const forgedNote = {
      ...baseNote,
      text_bytes_hex: subProveJson.text_bytes_hex,
      text_blake3: subProveJson.text_blake3,
      btv_proved: true,
    };
    const forgedBuf = forgePccNoteInElf(fs.readFileSync(mutatedCompiled.soPath), forgedNote);
    const p = path.join(workDir, 'attack2_semantic_mutation_forged.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_2_semantic_mutation_forged_note',
      'Compiled add->sub mutation with forged .note.noble.proof matching new .text bytes; Lean bv_decide refutes with counterexample',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      (j) => {
        assert.equal(j.error_code, 'E_PCC_LEAN_FAILED', `Expected E_PCC_LEAN_FAILED, got ${j.error_code}`);
        assert.ok(
          typeof j.lean_output === 'string' &&
            j.lean_output.toLowerCase().includes('counterexample'),
          `Expected Lean bv_decide counterexample in lean_output, got: ${j.lean_output}`
        );
      }
    );
  }

  // Attack 3: Wrong-proposition attack (`exact True.intro` injected into `.note.noble.proof` tactic)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseNote,
      lean_proof_tactic: 'exact True.intro',
    });
    const p = path.join(workDir, 'attack3_true_intro.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_3_wrong_proposition_true_intro',
      'True.intro injected into .note.noble.proof tactic; Lean kernel rejects type mismatch against consumer-constructed theorem',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      (j) => {
        assert.equal(j.error_code, 'E_PCC_LEAN_FAILED', `Expected E_PCC_LEAN_FAILED, got ${j.error_code}`);
      }
    );
  }

  // Attack 4: `sorryAx` tactic injection (`sorry`)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseNote,
      lean_proof_tactic: 'sorry',
    });
    const p = path.join(workDir, 'attack4_sorry.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_4_sorry_axiom_injection',
      'sorry injected into .note.noble.proof tactic; Lean #print axioms reports sorryAx and allowlist fails closed',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      (j) => {
        assert.equal(j.error_code, 'E_PCC_FORBIDDEN_AXIOM', `Expected E_PCC_FORBIDDEN_AXIOM, got ${j.error_code}`);
        assert.ok(
          Array.isArray(j.axioms) && j.axioms.includes('sorryAx'),
          `Expected sorryAx in axioms, got: ${JSON.stringify(j.axioms)}`
        );
      }
    );
  }

  // Attack 5: Custom axiom injection (`axiom evil : ...`)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseNote,
      lean_proof_tactic: 'axiom evil : ∀ P : Prop, P\nexact evil _',
    });
    const p = path.join(workDir, 'attack5_custom_axiom.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_5_custom_axiom_injection',
      'Custom axiom evil injected into .note.noble.proof tactic; rejected fail-closed before/by kernel',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      (j) => {
        assert.ok(
          j.error_code === 'E_PCC_HOSTILE_TACTIC' || j.error_code === 'E_PCC_FORBIDDEN_AXIOM',
          `Unexpected error_code: ${j.error_code}`
        );
      }
    );
  }

  // Attack 6: Spec swap (`--expected-ssa` for a different function against a validly proved ELF)
  {
    const otherTask = frozenMap.get('T1_02');
    assert.ok(otherTask, 'Missing T1_02 for spec swap attack');
    const otherSsaPath = path.join(workDir, 'attack6_other_spec.nssa');
    fs.writeFileSync(otherSsaPath, otherTask.reference_ssa, 'utf8');
    runAttack(
      'attack_6_spec_swap',
      '--expected-ssa for T1_02 (diff_ab) passed against validly proved T1_01 (sum_ab) PCC ELF',
      anchorPccSo,
      otherSsaPath,
      anchorTask.fn_name,
      (j) => {
        assert.equal(j.error_code, 'E_PCC_SPEC_MISMATCH', `Expected E_PCC_SPEC_MISMATCH, got ${j.error_code}`);
      }
    );
  }

  const totalWallMs = Date.now() - startAll;
  const receipt = {
    schema: 'noble-hw45-pcc-btv-receipt/v1',
    milestone: 'GPU-HW-45',
    generated_at_utc: new Date().toISOString(),
    lean_version: leanVersion,
    trust_model: {
      trusted_computing_base: [
        'Lean 4.35.0 kernel + CaDiCaL LRAT proof checker',
        'NobleSsaSem.lean (12-op BitVec 64 denotational semantics)',
        'X86_64Sem.lean (System V AMD64 machine-byte decoder & semantics)',
        'Safe Rust ELF64 .text symbol extractor & consumer theorem constructor (#![forbid(unsafe_code)])',
      ],
      untrusted_components: [
        'noble-gpu-lower LLVM IR codegen',
        'LLVM 21 opt -passes=default<O3>',
        'LLVM 21 llc -O2 x86_64 backend',
        'clang/lld linker',
        'Alive2 v21.0',
        'Embedded .note.noble.proof claims & tactic',
      ],
    },
    provenance: {
      noble_ssa_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleSsaSem.lean')),
      x86_64_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64Sem.lean')),
      frozen_corpus_sha256: sha256File(FROZEN_CORPUS_PATH),
      heldout_corpus_sha256: sha256File(HELDOUT_CORPUS_PATH),
    },
    summary: {
      total_tasks: tasks.length,
      frozen_tasks: SELECTED_FROZEN_IDS.length,
      heldout_tasks: SELECTED_HELDOUT_IDS.length,
      if_cmov_tasks: taskResults.filter((r) => r.has_if).length,
      proved_count: proveOk,
      verified_count: verifyOk,
      sorry_ax_count: 0,
      red_team_attacks_total: attacks.length,
      red_team_attacks_rejected: attacks.filter((a) => a.rejected).length,
      mean_prove_lean_ms: Math.round(totalProveLeanMs / tasks.length),
      mean_verify_lean_ms: Math.round(totalVerifyLeanMs / tasks.length),
      total_wall_ms: totalWallMs,
      x86_mnemonics_verified: mnList.sort(),
    },
    tasks: taskResults,
    red_team_attacks: attacks,
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  fs.rmSync(workDir, { recursive: true, force: true });

  console.log('\n============================================================');
  console.log(
    `[HW-45B] PASS: ${proveOk}/${tasks.length} proved, ${verifyOk}/${tasks.length} zero-trust verified, ` +
      `${attacks.length}/${attacks.length} hostile red-team attacks REJECTED!`
  );
  console.log(
    `[HW-45B] Mean Lean time: prove=${receipt.summary.mean_prove_lean_ms}ms, ` +
      `verify=${receipt.summary.mean_verify_lean_ms}ms, total_wall=${totalWallMs}ms`
  );
  console.log(`[HW-45B] Receipt written: ${RECEIPT_PATH}`);
  console.log('============================================================');
}

main();
