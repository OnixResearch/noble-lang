#!/usr/bin/env bun
/**
 * Exhaustive Verification Suite for Noble Untrusted AND-OR Linkset Solver (D2)
 *
 * Runs all 7 mandatory test families and emits `receipts/linkset-d2-receipt.json`:
 *  1. 100 Shuffled Registry Orders -> 100/100 byte-identical `linkset_blake3` & canonical manifest bytes
 *  2. Brute-Force Feasibility Oracle across 60 random AND-OR instances (<= 12 contracts x 3 impls,
 *     shared helpers, stack bounds, RX page budgets, stateful origins) -> 100% agreement, 0 false UNSAT
 *  3. 4 KB RX Page Knapsack (Astra's exact 3072+2048 vs 1024+2048 test + low-budget NeedPin) & Set-Cover
 *  4. Stateful Coherence & Dictionary Incoherence Diamonds (<=128 ∧ <=64 meet-semilattice -> <=64 AVX2;
 *     fnv1a vs siphash -> E_LINKSET_COHERENCE_UNSAT naming both chains; independent origins PASS)
 *  5. Leaf Revocation & Zero Caller Proof Invalidation (historical hash invariant, authorizeNow refusal,
 *     re-solve swaps leaf with 0 caller re-verifications, unrelated component hashes untouched)
 *  6. Polymorphic Recursion Guard (`f<T> -> f<Vec<T>>` -> E_LINKSET_EXPANSION_LIMIT) &
 *     Heterogeneous Multi-Fabric `system_linkset` (`x86_64` + `wasm32` + `fpga_rtl` via wire ports;
 *     raw cross-fabric `call` -> E_LINKSET_CROSS_FABRIC_CALL)
 *  7. All 15 D1 Negative Controls (mutated manifest + recomputed untrusted hash -> 15/15 fail-closed!)
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { blake3Domain, canonicalJson, createSeededRng } from '../noble-spec-dossier/dossier.mjs';
import {
  SOLVER_ID,
  authorizeNow,
  authorizeSystemNow,
  canonicalPageId,
  checkEdgeSubsumption,
  checkLocked,
  checkSystemLinkset,
  computeLinksetBlake3,
  computePolicyBlake3,
  computeReprId,
  solveLinkset,
  solveSystemLinkset,
  toAdmitPolicyJson,
} from './solve.mjs';

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = join(__dirname, '..', '..');
const RECEIPT_PATH = join(__dirname, 'receipts', 'linkset-d2-receipt.json');
function resolveNoblePccBin() {
  const candidates = [
    process.env.NOBLE_PCC_LEGACY_BIN,
    process.env.CARGO_TARGET_DIR ? join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc-legacy') : null,
    join(REPO_ROOT, 'target', 'release', 'noble-pcc-legacy'),
    process.env.HOME ? join(process.env.HOME, '.cargo-target', 'release', 'noble-pcc-legacy') : null,
  ].filter(Boolean);
  for (const cand of candidates) {
    if (existsSync(cand)) return cand;
  }
  return candidates[0] || join(REPO_ROOT, 'target', 'release', 'noble-pcc-legacy');
}
const RUST_NOBLE_PCC_BIN = resolveNoblePccBin();

let RUST_INTEROP_WORK_DIR = null;
let RUST_INTEROP_CALLS = 0;
let RUST_INTEROP_HASH_MATCHES = 0;

function getRustWorkDir() {
  if (!RUST_INTEROP_WORK_DIR) {
    RUST_INTEROP_WORK_DIR = mkdtempSync('/tmp/noble-linkset-interop-');
  }
  return RUST_INTEROP_WORK_DIR;
}

function assertRustCheckParity(manifest, tag, expectedOk, expectedCode = null) {
  assert(
    existsSync(RUST_NOBLE_PCC_BIN),
    `Compiled Rust noble-pcc binary missing at ${RUST_NOBLE_PCC_BIN}`,
  );
  const workDir = getRustWorkDir();
  const mPath = join(workDir, `${tag}.manifest.json`);
  writeFileSync(mPath, JSON.stringify(manifest, null, 2));
  const res = spawnSync(RUST_NOBLE_PCC_BIN, ['check-linkset', mPath], { encoding: 'utf8' });
  RUST_INTEROP_CALLS++;
  let parsed;
  try {
    parsed = JSON.parse(res.stdout);
  } catch (err) {
    throw new Error(`Rust noble-pcc check-linkset (${tag}) non-JSON stdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
  }
  if (expectedOk) {
    assert(
      res.status === 0 && parsed.verified === true,
      `Rust check-linkset unexpectedly rejected ${tag}: ${JSON.stringify(parsed)}`,
    );
    assert(
      parsed.linkset_blake3 === manifest.linkset_blake3,
      `Rust/JS linkset_blake3 MISMATCH on ${tag}: rust=${parsed.linkset_blake3} vs js=${manifest.linkset_blake3}`,
    );
    RUST_INTEROP_HASH_MATCHES++;
  } else {
    assert(
      res.status === 1 && parsed.verified === false,
      `Rust check-linkset unexpectedly accepted negative control ${tag}: ${JSON.stringify(parsed)}`,
    );
    if (expectedCode) {
      assert(
        parsed.error_code === expectedCode,
        `Rust check-linkset error_code mismatch on ${tag}: expected ${expectedCode}, got ${parsed.error_code} (${parsed.error})`,
      );
    }
  }
  return parsed;
}

function assertRustAdmitParity(manifest, policy, targetProfile, tag, expectedOk, expectedCode = null) {
  assert(
    existsSync(RUST_NOBLE_PCC_BIN),
    `Compiled Rust noble-pcc binary missing at ${RUST_NOBLE_PCC_BIN}`,
  );
  const workDir = getRustWorkDir();
  const mPath = join(workDir, `${tag}.manifest.json`);
  const pPath = join(workDir, `${tag}.policy.json`);
  const admitPol = toAdmitPolicyJson(policy, targetProfile);
  writeFileSync(mPath, JSON.stringify(manifest, null, 2));
  writeFileSync(pPath, JSON.stringify(admitPol, null, 2));
  const res = spawnSync(RUST_NOBLE_PCC_BIN, ['admit-linkset', mPath, '--policy', pPath], { encoding: 'utf8' });
  RUST_INTEROP_CALLS++;
  let parsed;
  try {
    parsed = JSON.parse(res.stdout);
  } catch (err) {
    throw new Error(`Rust noble-pcc admit-linkset (${tag}) non-JSON stdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
  }
  if (expectedOk) {
    assert(
      res.status === 0 &&
        parsed.status === 'structural_policy_ok' &&
        parsed.structural_policy_ok === true &&
        parsed.admitted === false &&
        parsed.certificate_bundles_verified === false,
      `Rust admit-linkset unexpected status on ${tag}: ${JSON.stringify(parsed)}`,
    );
    assert(
      parsed.linkset_blake3 === manifest.linkset_blake3,
      `Rust/JS admit linkset_blake3 MISMATCH on ${tag}`,
    );
    const jsPolHash = computePolicyBlake3(admitPol);
    assert(
      parsed.policy_blake3 === jsPolHash,
      `Rust/JS policy_blake3 MISMATCH on ${tag}: rust=${parsed.policy_blake3} vs js=${jsPolHash}`,
    );
    RUST_INTEROP_HASH_MATCHES++;
  } else {
    assert(
      res.status === 1 && parsed.admitted === false,
      `Rust admit-linkset unexpectedly admitted negative control ${tag}: ${JSON.stringify(parsed)}`,
    );
    if (expectedCode) {
      assert(
        parsed.error_code === expectedCode,
        `Rust admit-linkset error_code mismatch on ${tag}: expected ${expectedCode}, got ${parsed.error_code} (${parsed.error})`,
      );
    }
  }
  return parsed;
}

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function makeSpecId(name) {
  return blake3Domain('noble-spec/v1', canonicalJson({ name }));
}

function makeAbiId(name) {
  return blake3Domain('noble-abi/v1', canonicalJson({ name }));
}

function makeArtifactHash(name) {
  return blake3Domain('noble-artifact/v1', name);
}

function shuffleWithRng(arr, rng) {
  const copy = [...arr];
  for (let i = copy.length - 1; i > 0; i--) {
    const j = rng.nextInt(i + 1);
    const tmp = copy[i];
    copy[i] = copy[j];
    copy[j] = tmp;
  }
  return copy;
}

function deepClone(obj) {
  return JSON.parse(JSON.stringify(obj));
}

function recomputeManifestHash(manifest) {
  const { linkset_blake3 } = computeLinksetBlake3(manifest);
  manifest.linkset_blake3 = linkset_blake3;
  return manifest;
}

/* =========================================================================
 * TEST 1: 100 Shuffled Registry Orders -> 100/100 Byte-Identical Determinism
 * ========================================================================= */
function runTest1ShuffledDeterminism() {
  const specRoot = makeSpecId('kv_dispatch_root');
  const specHash = makeSpecId('fnv1a_hash_u8');
  const specEq = makeSpecId('bytes_eq_simd');
  const specProbe = makeSpecId('kv_table_probe');

  const reprKv = computeReprId({
    layout: { kind: 'open_addr_pod_v1', cap: 1024, slot_bytes: 32 },
    abstraction_relation: 'OpenAddrMapRel_v1',
    dict_op_spec_ids: { hash: specHash, eq: specEq },
  });

  const abiRoot = makeAbiId('abi_root');
  const abiHash = makeAbiId('abi_hash');
  const abiEq = makeAbiId('abi_eq');
  const abiProbe = makeAbiId('abi_probe');
  const abiHashFast = makeAbiId('abi_hash_fast');

  const baseAbis = [
    {
      abi_id: abiRoot,
      spec_id: specRoot,
      target_fabric: 'x86_64',
      max_stack_bytes: 256,
      clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9'],
      step_grade: 500,
      caps: ['Net'],
    },
    {
      abi_id: abiProbe,
      spec_id: specProbe,
      target_fabric: 'x86_64',
      max_stack_bytes: 160,
      clobbers: ['rax', 'rcx', 'rdx'],
      step_grade: 300,
      caps: [],
    },
    {
      abi_id: abiHash,
      spec_id: specHash,
      target_fabric: 'x86_64',
      max_stack_bytes: 64,
      clobbers: ['rax', 'rcx'],
      step_grade: 120,
      caps: [],
    },
    {
      abi_id: abiHashFast,
      spec_id: specHash,
      target_fabric: 'x86_64',
      max_stack_bytes: 32,
      clobbers: ['rax'],
      step_grade: 60,
      caps: [],
    },
    {
      abi_id: abiEq,
      spec_id: specEq,
      target_fabric: 'x86_64',
      max_stack_bytes: 64,
      clobbers: ['rax', 'rcx'],
      step_grade: 80,
      caps: [],
    },
  ];

  const baseImpls = [
    {
      label: 'root_impl_a',
      abi_id: abiRoot,
      spec_id: specRoot,
      artifact_blake3: makeArtifactHash('root_impl_a'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: ['sse4.2', 'avx2'],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 256,
      frame_live_bytes: 32,
      clobbers: ['rax', 'rcx', 'rdx'],
      step_grade: 420,
      caps: ['Net'],
      rx_bytes: 512,
      rx_page_ids: ['p_root'],
      arena_bytes: 4096,
      callee_assumptions: [
        { site_id: 's_probe', assumed_abi_id: abiProbe, state_token: 'origin:kv0', call_overhead_bytes: 8 },
        { site_id: 's_hash_direct', assumed_abi_id: abiHash, state_token: null, call_overhead_bytes: 8 },
      ],
    },
    {
      label: 'probe_impl_1',
      abi_id: abiProbe,
      spec_id: specProbe,
      artifact_blake3: makeArtifactHash('probe_impl_1'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: ['avx2'],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 128,
      frame_live_bytes: 24,
      clobbers: ['rax', 'rcx'],
      step_grade: 200,
      caps: [],
      repr_id: reprKv.repr_id,
      repr_spec: reprKv.spec,
      rx_bytes: 768,
      rx_page_ids: ['p_probe'],
      arena_bytes: 16384,
      callee_assumptions: [
        { site_id: 's_hash', assumed_abi_id: abiHash, state_token: null, call_overhead_bytes: 8 },
        { site_id: 's_eq', assumed_abi_id: abiEq, state_token: null, call_overhead_bytes: 8 },
      ],
    },
    // Intentional exact tie in step_grade, latency_score, rx_bytes, max_stack_bytes -> BLAKE3 tie-break!
    {
      label: 'hash_tie_alpha',
      abi_id: abiHashFast,
      spec_id: specHash,
      artifact_blake3: makeArtifactHash('hash_tie_alpha'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: ['sse4.2'],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 32,
      frame_live_bytes: 32,
      clobbers: ['rax'],
      step_grade: 50,
      latency_score: 10,
      caps: [],
      rx_bytes: 256,
      rx_page_ids: ['p_leaf'],
      arena_bytes: 0,
      callee_assumptions: [],
    },
    {
      label: 'hash_tie_beta',
      abi_id: abiHashFast,
      spec_id: specHash,
      artifact_blake3: makeArtifactHash('hash_tie_beta'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: ['sse4.2'],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 32,
      frame_live_bytes: 32,
      clobbers: ['rax'],
      step_grade: 50,
      latency_score: 10,
      caps: [],
      rx_bytes: 256,
      rx_page_ids: ['p_leaf'],
      arena_bytes: 0,
      callee_assumptions: [],
    },
    {
      label: 'hash_slow',
      abi_id: abiHash,
      spec_id: specHash,
      artifact_blake3: makeArtifactHash('hash_slow'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: [],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 48,
      frame_live_bytes: 48,
      clobbers: ['rax', 'rcx'],
      step_grade: 110,
      latency_score: 30,
      caps: [],
      rx_bytes: 192,
      rx_page_ids: ['p_leaf'],
      arena_bytes: 0,
      callee_assumptions: [],
    },
    {
      label: 'eq_avx2',
      abi_id: abiEq,
      spec_id: specEq,
      artifact_blake3: makeArtifactHash('eq_avx2'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: ['avx2'],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 48,
      frame_live_bytes: 48,
      clobbers: ['rax'],
      step_grade: 40,
      caps: [],
      rx_bytes: 384,
      rx_page_ids: ['p_leaf'],
      arena_bytes: 0,
      callee_assumptions: [],
    },
    {
      label: 'eq_scalar',
      abi_id: abiEq,
      spec_id: specEq,
      artifact_blake3: makeArtifactHash('eq_scalar'),
      target_fabric: 'x86_64',
      tier: 'T1_NATIVE_BYTES',
      isa_required: [],
      checker_id: 'lean4.35+nanoda',
      max_stack_bytes: 48,
      frame_live_bytes: 48,
      clobbers: ['rax', 'rcx'],
      step_grade: 75,
      caps: [],
      rx_bytes: 160,
      rx_page_ids: ['p_leaf'],
      arena_bytes: 0,
      callee_assumptions: [],
    },
  ];

  const baseSubEdges = [{ from_abi_id: abiHashFast, to_abi_id: abiHash }];
  const targetProfile = { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2', 'bmi2'] };
  const policy = {
    allowedTiers: ['T1_NATIVE_BYTES'],
    rxPageBudget: 4,
    heapBudget: 65536,
    maxInstances: 32,
    objective: 'fastest',
  };

  const rng = createSeededRng(0x51500001n);
  const shuffles = 100;
  let refHash = null;
  let refJson = null;
  let refRegRoot = null;

  for (let i = 0; i < shuffles; i++) {
    const shuffledAbis = shuffleWithRng(baseAbis, rng).map((a) => ({
      ...a,
      clobbers: shuffleWithRng(a.clobbers, rng),
      caps: shuffleWithRng(a.caps, rng),
    }));
    const shuffledImpls = shuffleWithRng(baseImpls, rng).map((im) => ({
      ...im,
      isa_required: shuffleWithRng(im.isa_required, rng),
      clobbers: shuffleWithRng(im.clobbers, rng),
      caps: shuffleWithRng(im.caps, rng),
      rx_page_ids: shuffleWithRng(im.rx_page_ids, rng),
      callee_assumptions: shuffleWithRng(im.callee_assumptions, rng),
    }));
    const shuffledSub = shuffleWithRng(baseSubEdges, rng);

    const res = solveLinkset({
      rootAbiId: abiRoot,
      registrySnapshot: {
        abis: shuffledAbis,
        impls: shuffledImpls,
        subsumptionEdges: shuffledSub,
      },
      targetProfile: {
        ...targetProfile,
        isaFeatures: shuffleWithRng(targetProfile.isaFeatures, rng),
      },
      policy,
    });

    assert(res.ok, `Shuffle ${i} failed: ${res.code} ${res.message}`);
    if (i === 0) {
      refHash = res.linkset_blake3;
      refJson = res.canonical_manifest_json;
      refRegRoot = res.resolution_record.registry_root;
      // Live Rust D1 check-linkset + admit-linkset parity on unmodified D2 manifest!
      assertRustCheckParity(res.manifest, 'test1_diamond', true);
      assertRustAdmitParity(res.manifest, policy, targetProfile, 'test1_diamond', true);
    } else {
      assert(res.linkset_blake3 === refHash, `Shuffle ${i} linkset_blake3 drifted!`);
      assert(res.canonical_manifest_json === refJson, `Shuffle ${i} canonical_manifest_json drifted!`);
      assert(res.resolution_record.registry_root === refRegRoot, `Shuffle ${i} registry_root drifted!`);
    }
  }

  return {
    shuffles,
    identical_hashes: shuffles,
    identical_canonical_bytes: shuffles,
    linkset_blake3: refHash,
    registry_root: refRegRoot,
  };
}

/* =========================================================================
 * TEST 2: Brute-Force Feasibility Oracle (>= 50 Random AND-OR Instances)
 * ========================================================================= */

/**
 * Completely independent exhaustive brute-force feasibility oracle (zero heuristic pruning).
 */
function bruteForceFeasible({ rootAbiId, registrySnapshot, targetProfile, policy }) {
  const abiMap = new Map(registrySnapshot.abis.map((a) => [a.abi_id, a]));
  const rootAbi = abiMap.get(rootAbiId);
  const profIsa = new Set(targetProfile.isaFeatures);
  const allowedTiers = new Set(policy.allowedTiers);
  const revoked = new Set(policy.revokedCerts ?? []);
  const banned = new Set(policy.bannedCheckers ?? []);
  const rxPageSize = policy.rxPageSize ?? 4096;

  // Filter admitted impls
  const admitted = registrySnapshot.impls.filter((im) => {
    if (im.target_fabric !== targetProfile.fabric) return false;
    if (!allowedTiers.has(im.tier)) return false;
    if (revoked.has(im.impl_id)) return false;
    if (banned.has(im.checker_id)) return false;
    return (im.isa_required ?? []).every((f) => profIsa.has(f));
  });

  function candsFor(assumed, caller) {
    return admitted.filter((im) => checkEdgeSubsumption(im, assumed, caller).ok);
  }

  function validateComplete(rootImpl, selectedMap, edgesList) {
    // 1. Check maxInstances
    if (selectedMap.size > policy.maxInstances) return false;

    // 2. Check acyclicity (Kahn / DFS) & compute ranks
    const adj = new Map();
    for (const id of selectedMap.keys()) adj.set(id, []);
    for (const e of edgesList) adj.get(e.caller_id).push(e.callee_id);
    const state = new Map(); // 0=unvisited, 1=visiting, 2=done
    const rank = new Map();
    function dfs(u) {
      const st = state.get(u) ?? 0;
      if (st === 1) return false;
      if (st === 2) return true;
      state.set(u, 1);
      let r = 0;
      for (const v of adj.get(u)) {
        if (!dfs(v)) return false;
        r = Math.max(r, rank.get(v) + 1);
      }
      state.set(u, 2);
      rank.set(u, r);
      return true;
    }
    if (!dfs(rootImpl.impl_id)) return false;

    // 3. Check C4 stateful coherence
    const tokenRepr = new Map();
    for (const e of edgesList) {
      if (e.state_token) {
        const callee = selectedMap.get(e.callee_id);
        if (!callee.repr_id) return false;
        if (tokenRepr.has(e.state_token) && tokenRepr.get(e.state_token) !== callee.repr_id) {
          return false;
        }
        tokenRepr.set(e.state_token, callee.repr_id);
      }
    }

    // 4. Check C6 RX pages/bytes & heap arena
    const distinctPages = new Set();
    let unpagedBytes = 0;
    let arenaSum = 0;
    for (const n of selectedMap.values()) {
      arenaSum += n.arena_bytes ?? 0;
      if ((n.rx_page_ids ?? []).length > 0) {
        for (const p of n.rx_page_ids) distinctPages.add(p);
      } else {
        unpagedBytes += n.rx_bytes ?? 0;
      }
    }
    const totalPages = distinctPages.size + (unpagedBytes === 0 ? 0 : Math.ceil(unpagedBytes / rxPageSize));
    if (totalPages > policy.rxPageBudget) return false;
    if (arenaSum > policy.heapBudget) return false;

    // 5. Check C6 peak stack (post-order by rank)
    const nodesByRank = Array.from(selectedMap.values()).sort((a, b) => rank.get(a.impl_id) - rank.get(b.impl_id));
    const peak = new Map();
    for (const n of nodesByRank) {
      const out = edgesList.filter((e) => e.caller_id === n.impl_id);
      const live = n.frame_live_bytes ?? 0;
      let p;
      if (out.length === 0) {
        p = Math.max(live, n.max_stack_bytes);
      } else {
        p = live;
        for (const e of out) {
          p = Math.max(p, live + (e.call_overhead_bytes ?? 8) + peak.get(e.callee_id));
        }
      }
      if (p > n.max_stack_bytes) return false;
      peak.set(n.impl_id, p);
    }
    if (peak.get(rootImpl.impl_id) > rootAbi.max_stack_bytes) return false;
    return true;
  }

  // Pure exhaustive enumeration over all closed assignments
  function enumerate(rootImpl, selectedMap, edgesList, pendingSites) {
    if (pendingSites.length === 0) {
      return validateComplete(rootImpl, selectedMap, edgesList);
    }
    const [{ callerId, site }, ...rest] = pendingSites;
    const caller = selectedMap.get(callerId);
    const cands = candsFor(site.assumed_abi, caller);
    for (const c of cands) {
      const isNew = !selectedMap.has(c.impl_id);
      if (isNew && selectedMap.size + 1 > policy.maxInstances) continue;
      if (isNew) selectedMap.set(c.impl_id, c);
      edgesList.push({
        caller_id: callerId,
        site_id: site.site_id,
        callee_id: c.impl_id,
        state_token: site.state_token,
        call_overhead_bytes: site.call_overhead_bytes ?? 8,
      });
      const nextPending = isNew
        ? [...rest, ...(c.callee_assumptions ?? []).map((s) => ({ callerId: c.impl_id, site: s }))]
        : rest;
      if (enumerate(rootImpl, selectedMap, edgesList, nextPending)) {
        return true;
      }
      edgesList.pop();
      if (isNew) selectedMap.delete(c.impl_id);
    }
    return false;
  }

  const rootCands = candsFor(rootAbi, null);
  for (const r of rootCands) {
    const sel = new Map([[r.impl_id, r]]);
    const pending = (r.callee_assumptions ?? []).map((s) => ({ callerId: r.impl_id, site: s }));
    if (enumerate(r, sel, [], pending)) return true;
  }
  return false;
}

function generateRandomInstance(idx, rng) {
  // 5..10 contracts (<= 12) arranged in layers so shared helpers & diamonds naturally appear
  const numContracts = 5 + rng.nextInt(6); // 5..10
  const implsPerContract = 2 + rng.nextInt(2); // 2..3
  const useExplicitPages = idx % 3 === 0;
  const useStatefulOrigin = idx % 2 === 0;

  const reprA = computeReprId({
    layout: { k: 'pod_A', idx },
    abstraction_relation: 'RelA',
    dict_op_spec_ids: { h: makeSpecId('hashA') },
  }).repr_id;
  const reprB = computeReprId({
    layout: { k: 'pod_B', idx },
    abstraction_relation: 'RelB',
    dict_op_spec_ids: { h: makeSpecId('hashB') },
  }).repr_id;

  const abis = [];
  for (let c = 0; c < numContracts; c++) {
    const isRoot = c === 0;
    abis.push({
      abi_id: makeAbiId(`rand_${idx}_c${c}`),
      spec_id: makeSpecId(`rand_${idx}_spec${c}`),
      target_fabric: 'x86_64',
      max_stack_bytes: isRoot ? 160 + rng.nextInt(4) * 48 : 48 + rng.nextInt(4) * 32,
      clobbers: ['rax', 'rcx', 'rdx'],
      step_grade: 500,
      caps: [],
    });
  }

  const impls = [];
  const pagePool = ['p0', 'p1', 'p2', 'p3', 'p4'];
  for (let c = 0; c < numContracts; c++) {
    const abi = abis[c];
    const isLeafContract = c >= numContracts - 2;
    const count = c === 0 ? 1 + rng.nextInt(2) : implsPerContract;

    for (let k = 0; k < count; k++) {
      const sites = [];
      if (!isLeafContract) {
        // 1 or 2 outgoing call sites to higher-indexed contracts (DAG) + occasional back-edge on rare instances
        const numSites = c === 0 ? 2 : 1 + rng.nextInt(2);
        const usedTargets = new Set();
        for (let s = 0; s < numSites; s++) {
          let targetIdx;
          if (idx % 15 === 14 && c === 1 && k === 0 && s === 0) {
            // Inject occasional cycle candidate to test cycle rejection vs oracle!
            targetIdx = 0;
          } else {
            const minT = c + 1;
            const span = numContracts - minT;
            targetIdx = minT + rng.nextInt(span);
          }
          if (usedTargets.has(targetIdx)) continue;
          usedTargets.add(targetIdx);

          const targetAbi = abis[targetIdx];
          const stackReq = targetAbi.max_stack_bytes - (rng.nextInt(2) === 0 ? 0 : 16);
          const statefulHere = useStatefulOrigin && targetIdx === numContracts - 1;
          sites.push({
            site_id: `s_${s}_to_c${targetIdx}`,
            assumed_abi_id: targetAbi.abi_id,
            assumed_abi: {
              ...targetAbi,
              max_stack_bytes: Math.max(32, stackReq),
            },
            state_token: statefulHere ? 'origin:shared_leaf' : null,
            call_overhead_bytes: 8,
          });
        }
      }

      const rxBytes = [512, 1024, 1536, 2048, 2560][rng.nextInt(5)];
      const rxPageIds = useExplicitPages
        ? Array.from(new Set([pagePool[rng.nextInt(pagePool.length)], pagePool[rng.nextInt(pagePool.length)]])).sort()
        : [];
      const frameLive = isLeafContract ? 16 + rng.nextInt(3) * 16 : 8 + rng.nextInt(3) * 16;
      const maxStack = isLeafContract
        ? Math.max(frameLive, Math.min(abi.max_stack_bytes, 32 + rng.nextInt(3) * 24))
        : abi.max_stack_bytes;

      const implId = blake3Domain('noble-impl-cert/v1', `rand_${idx}_c${c}_k${k}`);
      impls.push({
        impl_id: implId,
        label: `c${c}_k${k}`,
        abi_id: abi.abi_id,
        spec_id: abi.spec_id,
        artifact_blake3: makeArtifactHash(`rand_${idx}_c${c}_k${k}`),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: rng.nextInt(4) === 0 ? ['avx2'] : [],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: maxStack,
        frame_live_bytes: frameLive,
        clobbers: ['rax', 'rcx'],
        step_grade: 20 + rng.nextInt(100),
        caps: [],
        repr_id: c === numContracts - 1 && useStatefulOrigin ? (k % 2 === 0 ? reprA : reprB) : null,
        rx_bytes: rxBytes,
        rx_page_ids: rxPageIds,
        arena_bytes: rng.nextInt(3) * 1024,
        callee_assumptions: sites,
      });
    }
  }

  // Pick a budget right around the feasibility boundary so we get a healthy mix of SAT and UNSAT!
  const rxPageBudget = useExplicitPages ? 2 + rng.nextInt(3) : 1 + rng.nextInt(4);
  const heapBudget = 3072 + rng.nextInt(6) * 1024;

  return {
    rootAbiId: abis[0].abi_id,
    registrySnapshot: { abis, impls },
    targetProfile: { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2'] },
    policy: {
      allowedTiers: ['T1_NATIVE_BYTES'],
      rxPageSize: 4096,
      rxPageBudget,
      heapBudget,
      maxInstances: 12,
      searchBudgetSteps: 200000,
      objective: 'fastest',
    },
  };
}

function runTest2BruteForceOracle() {
  const rng = createSeededRng(0xbeef2026n);
  const total = 80;
  let satCount = 0;
  let unsatCount = 0;
  let agreements = 0;
  let falseUnsat = 0;
  let invalidManifests = 0;
  let dagSharedInstances = 0;

  for (let i = 0; i < total; i++) {
    const inst = generateRandomInstance(i, rng);
    const oracleSat = bruteForceFeasible(inst);
    const solverRes = solveLinkset(inst);

    assert(solverRes.status !== 'NeedPin', `Instance ${i} unexpectedly hit search budget!`);

    if (solverRes.ok) {
      const ck = checkLocked(solverRes.manifest);
      const au = authorizeNow(solverRes.manifest, inst.policy, inst.targetProfile);
      if (!ck.ok || !au.ok) invalidManifests++;
      // Detect true DAG sharing (node with in-degree >= 2)
      const inDeg = new Map();
      for (const e of solverRes.manifest.edges) {
        inDeg.set(e.callee_idx, (inDeg.get(e.callee_idx) ?? 0) + 1);
      }
      if (Array.from(inDeg.values()).some((d) => d >= 2)) {
        dagSharedInstances++;
      }
    }

    if (oracleSat && !solverRes.ok) {
      falseUnsat++;
      throw new Error(`FALSE UNSAT on random instance ${i}: solver=${solverRes.code} (${solverRes.message})`);
    }
    if (!oracleSat && solverRes.ok) {
      throw new Error(`ORACLE DISAGREEMENT (solver SAT, oracle UNSAT) on random instance ${i}`);
    }

    agreements++;
    if (oracleSat) satCount++;
    else unsatCount++;
  }

  assert(agreements === total, `Expected ${total} agreements, got ${agreements}`);
  assert(falseUnsat === 0, `Expected 0 false UNSAT`);
  assert(invalidManifests === 0, `Expected 0 invalid manifests`);
  assert(satCount >= 20 && unsatCount >= 20, `Expected balanced SAT/UNSAT mix, got SAT=${satCount}, UNSAT=${unsatCount}`);
  assert(dagSharedInstances >= 1, `Expected at least 1 SAT instance exercising shared-helper DAG deduplication`);

  return {
    instances_tested: total,
    agreements,
    sat_instances: satCount,
    unsat_instances: unsatCount,
    dag_shared_sat_instances: dagSharedInstances,
    false_unsat: falseUnsat,
    invalid_manifests: invalidManifests,
  };
}

/* =========================================================================
 * TEST 3: 4 KB RX Page Knapsack (Astra's Exact Test) & Set-Cover Family
 * ========================================================================= */
function runTest3RxKnapsackAndSetCover() {
  const specRoot = makeSpecId('knapsack_root');
  const specX = makeSpecId('knapsack_X');
  const specY = makeSpecId('knapsack_Y');
  const abiRoot = makeAbiId('knapsack_abi_root');
  const abiX = makeAbiId('knapsack_abi_X');
  const abiY = makeAbiId('knapsack_abi_Y');

  const regKnapsack = {
    abis: [
      { abi_id: abiRoot, spec_id: specRoot, target_fabric: 'x86_64', max_stack_bytes: 256, clobbers: ['rax'], step_grade: 500, caps: [] },
      { abi_id: abiX, spec_id: specX, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 200, caps: [] },
      { abi_id: abiY, spec_id: specY, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 200, caps: [] },
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'knap_root'),
        label: 'knap_root',
        abi_id: abiRoot,
        spec_id: specRoot,
        artifact_blake3: makeArtifactHash('knap_root'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: [],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 256,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 100,
        rx_bytes: 0, // 0 B dispatch shell so exact 3072+2048 vs 1024+2048 hits 4096 B page boundary!
        callee_assumptions: [
          { site_id: 'call_X', assumed_abi_id: abiX, call_overhead_bytes: 8 },
          { site_id: 'call_Y', assumed_abi_id: abiY, call_overhead_bytes: 8 },
        ],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'fast_X_3072B'),
        label: 'fast_X_3072B',
        abi_id: abiX,
        spec_id: specX,
        artifact_blake3: makeArtifactHash('fast_X_3072B'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: [],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 10, // fastest -> greedy tries this FIRST!
        rx_bytes: 3072,
        callee_assumptions: [],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'compact_X_1024B'),
        label: 'compact_X_1024B',
        abi_id: abiX,
        spec_id: specX,
        artifact_blake3: makeArtifactHash('compact_X_1024B'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: [],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 50, // slower but compact -> fits with Y!
        rx_bytes: 1024,
        callee_assumptions: [],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'impl_Y_2048B'),
        label: 'impl_Y_2048B',
        abi_id: abiY,
        spec_id: specY,
        artifact_blake3: makeArtifactHash('impl_Y_2048B'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: [],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 20,
        rx_bytes: 2048,
        callee_assumptions: [],
      },
    ],
  };

  const profile = { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2'] };
  const tightPolicy = {
    allowedTiers: ['T1_NATIVE_BYTES'],
    rxPageSize: 4096,
    rxPageBudget: 1, // Exactly 4096 B!
    heapBudget: 65536,
    maxInstances: 16,
    objective: 'fastest',
    searchBudgetSteps: 100,
  };

  // 3a. Branch-and-bound finds compact_X (1024 B) + Y (2048 B) = 3072 B <= 4096 B
  const solved = solveLinkset({
    rootAbiId: abiRoot,
    registrySnapshot: regKnapsack,
    targetProfile: profile,
    policy: tightPolicy,
  });
  assert(solved.ok, `Knapsack B&B failed: ${solved.code} ${solved.message}`);
  const compactXId = blake3Domain('noble-impl-cert/v1', 'compact_X_1024B');
  const fastXId = blake3Domain('noble-impl-cert/v1', 'fast_X_3072B');
  const yId = blake3Domain('noble-impl-cert/v1', 'impl_Y_2048B');
  const chosenIds = new Set(solved.manifest.nodes.map((n) => n.impl_id));
  assert(chosenIds.has(compactXId) && chosenIds.has(yId) && !chosenIds.has(fastXId), 'Expected compact_X + Y');
  assert(solved.check_locked.metrics.total_distinct_rx_bytes === 3072, 'Expected 3072 B total distinct RX');
  assert(solved.check_locked.metrics.distinct_rx_pages === 1, 'Expected 1 distinct RX page');
  assert(solved.stats.pruned_rx >= 1, 'Expected greedy fast_X+Y to be pruned by RX budget');
  // Live Rust D1 interop on unmodified RX knapsack manifest!
  const rustKnap = assertRustCheckParity(solved.manifest, 'test3_rx_knapsack', true);
  assert(rustKnap.distinct_rx_pages === 1 && rustKnap.total_rx_bytes === 3072, 'Rust RX knapsack metrics mismatch');
  assertRustAdmitParity(solved.manifest, tightPolicy, profile, 'test3_rx_knapsack', true);

  // 3b. Low searchBudgetSteps -> structured NeedPin / E_LINKSET_SEARCH_BUDGET (NEVER false UNSAT!)
  const lowBudgetRes = solveLinkset({
    rootAbiId: abiRoot,
    registrySnapshot: regKnapsack,
    targetProfile: profile,
    policy: { ...tightPolicy, searchBudgetSteps: 2 },
  });
  assert(!lowBudgetRes.ok, 'Low search budget should not succeed in 2 steps');
  assert(lowBudgetRes.status === 'NeedPin', `Expected status=NeedPin, got ${lowBudgetRes.status}`);
  assert(
    lowBudgetRes.code === 'E_LINKSET_SEARCH_BUDGET',
    `Expected code=E_LINKSET_SEARCH_BUDGET, got ${lowBudgetRes.code}`,
  );
  assert(
    lowBudgetRes.conflict_witness &&
      lowBudgetRes.conflict_witness.conflicting_site &&
      lowBudgetRes.conflict_witness.resource_arithmetic,
    'NeedPin must carry exact conflict witness with site and resource arithmetic',
  );

  // 3c. Explicit pin resolves immediately within small step budget
  const pinnedRes = solveLinkset({
    rootAbiId: abiRoot,
    registrySnapshot: regKnapsack,
    targetProfile: profile,
    policy: {
      ...tightPolicy,
      searchBudgetSteps: 4,
      pins: { [abiX]: compactXId },
    },
  });
  assert(pinnedRes.ok && pinnedRes.linkset_blake3 === solved.linkset_blake3, 'Pin should resolve identically');

  // 3d. Set-cover over distinct mapped RX pages (3 call sites, budget = 2 distinct pages)
  const specS = [0, 1, 2].map((i) => makeSpecId(`sc_s${i}`));
  const abiS = [0, 1, 2].map((i) => makeAbiId(`sc_abi_s${i}`));
  const specScRoot = makeSpecId('sc_root');
  const abiScRoot = makeAbiId('sc_abi_root');

  const regSetCover = {
    abis: [
      { abi_id: abiScRoot, spec_id: specScRoot, target_fabric: 'x86_64', max_stack_bytes: 256, clobbers: ['rax'], step_grade: 500, caps: [] },
      ...abiS.map((id, i) => ({
        abi_id: id,
        spec_id: specS[i],
        target_fabric: 'x86_64',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 100,
        caps: [],
      })),
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'sc_root'),
        abi_id: abiScRoot,
        spec_id: specScRoot,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 256,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 100,
        rx_page_ids: ['p_shared_0'],
        callee_assumptions: abiS.map((id, i) => ({ site_id: `site_${i}`, assumed_abi_id: id, call_overhead_bytes: 8 })),
      },
      // Fast isolated-page impls (3 distinct extra pages -> 4 total > budget 2!)
      ...abiS.map((id, i) => ({
        impl_id: blake3Domain('noble-impl-cert/v1', `sc_fast_${i}`),
        label: `sc_fast_${i}`,
        abi_id: id,
        spec_id: specS[i],
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 10,
        rx_page_ids: [`p_isolated_${i}`],
        callee_assumptions: [],
      })),
      // Shared-page impls (all fit in {p_shared_0, p_shared_1} = 2 distinct pages <= budget 2!)
      ...abiS.map((id, i) => ({
        impl_id: blake3Domain('noble-impl-cert/v1', `sc_shared_${i}`),
        label: `sc_shared_${i}`,
        abi_id: id,
        spec_id: specS[i],
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 40,
        rx_page_ids: [i === 0 ? 'p_shared_0' : 'p_shared_1'],
        callee_assumptions: [],
      })),
    ],
  };

  const setCoverRes = solveLinkset({
    rootAbiId: abiScRoot,
    registrySnapshot: regSetCover,
    targetProfile: profile,
    policy: { allowedTiers: ['T1_NATIVE_BYTES'], rxPageBudget: 2, heapBudget: 65536, maxInstances: 16 },
  });
  assert(setCoverRes.ok, `Set-cover B&B failed: ${setCoverRes.code}`);
  assert(setCoverRes.check_locked.metrics.distinct_rx_pages === 2, 'Expected exactly 2 distinct mapped RX pages');
  assertRustCheckParity(setCoverRes.manifest, 'test3_set_cover', true);

  return {
    knapsack_rx_bytes: solved.check_locked.metrics.total_distinct_rx_bytes,
    knapsack_distinct_rx_pages: solved.check_locked.metrics.distinct_rx_pages,
    knapsack_pruned_rx: solved.stats.pruned_rx,
    low_budget_status: lowBudgetRes.status,
    low_budget_code: lowBudgetRes.code,
    pinned_matches_optimal_hash: pinnedRes.linkset_blake3 === solved.linkset_blake3,
    set_cover_distinct_rx_pages: setCoverRes.check_locked.metrics.distinct_rx_pages,
  };
}

/* =========================================================================
 * TEST 4: Stateful Coherence & Dictionary Incoherence Diamonds
 * ========================================================================= */
function runTest4StatefulCoherenceDiamonds() {
  const profile = { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2'] };
  const policy = { allowedTiers: ['T1_NATIVE_BYTES'], rxPageBudget: 16, heapBudget: 65536, maxInstances: 32 };

  // --- 4a. Shared origin + stack <= 128 vs stack <= 64 meet-semilattice resolves to <= 64 AVX2 provider ---
  const specRootA = makeSpecId('diamond_meet_root');
  const specArmA = makeSpecId('diamond_arm_a');
  const specArmB = makeSpecId('diamond_arm_b');
  const specKvOp = makeSpecId('kv_probe_op');

  const abiRootA = makeAbiId('abi_diamond_meet_root');
  const abiArmA = makeAbiId('abi_diamond_arm_a');
  const abiArmB = makeAbiId('abi_diamond_arm_b');
  const abiKv128 = makeAbiId('abi_kv_128');
  const abiKv64 = makeAbiId('abi_kv_64');

  const reprScalar = computeReprId({
    layout: { kind: 'soa_scalar_v1', stride: 32 },
    abstraction_relation: 'KvMapRel',
    dict_op_spec_ids: { hash: makeSpecId('fnv1a') },
  });
  const reprAvx2 = computeReprId({
    layout: { kind: 'swiss_avx2_group16_v1', stride: 16 },
    abstraction_relation: 'KvMapRel',
    dict_op_spec_ids: { hash: makeSpecId('fnv1a') },
  });

  const kvScalarId = blake3Domain('noble-impl-cert/v1', 'kv_scalar_128');
  const kvAvx2Id = blake3Domain('noble-impl-cert/v1', 'kv_avx2_64');

  const meetReg = {
    abis: [
      { abi_id: abiRootA, spec_id: specRootA, target_fabric: 'x86_64', max_stack_bytes: 512, clobbers: ['rax'], step_grade: 500, caps: [] },
      { abi_id: abiArmA, spec_id: specArmA, target_fabric: 'x86_64', max_stack_bytes: 256, clobbers: ['rax'], step_grade: 200, caps: [] },
      { abi_id: abiArmB, spec_id: specArmB, target_fabric: 'x86_64', max_stack_bytes: 128, clobbers: ['rax'], step_grade: 200, caps: [] },
      { abi_id: abiKv128, spec_id: specKvOp, target_fabric: 'x86_64', max_stack_bytes: 128, clobbers: ['rax'], step_grade: 100, caps: [] },
      { abi_id: abiKv64, spec_id: specKvOp, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 100, caps: [] },
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'meet_root'),
        abi_id: abiRootA,
        spec_id: specRootA,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 512,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 200,
        callee_assumptions: [
          { site_id: 'call_arm_a', assumed_abi_id: abiArmA, call_overhead_bytes: 8 },
          { site_id: 'call_arm_b', assumed_abi_id: abiArmB, call_overhead_bytes: 8 },
        ],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'arm_a_impl'),
        abi_id: abiArmA,
        spec_id: specArmA,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 256,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 120,
        callee_assumptions: [
          { site_id: 'probe_a', assumed_abi_id: abiKv128, state_token: 'origin:kv_shared', call_overhead_bytes: 8 },
        ],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'arm_b_impl'),
        abi_id: abiArmB,
        spec_id: specArmB,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 128,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 120,
        callee_assumptions: [
          { site_id: 'probe_b', assumed_abi_id: abiKv64, state_token: 'origin:kv_shared', call_overhead_bytes: 8 },
        ],
      },
      {
        impl_id: kvScalarId,
        label: 'kv_scalar_128',
        abi_id: abiKv128,
        spec_id: specKvOp,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 128,
        clobbers: ['rax'],
        step_grade: 10, // faster -> arm A tries this FIRST!
        repr_id: reprScalar.repr_id,
        repr_spec: reprScalar.spec,
        callee_assumptions: [],
      },
      {
        impl_id: kvAvx2Id,
        label: 'kv_avx2_64',
        abi_id: abiKv64,
        spec_id: specKvOp,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 20, // meets both <=128 and <=64!
        repr_id: reprAvx2.repr_id,
        repr_spec: reprAvx2.spec,
        callee_assumptions: [],
      },
    ],
  };

  const meetRes = solveLinkset({
    rootAbiId: abiRootA,
    registrySnapshot: meetReg,
    targetProfile: profile,
    policy,
  });
  assert(meetRes.ok, `Meet-semilattice diamond failed: ${meetRes.code} ${meetRes.message}`);
  const meetNodes = new Set(meetRes.manifest.nodes.map((n) => n.impl_id));
  assert(meetNodes.has(kvAvx2Id) && !meetNodes.has(kvScalarId), 'Expected meet-semilattice <=64 AVX2 provider');
  assert(meetRes.stats.pruned_coherence >= 1, 'Expected Union-Find coherence backtrack from scalar to AVX2');
  assertRustCheckParity(meetRes.manifest, 'test4_meet_diamond', true);
  assertRustAdmitParity(meetRes.manifest, policy, profile, 'test4_meet_diamond', true);

  // --- 4b. Dictionary incoherence diamond (`fnv1a`-insert vs `siphash`-get on shared origin) ---
  const specDictRoot = makeSpecId('dict_diamond_root');
  const specInsert = makeSpecId('kv_insert');
  const specGet = makeSpecId('kv_get');
  const abiDictRoot = makeAbiId('abi_dict_root');
  const abiInsert = makeAbiId('abi_kv_insert');
  const abiGet = makeAbiId('abi_kv_get');

  const fnv1aSpec = makeSpecId('fnv1a_hash_u8');
  const siphashSpec = makeSpecId('siphash24_u8');

  const reprFnv1a = computeReprId({
    layout: { kind: 'open_addr_pod_v1', cap: 2048 },
    abstraction_relation: 'KvMapRel',
    dict_op_spec_ids: { hash: fnv1aSpec },
  });
  const reprSiphash = computeReprId({
    layout: { kind: 'open_addr_pod_v1', cap: 2048 }, // IDENTICAL layout, DIFFERENT dict hash spec!
    abstraction_relation: 'KvMapRel',
    dict_op_spec_ids: { hash: siphashSpec },
  });
  assert(reprFnv1a.repr_id !== reprSiphash.repr_id, 'repr_id MUST distinguish dict_op_spec_ids');

  const dictConflictReg = {
    abis: [
      { abi_id: abiDictRoot, spec_id: specDictRoot, target_fabric: 'x86_64', max_stack_bytes: 256, clobbers: ['rax'], step_grade: 300, caps: [] },
      { abi_id: abiInsert, spec_id: specInsert, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 100, caps: [] },
      { abi_id: abiGet, spec_id: specGet, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 100, caps: [] },
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'dict_root_shared'),
        label: 'dict_root_shared',
        abi_id: abiDictRoot,
        spec_id: specDictRoot,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 256,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 150,
        callee_assumptions: [
          { site_id: 's_insert', assumed_abi_id: abiInsert, state_token: 'origin:shared_kv', call_overhead_bytes: 8 },
          { site_id: 's_get', assumed_abi_id: abiGet, state_token: 'origin:shared_kv', call_overhead_bytes: 8 },
        ],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'insert_fnv1a'),
        label: 'insert_fnv1a',
        abi_id: abiInsert,
        spec_id: specInsert,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 40,
        repr_id: reprFnv1a.repr_id,
        repr_spec: reprFnv1a.spec,
        callee_assumptions: [],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'get_siphash'),
        label: 'get_siphash',
        abi_id: abiGet,
        spec_id: specGet,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 40,
        repr_id: reprSiphash.repr_id,
        repr_spec: reprSiphash.spec,
        callee_assumptions: [],
      },
    ],
  };

  const dictConflictRes = solveLinkset({
    rootAbiId: abiDictRoot,
    registrySnapshot: dictConflictReg,
    targetProfile: profile,
    policy,
  });
  assert(!dictConflictRes.ok, 'fnv1a-insert / siphash-get on shared origin MUST fail closed');
  assert(
    dictConflictRes.code === 'E_LINKSET_REPR_MISMATCH',
    `Expected E_LINKSET_REPR_MISMATCH, got ${dictConflictRes.code}`,
  );
  assert(
    dictConflictRes.conflict_witness?.reason === 'dict_incoherence',
    `Expected dict_incoherence reason, got ${dictConflictRes.conflict_witness?.reason}`,
  );
  const conflictLabels = new Set([
    dictConflictRes.conflict_witness?.chain_a?.callee_label,
    dictConflictRes.conflict_witness?.chain_b?.callee_label,
  ]);
  assert(
    conflictLabels.has('insert_fnv1a') &&
      conflictLabels.has('get_siphash') &&
      Array.isArray(dictConflictRes.conflict_witness?.chain_a?.path) &&
      Array.isArray(dictConflictRes.conflict_witness?.chain_b?.path),
    'Conflict witness MUST name BOTH conflicting requirement chains (insert_fnv1a & get_siphash)',
  );

  // --- 4c. Layout mismatch diamond on shared origin -> E_LINKSET_REPR_MISMATCH (`repr_layout_mismatch`) ---
  const reprAltLayout = computeReprId({
    layout: { kind: 'robin_hood_v2', cap: 2048 },
    abstraction_relation: 'KvMapRel',
    dict_op_spec_ids: { hash: fnv1aSpec },
  });
  const layoutConflictReg = deepClone(dictConflictReg);
  layoutConflictReg.impls[2].label = 'get_robin_hood';
  layoutConflictReg.impls[2].repr_id = reprAltLayout.repr_id;
  layoutConflictReg.impls[2].repr_spec = reprAltLayout.spec;
  const layoutConflictRes = solveLinkset({
    rootAbiId: abiDictRoot,
    registrySnapshot: layoutConflictReg,
    targetProfile: profile,
    policy,
  });
  assert(
    !layoutConflictRes.ok &&
      layoutConflictRes.code === 'E_LINKSET_REPR_MISMATCH' &&
      layoutConflictRes.conflict_witness?.reason === 'repr_layout_mismatch',
    'Layout mismatch on shared origin MUST fail closed with E_LINKSET_REPR_MISMATCH (repr_layout_mismatch)',
  );

  // --- 4d. Two genuinely independent state origins using distinct providers PASS! ---
  const indepReg = deepClone(dictConflictReg);
  indepReg.impls[0].callee_assumptions[0].state_token = 'origin:table_A';
  indepReg.impls[0].callee_assumptions[1].state_token = 'origin:table_B';

  const indepRes = solveLinkset({
    rootAbiId: abiDictRoot,
    registrySnapshot: indepReg,
    targetProfile: profile,
    policy,
  });
  assert(indepRes.ok, `Two independent origins must PASS, got ${indepRes.code}: ${indepRes.message}`);
  const rustIndep = assertRustCheckParity(indepRes.manifest, 'test4_indep_origins', true);
  assert(rustIndep.coherent_state_origins === 2, 'Rust expected 2 independent coherent origins');

  return {
    meet_semilattice_selected_avx2_64: true,
    meet_coherence_backtracks: meetRes.stats.pruned_coherence,
    dict_incoherence_code: dictConflictRes.code,
    dict_incoherence_reason: dictConflictRes.conflict_witness.reason,
    dict_conflict_chains_named: [
      dictConflictRes.conflict_witness.chain_a.callee_label,
      dictConflictRes.conflict_witness.chain_b.callee_label,
    ],
    layout_mismatch_code: layoutConflictRes.code,
    layout_mismatch_reason: layoutConflictRes.conflict_witness.reason,
    independent_origins_passed: indepRes.ok,
    independent_origins_linkset_blake3: indepRes.linkset_blake3,
  };
}

/* =========================================================================
 * TEST 5: Leaf Revocation & Zero Caller Proof Invalidation
 * ========================================================================= */
function runTest5LeafRevocation() {
  const specNetRoot = makeSpecId('net_pipeline_root');
  const specParser = makeSpecId('resp_frame_parser');
  const specK1 = makeSpecId('k1_byte_class_scanner');
  const specCryptoRoot = makeSpecId('crypto_audit_root');

  const abiNetRoot = makeAbiId('abi_net_root');
  const abiParser = makeAbiId('abi_resp_parser');
  const abiK1 = makeAbiId('abi_k1_scanner');
  const abiCryptoRoot = makeAbiId('abi_crypto_root');

  const k1Avx2LutId = blake3Domain('noble-impl-cert/v1', 'k1_avx2_lut');
  const k1FastBitmaskId = blake3Domain('noble-impl-cert/v1', 'k1_fast_bitmask');
  const netRootImplId = blake3Domain('noble-impl-cert/v1', 'net_root_v1');
  const parserImplId = blake3Domain('noble-impl-cert/v1', 'resp_parser_v1');
  const cryptoImplId = blake3Domain('noble-impl-cert/v1', 'crypto_audit_v1');

  const registry = {
    abis: [
      { abi_id: abiNetRoot, spec_id: specNetRoot, target_fabric: 'x86_64', max_stack_bytes: 256, clobbers: ['rax', 'rcx'], step_grade: 400, caps: ['Net'] },
      { abi_id: abiParser, spec_id: specParser, target_fabric: 'x86_64', max_stack_bytes: 128, clobbers: ['rax', 'rcx'], step_grade: 250, caps: [] },
      { abi_id: abiK1, spec_id: specK1, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 100, caps: [] },
      { abi_id: abiCryptoRoot, spec_id: specCryptoRoot, target_fabric: 'x86_64', max_stack_bytes: 128, clobbers: ['rax'], step_grade: 200, caps: [] },
    ],
    impls: [
      {
        impl_id: netRootImplId,
        label: 'net_root_v1',
        abi_id: abiNetRoot,
        spec_id: specNetRoot,
        artifact_blake3: makeArtifactHash('net_root_v1'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 256,
        frame_live_bytes: 32,
        clobbers: ['rax', 'rcx'],
        step_grade: 350,
        caps: ['Net'],
        rx_bytes: 512,
        callee_assumptions: [{ site_id: 's_parse', assumed_abi_id: abiParser, call_overhead_bytes: 8 }],
      },
      {
        impl_id: parserImplId,
        label: 'resp_parser_v1',
        abi_id: abiParser,
        spec_id: specParser,
        artifact_blake3: makeArtifactHash('resp_parser_v1'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 128,
        frame_live_bytes: 24,
        clobbers: ['rax', 'rcx'],
        step_grade: 200,
        caps: [],
        rx_bytes: 768,
        callee_assumptions: [{ site_id: 's_k1', assumed_abi_id: abiK1, call_overhead_bytes: 8 }],
      },
      {
        impl_id: k1Avx2LutId,
        label: 'k1_avx2_lut',
        abi_id: abiK1,
        spec_id: specK1,
        artifact_blake3: makeArtifactHash('k1_avx2_lut'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 32,
        clobbers: ['rax'],
        step_grade: 18, // fastest initially
        rx_bytes: 256,
        callee_assumptions: [],
      },
      {
        impl_id: k1FastBitmaskId,
        label: 'k1_fast_bitmask',
        abi_id: abiK1,
        spec_id: specK1,
        artifact_blake3: makeArtifactHash('k1_fast_bitmask'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['sse4.2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 16, // tighter stack (subsumes abiK1!)
        clobbers: ['rax'],
        step_grade: 24, // fallback after k1_avx2_lut revoked
        rx_bytes: 128,
        callee_assumptions: [],
      },
      {
        impl_id: cryptoImplId,
        label: 'crypto_audit_v1',
        abi_id: abiCryptoRoot,
        spec_id: specCryptoRoot,
        artifact_blake3: makeArtifactHash('crypto_audit_v1'),
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['sse4.2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 64,
        clobbers: ['rax'],
        step_grade: 90,
        rx_bytes: 384,
        callee_assumptions: [],
      },
    ],
  };

  const profile = { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2'] };
  const policyEpoch1 = {
    policyEpoch: 1,
    allowedTiers: ['T1_NATIVE_BYTES'],
    revokedCerts: [],
    rxPageBudget: 8,
    heapBudget: 65536,
    maxInstances: 32,
  };
  const policyEpoch2 = {
    ...policyEpoch1,
    policyEpoch: 2,
    revokedCerts: [k1Avx2LutId], // Revoke leaf k1_avx2_lut!
  };

  // Solve both components at Epoch 1
  const netV1 = solveLinkset({ rootAbiId: abiNetRoot, registrySnapshot: registry, targetProfile: profile, policy: policyEpoch1 });
  const cryptoV1 = solveLinkset({ rootAbiId: abiCryptoRoot, registrySnapshot: registry, targetProfile: profile, policy: policyEpoch1 });
  assert(netV1.ok && cryptoV1.ok, 'Epoch 1 solve must succeed');
  assert(netV1.manifest.nodes.some((n) => n.impl_id === k1Avx2LutId), 'Epoch 1 must pick k1_avx2_lut');

  // 1. Historical linkset_blake3 stays byte-identical & structurally valid (`checkLocked`)
  const historicalHashBefore = netV1.linkset_blake3;
  const historicalHashRecomputed = computeLinksetBlake3(netV1.manifest).linkset_blake3;
  assert(historicalHashBefore === historicalHashRecomputed, 'Historical linkset_blake3 must remain immutable');
  assert(checkLocked(netV1.manifest).ok, 'Historical locked manifest remains structurally valid');
  // Live Rust D1 parity on Epoch 1 manifest + Epoch 2 post-freeze revocation!
  assertRustCheckParity(netV1.manifest, 'test5_net_v1', true);
  assertRustAdmitParity(netV1.manifest, policyEpoch1, profile, 'test5_net_v1_epoch1', true);

  // 2. authorizeNow refuses old lock under Epoch 2 live policy with E_LINKSET_REVOKED_CERT
  const oldAuthEpoch2 = authorizeNow(netV1.manifest, policyEpoch2, profile);
  assert(!oldAuthEpoch2.ok, 'authorizeNow must refuse revoked old lock');
  assert(
    oldAuthEpoch2.code === 'E_LINKSET_REVOKED_CERT',
    `Expected E_LINKSET_REVOKED_CERT, got ${oldAuthEpoch2.code}`,
  );
  assert(netV1.linkset_blake3 === historicalHashBefore, 'authorizeNow must NOT mutate linkset_blake3');
  assertRustAdmitParity(netV1.manifest, policyEpoch2, profile, 'test5_net_v1_epoch2_revoked', false, 'E_LINKSET_REVOKED_CERT');

  // 3. Re-solve under Epoch 2 selects k1_fast_bitmask with ZERO caller re-verifications!
  const netV2 = solveLinkset({ rootAbiId: abiNetRoot, registrySnapshot: registry, targetProfile: profile, policy: policyEpoch2 });
  const cryptoV2 = solveLinkset({ rootAbiId: abiCryptoRoot, registrySnapshot: registry, targetProfile: profile, policy: policyEpoch2 });
  assert(netV2.ok && cryptoV2.ok, 'Epoch 2 re-solve must succeed');
  assertRustCheckParity(netV2.manifest, 'test5_net_v2_swapped', true);
  assertRustAdmitParity(netV2.manifest, policyEpoch2, profile, 'test5_net_v2_swapped', true);
  assert(netV2.manifest.nodes.some((n) => n.impl_id === k1FastBitmaskId), 'Epoch 2 must select k1_fast_bitmask');
  assert(!netV2.manifest.nodes.some((n) => n.impl_id === k1Avx2LutId), 'Epoch 2 must not contain revoked leaf');

  // Verify 0 caller re-verifications: all caller nodes keep identical impl_id & artifact_blake3
  const v1Callers = netV1.manifest.nodes.filter((n) => n.impl_id !== k1Avx2LutId);
  const v2Callers = netV2.manifest.nodes.filter((n) => n.impl_id !== k1FastBitmaskId);
  assert(v1Callers.length === v2Callers.length && v1Callers.length === 2, 'Expected 2 unchanged callers');
  let callerReverifications = 0;
  for (let i = 0; i < v1Callers.length; i++) {
    if (
      v1Callers[i].impl_id !== v2Callers[i].impl_id ||
      v1Callers[i].artifact_blake3 !== v2Callers[i].artifact_blake3 ||
      v1Callers[i].abi_id !== v2Callers[i].abi_id
    ) {
      callerReverifications++;
    }
  }
  assert(callerReverifications === 0, 'Expected 0 caller re-verifications on leaf swap');

  // Verify unrelated component linkset_blake3 is byte-identical!
  assert(cryptoV1.linkset_blake3 === cryptoV2.linkset_blake3, 'Unrelated component linkset_blake3 must be untouched');

  return {
    epoch1_linkset_blake3: netV1.linkset_blake3,
    epoch2_linkset_blake3: netV2.linkset_blake3,
    historical_hash_immutable: historicalHashBefore === historicalHashRecomputed,
    old_lock_refusal_code: oldAuthEpoch2.code,
    caller_reverifications: callerReverifications,
    unrelated_component_hash_untouched: cryptoV1.linkset_blake3 === cryptoV2.linkset_blake3,
  };
}

/* =========================================================================
 * TEST 6: Polymorphic Recursion Guard & Heterogeneous Multi-Fabric `system_linkset`
 * ========================================================================= */
function runTest6PolyRecAndHeterogeneousSystem() {
  // --- 6a. Polymorphic recursion guard: f<T> -> f<Vec<T>> -> E_LINKSET_EXPANSION_LIMIT ---
  const polyRegistry = {
    abis: [],
    impls: [],
    genericExpander(abiId) {
      // Matches "poly:f<depth>" and expands to call "poly:f<depth+1>"
      const m = /^poly:f<(\d+)>$/.exec(abiId);
      if (!m) return null;
      const depth = Number(m[1]);
      const nextAbiId = `poly:f<${depth + 1}>`;
      const typeName = `${'Vec<'.repeat(depth)}u64${'>'.repeat(depth)}`;
      const nextTypeName = `${'Vec<'.repeat(depth + 1)}u64${'>'.repeat(depth + 1)}`;
      const specId = makeSpecId(`poly_f_${typeName}`);
      const nextSpecId = makeSpecId(`poly_f_${nextTypeName}`);
      const abi = {
        abi_id: abiId,
        spec_id: specId,
        target_fabric: 'x86_64',
        max_stack_bytes: 1024,
        clobbers: ['rax'],
        step_grade: 1000,
        caps: [],
        generic_template: 'f<T>',
        generic_depth: depth,
      };
      const nextAbi = {
        abi_id: nextAbiId,
        spec_id: nextSpecId,
        target_fabric: 'x86_64',
        max_stack_bytes: 1024,
        clobbers: ['rax'],
        step_grade: 1000,
        caps: [],
        generic_template: 'f<T>',
        generic_depth: depth + 1,
      };
      const impl = {
        impl_id: blake3Domain('noble-impl-cert/v1', `impl_f_${typeName}`),
        label: `f<${typeName}>`,
        abi_id: abiId,
        spec_id: specId,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 1024,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 50,
        generic_template: 'f<T>',
        generic_depth: depth,
        callee_assumptions: [
          {
            site_id: `call_f_${nextTypeName}`,
            assumed_abi_id: nextAbiId,
            assumed_abi: nextAbi,
            call_overhead_bytes: 8,
          },
        ],
      };
      return { abi, impls: [impl] };
    },
  };

  const polyRes = solveLinkset({
    rootAbiId: 'poly:f<0>',
    registrySnapshot: polyRegistry,
    targetProfile: { fabric: 'x86_64', isaFeatures: [] },
    policy: { allowedTiers: ['T1_NATIVE_BYTES'], maxInstances: 8, maxGenericDepth: 8, rxPageBudget: 64 },
  });
  assert(!polyRes.ok, 'Polymorphic recursion f<T> -> f<Vec<T>> must fail closed');
  assert(
    polyRes.code === 'E_LINKSET_EXPANSION_LIMIT',
    `Expected E_LINKSET_EXPANSION_LIMIT, got ${polyRes.code}`,
  );

  // --- 6b. Raw cross-fabric call (x86_64 -> wasm32) rejected with E_LINKSET_CROSS_FABRIC_CALL ---
  const specX86 = makeSpecId('x86_caller');
  const specWasm = makeSpecId('wasm_callee');
  const abiX86 = makeAbiId('abi_x86_caller');
  const abiWasm = makeAbiId('abi_wasm_callee');

  const crossReg = {
    abis: [
      { abi_id: abiX86, spec_id: specX86, target_fabric: 'x86_64', max_stack_bytes: 128, clobbers: ['rax'], step_grade: 200, caps: [] },
      { abi_id: abiWasm, spec_id: specWasm, target_fabric: 'wasm32', max_stack_bytes: 64, clobbers: [], step_grade: 100, caps: [] },
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'x86_bad_caller'),
        abi_id: abiX86,
        spec_id: specX86,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        max_stack_bytes: 128,
        frame_live_bytes: 16,
        clobbers: ['rax'],
        step_grade: 150,
        callee_assumptions: [{ site_id: 'bad_cross_call', assumed_abi_id: abiWasm, call_overhead_bytes: 8 }],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'wasm_callee_impl'),
        abi_id: abiWasm,
        spec_id: specWasm,
        target_fabric: 'wasm32',
        tier: 'T2_PORTABLE_BYTECODE',
        max_stack_bytes: 64,
        clobbers: [],
        step_grade: 50,
        callee_assumptions: [],
      },
    ],
  };

  const crossRes = solveLinkset({
    rootAbiId: abiX86,
    registrySnapshot: crossReg,
    targetProfile: { fabric: 'x86_64', isaFeatures: [] },
    policy: { allowedTiers: ['T1_NATIVE_BYTES', 'T2_PORTABLE_BYTECODE'], rxPageBudget: 8 },
  });
  assert(!crossRes.ok, 'Raw cross-fabric call x86_64 -> wasm32 must be rejected');
  assert(
    crossRes.code === 'E_LINKSET_CROSS_FABRIC_CALL',
    `Expected E_LINKSET_CROSS_FABRIC_CALL, got ${crossRes.code}`,
  );

  // --- 6c. Heterogeneous multi-fabric `system_linkset` (x86_64 + wasm32 + fpga_rtl via PackedLayout wire ports) ---
  const specFpgaIngest = makeSpecId('fpga_axi4_rx_parser');
  const specX86Engine = makeSpecId('x86_kv_match_engine');
  const specWasmUi = makeSpecId('wasm_telemetry_ui');
  const abiFpgaIngest = makeAbiId('abi_fpga_ingest');
  const abiX86Engine = makeAbiId('abi_x86_engine');
  const abiWasmUi = makeAbiId('abi_wasm_ui');

  const sysReg = {
    abis: [
      { abi_id: abiFpgaIngest, spec_id: specFpgaIngest, target_fabric: 'fpga_rtl', max_stack_bytes: 0, clobbers: [], step_grade: 4, caps: ['DMA'] },
      { abi_id: abiX86Engine, spec_id: specX86Engine, target_fabric: 'x86_64', max_stack_bytes: 128, clobbers: ['rax', 'rcx'], step_grade: 180, caps: ['Net'] },
      { abi_id: abiWasmUi, spec_id: specWasmUi, target_fabric: 'wasm32', max_stack_bytes: 64, clobbers: [], step_grade: 300, caps: [] },
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'fpga_rx_rtl_v1'),
        abi_id: abiFpgaIngest,
        spec_id: specFpgaIngest,
        target_fabric: 'fpga_rtl',
        tier: 'T1_RTL_HARDWARE',
        isa_required: ['axi4_stream_64b'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 0,
        clobbers: [],
        step_grade: 4,
        caps: ['DMA'],
        rx_bytes: 0,
        callee_assumptions: [],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'x86_engine_v1'),
        abi_id: abiX86Engine,
        spec_id: specX86Engine,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 128,
        clobbers: ['rax'],
        step_grade: 120,
        caps: ['Net'],
        rx_bytes: 1024,
        callee_assumptions: [],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'wasm_ui_v1'),
        abi_id: abiWasmUi,
        spec_id: specWasmUi,
        target_fabric: 'wasm32',
        tier: 'T2_PORTABLE_BYTECODE',
        isa_required: ['wasm1.0'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 64,
        clobbers: [],
        step_grade: 200,
        caps: [],
        rx_bytes: 2048,
        callee_assumptions: [],
      },
    ],
  };

  const frameWireLayoutId = blake3Domain('noble-packed-layout/v1', 'rx_wire_frame_be64');
  const telemetryWireLayoutId = blake3Domain('noble-packed-layout/v1', 'telemetry_frame_be32');
  const frameMsgSpec = makeSpecId('wire_rx_frame_msg');
  const telemetryMsgSpec = makeSpecId('wire_telemetry_msg');

  const profilesByComp = {
    nic_fpga: { fabric: 'fpga_rtl', isaFeatures: ['axi4_stream_64b'] },
    host_x86: { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2'] },
    browser_wasm: { fabric: 'wasm32', isaFeatures: ['wasm1.0'] },
  };
  const policiesByComp = {
    nic_fpga: { allowedTiers: ['T1_RTL_HARDWARE'], rxPageBudget: 1 },
    host_x86: { allowedTiers: ['T1_NATIVE_BYTES'], rxPageBudget: 4 },
    browser_wasm: { allowedTiers: ['T2_PORTABLE_BYTECODE'], rxPageBudget: 8 },
  };

  const sysRes = solveSystemLinkset({
    components: [
      {
        component_id: 'nic_fpga',
        root_abi_id: abiFpgaIngest,
        exported_ports: [
          {
            port_id: 'rx_out',
            direction: 'out',
            packed_layout_id: frameWireLayoutId,
            packed_layout_bytes: 64,
            endianness: 'big',
            message_spec_id: frameMsgSpec,
          },
        ],
      },
      {
        component_id: 'host_x86',
        root_abi_id: abiX86Engine,
        exported_ports: [
          {
            port_id: 'rx_in',
            direction: 'in',
            packed_layout_id: frameWireLayoutId,
            packed_layout_bytes: 64,
            endianness: 'big',
            message_spec_id: frameMsgSpec,
          },
          {
            port_id: 'telemetry_out',
            direction: 'out',
            packed_layout_id: telemetryWireLayoutId,
            packed_layout_bytes: 32,
            endianness: 'big',
            message_spec_id: telemetryMsgSpec,
          },
        ],
      },
      {
        component_id: 'browser_wasm',
        root_abi_id: abiWasmUi,
        exported_ports: [
          {
            port_id: 'telemetry_in',
            direction: 'in',
            packed_layout_id: telemetryWireLayoutId,
            packed_layout_bytes: 32,
            endianness: 'big',
            message_spec_id: telemetryMsgSpec,
          },
        ],
      },
    ],
    wireLinks: [
      { src_component_id: 'nic_fpga', src_port_id: 'rx_out', dst_component_id: 'host_x86', dst_port_id: 'rx_in', transport: 'dma_axi4_ring' },
      { src_component_id: 'host_x86', src_port_id: 'telemetry_out', dst_component_id: 'browser_wasm', dst_port_id: 'telemetry_in', transport: 'packed_wire_ws' },
    ],
    registrySnapshot: sysReg,
    policiesByComponent: policiesByComp,
    targetProfilesByComponent: profilesByComp,
  });

  assert(sysRes.ok, `Heterogeneous system_linkset must PASS, got ${sysRes.code}: ${sysRes.message}`);
  const sysCheck = checkSystemLinkset(sysRes.system_manifest);
  const sysAuth = authorizeSystemNow(sysRes.system_manifest, policiesByComp, profilesByComp);
  assert(sysCheck.ok && sysAuth.ok, 'checkSystemLinkset and authorizeSystemNow must PASS');
  // Live Rust D1 parity on all 3 heterogeneous single-fabric component manifests!
  for (const c of sysRes.system_manifest.components) {
    const subM = sysRes.system_manifest.component_manifests[c.component_id];
    assertRustCheckParity(subM, `test6_comp_${c.component_id}`, true);
    assertRustAdmitParity(subM, policiesByComp[c.component_id], profilesByComp[c.component_id], `test6_comp_${c.component_id}`, true);
  }

  // Wire port mismatch negative control
  const badWireRes = solveSystemLinkset({
    components: [
      {
        component_id: 'nic_fpga',
        root_abi_id: abiFpgaIngest,
        exported_ports: [
          { port_id: 'rx_out', direction: 'out', packed_layout_id: frameWireLayoutId, packed_layout_bytes: 64, endianness: 'big', message_spec_id: frameMsgSpec },
        ],
      },
      {
        component_id: 'host_x86',
        root_abi_id: abiX86Engine,
        exported_ports: [
          { port_id: 'rx_in', direction: 'in', packed_layout_id: frameWireLayoutId, packed_layout_bytes: 128, endianness: 'big', message_spec_id: frameMsgSpec },
        ],
      },
    ],
    wireLinks: [
      { src_component_id: 'nic_fpga', src_port_id: 'rx_out', dst_component_id: 'host_x86', dst_port_id: 'rx_in' },
    ],
    registrySnapshot: sysReg,
    policiesByComponent: policiesByComp,
    targetProfilesByComponent: profilesByComp,
  });
  assert(!badWireRes.ok && badWireRes.code === 'E_LINKSET_WIRE_PORT_MISMATCH', 'Wire port size mismatch must fail closed');

  return {
    poly_recursion_code: polyRes.code,
    cross_fabric_call_code: crossRes.code,
    system_linkset_blake3: sysRes.system_linkset_blake3,
    system_fabrics: sysCheck.fabrics,
    wire_links_verified: sysCheck.wire_link_count,
    wire_mismatch_rejected_code: badWireRes.code,
  };
}

/* =========================================================================
 * TEST 7: All 15 D1 Negative Controls (Mutated Manifest + Recomputed Hash!)
 * ========================================================================= */
function runTest7All15D1NegativeControls() {
  const specRoot = makeSpecId('d1_root');
  const specInsert = makeSpecId('d1_insert');
  const specGet = makeSpecId('d1_get');
  const abiRoot = makeAbiId('d1_abi_root');
  const abiInsert = makeAbiId('d1_abi_insert');
  const abiGet = makeAbiId('d1_abi_get');

  const fnv1aSpec = makeSpecId('fnv1a');
  const siphashSpec = makeSpecId('siphash');
  const reprGood = computeReprId({
    layout: { kind: 'pod_kv_v1', cap: 1024 },
    abstraction_relation: 'KvRel',
    dict_op_spec_ids: { hash: fnv1aSpec },
  });
  const reprOtherLayout = computeReprId({
    layout: { kind: 'chained_kv_v2', cap: 1024 },
    abstraction_relation: 'KvRel',
    dict_op_spec_ids: { hash: fnv1aSpec },
  });
  const reprOtherDict = computeReprId({
    layout: { kind: 'pod_kv_v1', cap: 1024 },
    abstraction_relation: 'KvRel',
    dict_op_spec_ids: { hash: siphashSpec },
  });

  const baseReg = {
    abis: [
      { abi_id: abiRoot, spec_id: specRoot, target_fabric: 'x86_64', max_stack_bytes: 256, clobbers: ['rax', 'rcx'], step_grade: 300, caps: ['Net'] },
      { abi_id: abiInsert, spec_id: specInsert, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 100, caps: ['Net'] },
      { abi_id: abiGet, spec_id: specGet, target_fabric: 'x86_64', max_stack_bytes: 64, clobbers: ['rax'], step_grade: 100, caps: [] },
    ],
    impls: [
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'd1_root_impl'),
        abi_id: abiRoot,
        spec_id: specRoot,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 256,
        frame_live_bytes: 32,
        clobbers: ['rax', 'rcx'],
        step_grade: 200,
        caps: ['Net'],
        rx_page_ids: ['p0'],
        callee_assumptions: [
          { site_id: 's_get', assumed_abi_id: abiGet, state_token: 'origin:kv', call_overhead_bytes: 8 },
          { site_id: 's_insert', assumed_abi_id: abiInsert, state_token: 'origin:kv', call_overhead_bytes: 8 },
        ],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'd1_insert_impl'),
        abi_id: abiInsert,
        spec_id: specInsert,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 48,
        clobbers: ['rax'],
        step_grade: 50,
        caps: ['Net'],
        repr_id: reprGood.repr_id,
        repr_spec: reprGood.spec,
        rx_page_ids: ['p1'],
        callee_assumptions: [],
      },
      {
        impl_id: blake3Domain('noble-impl-cert/v1', 'd1_get_impl'),
        abi_id: abiGet,
        spec_id: specGet,
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'lean4.35+nanoda',
        max_stack_bytes: 48,
        clobbers: ['rax'],
        step_grade: 50,
        caps: [],
        repr_id: reprGood.repr_id,
        repr_spec: reprGood.spec,
        rx_page_ids: ['p1'],
        callee_assumptions: [],
      },
    ],
  };

  const baseProfile = { fabric: 'x86_64', isaFeatures: ['sse4.2', 'avx2'] };
  const basePolicy = {
    allowedTiers: ['T1_NATIVE_BYTES'],
    bannedCheckers: [],
    revokedCerts: [],
    rxPageBudget: 2, // exactly p0, p1 = 2 distinct pages!
    heapBudget: 65536,
    maxInstances: 16,
  };

  const baseSolved = solveLinkset({
    rootAbiId: abiRoot,
    registrySnapshot: baseReg,
    targetProfile: baseProfile,
    policy: basePolicy,
  });
  assert(baseSolved.ok, 'Base manifest for Test 7 must solve cleanly');
  const baseManifest = baseSolved.manifest;
  assertRustCheckParity(baseManifest, 'test7_base', true);
  assertRustAdmitParity(baseManifest, basePolicy, baseProfile, 'test7_base', true);

  const findNodeIdx = (m, abiId) => m.nodes.findIndex((n) => n.abi_id === abiId);
  const findNode = (m, abiId) => m.nodes.find((n) => n.abi_id === abiId);
  const results = [];

  function runNeg(id, name, expectedCode, mode, mutateFn) {
    const m = deepClone(baseManifest);
    let pol = deepClone(basePolicy);
    let prof = deepClone(baseProfile);
    const overrides = mutateFn(m, pol, prof);
    if (overrides?.policy) pol = overrides.policy;
    if (overrides?.profile) prof = overrides.profile;
    // Recompute untrusted hash so we truly exercise the semantic check (not a trivial hash error)!
    recomputeManifestHash(m);

    const outcome = mode === 'checkLocked' ? checkLocked(m) : authorizeNow(m, pol, prof);
    assert(!outcome.ok, `Negative control ${id} (${name}) unexpectedly PASSED in JS!`);
    assert(
      outcome.code === expectedCode,
      `Negative control ${id} (${name}): expected ${expectedCode}, got ${outcome.code} (${outcome.message})`,
    );

    // Live Rust D1 `noble-pcc` parity check on the EXACT SAME mutated JSON manifest!
    if (mode === 'checkLocked') {
      assertRustCheckParity(m, `test7_neg_${id}_${name}`, false, expectedCode);
    } else {
      assertRustAdmitParity(m, pol, prof, `test7_neg_${id}_${name}`, false, expectedCode);
    }

    results.push({
      id,
      name,
      validator: mode,
      expected_code: expectedCode,
      actual_code: outcome.code,
      rust_verified_same_code: true,
      passed: true,
    });
  }

  // 1. Mutually-assuming X/Y cycle (neg_xy_cycle)
  runNeg(1, 'neg_xy_cycle', 'E_LINKSET_CYCLE', 'checkLocked', (m) => {
    const insIdx = findNodeIdx(m, abiInsert);
    const getIdx = findNodeIdx(m, abiGet);
    const ins = m.nodes[insIdx];
    const get = m.nodes[getIdx];
    ins.callee_assumptions = [
      {
        site_id: 0,
        expected_contract_id: get.contract_id,
        expected_spec_id: get.spec_id,
        assumed_abi_id: get.abi_id,
        target_fabric: 'x86_64',
        max_stack_bytes: 64,
        allowed_clobbers: ['rax'],
        step_grade: 100,
        caps: [],
        oom_success_region: 0,
        caller_live_stack: 16,
        call_overhead: 8,
      },
    ];
    get.callee_assumptions = [
      {
        site_id: 0,
        expected_contract_id: ins.contract_id,
        expected_spec_id: ins.spec_id,
        assumed_abi_id: ins.abi_id,
        target_fabric: 'x86_64',
        max_stack_bytes: 64,
        allowed_clobbers: ['rax'],
        step_grade: 100,
        caps: ['Net'],
        oom_success_region: 0,
        caller_live_stack: 16,
        call_overhead: 8,
      },
    ];
    m.edges.push(
      { caller_idx: insIdx, site_id: 0, callee_idx: getIdx },
      { caller_idx: getIdx, site_id: 0, callee_idx: insIdx },
    );
    m.edges.sort((a, b) => a.caller_idx - b.caller_idx || a.site_id - b.site_id);
  });

  // 2. insert and get with different repr_id on one state origin (neg_repr_mismatch)
  runNeg(2, 'neg_repr_mismatch', 'E_LINKSET_REPR_MISMATCH', 'checkLocked', (m) => {
    const get = findNode(m, abiGet);
    get.repr_id = reprOtherLayout.repr_id;
    get.repr_descriptor = reprOtherLayout.spec;
  });

  // 3. Same generic container with two hash spec_ids exchanging a handle (neg_dict_incoherence)
  runNeg(3, 'neg_dict_incoherence', 'E_LINKSET_REPR_MISMATCH', 'checkLocked', (m) => {
    const get = findNode(m, abiGet);
    get.repr_id = reprOtherDict.repr_id;
    get.repr_descriptor = reprOtherDict.spec;
  });

  // 4. Callee stack = assumed + 8 (neg_stack_exceeded)
  runNeg(4, 'neg_stack_exceeded', 'E_LINKSET_STACK_EXCEEDED', 'checkLocked', (m) => {
    const ins = findNode(m, abiInsert);
    ins.max_stack_bytes = 64 + 8; // assumed is 64 -> +8 overflow!
  });

  // 5. Missing step grade on guarantee side when required (neg_absent_step_grade)
  runNeg(5, 'neg_absent_step_grade', 'E_LINKSET_ABSENT_STEP_GRADE', 'checkLocked', (m) => {
    const ins = findNode(m, abiInsert);
    delete ins.step_grade; // absent = unconstrained ⊤, NEVER 0!
  });

  // 6. Extra clobbered register (neg_extra_clobber)
  runNeg(6, 'neg_extra_clobber', 'E_LINKSET_EXTRA_CLOBBER', 'checkLocked', (m) => {
    const ins = findNode(m, abiInsert);
    ins.clobbers = ['r15', 'rax']; // sorted, contains forbidden r15!
  });

  // 7. DMA needed where only {Net} is granted (neg_cap_leak) + per-arm cap non-unioning check!
  runNeg(7, 'neg_cap_leak', 'E_LINKSET_CAP_LEAK', 'checkLocked', (m) => {
    const ins = findNode(m, abiInsert);
    ins.caps = ['DMA', 'Net']; // sorted, DMA not granted on edge!
  });
  // Also verify arm-B cap leak (Net granted only on s_insert, invoked via s_get which grants {})
  const armBLeak = deepClone(baseManifest);
  const getNodeArmB = findNode(armBLeak, abiGet);
  getNodeArmB.caps = ['Net']; // s_get grants caps: [] (even though sibling s_insert grants ['Net']!)
  recomputeManifestHash(armBLeak);
  const armBCheck = checkLocked(armBLeak);
  assert(!armBCheck.ok && armBCheck.code === 'E_LINKSET_CAP_LEAK', 'Cross-arm cap union leak must fail closed');
  assertRustCheckParity(armBLeak, 'test7_neg_7b_arm_b_cap_leak', false, 'E_LINKSET_CAP_LEAK');

  // 8. T2 impl under a T1-only policy (neg_tier_disallowed)
  runNeg(8, 'neg_tier_disallowed', 'E_LINKSET_TIER_DISALLOWED', 'authorizeNow', (m) => {
    const ins = findNode(m, abiInsert);
    ins.tier = 'T2_PORTABLE_BYTECODE';
  });

  // 9. Revoked cert (neg_revoked_cert)
  runNeg(9, 'neg_revoked_cert', 'E_LINKSET_REVOKED_CERT', 'authorizeNow', (m, pol) => {
    const ins = findNode(m, abiInsert);
    pol.revokedCerts = [ins.impl_id];
  });

  // 10. AVX-512 impl on a non-AVX-512 profile (neg_isa_unsupported)
  runNeg(10, 'neg_isa_unsupported', 'E_LINKSET_ISA_UNSUPPORTED', 'authorizeNow', (m) => {
    const ins = findNode(m, abiInsert);
    ins.isa_required = ['avx2', 'avx512f']; // sorted; profile lacks avx512f!
  });

  // 11. Distinct RX pages = budget + 1 (neg_rx_budget_exceeded)
  runNeg(11, 'neg_rx_budget_exceeded', 'E_LINKSET_RX_BUDGET_EXCEEDED', 'checkLocked', (m) => {
    const get = findNode(m, abiGet);
    get.rx_pages = [canonicalPageId('p2')]; // now {p0, p1, p2} = 3 > budget 2!
  });

  // 12. Unreachable extra node (neg_unreachable_node)
  runNeg(12, 'neg_unreachable_node', 'E_LINKSET_UNREACHABLE_NODE', 'checkLocked', (m) => {
    const extra = deepClone(findNode(m, abiGet));
    extra.impl_id = 'ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff';
    extra.rx_pages = [canonicalPageId('p1')];
    m.nodes.push(extra);
    // Keep strictly sorted (impl_id 'ffff...' is strictly last, so existing indices unchanged!)
  });

  // 13. Permuted / unsorted node order (neg_unsorted_nodes)
  runNeg(13, 'neg_unsorted_nodes', 'E_LINKSET_UNSORTED_NODES', 'checkLocked', (m) => {
    m.nodes.reverse();
  });

  // 14. Cross-fabric call x86_64 -> wasm32 (neg_cross_fabric_call)
  runNeg(14, 'neg_cross_fabric_call', 'E_LINKSET_CROSS_FABRIC_CALL', 'checkLocked', (m) => {
    const get = findNode(m, abiGet);
    get.target_fabric = 'wasm32';
  });

  // 14b. Cross-fabric call where caller's site explicitly declares callee's fabric (P0 audit catch!)
  runNeg(15, 'neg_cross_fabric_site_declared_callee', 'E_LINKSET_CROSS_FABRIC_CALL', 'checkLocked', (m) => {
    const get = findNode(m, abiGet);
    const root = findNode(m, abiRoot);
    get.target_fabric = 'wasm32';
    for (const site of root.callee_assumptions) {
      if (site.assumed_abi_id === abiGet) {
        site.target_fabric = 'wasm32';
      }
    }
  });

  // 15. Banned checker_id (neg_banned_checker)
  runNeg(16, 'neg_banned_checker', 'E_LINKSET_BANNED_CHECKER', 'authorizeNow', (m, pol) => {
    const get = findNode(m, abiGet);
    get.checker_id = 'deprecated_checker_v0';
    pol.bannedCheckers = ['deprecated_checker_v0'];
  });

  // Bonus: Raw hash tamper without recompute -> E_LINKSET_HASH_MISMATCH (JS + Rust!)
  const tampered = deepClone(baseManifest);
  tampered.nodes[0].max_stack_bytes = 9999; // NOT recomputed
  const tamperCheck = checkLocked(tampered);
  assert(!tamperCheck.ok && tamperCheck.code === 'E_LINKSET_HASH_MISMATCH', 'Tampered hash must fail closed');
  assertRustCheckParity(tampered, 'test7_tampered_hash', false, 'E_LINKSET_HASH_MISMATCH');

  assert(results.length === 16, 'Expected 16 D1 negative controls (15 + site-declared cross-fabric)');
  return {
    total_controls: results.length,
    rejected_fail_closed: results.filter((r) => r.passed).length,
    rust_d1_parity_controls: results.filter((r) => r.rust_verified_same_code).length,
    raw_hash_tamper_rejected: tamperCheck.code,
    controls: results,
  };
}

/* =========================================================================
 * Main Runner & Receipt Writer
 * ========================================================================= */
function main() {
  const t0 = performance.now();
  try {
    const tests = [
      ['1. 100 Shuffled Registry Orders (Byte-Identical Determinism + Rust D1 Interop)', runTest1ShuffledDeterminism],
      ['2. Brute-Force Feasibility Oracle (80 Random AND-OR Instances)', runTest2BruteForceOracle],
      ['3. 4 KB RX Page Knapsack (Astra) & Set-Cover Family + NeedPin + Rust D1 Interop', runTest3RxKnapsackAndSetCover],
      ['4. Stateful Coherence & Dictionary Incoherence Diamonds + Rust D1 Interop', runTest4StatefulCoherenceDiamonds],
      ['5. Leaf Revocation & Zero Caller Proof Invalidation + Rust D1 Interop', runTest5LeafRevocation],
      ['6. Polymorphic Recursion Guard & Multi-Fabric system_linkset + Rust D1 Interop', runTest6PolyRecAndHeterogeneousSystem],
      ['7. All 16 D1 Negative Controls (Mutated + Recomputed Hash + Live Rust D1 Parity)', runTest7All15D1NegativeControls],
    ];

    const summary = {};
    for (const [label, fn] of tests) {
      const ts = performance.now();
      const res = fn();
      const ms = Math.round((performance.now() - ts) * 100) / 100;
      console.log(`[PASS] ${label} (${ms}ms)`);
      summary[label] = { elapsed_ms: ms, ...res };
    }

    const totalMs = Math.round((performance.now() - t0) * 100) / 100;

    const receipt = {
      schema: 'noble-linkset-d2-receipt/v1',
      solver_id: SOLVER_ID,
      status: 'PASS',
      tests_passed: tests.length,
      tests_total: tests.length,
      total_elapsed_ms: totalMs,
      rust_d1_interop: {
        binary: RUST_NOBLE_PCC_BIN,
        cli_invocations: RUST_INTEROP_CALLS,
        identical_blake3_matches: RUST_INTEROP_HASH_MATCHES,
        unified_protocol_verified: true,
      },
      results: summary,
    };
    receipt.receipt_blake3 = blake3Domain('noble-linkset-d2-receipt/v1', canonicalJson(receipt));

    mkdirSync(dirname(RECEIPT_PATH), { recursive: true });
    writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');

    console.log(
      `\n[ALL PASS] ${tests.length}/${tests.length} D2 linkset solver checks + ${RUST_INTEROP_CALLS} live Rust noble-pcc CLI interop checks passed in ${totalMs}ms`,
    );
    console.log(`[RECEIPT]  ${RECEIPT_PATH} (receipt_blake3=${receipt.receipt_blake3.slice(0, 16)}...)`);
  } finally {
    if (RUST_INTEROP_WORK_DIR) {
      rmSync(RUST_INTEROP_WORK_DIR, { recursive: true, force: true });
    }
  }
}

main();
