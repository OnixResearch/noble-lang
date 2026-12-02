#!/usr/bin/env bun
/**
 * Noble D1 Trusted Linkset Checker Verification & Linear 8 MB `nanoda_bin` Scaling Benchmark
 *
 * End-to-end verification of the joint Fable + Astra D1 deliverable:
 *   1. Compiles `verification/gpu-lower/proofs/NobleLinksetSem.lean` into isolated
 *      `/tmp/linkset-d1-olean-*` using pinned Lean 4.35.0 (0 errors, 0 warnings, 0 sorry).
 *   2. Audits `#print axioms` on ALL 25 exported theorems (strictly subset of
 *      `["propext", "Classical.choice", "Quot.sound"]`, 0 sorryAx, 0 native axioms).
 *   3. Exports full theorem closure with `leanexport` and re-checks independently in
 *      `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`,
 *      `unpermitted_axiom_hard_error: true`) AND `leanchecker-paranoid --fresh`.
 *   4. Benchmarks linear `nanoda_bin` 8 MB scaling across `V ∈ {16, 128, 1024}` linkset
 *      nodes via consumer-owned `rfl` + `linkset_check_sound` stubs (zero hand-written
 *      per-linkset Lean!), verifying near-linear exponent `<= 1.15` and zero stack overflows.
 *   5. Exercises the trusted Rust `noble-pcc` binary CLI (`check-linkset` and
 *      `admit-linkset --policy`) on positive, revoked-post-freeze, tampered-hash, and
 *      fail-closed semantic negative controls.
 *   6. Confirms `0` `.olean` files inside `verification/gpu-lower/proofs/` and writes
 *      `verification/gpu-lower/receipts/linkset-d1-receipt.json`.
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

const LEAN_STORE_DIR =
  process.env.NOBLE_LEAN_STORE_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0';
const LEAN_DIR = path.join(LEAN_STORE_DIR, 'bin');
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');

const CARGO_TARGET_DIR =
  process.env.CARGO_TARGET_DIR ||
  (fs.existsSync(path.join(REPO_ROOT, 'target', 'release', 'noble-pcc'))
    ? path.join(REPO_ROOT, 'target')
    : path.join(process.env.HOME || '/home/brittonr', '.cargo-target'));
const NOBLE_PCC_BIN = fs.existsSync(path.join(CARGO_TARGET_DIR, 'release', 'noble-pcc'))
  ? path.join(CARGO_TARGET_DIR, 'release', 'noble-pcc')
  : path.join(CARGO_TARGET_DIR, 'debug', 'noble-pcc');

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'NobleLinksetSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'linkset-d1-receipt.json',
);

const NANODA_STACK_BYTES = 8388608;
const PERMITTED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound'];
const PERMITTED_AXIOM_SET = new Set(PERMITTED_AXIOMS);

const FLAGSHIP_THEOREMS = [
  'NobleLinksetSem.linkset_check_sound',
  'NobleLinksetSem.swap_leaf_preserves_check',
  'NobleLinksetSem.linkset_check_all_reachable',
  'NobleLinksetSem.linkset_check_admitted',
  'NobleLinksetSem.linkset_check_resources_bounded',
  'NobleLinksetSem.linkset_check_same_fabric',
];

const POSITIVE_WITNESS_THEOREMS = [
  'NobleLinksetSem.shared_state_diamond_accepted',
  'NobleLinksetSem.shared_state_diamond_sound',
  'NobleLinksetSem.leaf_swap_concrete_accepted',
  'NobleLinksetSem.independent_origins_accepted',
];

const NEGATIVE_CONTROL_THEOREMS = [
  'NobleLinksetSem.neg_xy_cycle',
  'NobleLinksetSem.neg_repr_mismatch',
  'NobleLinksetSem.neg_dict_incoherence',
  'NobleLinksetSem.neg_stack_exceeded',
  'NobleLinksetSem.neg_absent_step_grade',
  'NobleLinksetSem.neg_extra_clobber',
  'NobleLinksetSem.neg_cap_leak',
  'NobleLinksetSem.neg_cap_leak_diamond_arm',
  'NobleLinksetSem.neg_tier_disallowed',
  'NobleLinksetSem.neg_revoked_cert',
  'NobleLinksetSem.neg_isa_unsupported',
  'NobleLinksetSem.neg_rx_budget_exceeded',
  'NobleLinksetSem.neg_unreachable_node',
  'NobleLinksetSem.neg_unsorted_nodes',
  'NobleLinksetSem.neg_cross_fabric_call',
  'NobleLinksetSem.neg_cross_fabric_site_declared_callee',
  'NobleLinksetSem.neg_banned_checker',
];

const ALL_THEOREMS = [
  ...FLAGSHIP_THEOREMS,
  ...POSITIVE_WITNESS_THEOREMS,
  ...NEGATIVE_CONTROL_THEOREMS,
];

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 512 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
    ...opts,
  });
  const elapsedMs = performance.now() - t0;
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs,
  };
}

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
}

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function makeLeanEnv(oleanPaths) {
  return {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_SYSROOT: LEAN_STORE_DIR,
    LEAN_PATH: oleanPaths.join(':'),
  };
}

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(PERMITTED_AXIOM_SET.has(ax), `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`);
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m = combined.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+typechecker\s+errors/i) ||
    combined.match(/Checked\s+(\d+)\s+declarations/i);
  return m ? Number(m[1]) : null;
}

function runNanoda8MB({ oleanPaths, moduleName, theorems, workDir, tag, repeat = 1 }) {
  const env = makeLeanEnv(oleanPaths);
  const expRes = runCmd(LEANEXPORT_BIN, [moduleName, '--', ...theorems], { env });
  assert.equal(expRes.status, 0, `leanexport failed for ${tag}:\n${expRes.stderr}\n${expRes.stdout}`);
  const exportPath = path.join(workDir, `${tag}.export.ndjson`);
  fs.writeFileSync(exportPath, expRes.stdout);
  const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
  const exportLines = expRes.stdout.split('\n').filter(Boolean).length;

  const cfgPath = path.join(workDir, `${tag}.nanoda.json`);
  fs.writeFileSync(
    cfgPath,
    JSON.stringify(
      {
        export_file_path: exportPath,
        use_stdin: false,
        num_threads: 1,
        permitted_axioms: PERMITTED_AXIOMS,
        unpermitted_axiom_hard_error: true,
        unsafe_permit_all_axioms: false,
        nat_extension: true,
        string_extension: true,
        print_success_message: true,
        stack_size_bytes: NANODA_STACK_BYTES,
      },
      null,
      2,
    ),
  );

  const timings = [];
  let decls = null;
  let lastStdout = '';
  for (let r = 0; r < repeat; r++) {
    const nanRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${cfgPath}"`],
      { env, timeoutMs: 300000 },
    );
    assert.equal(
      nanRes.status,
      0,
      `nanoda_bin (strict 8 MB stack) FAILED for ${tag} (run ${r + 1}):\n${nanRes.stderr}\n${nanRes.stdout}`,
    );
    decls = parseNanodaDecls(nanRes.stdout, nanRes.stderr);
    assert.ok(decls !== null && decls > 0, `Missing nanoda decl count for ${tag}: ${nanRes.stdout}`);
    timings.push(nanRes.elapsedMs);
    lastStdout = nanRes.stdout.trim();
  }
  timings.sort((a, b) => a - b);
  const medianMs = timings[Math.floor(timings.length / 2)];
  return {
    leanexport_ms: Number(expRes.elapsedMs.toFixed(1)),
    export_lines: exportLines,
    export_bytes: exportBytes,
    nanoda_ms: Number(medianMs.toFixed(1)),
    nanoda_runs_ms: timings.map((t) => Number(t.toFixed(1))),
    declarations_checked: decls,
    stdout: lastStdout,
  };
}

// ---------------------------------------------------------------------------
// Consumer-Owned Scaling Stub Generator (`V ∈ {16, 128, 1024}`)
// ---------------------------------------------------------------------------

function buildBalancedIdxTreeExpr(items) {
  if (items.length === 0) return { expr: 'IdxTree.empty', count: 0 };
  if (items.length === 1) return { expr: `IdxTree.leaf (${items[0]})`, count: 1 };
  const mid = items.length >> 1;
  const l = buildBalancedIdxTreeExpr(items.slice(0, mid));
  const r = buildBalancedIdxTreeExpr(items.slice(mid));
  return {
    expr: `IdxTree.branch ${l.count} ${l.count + r.count} (${l.expr}) (${r.expr})`,
    count: l.count + r.count,
  };
}

function buildBalancedTreeOfChunkRefs(chunks) {
  if (chunks.length === 0) return { expr: 'IdxTree.empty', count: 0 };
  if (chunks.length === 1) return chunks[0];
  const mid = chunks.length >> 1;
  const l = buildBalancedTreeOfChunkRefs(chunks.slice(0, mid));
  const r = buildBalancedTreeOfChunkRefs(chunks.slice(mid));
  return {
    expr: `IdxTree.branch ${l.count} ${l.count + r.count} (${l.expr}) (${r.expr})`,
    count: l.count + r.count,
  };
}

function buildBalancedNatBST(entries) {
  if (entries.length === 0) return { expr: 'NatBST.empty', size: 0 };
  const mid = entries.length >> 1;
  const [k, vExpr] = entries[mid];
  const l = buildBalancedNatBST(entries.slice(0, mid));
  const r = buildBalancedNatBST(entries.slice(mid + 1));
  const sz = 1 + l.size + r.size;
  return {
    expr: `NatBST.node ${sz} ${k} ${vExpr} (${l.expr}) (${r.expr})`,
    size: sz,
  };
}

/**
 * Generates a consumer-owned Lean 4.35 verification stub for a balanced binary-tree DAG
 * linkset of `V` nodes (`V - 1` edges, `V / 4` distinct RX pages, 4 stateful `StateOrigin`
 * tokens), discharged in ONE line via `rfl` + `linkset_check_sound` (ZERO hand-written
 * per-linkset proof scripts!).
 */
function generateScalingStub(modName, V) {
  const depthOf = (i) => Math.floor(Math.log2(i + 1));
  const maxDepth = depthOf(V - 1);
  const numRxPages = Math.max(1, Math.floor(V / 4));

  // Build edges in canonical sorted (callerIdx, siteId) order
  const edges = [];
  const edgeStart = new Array(V).fill(0);
  const parentEdgeOf = new Array(V).fill(null);

  for (let i = 0; i < V; i++) {
    edgeStart[i] = edges.length;
    const left = 2 * i + 1;
    const right = 2 * i + 2;
    const tok = (i % 4) + 1;
    if (left < V) {
      parentEdgeOf[left] = edges.length;
      edges.push({ callerIdx: i, siteId: 0, calleeIdx: left, stateToken: tok });
    }
    if (right < V) {
      parentEdgeOf[right] = edges.length;
      edges.push({ callerIdx: i, siteId: 1, calleeIdx: right, stateToken: tok });
    }
  }

  // Emit node chunks of 16 to keep Lean AST depth <= 10 (strict 8 MB nanoda_bin stack!)
  const CHUNK_SIZE = 16;
  const nodeChunkDefs = [];
  const nodeChunkRefs = [];

  for (let start = 0; start < V; start += CHUNK_SIZE) {
    const end = Math.min(V, start + CHUNK_SIZE);
    const items = [];
    for (let i = start; i < end; i++) {
      const d = depthOf(i);
      const rank = maxDepth - d;
      const peak = 16 + 24 * rank;
      const maxStk = 32 + 24 * rank;
      const parentIdx = i === 0 ? -1 : (i - 1) >> 1;
      const reprExpr = i === 0 ? 'none' : `some "r${(parentIdx % 4) + 1}"`;
      const parentEdgeExpr = i === 0 ? 'none' : `some ${parentEdgeOf[i]}`;
      const rxPg = i % numRxPages;
      const sites = [];
      const left = 2 * i + 1;
      const right = 2 * i + 2;
      const childRank = rank - 1;
      const childMaxStk = 32 + 24 * childRank;
      if (left < V) {
        sites.push(
          `(0, { expectedContractId := "c", targetFabric := .x86_64, maxStackBytes := ${childMaxStk}, allowedClobbers := ["r10"], stepGrade := some 64, caps := ["Net"], oomSuccessRegion := 512, callerLiveStack := 16, callOverhead := 8 })`,
        );
      }
      if (right < V) {
        sites.push(
          `(1, { expectedContractId := "c", targetFabric := .x86_64, maxStackBytes := ${childMaxStk}, allowedClobbers := ["r10"], stepGrade := some 64, caps := ["Net"], oomSuccessRegion := 512, callerLiveStack := 16, callOverhead := 8 })`,
        );
      }
      items.push(
        `{ nodeKey := ${i}, implId := "i", contractId := "c", abiId := "a", targetFabric := .x86_64, tier := .t1NativeBytes, isaRequired := ["avx2"], checkerId := "ck", maxStackBytes := ${maxStk}, liveStackBytes := 16, peakStackWitness := ${peak}, clobbers := ["r10"], stepGrade := some 32, caps := ["Net"], oomSuccessRegion := 1024, reprId := ${reprExpr}, rxPages := [${rxPg}], arenaBytes := 64, rank := ${rank}, reachDepth := ${d}, reachParentEdge := ${parentEdgeExpr}, edgeStart := ${edgeStart[i]}, calleeAssumptions := [${sites.join(', ')}] }`,
      );
    }
    const chunkName = `nodeChunk_${start}`;
    const tree = buildBalancedIdxTreeExpr(items);
    nodeChunkDefs.push(`private def ${chunkName} : IdxTree LinkNode :=\n  ${tree.expr}`);
    nodeChunkRefs.push({ expr: chunkName, count: tree.count });
  }

  const edgeChunkDefs = [];
  const edgeChunkRefs = [];
  for (let start = 0; start < edges.length; start += CHUNK_SIZE) {
    const end = Math.min(edges.length, start + CHUNK_SIZE);
    const items = [];
    for (let i = start; i < end; i++) {
      const e = edges[i];
      items.push(
        `{ callerIdx := ${e.callerIdx}, siteId := ${e.siteId}, calleeIdx := ${e.calleeIdx}, stateToken := some ${e.stateToken} }`,
      );
    }
    const chunkName = `edgeChunk_${start}`;
    const tree = buildBalancedIdxTreeExpr(items);
    edgeChunkDefs.push(`private def ${chunkName} : IdxTree LinkEdge :=\n  ${tree.expr}`);
    edgeChunkRefs.push({ expr: chunkName, count: tree.count });
  }

  const nodesTree = buildBalancedTreeOfChunkRefs(nodeChunkRefs);
  const edgesTree = buildBalancedTreeOfChunkRefs(edgeChunkRefs);
  const rxEntries = Array.from({ length: numRxPages }, (_, p) => [p, '()']);
  const rxTree = buildBalancedNatBST(rxEntries);
  const origTree = buildBalancedNatBST([
    [1, '"r1"'],
    [2, '"r2"'],
    [3, '"r3"'],
    [4, '"r4"'],
  ]);

  return `import NobleLinksetSem

namespace ${modName}

open NobleLinksetSem

${nodeChunkDefs.join('\n\n')}

${edgeChunkDefs.join('\n\n')}

def benchNodes : IdxTree LinkNode :=
  ${nodesTree.expr}

def benchEdges : IdxTree LinkEdge :=
  ${edgesTree.expr}

def benchRxPages : NatBST Unit :=
  ${rxTree.expr}

def benchOriginReprs : NatBST String :=
  ${origTree.expr}

def benchLinkset : Linkset :=
  { rootIdx := 0
  , nodes := benchNodes
  , edges := benchEdges
  , distinctRxPages := benchRxPages
  , originReprs := benchOriginReprs
  , rxPageBudget := ${numRxPages}
  , heapBudget := ${V * 64}
  , maxInstances := ${V}
  }

theorem bench_checked : benchLinkset.check defaultPolicy = true := rfl

theorem bench_sound (ContractOK : LinkNode → Prop)
    (hcerts : ∀ i n, benchLinkset.nodes.get? i = some n → CertHolds ContractOK n) :
    RootSatisfies ContractOK benchLinkset ∧
    StackSafe benchLinkset ∧
    CoherentStateOrigins benchLinkset ∧
    DelegatedCapsSafe benchLinkset :=
  linkset_check_sound ContractOK benchLinkset defaultPolicy bench_checked hcerts

end ${modName}
`;
}

// ---------------------------------------------------------------------------
// Rust `noble-pcc` CLI E2E Verification (`check-linkset` & `admit-linkset`)
// ---------------------------------------------------------------------------

function runRustCliE2E(workDir) {
  assert.ok(
    fs.existsSync(NOBLE_PCC_BIN),
    `Expected noble-pcc binary at ${NOBLE_PCC_BIN} (run cargo build --bin noble-pcc first)`,
  );

  const diamond = {
    schema: 'noble-linkset/v1',
    root_idx: 3,
    nodes: [
      {
        impl_id: 'impl_0_kv_leaf_avx2',
        contract_id: 'ctr_kv_slot',
        abi_id: 'abi_kv_slot_avx2',
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'noble-pcc-lean435-v1',
        max_stack_bytes: 64,
        live_stack_bytes: 32,
        clobbers: ['r10'],
        step_grade: 32,
        caps: ['Net'],
        oom_success_region: 1024,
        repr_id: 'repr_kv_soa_fnv1a',
        rx_pages: [10],
        arena_bytes: 4096,
        rank: 0,
        callee_assumptions: [],
      },
      {
        impl_id: 'impl_1_kv_insert_avx2',
        contract_id: 'ctr_kv_insert',
        abi_id: 'abi_kv_insert_avx2',
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'noble-pcc-lean435-v1',
        max_stack_bytes: 112,
        live_stack_bytes: 48,
        clobbers: ['r10'],
        step_grade: 96,
        caps: ['Net'],
        oom_success_region: 1024,
        repr_id: 'repr_kv_soa_fnv1a',
        rx_pages: [10, 11],
        arena_bytes: 1024,
        rank: 1,
        callee_assumptions: [
          {
            site_id: 0,
            expected_contract_id: 'ctr_kv_slot',
            target_fabric: 'x86_64',
            max_stack_bytes: 64,
            allowed_clobbers: ['r10', 'r11'],
            step_grade: 64,
            caps: ['Net'],
            oom_success_region: 512,
            caller_live_stack: 48,
            call_overhead: 16,
          },
        ],
      },
      {
        impl_id: 'impl_2_kv_get_avx2',
        contract_id: 'ctr_kv_get',
        abi_id: 'abi_kv_get_avx2',
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'noble-pcc-lean435-v1',
        max_stack_bytes: 96,
        live_stack_bytes: 32,
        clobbers: ['r10'],
        step_grade: 80,
        caps: ['Net'],
        oom_success_region: 1024,
        repr_id: 'repr_kv_soa_fnv1a',
        rx_pages: [11],
        arena_bytes: 512,
        rank: 1,
        callee_assumptions: [
          {
            site_id: 0,
            expected_contract_id: 'ctr_kv_slot',
            target_fabric: 'x86_64',
            max_stack_bytes: 64,
            allowed_clobbers: ['r10'],
            step_grade: 64,
            caps: ['Net'],
            oom_success_region: 512,
            caller_live_stack: 32,
            call_overhead: 16,
          },
        ],
      },
      {
        impl_id: 'impl_3_kv_root_avx2',
        contract_id: 'ctr_kv_service',
        abi_id: 'abi_kv_service_avx2',
        target_fabric: 'x86_64',
        tier: 'T1_NATIVE_BYTES',
        isa_required: ['avx2'],
        checker_id: 'noble-pcc-lean435-v1',
        max_stack_bytes: 160,
        live_stack_bytes: 32,
        clobbers: ['r10'],
        step_grade: 256,
        caps: ['Net'],
        oom_success_region: 1024,
        rx_pages: [12],
        arena_bytes: 256,
        rank: 2,
        callee_assumptions: [
          {
            site_id: 0,
            expected_contract_id: 'ctr_kv_insert',
            target_fabric: 'x86_64',
            max_stack_bytes: 112,
            allowed_clobbers: ['r10'],
            step_grade: 128,
            caps: ['Net'],
            oom_success_region: 512,
            caller_live_stack: 32,
            call_overhead: 16,
          },
          {
            site_id: 1,
            expected_contract_id: 'ctr_kv_get',
            target_fabric: 'x86_64',
            max_stack_bytes: 96,
            allowed_clobbers: ['r10'],
            step_grade: 128,
            caps: ['Net'],
            oom_success_region: 512,
            caller_live_stack: 32,
            call_overhead: 16,
          },
        ],
      },
    ],
    edges: [
      { caller_idx: 1, site_id: 0, callee_idx: 0, state_token: 1 },
      { caller_idx: 2, site_id: 0, callee_idx: 0, state_token: 1 },
      { caller_idx: 3, site_id: 0, callee_idx: 1, state_token: 1 },
      { caller_idx: 3, site_id: 1, callee_idx: 2, state_token: 1 },
    ],
    rx_page_budget: 3,
    heap_budget: 8192,
    max_instances: 8,
  };

  const policyOk = {
    allowed_tiers: ['T1_NATIVE_BYTES'],
    banned_checkers: ['legacy-broken-checker-v0'],
    revoked_impls: ['impl_revoked_000'],
    isa_profile: ['avx2', 'sse42'],
  };

  const policyRevoked = {
    ...policyOk,
    revoked_impls: ['impl_revoked_000', 'impl_0_kv_leaf_avx2'],
  };

  const manifestPath = path.join(workDir, 'diamond.json');
  const policyOkPath = path.join(workDir, 'policy-ok.json');
  const policyRevPath = path.join(workDir, 'policy-revoked.json');
  fs.writeFileSync(manifestPath, JSON.stringify(diamond, null, 2));
  fs.writeFileSync(policyOkPath, JSON.stringify(policyOk, null, 2));
  fs.writeFileSync(policyRevPath, JSON.stringify(policyRevoked, null, 2));

  // 1. check-linkset PASS
  const rCheck = runCmd(NOBLE_PCC_BIN, ['check-linkset', manifestPath]);
  assert.equal(rCheck.status, 0, `check-linkset failed:\n${rCheck.stdout}\n${rCheck.stderr}`);
  const checkJson = JSON.parse(rCheck.stdout);
  assert.equal(checkJson.verified, true);
  assert.equal(checkJson.distinct_rx_pages, 3);
  assert.equal(checkJson.root_peak_stack_bytes, 144);
  const lockedHash = checkJson.linkset_blake3;
  assert.equal(lockedHash.length, 64);

  // 2. admit-linkset PASS (honestly reports structural_policy_ok without resolved per-node cert bundles!)
  const rAdmit = runCmd(NOBLE_PCC_BIN, ['admit-linkset', manifestPath, '--policy', policyOkPath]);
  assert.equal(rAdmit.status, 0, `admit-linkset failed:\n${rAdmit.stdout}\n${rAdmit.stderr}`);
  const admitJson = JSON.parse(rAdmit.stdout);
  assert.equal(admitJson.status, 'structural_policy_ok');
  assert.equal(admitJson.structural_policy_ok, true);
  assert.equal(admitJson.admitted, false);
  assert.equal(admitJson.certificate_bundles_verified, false);
  assert.equal(admitJson.linkset_blake3, lockedHash);

  // 3. Post-freeze revocation: check-linkset STILL passes with identical linkset_blake3; admit-linkset rejects E_LINKSET_REVOKED_CERT
  const rCheck2 = runCmd(NOBLE_PCC_BIN, ['check-linkset', manifestPath]);
  assert.equal(rCheck2.status, 0);
  assert.equal(JSON.parse(rCheck2.stdout).linkset_blake3, lockedHash);
  const rRev = runCmd(NOBLE_PCC_BIN, ['admit-linkset', manifestPath, '--policy', policyRevPath]);
  assert.equal(rRev.status, 1);
  assert.equal(JSON.parse(rRev.stdout).error_code, 'E_LINKSET_REVOKED_CERT');

  // 4. Tampered hash rejected fail-closed with E_LINKSET_HASH_MISMATCH
  const tamperedPath = path.join(workDir, 'tampered.json');
  fs.writeFileSync(
    tamperedPath,
    JSON.stringify({ ...diamond, linkset_blake3: '0'.repeat(64) }, null, 2),
  );
  const rTamper = runCmd(NOBLE_PCC_BIN, ['check-linkset', tamperedPath]);
  assert.equal(rTamper.status, 1);
  assert.equal(JSON.parse(rTamper.stdout).error_code, 'E_LINKSET_HASH_MISMATCH');

  // 5. Cross-fabric call rejected fail-closed with E_LINKSET_CROSS_FABRIC_CALL
  const crossFabric = structuredClone(diamond);
  crossFabric.nodes[0].target_fabric = 'wasm32';
  const crossPath = path.join(workDir, 'cross-fabric.json');
  fs.writeFileSync(crossPath, JSON.stringify(crossFabric, null, 2));
  const rCross = runCmd(NOBLE_PCC_BIN, ['check-linkset', crossPath]);
  assert.equal(rCross.status, 1);
  assert.equal(JSON.parse(rCross.stdout).error_code, 'E_LINKSET_CROSS_FABRIC_CALL');

  // 6. Cross-fabric call where caller's site explicitly declares callee fabric STILL rejected!
  const crossSite = structuredClone(diamond);
  crossSite.nodes[0].target_fabric = 'wasm32';
  crossSite.nodes[1].callee_assumptions[0].target_fabric = 'wasm32';
  crossSite.nodes[2].callee_assumptions[0].target_fabric = 'wasm32';
  const crossSitePath = path.join(workDir, 'cross-fabric-site.json');
  fs.writeFileSync(crossSitePath, JSON.stringify(crossSite, null, 2));
  const rCrossSite = runCmd(NOBLE_PCC_BIN, ['check-linkset', crossSitePath]);
  assert.equal(rCrossSite.status, 1);
  assert.equal(JSON.parse(rCrossSite.stdout).error_code, 'E_LINKSET_CROSS_FABRIC_CALL');

  return {
    binary: NOBLE_PCC_BIN,
    check_linkset_pass: true,
    admit_linkset_pass: true,
    linkset_blake3: lockedHash,
    historical_hash_invariant_under_revocation: true,
    revoked_error_code: 'E_LINKSET_REVOKED_CERT',
    tampered_error_code: 'E_LINKSET_HASH_MISMATCH',
    cross_fabric_error_code: 'E_LINKSET_CROSS_FABRIC_CALL',
    cross_fabric_site_declared_error_code: 'E_LINKSET_CROSS_FABRIC_CALL',
  };
}

function main() {
  console.log('=== Noble D1 Trusted Linkset Checker & Linear 8 MB nanoda_bin Scaling ===');

  assert.ok(fs.existsSync(PROOF_PATH), `Missing proof file: ${PROOF_PATH}`);
  const sourceText = fs.readFileSync(PROOF_PATH, 'utf8');
  const sourceLines = sourceText.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  // Check zero sorry/admit/axiom tokens outside comments
  const stripped = sourceText.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbiddenTokens = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(
    forbiddenTokens.length,
    0,
    `Forbidden sorry/admit/axiom tokens found: ${forbiddenTokens.join(', ')}`,
  );

  const verRes = runCmd(LEAN_BIN, ['--version']);
  assert.equal(verRes.status, 0, `lean --version failed: ${verRes.stderr}`);
  const leanVersion = verRes.stdout.trim();
  console.log(`Toolchain: ${leanVersion}`);

  const tmpDir = fs.mkdtempSync(path.join('/tmp', 'linkset-d1-olean-'));
  const oleanPath = path.join(tmpDir, 'NobleLinksetSem.olean');
  const leanEnv = makeLeanEnv([tmpDir]);

  try {
    // [1/6] Compile NobleLinksetSem.lean
    console.log(`\n[1/6] Compiling NobleLinksetSem.lean into ${tmpDir} ...`);
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `Lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
    );
    const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
    assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);
    console.log(
      `  PASS: ${compileRes.elapsedMs.toFixed(1)} ms, 0 warnings, ${sourceLines} lines, sha256=${proofSha256.slice(0, 16)}...`,
    );

    // [2/6] Audit #print axioms on ALL exported theorems
    console.log(`\n[2/6] Auditing #print axioms on ${ALL_THEOREMS.length} exported theorems ...`);
    const auditLeanPath = path.join(tmpDir, 'AuditAxioms.lean');
    fs.writeFileSync(
      auditLeanPath,
      ['import NobleLinksetSem', ...ALL_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
    );
    const auditRes = runCmd(LEAN_BIN, ['-R', tmpDir, auditLeanPath], { env: leanEnv });
    assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
    const theoremAxioms = parseAxioms(auditRes.stdout);
    const observedSet = new Set();
    for (const thm of ALL_THEOREMS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(theoremAxioms, thm),
        `Missing #print axioms output for ${thm}`,
      );
      for (const ax of theoremAxioms[thm]) observedSet.add(ax);
    }
    const observedAxioms = [...observedSet].sort();
    console.log(
      `  PASS: ${ALL_THEOREMS.length}/${ALL_THEOREMS.length} theorems audited; observed axioms = ${JSON.stringify(observedAxioms)}`,
    );

    // [3/6] Independent Rust kernel nanoda_bin (strict 8 MB stack) + leanchecker-paranoid --fresh
    console.log('\n[3/6] Running leanexport + nanoda_bin (strict 8 MB) + leanchecker-paranoid --fresh ...');
    const coreNanoda = runNanoda8MB({
      oleanPaths: [tmpDir],
      moduleName: 'NobleLinksetSem',
      theorems: ALL_THEOREMS,
      workDir: tmpDir,
      tag: 'core',
      repeat: 1,
    });
    console.log(
      `  PASS nanoda_bin (8 MB): ${coreNanoda.nanoda_ms} ms, decls=${coreNanoda.declarations_checked}, export_lines=${coreNanoda.export_lines}`,
    );

    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleLinksetSem'], {
      env: leanEnv,
      timeoutMs: 600000,
    });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
    );
    console.log(`  PASS leanchecker-paranoid --fresh: ${paranoidRes.elapsedMs.toFixed(1)} ms`);

    // [4/6] Linear nanoda_bin 8 MB scaling benchmark across V ∈ {16, 128, 1024}
    console.log('\n[4/6] Benchmarking linear nanoda_bin 8 MB scaling across V ∈ {16, 128, 1024} ...');
    const scalingSizes = [16, 128, 1024];
    const scalingPoints = [];

    for (const V of scalingSizes) {
      const modName = `LinksetBenchV${V}`;
      const stubPath = path.join(tmpDir, `${modName}.lean`);
      const stubOlean = path.join(tmpDir, `${modName}.olean`);
      const stubSrc = generateScalingStub(modName, V);
      fs.writeFileSync(stubPath, stubSrc);

      const cRes = runCmd(LEAN_BIN, ['-R', tmpDir, '-o', stubOlean, stubPath], { env: leanEnv });
      assert.equal(
        cRes.status,
        0,
        `Scaling stub V=${V} Lean compile failed:\n${cRes.stderr}\n${cRes.stdout}`,
      );

      const nanStats = runNanoda8MB({
        oleanPaths: [tmpDir],
        moduleName: modName,
        theorems: [`${modName}.bench_checked`, `${modName}.bench_sound`],
        workDir: tmpDir,
        tag: `scale_v${V}`,
        repeat: 3,
      });

      const pt = {
        nodes_v: V,
        edges_e: V - 1,
        distinct_rx_pages: Math.max(1, Math.floor(V / 4)),
        lean_compile_ms: Number(cRes.elapsedMs.toFixed(1)),
        leanexport_ms: nanStats.leanexport_ms,
        export_lines: nanStats.export_lines,
        export_bytes: nanStats.export_bytes,
        nanoda_8mb_ms: nanStats.nanoda_ms,
        nanoda_8mb_runs_ms: nanStats.nanoda_runs_ms,
        declarations_checked: nanStats.declarations_checked,
        stack_overflow: false,
      };
      scalingPoints.push(pt);
      console.log(
        `  V=${String(V).padStart(4)} (E=${String(V - 1).padStart(4)}): lean=${pt.lean_compile_ms}ms, export=${pt.leanexport_ms}ms (${pt.export_lines} lines), nanoda_8mb=${pt.nanoda_8mb_ms}ms (runs=${JSON.stringify(pt.nanoda_8mb_runs_ms)}, decls=${pt.declarations_checked})`,
      );
    }

    // Compute empirical scaling exponents:
    //   1. High-V exponent (V=128 -> V=1024): log(T_1024 / T_128) / log(1024 / 128)
    //   2. Overall OLS log-log slope across V ∈ {16, 128, 1024}
    const t16 = scalingPoints[0].nanoda_8mb_ms;
    const t128 = scalingPoints[1].nanoda_8mb_ms;
    const t1024 = scalingPoints[2].nanoda_8mb_ms;
    const exp128To1024 = Math.log(t1024 / t128) / Math.log(1024 / 128);
    const exp16To1024 = Math.log(t1024 / t16) / Math.log(1024 / 16);
    const xs = scalingSizes.map((v) => Math.log(v));
    const ys = [t16, t128, t1024].map((t) => Math.log(t));
    const mx = xs.reduce((a, b) => a + b, 0) / xs.length;
    const my = ys.reduce((a, b) => a + b, 0) / ys.length;
    const olsExponent =
      xs.reduce((acc, x, idx) => acc + (x - mx) * (ys[idx] - my), 0) /
      xs.reduce((acc, x) => acc + (x - mx) ** 2, 0);

    console.log(
      `  Scaling exponents (strict 8 MB nanoda_bin): V=128->1024=${exp128To1024.toFixed(3)}, V=16->1024=${exp16To1024.toFixed(3)}, OLS=${olsExponent.toFixed(3)} (gate: <= 1.15)`,
    );
    assert.ok(
      exp128To1024 <= 1.15,
      `Superlinear nanoda_bin 8 MB scaling V=128->1024: exponent=${exp128To1024.toFixed(3)} > 1.15!`,
    );
    assert.ok(
      olsExponent <= 1.15,
      `Superlinear nanoda_bin 8 MB OLS scaling: exponent=${olsExponent.toFixed(3)} > 1.15!`,
    );

    // [5/6] Rust noble-pcc CLI E2E verification
    console.log('\n[5/6] Running trusted Rust noble-pcc CLI E2E checks (check-linkset & admit-linkset) ...');
    const cliReport = runRustCliE2E(tmpDir);
    console.log(
      `  PASS: check-linkset & admit-linkset verified, linkset_blake3=${cliReport.linkset_blake3.slice(0, 16)}..., revocation invariance & fail-closed codes confirmed`,
    );

    // [6/6] Confirm 0 stray .olean files inside verification/gpu-lower/proofs/
    console.log('\n[6/6] Verifying 0 stray .olean files in verification/gpu-lower/proofs/ ...');
    const strayOleans = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert.equal(strayOleans.length, 0, `Stray .olean files found: ${strayOleans.join(', ')}`);
    console.log('  PASS: 0 .olean files in verification/gpu-lower/proofs/');

    // Write receipt
    const receipt = {
      milestone: 'LINKSET-D1',
      title: 'Trusted Linkset Checker (NobleLinksetSem.lean + crates/noble-pcc/src/linkset.rs)',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      proof_module: {
        path: 'verification/gpu-lower/proofs/NobleLinksetSem.lean',
        sha256: proofSha256,
        line_count: sourceLines,
        exported_theorem_count: ALL_THEOREMS.length,
        flagship_theorems: FLAGSHIP_THEOREMS,
        positive_witness_theorems: POSITIVE_WITNESS_THEOREMS,
        negative_control_theorems: NEGATIVE_CONTROL_THEOREMS,
        negative_control_count: NEGATIVE_CONTROL_THEOREMS.length,
      },
      formal_verification: {
        lean_version: leanVersion,
        lean_store_dir: LEAN_STORE_DIR,
        lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
        lean_warnings: warningCount,
        sorry_count: 0,
        native_axioms: 0,
        permitted_axioms: PERMITTED_AXIOMS,
        observed_axioms: observedAxioms,
        theorem_axioms: theoremAxioms,
        nanoda_bin_8mb: {
          status: 'PASS',
          ulimit_s_kb: 8192,
          stack_size_bytes: NANODA_STACK_BYTES,
          unpermitted_axiom_hard_error: true,
          ...coreNanoda,
        },
        leanchecker_paranoid_fresh: {
          status: 'PASS',
          wall_ms: Number(paranoidRes.elapsedMs.toFixed(1)),
        },
        proofs_dir_olean_count: strayOleans.length,
      },
      scaling_benchmark_nanoda_8mb: {
        status: 'PASS',
        zero_handwritten_per_linkset_lean: true,
        ulimit_s_kb: 8192,
        stack_size_bytes: NANODA_STACK_BYTES,
        gate_max_exponent: 1.15,
        exponent_128_to_1024: Number(exp128To1024.toFixed(4)),
        exponent_16_to_1024: Number(exp16To1024.toFixed(4)),
        exponent_ols_16_128_1024: Number(olsExponent.toFixed(4)),
        points: scalingPoints,
      },
      rust_noble_pcc_cli: cliReport,
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log(`\nReceipt written to: ${RECEIPT_PATH}`);
    console.log('=== LINKSET-D1 ALL CHECKS PASSED ===');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
