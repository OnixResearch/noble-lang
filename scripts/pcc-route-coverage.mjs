#!/usr/bin/env bun
/**
 * Automatic-proof route coverage ledger (`scripts/pcc-route-coverage.mjs`).
 *
 * For every `kernels/**\/*.nssa` this compiles the kernel with the untrusted `noble-lower`
 * register-allocating back end and asks `noble-pcc-legacy verify-store-world-regalloc-pcc`
 * to certify the bytes with ZERO per-kernel Lean, along two routes:
 *
 *   - `regalloc_leaf`:   `compile-store-world-regalloc` (optimized leaf lowering), validated by
 *                        `X86_64RegAllocSem`.
 *   - `regalloc_linked`: `compile-store-world-regalloc --canonical-linked-pcc`, validated by
 *                        `X86_64RegAllocLinkedSem` (`validateRALinked_sound`). Call-free kernels
 *                        take this route with an empty callee table.
 *
 * The result is `verification/pcc-route-coverage.json`: which kernels each route proves, and
 * the exact rejection code for those it does not. `--check` recomputes the ledger and fails if
 * it differs from the committed file, so a compiler or verifier change that moves a kernel in
 * or out of the automatically proven set has to show up in a diff.
 *
 * Kernels listed in `RESOURCE_SKIPS` are recorded as `skipped`. Any proof that is stopped by
 * the memory ceiling, killed, or times out aborts the script: nothing that depends on the
 * machine is ever written to the ledger.
 *
 * Trust label: this is a DIAGNOSTIC run. It uses whatever Lean 4.35.0 binary it is given
 * (`--allow-unpinned-lean`), so receipts say `trust_model: "unpinned-dev"`, and only Lean's own
 * kernel checks the proofs. It is not a release-custody replay (no `nanoda_bin`, `con-ron` or
 * `leanchecker-paranoid`), and it mints no release receipt.
 *
 * Usage:
 *   bun scripts/pcc-route-coverage.mjs --lean-bin <lean> --olean-dir <cache> [--check]
 *       [--only <substring>] [--noble-lower <bin>] [--noble-pcc-legacy <bin>] [--timeout-ms <n>]
 *       [--state <file>]
 *
 * `--state <file>` (local iteration only) keeps finished verdicts between invocations, keyed by
 * the kernel source, both binaries and the base `.olean` pins, so an interrupted run resumes.
 */
import { spawn, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { blake3Hex } from "../tools/noble-spec-dossier/blake3.mjs";

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const PROOFS_DIR = path.join(REPO_ROOT, "verification", "gpu-lower", "proofs");
const KERNELS_DIR = path.join(REPO_ROOT, "kernels");
const LEDGER_PATH = path.join(REPO_ROOT, "verification", "pcc-route-coverage.json");
const LEDGER_SCHEMA = "noble-pcc-route-coverage/v1";
const REQUIRED_LEAN_VERSION = "4.35.0";
const PERMITTED_AXIOMS = ["Classical.choice", "Quot.sound", "propext"];

/** Root Lean module of each route's pinned base closure. */
const ROUTES = [
  { id: "regalloc_leaf", compileArgs: [], closureRoot: "X86_64RegAllocSem" },
  { id: "regalloc_linked", compileArgs: ["--canonical-linked-pcc"], closureRoot: "X86_64RegAllocLinkedSem" },
];

/**
 * Kernels whose consumer proof is too heavy for the diagnostic budget. They are compiled, so
 * their sizes are recorded, but never offered to Lean, and the ledger says `skipped`.
 *
 * The list is explicit on purpose. How much memory Lean uses for one proof varies with the
 * machine (it scales with the core count), so a measured "ran out of memory" verdict is not
 * reproducible: `keccak_f1600` finishes under the budget on a 2-core host and exceeds it on a
 * 4-core hosted runner. A kernel is added here once it has exceeded the budget anywhere.
 */
const RESOURCE_SKIPS = {
  regalloc_leaf: [],
  regalloc_linked: [
    "kernels/crypto/keccak_f1600.nssa",
    "kernels/crypto/lms_verify.nssa",
    "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
    "kernels/parse/http1_req_parse.nssa",
  ],
};

/**
 * Resident-memory ceiling for the verifier's whole process tree. It protects the machine; it
 * is NOT a verdict. A proof that reaches it is stopped and the script aborts, naming the
 * kernel, so that it gets listed in RESOURCE_SKIPS instead of entering the ledger.
 */
const MEMORY_BUDGET_KIB = 5 * 1024 * 1024;

function argVal(name) {
  const i = process.argv.indexOf(name);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1] : null;
}

function fail(msg) {
  console.error(`pcc-route-coverage: ${msg}`);
  process.exit(1);
}

const CHECK = process.argv.includes("--check");
const ONLY = argVal("--only");
const LEAN_BIN = argVal("--lean-bin");
const OLEAN_DIR = argVal("--olean-dir");
const NOBLE_LOWER = argVal("--noble-lower") ?? path.join(REPO_ROOT, "target", "release", "noble-lower");
const NOBLE_PCC_LEGACY =
  argVal("--noble-pcc-legacy") ?? path.join(REPO_ROOT, "target", "release", "noble-pcc-legacy");
const TIMEOUT_MS = Number(argVal("--timeout-ms") ?? "900000");
const STATE_PATH = argVal("--state");

if (!LEAN_BIN || !OLEAN_DIR) fail("--lean-bin <lean> and --olean-dir <cache dir> are required");
for (const bin of [LEAN_BIN, NOBLE_LOWER, NOBLE_PCC_LEGACY]) {
  if (!fs.existsSync(bin)) fail(`missing binary ${bin}`);
}
if (ONLY && CHECK) fail("--only cannot be combined with --check (the ledger covers every kernel)");

function run(bin, args, timeoutMs) {
  const res = spawnSync(bin, args, {
    encoding: "utf8",
    timeout: timeoutMs,
    maxBuffer: 256 * 1024 * 1024,
    stdio: ["ignore", "pipe", "pipe"],
  });
  return { status: res.status, stdout: res.stdout ?? "", stderr: res.stderr ?? "", timedOut: res.error?.code === "ETIMEDOUT" };
}

/** Resident memory (KiB) of `rootPid` and all of its descendants. */
function treeRssKib(rootPid) {
  const ps = spawnSync("ps", ["-eo", "pid=,ppid=,rss="], { encoding: "utf8" });
  if (ps.status !== 0) fail("`ps` is required to enforce the memory budget");
  const children = new Map();
  const rss = new Map();
  for (const line of ps.stdout.split("\n")) {
    const cols = line.trim().split(/\s+/).map(Number);
    if (cols.length !== 3 || cols.some(Number.isNaN)) continue;
    rss.set(cols[0], cols[2]);
    if (!children.has(cols[1])) children.set(cols[1], []);
    children.get(cols[1]).push(cols[0]);
  }
  let total = 0;
  const stack = [rootPid];
  while (stack.length > 0) {
    const pid = stack.pop();
    total += rss.get(pid) ?? 0;
    stack.push(...(children.get(pid) ?? []));
  }
  return total;
}

/** Run a command in its own process group under the memory budget and a wall-clock limit. */
function runBudgeted(bin, args, timeoutMs) {
  return new Promise((resolve) => {
    const child = spawn(bin, args, { detached: true, stdio: ["ignore", "pipe", "pipe"] });
    let stdout = "";
    let stderr = "";
    let stopped = null;
    child.stdout.on("data", (d) => (stdout += d));
    child.stderr.on("data", (d) => (stderr += d));
    const stop = (why) => {
      if (stopped) return;
      stopped = why;
      try {
        process.kill(-child.pid, "SIGKILL");
      } catch {
        // already gone
      }
    };
    const poll = setInterval(() => {
      if (treeRssKib(child.pid) > MEMORY_BUDGET_KIB) stop("over_budget");
    }, 500);
    const timer = setTimeout(() => stop("timeout"), timeoutMs);
    child.on("close", (status) => {
      clearInterval(poll);
      clearTimeout(timer);
      // A stopped verifier cannot remove its private sandbox directory itself.
      if (stopped) {
        for (const name of fs.readdirSync(os.tmpdir())) {
          if (name.startsWith(`noble_pcc_regalloc_${child.pid}_`)) {
            spawnSync("chmod", ["-R", "u+rwx", path.join(os.tmpdir(), name)]);
            fs.rmSync(path.join(os.tmpdir(), name), { recursive: true, force: true });
          }
        }
      }
      resolve({ status, stdout, stderr, stopped });
    });
  });
}

function parseJson(text) {
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
}

/** Imports of a proof module that live in the proofs directory (stdlib imports are skipped). */
function localImports(mod) {
  const src = fs.readFileSync(path.join(PROOFS_DIR, `${mod}.lean`), "utf8");
  const cleaned = src.replace(/\/-[\s\S]*?-\//g, "").replace(/--[^\n]*/g, "");
  const out = [];
  for (const m of cleaned.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)) {
    if (fs.existsSync(path.join(PROOFS_DIR, `${m[1]}.lean`))) out.push(m[1]);
  }
  return out;
}

/** Import closure of `root` in dependency order. */
function closureOf(root) {
  const order = [];
  const seen = new Set();
  const visit = (mod) => {
    if (seen.has(mod)) return;
    seen.add(mod);
    for (const dep of localImports(mod)) visit(dep);
    order.push(mod);
  };
  visit(root);
  return order;
}

function ensureBaseOleans(modules) {
  fs.mkdirSync(OLEAN_DIR, { recursive: true });
  const stampPath = path.join(OLEAN_DIR, "source-stamps.json");
  const stamps = parseJson(fs.existsSync(stampPath) ? fs.readFileSync(stampPath, "utf8") : "{}") ?? {};
  let rebuilt = false;
  for (const mod of modules) {
    const srcHash = blake3Hex(fs.readFileSync(path.join(PROOFS_DIR, `${mod}.lean`)));
    const olean = path.join(OLEAN_DIR, `${mod}.olean`);
    // A module is rebuilt when its source changed or anything it imports was rebuilt.
    if (!rebuilt && stamps[mod] === srcHash && fs.existsSync(olean)) continue;
    rebuilt = true;
    const started = Date.now();
    const res = spawnSync(LEAN_BIN, ["-R", PROOFS_DIR, "-o", olean, path.join(PROOFS_DIR, `${mod}.lean`)], {
      encoding: "utf8",
      env: { ...process.env, LEAN_PATH: OLEAN_DIR },
      maxBuffer: 256 * 1024 * 1024,
    });
    if (res.status !== 0) fail(`lean failed building ${mod}.olean:\n${res.stdout}\n${res.stderr}`);
    stamps[mod] = srcHash;
    fs.writeFileSync(stampPath, `${JSON.stringify(stamps, null, 2)}\n`);
    console.error(`  [base] ${mod}.olean built in ${((Date.now() - started) / 1000).toFixed(0)}s`);
  }
}

function listKernels(dir) {
  const out = [];
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, ent.name);
    if (ent.isDirectory()) out.push(...listKernels(p));
    else if (ent.name.endsWith(".nssa")) out.push(p);
  }
  return out.sort();
}

function firstLine(text) {
  return String(text ?? "").split("\n")[0].slice(0, 200);
}

async function runRoute(route, kernelPath, rel, tmpDir, pinsCsv, cached) {
  const stem = `${path.basename(kernelPath, ".nssa")}.${route.id}`;
  const elf = path.join(tmpDir, `${stem}.so`);
  const map = path.join(tmpDir, `${stem}.alloc-map.json`);
  const comp = run(
    NOBLE_LOWER,
    ["compile-store-world-regalloc", "--ssa", kernelPath, ...route.compileArgs, "--out-elf", elf, "--out-alloc-map", map],
    120000,
  );
  const compJson = parseJson(comp.stdout);
  if (comp.status !== 0 || compJson?.status !== "ok") {
    return { compile: compJson?.code ?? compJson?.error_code ?? "E_COMPILE_FAILED", detail: firstLine(compJson?.error) };
  }
  // Leaf receipts report `regalloc_text_len`, linked receipts `linked_text_len`; the unoptimized
  // `compile-store-world` size is reported by both, under different names.
  const textLen = compJson.regalloc_text_len ?? compJson.linked_text_len;
  const baselineLen = compJson.baseline_text_len ?? compJson.baseline_linked_text_len;
  if (!Number.isInteger(textLen) || !Number.isInteger(baselineLen)) {
    fail(`compile receipt for ${kernelPath} [${route.id}] has no text length`);
  }
  const entry = { compile: "ok", text_len: textLen, baseline_text_len: baselineLen };
  if (RESOURCE_SKIPS[route.id].includes(rel)) {
    return { ...entry, verify: "skipped", error_code: "E_COVERAGE_RESOURCE_BUDGET", uncached: true };
  }
  if (cached !== undefined) return cached;
  const started = Date.now();
  const ver = await runBudgeted(
    NOBLE_PCC_LEGACY,
    [
      "verify-store-world-regalloc-pcc",
      "--ssa", kernelPath,
      "--elf", elf,
      "--alloc-map", map,
      "--proof-dir", PROOFS_DIR,
      "--lean-bin", LEAN_BIN,
      "--olean-dir", OLEAN_DIR,
      "--timeout-ms", String(TIMEOUT_MS),
      "--allow-unpinned-lean",
      "--allow-unpinned-base-cache",
      "--expected-olean-blake3", pinsCsv,
    ],
    TIMEOUT_MS + 60000,
  );
  const verJson = parseJson(ver.stdout);
  entry.ms = Date.now() - started;
  if (ver.stopped === "over_budget") {
    return { ...entry, unfinished: `exceeded the ${MEMORY_BUDGET_KIB} KiB memory ceiling; list it in RESOURCE_SKIPS` };
  }
  if (ver.status === 0 && verJson?.status === "verified" && verJson.verified === true) {
    const axioms = [...(verJson.axioms ?? [])].sort();
    if (axioms.some((a) => !PERMITTED_AXIOMS.includes(a))) {
      return { ...entry, verify: "rejected", error_code: "E_COVERAGE_UNPERMITTED_AXIOM", detail: axioms.join(",") };
    }
    return { ...entry, verify: "verified" };
  }
  // A verdict is recorded only when Lean itself returned one. A killed or timed-out run is a
  // property of this machine, not of the kernel.
  const detail = firstLine(verJson?.error ?? ver.stderr);
  if (ver.stopped === "timeout" || !verJson?.error_code || /\(exit None\)|timed out/i.test(detail)) {
    return { ...entry, unfinished: detail || "no receipt" };
  }
  return { ...entry, verify: "rejected", error_code: verJson.error_code, detail };
}

/** The committed ledger keeps what is deterministic; timings and messages go to stderr only. */
function ledgerEntry(result) {
  const out = { compile: result.compile };
  if (result.text_len !== undefined) out.text_len = result.text_len;
  if (result.baseline_text_len !== undefined) out.baseline_text_len = result.baseline_text_len;
  if (result.verify !== undefined) out.verify = result.verify;
  if (result.error_code !== undefined) out.error_code = result.error_code;
  return out;
}

const leanVersion = run(LEAN_BIN, ["--version"], 60000).stdout;
if (!leanVersion.includes(`version ${REQUIRED_LEAN_VERSION},`)) {
  fail(`--lean-bin must be Lean ${REQUIRED_LEAN_VERSION}; got: ${firstLine(leanVersion)}`);
}

const closures = Object.fromEntries(ROUTES.map((r) => [r.id, closureOf(r.closureRoot)]));
const allModules = closureOf("X86_64RegAllocLinkedSem");
for (const mods of Object.values(closures)) {
  for (const m of mods) if (!allModules.includes(m)) fail(`module ${m} is outside the linked closure`);
}
console.error(`[pcc-route-coverage] base closure: ${allModules.length} Lean modules`);
ensureBaseOleans(allModules);
const pins = Object.fromEntries(
  allModules.map((m) => [m, blake3Hex(fs.readFileSync(path.join(OLEAN_DIR, `${m}.olean`)))]),
);
const pinsCsvFor = (routeId) => closures[routeId].map((m) => `${m}=${pins[m]}`).join(",");

// Local resume state: a verdict is reused only for identical inputs.
const toolsKey = blake3Hex(
  Buffer.concat([fs.readFileSync(NOBLE_LOWER), fs.readFileSync(NOBLE_PCC_LEGACY), Buffer.from(JSON.stringify(pins))]),
);
const state = STATE_PATH && fs.existsSync(STATE_PATH) ? (parseJson(fs.readFileSync(STATE_PATH, "utf8")) ?? {}) : {};
const stateKey = (routeId, kernelPath) => `${toolsKey}:${routeId}:${blake3Hex(fs.readFileSync(kernelPath))}`;
const unfinished = [];

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "pcc-route-coverage-"));
const kernels = listKernels(KERNELS_DIR).filter((k) => !ONLY || k.includes(ONLY));
const ledgerKernels = {};
const summary = Object.fromEntries(
  ROUTES.map((r) => [r.id, { verified: 0, rejected: 0, skipped: 0, not_compiled: 0 }]),
);
let anyRoute = 0;

for (const kernelPath of kernels) {
  const rel = path.relative(REPO_ROOT, kernelPath).split(path.sep).join("/");
  const routes = {};
  let proven = false;
  for (const route of ROUTES) {
    const key = stateKey(route.id, kernelPath);
    const result = await runRoute(route, kernelPath, rel, tmpDir, pinsCsvFor(route.id), state[key]);
    if (result.unfinished !== undefined) {
      // Never recorded: whether Lean was killed or timed out depends on this machine.
      unfinished.push(`${rel} [${route.id}]: ${result.unfinished}`);
      console.error(`  ${rel} [${route.id}] DID NOT FINISH — ${result.unfinished}`);
      continue;
    }
    if (STATE_PATH && state[key] === undefined && !result.uncached) {
      state[key] = result;
      fs.writeFileSync(STATE_PATH, JSON.stringify(state));
    }
    routes[route.id] = ledgerEntry(result);
    const bucket = result.compile !== "ok" ? "not_compiled" : result.verify;
    summary[route.id][bucket] += 1;
    proven ||= bucket === "verified";
    const tag = bucket === "verified" ? "verified" : (result.error_code ?? result.compile);
    console.error(`  ${rel} [${route.id}] ${tag}${result.ms ? ` (${(result.ms / 1000).toFixed(1)}s)` : ""}${result.detail ? ` — ${result.detail}` : ""}`);
  }
  if (proven) anyRoute += 1;
  ledgerKernels[rel] = routes;
}
fs.rmSync(tmpDir, { recursive: true, force: true });
if (unfinished.length > 0) {
  fail(
    `${unfinished.length} run(s) did not finish, so no ledger was produced:\n  ${unfinished.join("\n  ")}\n` +
      "A run that hit the memory ceiling belongs in RESOURCE_SKIPS; for a timeout, raise --timeout-ms.",
  );
}

const ledger = {
  schema: LEDGER_SCHEMA,
  trust_model: "unpinned-dev",
  lean_version: REQUIRED_LEAN_VERSION,
  resource_skips: RESOURCE_SKIPS,
  note: "Diagnostic coverage of the zero-bespoke-Lean regalloc proof routes; not a release-custody replay.",
  summary: { kernels: kernels.length, proven_by_some_route: anyRoute, routes: summary },
  kernels: ledgerKernels,
};
const rendered = `${JSON.stringify(ledger, null, 2)}\n`;
console.error(`[pcc-route-coverage] ${anyRoute}/${kernels.length} kernels proven by some route: ${JSON.stringify(summary)}`);

if (ONLY) {
  process.stdout.write(rendered);
} else if (CHECK) {
  const committed = fs.existsSync(LEDGER_PATH) ? fs.readFileSync(LEDGER_PATH, "utf8") : "";
  if (committed !== rendered) {
    const want = parseJson(committed)?.kernels ?? {};
    for (const [k, routes] of Object.entries(ledgerKernels)) {
      if (JSON.stringify(want[k]) !== JSON.stringify(routes)) {
        console.error(`  DRIFT ${k}: committed ${JSON.stringify(want[k])} != actual ${JSON.stringify(routes)}`);
      }
    }
    fail(`${path.relative(REPO_ROOT, LEDGER_PATH)} is stale; regenerate with scripts/pcc-route-coverage.mjs and commit the diff`);
  }
  console.error("[pcc-route-coverage] committed ledger matches");
} else {
  fs.writeFileSync(LEDGER_PATH, rendered);
  console.error(`[pcc-route-coverage] wrote ${path.relative(REPO_ROOT, LEDGER_PATH)}`);
}
