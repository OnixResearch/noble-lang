#!/usr/bin/env bun
/**
 * Why does the reflective safety checker reject a kernel? (`scripts/pcc-safety-diagnose.mjs`)
 *
 * `verify-store-world-regalloc-pcc` reports `E_PCC_STORE_WORLD_SAFETY_FAILED` when the bytes
 * validate but `checkStoreWorldSafeWithCallees` does not reduce to `true`. That says nothing
 * about WHERE. This script compiles the kernel with the canonical-linked lowering, has the
 * verifier write the consumer module it generates, and evaluates
 * `X86_64StoreWorldSafeDiag.explainStoreWorldSafe` on that module's own program, entry
 * precondition and callee table. It prints the first statement the checker cannot justify and
 * what the abstract state knows about the slots involved.
 *
 * Diagnostic only: Lean's evaluator runs the checker; no proof is produced or checked.
 *
 * Usage:
 *   bun scripts/pcc-safety-diagnose.mjs --lean-bin <lean> --olean-dir <dir> <kernel.nssa>...
 *
 * `--olean-dir` must hold the regalloc base closure, as left by `scripts/pcc-route-coverage.mjs`.
 */
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { blake3Hex } from "../tools/noble-spec-dossier/blake3.mjs";

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const PROOFS_DIR = path.join(REPO_ROOT, "verification", "gpu-lower", "proofs");

function argVal(name) {
  const i = process.argv.indexOf(name);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1] : null;
}
function fail(msg) {
  console.error(`pcc-safety-diagnose: ${msg}`);
  process.exit(1);
}

const LEAN_BIN = argVal("--lean-bin");
const OLEAN_DIR = argVal("--olean-dir");
const NOBLE_LOWER = argVal("--noble-lower") ?? path.join(REPO_ROOT, "target", "release", "noble-lower");
const NOBLE_PCC_LEGACY =
  argVal("--noble-pcc-legacy") ?? path.join(REPO_ROOT, "target", "release", "noble-pcc-legacy");
const flagsWithValue = new Set(["--lean-bin", "--olean-dir", "--noble-lower", "--noble-pcc-legacy"]);
const kernels = [];
for (let i = 2; i < process.argv.length; i += 1) {
  if (flagsWithValue.has(process.argv[i])) i += 1;
  else kernels.push(process.argv[i]);
}
if (!LEAN_BIN || !OLEAN_DIR || kernels.length === 0) {
  fail("usage: --lean-bin <lean> --olean-dir <dir> <kernel.nssa>...");
}
for (const bin of [LEAN_BIN, NOBLE_LOWER, NOBLE_PCC_LEGACY]) {
  if (!fs.existsSync(bin)) fail(`missing binary ${bin}`);
}

function localImports(mod) {
  const src = fs.readFileSync(path.join(PROOFS_DIR, `${mod}.lean`), "utf8");
  const cleaned = src.replace(/\/-[\s\S]*?-\//g, "").replace(/--[^\n]*/g, "");
  return [...cleaned.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)]
    .map((m) => m[1])
    .filter((m) => fs.existsSync(path.join(PROOFS_DIR, `${m}.lean`)));
}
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

const closure = closureOf("X86_64RegAllocLinkedSem");
for (const m of closure) {
  if (!fs.existsSync(path.join(OLEAN_DIR, `${m}.olean`))) {
    fail(`${OLEAN_DIR} has no ${m}.olean; build the base closure with scripts/pcc-route-coverage.mjs first`);
  }
}
const pinsCsv = closure.map((m) => `${m}=${blake3Hex(fs.readFileSync(path.join(OLEAN_DIR, `${m}.olean`)))}`).join(",");

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "pcc-safety-diagnose-"));
const leanEnv = { ...process.env, LEAN_PATH: `${OLEAN_DIR}${path.delimiter}${tmp}` };
const diagBuild = spawnSync(
  LEAN_BIN,
  ["-R", PROOFS_DIR, "-o", path.join(tmp, "X86_64StoreWorldSafeDiag.olean"), path.join(PROOFS_DIR, "X86_64StoreWorldSafeDiag.lean")],
  { encoding: "utf8", env: leanEnv },
);
if (diagBuild.status !== 0) fail(`could not build X86_64StoreWorldSafeDiag:\n${diagBuild.stdout}\n${diagBuild.stderr}`);

let anyRejected = false;
for (const kernel of kernels) {
  const stem = path.basename(kernel, ".nssa");
  const elf = path.join(tmp, `${stem}.so`);
  const map = path.join(tmp, `${stem}.alloc-map.json`);
  const consumer = path.join(tmp, `${stem}.consumer.lean`);
  console.log(`== ${kernel}`);
  const comp = spawnSync(
    NOBLE_LOWER,
    ["compile-store-world-regalloc", "--ssa", kernel, "--canonical-linked-pcc", "--out-elf", elf, "--out-alloc-map", map],
    { encoding: "utf8" },
  );
  let compJson = null;
  try {
    compJson = JSON.parse(comp.stdout);
  } catch {
    compJson = null;
  }
  if (comp.status !== 0 || compJson?.status !== "ok") {
    console.log(`   not compiled: ${compJson?.code ?? compJson?.error_code ?? "error"} ${compJson?.error ?? ""}`);
    continue;
  }
  const ver = spawnSync(
    NOBLE_PCC_LEGACY,
    [
      "verify-store-world-regalloc-pcc",
      "--ssa", kernel,
      "--elf", elf,
      "--alloc-map", map,
      "--out-lean", consumer,
      "--proof-dir", PROOFS_DIR,
      "--lean-bin", LEAN_BIN,
      "--olean-dir", OLEAN_DIR,
      "--timeout-ms", "900000",
      "--allow-unpinned-lean",
      "--allow-unpinned-base-cache",
      "--expected-olean-blake3", pinsCsv,
    ],
    { encoding: "utf8", maxBuffer: 256 * 1024 * 1024 },
  );
  let verJson = null;
  try {
    verJson = JSON.parse(ver.stdout);
  } catch {
    verJson = null;
  }
  if (verJson?.status === "verified") {
    console.log("   verified: nothing to diagnose");
    continue;
  }
  anyRejected = true;
  console.log(`   verifier: ${verJson?.error_code ?? "no receipt"} ${String(verJson?.error ?? "").split("\n")[0]}`);
  if (!fs.existsSync(consumer)) {
    console.log("   rejected before any Lean module was generated; the message above is the whole story");
    continue;
  }
  // Keep the generated definitions (program, entry precondition, callees), drop its theorems.
  const src = fs.readFileSync(consumer, "utf8");
  const ns = /^namespace (\S+)/m.exec(src)?.[1];
  const cut = src.search(/^(private )?theorem /m);
  if (!ns || cut < 0) {
    console.log("   generated module has an unexpected shape; cannot diagnose");
    continue;
  }
  const diagSrc =
    `import X86_64StoreWorldSafeDiag\n${src.slice(0, cut)}\n` +
    "#eval IO.println (X86_64StoreWorldSafeDiag.explainStoreWorldSafe raProg " +
    "(raCalleesClosed.map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap)\n" +
    `end ${ns}\n`;
  const diagPath = path.join(tmp, `${stem}.diag.lean`);
  fs.writeFileSync(diagPath, diagSrc);
  const run = spawnSync(LEAN_BIN, [diagPath], { encoding: "utf8", env: leanEnv, maxBuffer: 64 * 1024 * 1024 });
  const text = (run.stdout || run.stderr).trim().replaceAll("X86_64StoreWorldSem.SWAbsVal.", "").replaceAll("X86_64StoreWorldSem.SWAbsFact.", "");
  console.log(text.split("\n").map((l) => `   ${l}`).join("\n"));
}
fs.rmSync(tmp, { recursive: true, force: true });
process.exit(anyRejected ? 1 : 0);
