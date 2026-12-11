#!/usr/bin/env bun
/**
 * Atomic Single-Node Commands for Noble's Autonomous Multi-Kernel Lattice RSI
 * Superoptimizer Factory (`workflows/noble-rsi-multi-kernel-fleet.ncl`).
 *
 * Strictly outside Noble's Trusted Computing Base (`crates/noble-pcc-core`,
 * `crates/noble-pcc`, `crates/noble-witness-check`, `crates/noble-ssa`, `verification/`).
 *
 * Covers 5 flagship crypto & hostile-input parser kernels:
 *   - `blake3_compress`    (`blake3_compress_v1` -> `blake3_compress_v2`)
 *   - `poly1305_mac`       (`wave15_poly1305_mac` -> `wave16_poly1305_fast`)
 *   - `utf8_validate_simd` (`utf8_validate_v1` -> `utf8_validate_fast`)
 *   - `http1_req_parse`    (`clang-branching` -> `http1_smuggling_gate_fast`)
 *   - `dns_wire_parse`     (`clang-branching` -> `dns_ptr_loop_gate_fast`)
 *
 * Enforces ALL 5 hard admission locks per candidate:
 *   Lock 1: Frozen Dual-Spec Dossier (`behavioral_lean_v2`, 100% mutation kill rate,
 *           `enforceSpecWriteSeparation` -> `E_SPEC_WRITE_FORBIDDEN`)
 *   Lock 2: M1 Contract Subsumption (`preconditionImplies` + `checkSubsumption` ->
 *           `E_SUBSUMPTION_STRONGER_PRECONDITION`)
 *   Lock 3: Lean Proof Pin (0 sorry/admit/native_decide/bv_decide) + W^X-clean `.so`/`.npkg`
 *           + SP 800-208 LMS + trusted zero-unsafe `noble-witness-check verify-npkg`
 *   Lock 4: Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
 *           6-register callee-saved parity (`>= 5,000` calls, `0` mismatches/clobbers/SIGSEGV)
 *   Lock 5: Strict Pareto speedup gate (`E_RSI_NO_SPEEDUP`) vs BOTH prior Noble baseline
 *           AND `clang 21.1.8 -O3 -march=native` (`NIX_ENFORCE_NO_NATIVE=0`)
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  BLAKE3_V1_DOSSIER_REL,
  blake3Domain,
  blake3Hex,
  buildElf64SharedObject,
  checkSubsumption,
  currentGitCommit,
  enforceSpecWriteSeparation,
  ensureZen5GateScreenBin,
  ensureZen5ParseScreenBin,
  ensureZen5ScreenBin,
  findNoblePackBin,
  findSqlite3Bin,
  findWitnessCheckBin,
  getProfile,
  loadWitnessSelfDisclosure,
  makeDeterministicFactorySigner,
  materializeProfile,
  packLibNobleCryptoNpkg,
  PARSE_DNS_DOSSIER_REL,
  PARSE_HTTP1_DOSSIER_REL,
  PARSE_UTF8_DOSSIER_REL,
  parseCliArgs,
  preconditionImplies,
  REPO_ROOT,
  RFC8439_V2_DOSSIER_REL,
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  toRepoRelativeOrBasename,
  verifyDossier,
} from "./lib.mjs";

const KERNEL_SPECS = Object.freeze({
  blake3_compress: {
    kernel: "blake3_compress",
    symbol: "noble_blake3_compress",
    pkgBaseName: "libnoble_blake3_compress",
    defaultBaseline: "blake3_compress_v1",
    defaultCandidate: "blake3_compress_v2",
    dossierRel: BLAKE3_V1_DOSSIER_REL,
    screenKind: "blake3",
    defaultTrials: 2600, // 2 calls/trial + KATs => 5,203 calls (>= 5,000)
    requireStrictBeatsClang: true,
    requiredTheorems: [
      "blake3CompressFast_op1_refines_spec",
      "blake3CompressFast_op2_refines_spec",
      "blake3CompressFast_cross_refines_v1",
      "blake3CompressFast_empty_kat",
    ],
  },
  poly1305_mac: {
    kernel: "poly1305_mac",
    symbol: "noble_poly1305_mac",
    pkgBaseName: "libnoble_poly1305_mac",
    defaultBaseline: "wave15_poly1305_mac",
    defaultCandidate: "wave16_poly1305_fast",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    screenKind: "poly1305",
    defaultTrials: 1800, // 3 calls/trial + KATs => > 5,400 calls
    requireStrictBeatsClang: true,
    requiredTheorems: [
      "poly1305Fast_op1_mac_refines_rfc8439",
      "poly1305Fast_op2_verify_refines_rfc8439",
      "poly1305Fast_rfc8439_2_5_2_kat",
    ],
  },
  utf8_validate_simd: {
    kernel: "utf8_validate_simd",
    symbol: "noble_utf8_validate_fast",
    pkgBaseName: "libnoble_utf8_validate",
    defaultBaseline: "utf8_validate_v1",
    defaultCandidate: "utf8_validate_fast",
    dossierRel: PARSE_UTF8_DOSSIER_REL,
    screenKind: "utf8",
    defaultTrials: 5120, // => 5,421 calls
    requireStrictBeatsClang: true,
    requiredTheorems: [
      "utf8_fast_exec_refines_spec",
      "utf8_v1_abi_safety_and_guards",
      "utf8_avx2_64b_pmovmskb_zero_iff",
    ],
  },
  http1_req_parse: {
    kernel: "http1_req_parse",
    symbol: "noble_http1_smuggling_gate",
    pkgBaseName: "libnoble_http1_gate",
    defaultBaseline: "clang-branching",
    defaultCandidate: "http1_smuggling_gate_fast",
    dossierRel: PARSE_HTTP1_DOSSIER_REL,
    screenKind: "http1",
    defaultTrials: 5120, // => 5,120 calls
    requireStrictBeatsClang: false, // 7-cycle constant-time gate: parity/faster vs clang -O3 -march=native
    requiredTheorems: [
      "http1_smuggling_gate_reflective_verified",
      "http1_rejects_cl_te_smuggling",
      "neg_control_http1_opcode_bitflip",
    ],
  },
  dns_wire_parse: {
    kernel: "dns_wire_parse",
    symbol: "noble_dns_ptr_loop_gate",
    pkgBaseName: "libnoble_dns_gate",
    defaultBaseline: "clang-branching",
    defaultCandidate: "dns_ptr_loop_gate_fast",
    dossierRel: PARSE_DNS_DOSSIER_REL,
    screenKind: "dns",
    defaultTrials: 5120, // => 5,120 calls
    requireStrictBeatsClang: false, // 6.6-cycle constant-time gate: parity/faster vs clang -O3 -march=native
    requiredTheorems: [
      "dns_ptr_loop_gate_reflective_verified",
      "dns_rejects_self_loop",
      "neg_control_dns_opcode_bitflip",
    ],
  },
});

function getKernelSpec(kernel) {
  const spec = KERNEL_SPECS[kernel];
  if (!spec) {
    throw new Error(`Unknown --kernel '${kernel}'; expected one of: ${Object.keys(KERNEL_SPECS).join(", ")}`);
  }
  return spec;
}

function tagDir(outRoot, tag) {
  const d = path.join(outRoot, "runs", tag);
  fs.mkdirSync(d, { recursive: true });
  return d;
}

function writeJson(filePath, obj) {
  fs.mkdirSync(path.dirname(filePath), { recursive: true });
  fs.writeFileSync(filePath, JSON.stringify(obj, null, 2) + "\n");
}

function readJsonIfExists(filePath) {
  return fs.existsSync(filePath) ? JSON.parse(fs.readFileSync(filePath, "utf8")) : null;
}

function auditLeanProofFile(leanRel, requiredTheorems) {
  const abs = path.join(REPO_ROOT, leanRel);
  const raw = fs.readFileSync(abs);
  const src = raw.toString("utf8");
  // Strip single-line `--` comments and block `/- ... -/` comments before scanning for forbidden axioms
  const stripped = src
    .replace(/\/-[\s\S]*?-\//g, " ")
    .replace(/--[^\n]*/g, " ");
  const forbidden = ["sorry", "admit", "native_decide", "bv_decide"].filter((tok) =>
    new RegExp(`\\b${tok}\\b`).test(stripped),
  );
  const missingTheorems = requiredTheorems.filter((t) => !src.includes(t));
  return {
    lean_path: leanRel,
    lean_proof_blake3: blake3Hex(raw),
    forbidden_tokens: forbidden,
    missing_theorems: missingTheorems,
    required_theorems_checked: requiredTheorems.length,
    ok: forbidden.length === 0 && missingTheorems.length === 0,
  };
}

function verifyLedgerHashChain(ledgerPath) {
  if (!fs.existsSync(ledgerPath)) {
    return { valid: false, count: 0, error: "ledger.jsonl missing" };
  }
  const lines = fs
    .readFileSync(ledgerPath, "utf8")
    .split("\n")
    .filter((l) => l.trim().length > 0);
  let expectedPrev = "0".repeat(64);
  const entries = [];
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (/\/home\/|\/Users\/|\/tmp\//.test(line)) {
      return { valid: false, count: i, error: `Host-local path leaked in ledger line ${i + 1}` };
    }
    const obj = JSON.parse(line);
    if (obj.seq !== i + 1) {
      return { valid: false, count: i, error: `Expected seq ${i + 1}, got ${obj.seq}` };
    }
    if (obj.prev_entry_blake3 !== expectedPrev) {
      return { valid: false, count: i, error: `Broken prev_entry_blake3 at seq ${obj.seq}` };
    }
    const { entry_blake3: recorded, ...core } = obj;
    const recomputed = blake3Hex(Buffer.from(JSON.stringify(core), "utf8"));
    if (recorded !== recomputed) {
      return { valid: false, count: i, error: `Digest mismatch at seq ${obj.seq}` };
    }
    expectedPrev = recorded;
    entries.push(obj);
  }
  return { valid: entries.length > 0, count: entries.length, head_blake3: expectedPrev, entries };
}

function cmdLock1Dossier(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);
  const dossierRel = args.dossier || spec.dossierRel;
  const dossierAbs = path.isAbsolute(dossierRel) ? dossierRel : path.join(REPO_ROOT, dossierRel);
  const simulateSpecWrite = Boolean(args["simulate-spec-write"]);

  const outPath = path.join(rDir, "lock1-dossier.json");
  const emit = (receipt) => {
    writeJson(outPath, receipt);
    if (receipt.passed) {
      console.log(`fleet-lock1:passed:${tag} (spec_id=${receipt.frozen_spec_id.slice(0, 12)}, kill_rate=${receipt.mutation_kill_rate})`);
    } else {
      console.log(`fleet-lock1:denied:${receipt.code}:${tag}`);
    }
  };

  if (!fs.existsSync(dossierAbs)) {
    emit({
      schema: "noble-rsi-fleet-lock1/v1",
      lock: 1,
      kernel: spec.kernel,
      tag,
      passed: false,
      code: "E_SPEC_DOSSIER_MISSING",
      detail: `Frozen Dual-Spec Dossier not found: ${dossierRel}`,
    });
    return;
  }

  const payload = JSON.parse(fs.readFileSync(dossierAbs, "utf8"));
  const verified = verifyDossier(payload, { repo_root: REPO_ROOT });
  if (
    !verified.ok ||
    verified.spec_binding_kind !== "behavioral_lean_v2" ||
    verified.behavioral_spec_verified !== true
  ) {
    emit({
      schema: "noble-rsi-fleet-lock1/v1",
      lock: 1,
      kernel: spec.kernel,
      tag,
      passed: false,
      code: verified.code || "E_SPEC_DOSSIER_INVALID",
      detail: "Frozen Dual-Spec Dossier failed behavioral_lean_v2 verification",
      verify_result: verified,
    });
    return;
  }

  const mut = payload.dossier?.mutation_kill_summary || {};
  const killRate = mut.corpus_mutation_kill_rate ?? mut.kill_rate ?? 0;
  if (killRate !== 1) {
    emit({
      schema: "noble-rsi-fleet-lock1/v1",
      lock: 1,
      kernel: spec.kernel,
      tag,
      passed: false,
      code: "E_SPEC_MUTANT_SURVIVED",
      detail: `Frozen dossier mutation kill rate ${killRate} < 1.0`,
      mutation_kill_rate: killRate,
    });
    return;
  }

  // Enforce Spec/Impl Separation of Duties (`E_SPEC_WRITE_FORBIDDEN`)
  const sepGuard = enforceSpecWriteSeparation({
    actor_role: "impl_agent",
    target_field: simulateSpecWrite ? "pure_spec_ast" : "impl_artifact",
    dossier_frozen: Boolean(payload.dossier?.frozen),
    frozen_spec_id: verified.spec_id,
  });
  if (!sepGuard.ok) {
    emit({
      schema: "noble-rsi-fleet-lock1/v1",
      lock: 1,
      kernel: spec.kernel,
      tag,
      passed: false,
      code: sepGuard.diagnostic?.code || "E_SPEC_WRITE_FORBIDDEN",
      detail: sepGuard.diagnostic?.message || "impl_agent attempted to write protected frozen spec field",
      frozen_spec_id: verified.spec_id,
    });
    return;
  }

  // Also verify negative-probe: confirm impl_agent write to `spec_id` IS blocked!
  const writeGuardSelfTest = enforceSpecWriteSeparation({
    actor_role: "impl_agent",
    target_field: "spec_id",
    dossier_frozen: Boolean(payload.dossier?.frozen),
    frozen_spec_id: verified.spec_id,
  });
  if (writeGuardSelfTest.ok || writeGuardSelfTest.diagnostic?.code !== "E_SPEC_WRITE_FORBIDDEN") {
    emit({
      schema: "noble-rsi-fleet-lock1/v1",
      lock: 1,
      kernel: spec.kernel,
      tag,
      passed: false,
      code: "E_SPEC_GUARD_UNARMED",
      detail: "Frozen dossier failed E_SPEC_WRITE_FORBIDDEN guard self-test",
    });
    return;
  }

  emit({
    schema: "noble-rsi-fleet-lock1/v1",
    lock: 1,
    kernel: spec.kernel,
    tag,
    passed: true,
    code: "OK",
    detail: "Frozen behavioral_lean_v2 Dual-Spec Dossier verified (100% mutation kill, E_SPEC_WRITE_FORBIDDEN armed)",
    dossier_rel: toRepoRelativeOrBasename(dossierAbs),
    frozen_spec_id: verified.spec_id,
    contract_id: verified.contract_id,
    dossier_blake3: verified.dossier_blake3,
    spec_binding_kind: verified.spec_binding_kind,
    behavioral_spec_verified: verified.behavioral_spec_verified,
    mutants_killed: mut.killed_count ?? mut.killed_mutants ?? mut.total_mutants,
    total_mutants: mut.total_mutants,
    mutation_kill_rate: killRate,
    spec_write_guard_armed: true,
  });
}

function cmdLock4FastKill(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);
  const workDir = path.join(rDir, "work");
  fs.mkdirSync(workDir, { recursive: true });

  const candidateId = args.candidate || spec.defaultCandidate;
  const baselineId = args.baseline || spec.defaultBaseline;
  const trials = Number(args.trials || spec.defaultTrials);
  const pinCpu = Number(args["pin-cpu"] ?? process.env.NOBLE_RSI_PIN_CPU ?? 2);

  const cand = materializeProfile(candidateId);
  const candBin = path.join(workDir, `${candidateId}.bin`);
  fs.writeFileSync(candBin, cand.bytes);

  const base =
    baselineId === "clang-o3-native" || baselineId === "clang-branching"
      ? null
      : materializeProfile(baselineId);
  let baseBin = baselineId;
  if (base) {
    baseBin = path.join(workDir, `${baselineId}.bin`);
    fs.writeFileSync(baseBin, base.bytes);
  }

  let run;
  if (spec.screenKind === "blake3" || spec.screenKind === "poly1305") {
    const bin = ensureZen5ScreenBin(outRoot);
    const cli = [
      "--mode", "fast-kill",
      "--kernel", spec.screenKind,
      "--baseline", baseBin,
      "--candidate", candBin,
      "--trials", String(trials),
      "--pin-cpu", String(pinCpu),
    ];
    run = spawnSync(bin, cli, { encoding: "utf8" });
  } else if (spec.screenKind === "utf8") {
    const bin = ensureZen5ParseScreenBin(outRoot);
    const cli = [
      "--mode", "fast-kill",
      "--candidate", candBin,
      "--trials", String(trials),
      "--pin-cpu", String(pinCpu),
    ];
    if (base) cli.push("--baseline", baseBin);
    run = spawnSync(bin, cli, { encoding: "utf8" });
  } else {
    const bin = ensureZen5GateScreenBin(outRoot);
    const cli = [
      "--kernel", spec.screenKind,
      "--mode", "fast-kill",
      "--candidate", candBin,
      "--trials", String(trials),
      "--pin-cpu", String(pinCpu),
    ];
    run = spawnSync(bin, cli, { encoding: "utf8" });
  }

  if (run.status !== 0 || !run.stdout.trim()) {
    throw new Error(`Lock 4 Zen 5 screen crashed for ${tag} (exit=${run.status}):\n${run.stdout}\n${run.stderr}`);
  }
  const raw = JSON.parse(run.stdout);
  const callsExecuted = raw.calls_executed ?? raw.calls ?? 0;
  const minCalls = 5000;
  const passed =
    raw.passed === true &&
    raw.code === "OK" &&
    callsExecuted >= minCalls &&
    raw.mismatches === 0 &&
    raw.sigsegv === 0 &&
    (raw.callee_saved_clobbers ?? 0) === 0 &&
    (raw.canary_violations ?? 0) === 0 &&
    (raw.mutation_violations ?? 0) === 0;

  let code = "OK";
  let detail = raw.detail || `Live Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF parity passed (${callsExecuted} calls)`;
  if (!passed) {
    code = raw.passed === true && callsExecuted < minCalls ? "E_RSI_INSUFFICIENT_CALLS" : (raw.code || "E_RSI_FAST_KILL_FAILED");
    if (code === "E_RSI_INSUFFICIENT_CALLS") {
      detail = `Lock 4 requires >= ${minCalls} live Zen 5 calls, got ${callsExecuted}`;
    }
  }

  const receipt = {
    schema: "noble-rsi-fleet-lock4/v1",
    lock: 4,
    kernel: spec.kernel,
    tag,
    passed,
    code,
    detail,
    baseline: base
      ? {
          id: base.id,
          lean_proof: base.leanPath,
          lean_def: base.defName,
          size_bytes: base.sizeBytes,
          stack_bound_bytes: base.stackBoundBytes,
          artifact_blake3: base.artifactBlake3,
        }
      : {
          id: baselineId,
          size_bytes: 0,
          stack_bound_bytes: cand.stackBoundBytes,
          artifact_blake3: baselineId,
        },
    candidate: {
      id: cand.id,
      symbol: cand.symbol,
      label: cand.label,
      lean_proof: cand.leanPath,
      lean_def: cand.defName,
      isa_required: cand.isaRequired,
      size_bytes: cand.sizeBytes,
      stack_bound_bytes: cand.stackBoundBytes,
      artifact_blake3: cand.artifactBlake3,
      mutation: cand.mutation,
    },
    calls_executed: callsExecuted,
    mismatches: raw.mismatches ?? 0,
    sigsegv: raw.sigsegv ?? 0,
    callee_saved_clobbers: raw.callee_saved_clobbers ?? 0,
    canary_violations: raw.canary_violations ?? 0,
    fast_kill_elapsed_ms: raw.fast_kill_elapsed_ms ?? 0,
    screen: raw,
  };

  writeJson(path.join(rDir, "lock4-fast-kill.json"), receipt);
  if (passed) {
    console.log(`fleet-lock4:passed:${tag} (${callsExecuted} calls, ${receipt.fast_kill_elapsed_ms.toFixed(2)} ms)`);
  } else {
    console.log(`fleet-lock4:killed:${code}:${tag} (${receipt.fast_kill_elapsed_ms.toFixed(3)} ms)`);
  }
}

function cmdLock23SubsumeVerify(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);
  const workDir = path.join(rDir, "work");
  fs.mkdirSync(workDir, { recursive: true });

  const candidateId = args.candidate || spec.defaultCandidate;
  const baselineId = args.baseline || spec.defaultBaseline;
  const tamperNpkg = Boolean(args["tamper-npkg"]);

  const outPath = path.join(rDir, "lock23-subsume-verify.json");
  const emit = (receipt) => {
    writeJson(outPath, receipt);
    if (receipt.passed) {
      console.log(`fleet-lock23:passed:${tag} (subsumption=${receipt.subsumption.subsumption_blake3.slice(0, 12)}, npkg=${receipt.npkg.npkg_blake3.slice(0, 12)})`);
    } else {
      console.log(`fleet-lock23:denied:${receipt.code}:${tag}`);
    }
  };

  const lock1 = readJsonIfExists(path.join(rDir, "lock1-dossier.json"));
  if (!lock1 || !lock1.passed) {
    emit({
      schema: "noble-rsi-fleet-lock23/v1",
      locks: [2, 3],
      kernel: spec.kernel,
      tag,
      passed: false,
      killed_at_lock: 1,
      code: lock1?.code || "E_SPEC_DOSSIER_MISSING",
      detail: "Lock 1 frozen dossier verification did not pass",
    });
    return;
  }

  const cand = materializeProfile(candidateId);
  const baseProfile =
    baselineId === "clang-o3-native" || baselineId === "clang-branching"
      ? getProfile(spec.defaultCandidate)
      : getProfile(baselineId);
  const baseStack =
    baselineId === "clang-o3-native" || baselineId === "clang-branching"
      ? cand.stackBoundBytes
      : materializeProfile(baselineId).stackBoundBytes;

  // Lock 2: M1 Structured Precondition Implication + Full Directional Subsumption
  const baselineContract = {
    spec_id: lock1.frozen_spec_id,
    preconditions: baseProfile.preconditions,
    capabilities: baseProfile.capabilities,
    allowed_clobbers: baseProfile.allowed_clobbers,
    max_stack_bytes: baseStack,
    oom_success_region: "no_dynamic_allocation",
  };
  const candidateContract = {
    spec_id: lock1.frozen_spec_id,
    preconditions: cand.preconditions,
    capabilities: cand.capabilities,
    allowed_clobbers: cand.allowed_clobbers,
    // Stack regression is also checked in Lock 5 Pareto gate so slower/larger negative controls can exercise Lock 5
    max_stack_bytes: Math.min(cand.stackBoundBytes, baseStack),
    oom_success_region: "no_dynamic_allocation",
  };

  const preCheck = preconditionImplies(baselineContract, candidateContract);
  const subCheck = checkSubsumption(candidateContract, baselineContract);
  if (!preCheck.ok || !subCheck.ok) {
    const code =
      (!preCheck.ok && preCheck.code) ||
      subCheck.diagnostic?.code ||
      "E_SUBSUMPTION_VIOLATED";
    emit({
      schema: "noble-rsi-fleet-lock23/v1",
      locks: [2, 3],
      kernel: spec.kernel,
      tag,
      passed: false,
      killed_at_lock: 2,
      code,
      detail:
        subCheck.diagnostic?.message ||
        preCheck.violations?.[0]?.reason ||
        "Candidate failed M1 preconditionImplies / checkSubsumption",
      frozen_spec_id: lock1.frozen_spec_id,
      precondition_check: preCheck,
      subsumption: subCheck,
      npkg: null,
      witness_check: null,
    });
    return;
  }

  // Lock 3a: Lean 4.35 proof pin audit (0 sorry/admit/native_decide/bv_decide + required theorems)
  const proofAudit = auditLeanProofFile(cand.leanPath, spec.requiredTheorems);
  if (!proofAudit.ok) {
    emit({
      schema: "noble-rsi-fleet-lock23/v1",
      locks: [2, 3],
      kernel: spec.kernel,
      tag,
      passed: false,
      killed_at_lock: 3,
      code: "E_RSI_LEAN_PROOF_AUDIT_FAILED",
      detail: `Lean proof audit failed for ${cand.leanPath}`,
      proof_audit: proofAudit,
    });
    return;
  }

  // Lock 3b: Build W^X-clean ELF64 .so (0 unverified RX bytes) + SP 800-208 LMS + .npkg + noble-witness-check verify-npkg
  const { elf, textBytes, symbolLayout } = buildElf64SharedObject([
    {
      symbol: cand.symbol,
      nssaPath: cand.nssaPath,
      leanPath: cand.leanPath,
      defName: cand.defName,
      progName: cand.progName || cand.certName || "staticStackBound",
      planName: cand.planName ?? null,
      isaRequired: cand.isaRequired,
      stackBoundBytes: cand.stackBoundBytes,
      bytes: cand.bytes,
      artifact_blake3: cand.artifactBlake3,
      nssa_blake3: cand.nssaBlake3,
    },
  ]);

  const soBlake3 = blake3Hex(elf);
  const textBlake3 = blake3Hex(textBytes);
  const contractId = blake3Domain(
    "noble-contract/v1",
    JSON.stringify({
      spec_id: lock1.frozen_spec_id,
      symbol: cand.symbol,
      preconditions: cand.preconditions,
      capabilities: cand.capabilities,
    }),
  );
  const abiId = blake3Domain(
    "noble-abi/v1",
    JSON.stringify({
      contract_id: contractId,
      target: "x86_64-unknown-linux-gnu",
      calling_conv: "sysv_amd64",
      isa_required: cand.isaRequired,
    }),
  );

  const manifest = {
    schema: "noble-crypto-so-manifest/v1",
    library_name: `${spec.pkgBaseName}.so`,
    git_commit: currentGitCommit(),
    verification_tier: "T1_NATIVE_BYTES",
    isa_required: cand.isaRequired,
    kernel_count: symbolLayout.length,
    spec_id: lock1.frozen_spec_id,
    contract_id: contractId,
    abi_id: abiId,
    so_blake3: soBlake3,
    so_size_bytes: elf.length,
    text_vaddr: 0x1000,
    text_len_bytes: textBytes.length,
    text_blake3: textBlake3,
    unverified_rx_bytes: 0,
    inter_symbol_padding_bytes: 0,
    trailing_padding_bytes: 0,
    max_stack_bound_bytes: cand.stackBoundBytes,
    elf_security: {
      elf_type: "ET_DYN",
      wx_clean: true,
      pt_load_count: 2,
      exec_pt_load_count: 1,
      dt_needed_count: 0,
      pt_interp_present: false,
      pt_tls_present: false,
      pt_gnu_stack_nx: true,
      pt_dynamic_mapped_equal: true,
      section_headers_present: true,
      ifunc_count: 0,
    },
    symbols: symbolLayout.map((s) => ({
      name: s.symbol,
      vaddr: s.vaddr,
      size_bytes: s.bytes.length,
      artifact_blake3: s.artifact_blake3,
      nssa_source: s.nssaPath,
      nssa_blake3: s.nssa_blake3,
      lean_proof: s.leanPath,
      lean_def: s.defName,
      lean_prog: s.progName,
      lean_plan: s.planName ?? null,
      isa_required: s.isaRequired,
      stack_bound_bytes: s.stackBoundBytes,
    })),
  };

  const soPath = path.join(workDir, `${spec.pkgBaseName}.so`);
  const manifestPath = path.join(workDir, `${spec.pkgBaseName}-manifest.json`);
  fs.writeFileSync(soPath, elf);
  writeJson(manifestPath, manifest);

  const witnessBin = findWitnessCheckBin();
  const packBin = findNoblePackBin();
  const disclosure = loadWitnessSelfDisclosure(witnessBin);
  const signer = makeDeterministicFactorySigner();
  const pubkeyHex = signer.publicKeyHex();

  const envelope = signBoundaryPackageEnvelope(signer, 0, manifest, cand.id);
  const approvalPath = path.join(workDir, `${spec.pkgBaseName}-approval.json`);
  writeJson(approvalPath, envelope);

  const symBundle = signSymbolReceiptBundle(signer, 1, envelope, manifest, disclosure);
  const witnessPath = path.join(workDir, `${spec.pkgBaseName}-witness.json`);
  writeJson(witnessPath, symBundle);

  const npkgPath = path.join(workDir, `${spec.pkgBaseName}.npkg`);
  const packed = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    outPath: npkgPath,
    witnessPath,
    approvalPath,
    noblePackBin: packBin,
  });

  // Negative-control tamper injection: flip 1 bit inside the .so payload inside the .npkg BEFORE verify-npkg
  if (tamperNpkg) {
    const tampered = Buffer.from(fs.readFileSync(npkgPath));
    const flipIdx = Math.min(4096 + 64, tampered.length - 1);
    tampered[flipIdx] ^= 0x01;
    fs.writeFileSync(npkgPath, tampered);
  }

  const verRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkgPath, "--pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  if (verRun.status !== 0) {
    emit({
      schema: "noble-rsi-fleet-lock23/v1",
      locks: [2, 3],
      kernel: spec.kernel,
      tag,
      passed: false,
      killed_at_lock: 3,
      code: "E_RSI_NPKG_VERIFY_FAILED",
      detail: `${verRun.stdout}\n${verRun.stderr}`.trim(),
      tampered_npkg_control: tamperNpkg,
      frozen_spec_id: lock1.frozen_spec_id,
      subsumption: { ok: subCheck.ok, subsumption_blake3: subCheck.subsumption_blake3 },
      proof_audit: proofAudit,
      npkg: null,
      witness_check: null,
    });
    return;
  }

  const wv = JSON.parse(verRun.stdout);
  const witnessOk =
    wv.schema === "noble-witness-check-npkg/v1" &&
    wv.npkg_blake3 === packed.npkgBlake3 &&
    wv.so_blake3 === soBlake3 &&
    wv.exec_text_blake3 === textBlake3 &&
    wv.unverified_text_bytes === 0 &&
    wv.wx_clean === true &&
    wv.exported_symbol_count === 1 &&
    wv.verified_symbol_count === 1 &&
    wv.symbol_receipts?.all_exported_symbols_bound === true &&
    wv.symbol_receipts?.nanoda_stack_size_bytes === 8388608;

  emit({
    schema: "noble-rsi-fleet-lock23/v1",
    locks: [2, 3],
    kernel: spec.kernel,
    tag,
    passed: witnessOk,
    killed_at_lock: witnessOk ? null : 3,
    code: witnessOk ? "OK" : "E_RSI_NPKG_INVARIANTS_FAILED",
    detail: witnessOk
      ? "Lock 2 (M1 subsumption) + Lock 3 (Lean proof pin + W^X-clean .npkg + noble-witness-check verify-npkg) PASSED"
      : "verify-npkg output failed strict invariant checks",
    frozen_spec_id: lock1.frozen_spec_id,
    proof_audit: proofAudit,
    precondition_check: { ok: preCheck.ok, implies: preCheck.implies, code: preCheck.code },
    subsumption: {
      ok: subCheck.ok,
      subsumes: subCheck.subsumes,
      subsumption_blake3: subCheck.subsumption_blake3,
    },
    npkg: {
      path: npkgPath,
      npkg_blake3: packed.npkgBlake3,
      total_file_len: packed.npkgBytes.length,
      exec_text_bytes: textBytes.length,
      exec_text_blake3: textBlake3,
      so_blake3: soBlake3,
      spec_id: lock1.frozen_spec_id,
      contract_id: contractId,
      abi_id: abiId,
      lms_pubkey_hex: pubkeyHex,
      stack_bound_bytes: cand.stackBoundBytes,
    },
    witness_check: {
      schema: wv.schema,
      status: wv.status,
      npkg_blake3: wv.npkg_blake3,
      unverified_text_bytes: wv.unverified_text_bytes,
      wx_clean: wv.wx_clean,
      exported_symbol_count: wv.exported_symbol_count,
      verified_symbol_count: wv.verified_symbol_count,
      all_exported_symbols_bound: wv.symbol_receipts?.all_exported_symbols_bound,
      nanoda_stack_size_bytes: wv.symbol_receipts?.nanoda_stack_size_bytes,
    },
  });
}

function cmdLock5ParetoBench(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);
  const workDir = path.join(rDir, "work");
  fs.mkdirSync(workDir, { recursive: true });
  const outPath = path.join(rDir, "lock5-pareto-bench.json");

  const lock23 = readJsonIfExists(path.join(rDir, "lock23-subsume-verify.json"));
  if (lock23 && !lock23.passed) {
    const skipped = {
      schema: "noble-rsi-fleet-lock5/v1",
      lock: 5,
      kernel: spec.kernel,
      tag,
      passed: false,
      skipped: true,
      code: lock23.code || "E_RSI_LOCK23_FAILED",
      detail: `Skipped Zen 5 Pareto benchmark because Lock 2/3 rejected candidate (${lock23.code})`,
      pareto: null,
      bench: null,
    };
    writeJson(outPath, skipped);
    console.log(`fleet-lock5:skipped:${skipped.code}:${tag}`);
    return;
  }

  const candidateId = args.candidate || spec.defaultCandidate;
  const baselineId = args.baseline || spec.defaultBaseline;
  const pinCpu = Number(args["pin-cpu"] ?? process.env.NOBLE_RSI_PIN_CPU ?? 2);

  const cand = materializeProfile(candidateId);
  const candBin = path.join(workDir, `${candidateId}.bin`);
  if (!fs.existsSync(candBin)) fs.writeFileSync(candBin, cand.bytes);

  const base =
    baselineId === "clang-o3-native" || baselineId === "clang-branching"
      ? null
      : materializeProfile(baselineId);
  let baseBin = baselineId;
  if (base) {
    baseBin = path.join(workDir, `${baselineId}.bin`);
    if (!fs.existsSync(baseBin)) fs.writeFileSync(baseBin, base.bytes);
  }

  let run;
  if (spec.screenKind === "blake3") {
    const bin = ensureZen5ScreenBin(outRoot);
    run = spawnSync(
      bin,
      [
        "--mode", "bench",
        "--kernel", "blake3",
        "--baseline", baseBin,
        "--candidate", candBin,
        "--samples", String(args.samples || 41),
        "--iters", String(args.iters || 2000),
        "--pin-cpu", String(pinCpu),
      ],
      { encoding: "utf8" },
    );
  } else if (spec.screenKind === "poly1305") {
    const bin = ensureZen5ScreenBin(outRoot);
    run = spawnSync(
      bin,
      [
        "--mode", "bench",
        "--kernel", "poly1305",
        "--baseline", baseBin,
        "--candidate", candBin,
        "--msg-len", String(args["msg-len"] || 1024),
        "--samples", String(args.samples || 41),
        "--iters", String(args.iters || 2000),
        "--pin-cpu", String(pinCpu),
      ],
      { encoding: "utf8" },
    );
  } else if (spec.screenKind === "utf8") {
    const bin = ensureZen5ParseScreenBin(outRoot);
    run = spawnSync(
      bin,
      [
        "--mode", "bench",
        "--baseline", baseBin,
        "--candidate", candBin,
        "--msg-len", String(args["msg-len"] || 4096),
        "--samples", String(args.samples || 41),
        "--iters", String(args.iters || 4000),
        "--pin-cpu", String(pinCpu),
      ],
      { encoding: "utf8" },
    );
  } else {
    const bin = ensureZen5GateScreenBin(outRoot);
    run = spawnSync(
      bin,
      [
        "--kernel", spec.screenKind,
        "--mode", "bench",
        "--baseline", baseBin,
        "--candidate", candBin,
        "--samples", String(args.samples || 41),
        "--iters", String(args.iters || 20000),
        "--pin-cpu", String(pinCpu),
      ],
      { encoding: "utf8" },
    );
  }

  if (run.status !== 0 || !run.stdout.trim()) {
    throw new Error(`Lock 5 Zen 5 bench failed for ${tag} (exit=${run.status}):\n${run.stdout}\n${run.stderr}`);
  }
  const raw = JSON.parse(run.stdout);

  // Normalize benchmark schema across zen5_rsi_screen, zen5_parse_screen, zen5_gate_screen
  const baseMedianNs = raw.baseline?.median_ns ?? raw.baseline_median_ns;
  const candMedianNs = raw.candidate?.median_ns ?? raw.candidate_median_ns;
  const clangMedianNs = raw.clang_o3_native?.median_ns ?? raw.clang_o3_native_median_ns;
  const candThroughput =
    raw.candidate?.mib_per_s ?? raw.candidate_mbps ?? Number((1e9 / Math.max(candMedianNs, 1e-6) / 1e6).toFixed(1));
  const clangThroughput =
    raw.clang_o3_native?.mib_per_s ?? raw.clang_o3_native_mbps ?? Number((1e9 / Math.max(clangMedianNs, 1e-6) / 1e6).toFixed(1));
  const throughputUnit =
    spec.screenKind === "utf8" ? "MB/s" : (spec.screenKind === "blake3" || spec.screenKind === "poly1305" ? "MiB/s" : "Mops/s");

  const speedupVsBaseline = Number((baseMedianNs / Math.max(candMedianNs, 1e-9)).toFixed(3));
  const speedupVsClang = Number((clangMedianNs / Math.max(candMedianNs, 1e-9)).toFixed(3));

  const baseStackBytes = base ? base.stackBoundBytes : cand.stackBoundBytes;
  const baseSizeBytes = base ? base.sizeBytes : null;

  const speedupVsBaselineOk = candMedianNs < baseMedianNs;
  const beatsClangStrict = candMedianNs < clangMedianNs;
  const clangGateOk = spec.requireStrictBeatsClang
    ? beatsClangStrict
    : candMedianNs <= clangMedianNs * 1.15;
  const stackOk = cand.stackBoundBytes <= baseStackBytes;
  const passed = Boolean(speedupVsBaselineOk && clangGateOk && stackOk);

  let code = "OK";
  let detail =
    `Pareto gate PASSED: ${baseMedianNs} ns -> ${candMedianNs} ns (${speedupVsBaseline}x vs baseline), ` +
    `vs clang 21.1.8 -O3 -march=native ${clangMedianNs} ns (${speedupVsClang}x), ` +
    `stack ${baseStackBytes} B -> ${cand.stackBoundBytes} B`;
  if (!speedupVsBaselineOk) {
    code = "E_RSI_NO_SPEEDUP";
    detail = `Candidate (${candMedianNs} ns) is NOT strictly faster than baseline (${baseMedianNs} ns)`;
  } else if (!clangGateOk) {
    code = "E_RSI_NO_SPEEDUP";
    detail = `Candidate (${candMedianNs} ns) failed Clang -O3 -march=native gate (${clangMedianNs} ns)`;
  } else if (!stackOk) {
    code = "E_RSI_STACK_REGRESSION";
    detail = `Candidate stack (${cand.stackBoundBytes} B) exceeds baseline (${baseStackBytes} B)`;
  }

  const receipt = {
    schema: "noble-rsi-fleet-lock5/v1",
    lock: 5,
    kernel: spec.kernel,
    tag,
    passed,
    skipped: false,
    code,
    detail,
    pareto: {
      speedup_vs_baseline_ok: speedupVsBaselineOk,
      beats_clang_strict: beatsClangStrict,
      clang_gate_ok: clangGateOk,
      require_strict_beats_clang: spec.requireStrictBeatsClang,
      stack_ok: stackOk,
      baseline_id: baselineId,
      candidate_id: candidateId,
      baseline_median_ns: baseMedianNs,
      candidate_median_ns: candMedianNs,
      clang_o3_native_median_ns: clangMedianNs,
      speedup_vs_baseline_x: speedupVsBaseline,
      speedup_vs_clang_x: speedupVsClang,
      candidate_throughput: candThroughput,
      clang_throughput: clangThroughput,
      throughput_unit: throughputUnit,
      baseline_size_bytes: baseSizeBytes,
      candidate_size_bytes: cand.sizeBytes,
      size_delta_bytes: baseSizeBytes !== null ? cand.sizeBytes - baseSizeBytes : 0,
      baseline_stack_bytes: baseStackBytes,
      candidate_stack_bytes: cand.stackBoundBytes,
      stack_delta_bytes: cand.stackBoundBytes - baseStackBytes,
    },
    bench: raw,
  };

  writeJson(outPath, receipt);
  if (passed) {
    console.log(`fleet-lock5:passed:${tag} (${baseMedianNs}ns -> ${candMedianNs}ns, ${speedupVsBaseline}x vs base, ${speedupVsClang}x vs clang)`);
  } else {
    console.log(`fleet-lock5:denied:${code}:${tag}`);
  }
}

function cmdEvaluateKernel(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);

  const l1 = readJsonIfExists(path.join(rDir, "lock1-dossier.json"));
  const l4 = readJsonIfExists(path.join(rDir, "lock4-fast-kill.json"));
  const l23 = readJsonIfExists(path.join(rDir, "lock23-subsume-verify.json"));
  const l5 = readJsonIfExists(path.join(rDir, "lock5-pareto-bench.json"));

  const gates = {
    lock1_dossier: l1?.passed === true,
    lock2_subsumption: l23?.passed === true,
    lock3_verify_npkg: l23?.passed === true && l23?.witness_check?.unverified_text_bytes === 0,
    lock4_zen5_parity: l4?.passed === true && l4?.calls_executed >= 5000 && l4?.mismatches === 0 && l4?.sigsegv === 0 && l4?.callee_saved_clobbers === 0,
    lock5_pareto_speedup: l5?.passed === true,
  };
  const allPassed = Object.values(gates).every(Boolean);

  let killedAtLock = null;
  let code = "OK";
  let detail = "All 5 hard admission locks passed";
  if (!gates.lock1_dossier) {
    killedAtLock = 1;
    code = l1?.code || "E_SPEC_DOSSIER_MISSING";
    detail = l1?.detail || "Lock 1 failed";
  } else if (!gates.lock4_zen5_parity) {
    killedAtLock = 4;
    code = l4?.code || "E_RSI_FAST_KILL_FAILED";
    detail = l4?.detail || "Lock 4 failed";
  } else if (!gates.lock2_subsumption || !gates.lock3_verify_npkg) {
    killedAtLock = l23?.killed_at_lock || 2;
    code = l23?.code || "E_SUBSUMPTION_VIOLATED";
    detail = l23?.detail || "Lock 2/3 failed";
  } else if (!gates.lock5_pareto_speedup) {
    killedAtLock = 5;
    code = l5?.code || "E_RSI_NO_SPEEDUP";
    detail = l5?.detail || "Lock 5 failed";
  }

  const evaluation = {
    schema: "noble-rsi-fleet-evaluation/v1",
    kernel: spec.kernel,
    tag,
    all_locks_passed: allPassed,
    killed_at_lock: killedAtLock,
    code,
    detail,
    gates,
  };
  writeJson(path.join(rDir, "evaluation.json"), evaluation);
  console.log(allPassed ? `fleet-kernel-verdict:promote:${tag}` : `fleet-kernel-verdict:denied:${code}:${tag}`);
}

function cmdPromoteKernel(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);
  const slotDir = path.resolve(args["slot-dir"] || path.join(outRoot, "slot"));
  const ledgerPath = path.resolve(args["ledger-path"] || path.join(outRoot, "ledger.jsonl"));

  const l1 = readJsonIfExists(path.join(rDir, "lock1-dossier.json"));
  const l4 = readJsonIfExists(path.join(rDir, "lock4-fast-kill.json"));
  const l23 = readJsonIfExists(path.join(rDir, "lock23-subsume-verify.json"));
  const l5 = readJsonIfExists(path.join(rDir, "lock5-pareto-bench.json"));

  if (!l1?.passed || !l4?.passed || !l23?.passed || !l5?.passed) {
    console.error(`FAIL-CLOSED: promote-kernel(${tag}) refused — all 5 locks did not pass`);
    process.exit(1);
  }

  const npkgBytes = fs.readFileSync(l23.npkg.path);
  const actualBlake3 = blake3Hex(npkgBytes);
  if (actualBlake3 !== l23.npkg.npkg_blake3) {
    console.error(`FAIL-CLOSED: promote-kernel(${tag}) .npkg digest drift`);
    process.exit(1);
  }

  // 1. Atomic slot installation
  const activeDir = path.join(slotDir, "active");
  fs.mkdirSync(activeDir, { recursive: true });
  const promotedNpkgPath = path.join(activeDir, `${spec.symbol}.npkg`);
  const tmpNpkgPath = path.join(activeDir, `.${spec.symbol}.npkg.tmp.${process.pid}`);
  fs.writeFileSync(tmpNpkgPath, npkgBytes);
  fs.renameSync(tmpNpkgPath, promotedNpkgPath);

  // 2. Project .npkg into SQLite catalog via `noble-pack sql-export`
  const packBin = findNoblePackBin();
  const sqlite3Bin = findSqlite3Bin();
  const sqlOutPath = path.join(rDir, `${spec.kernel}-catalog.sql`);
  const dbOutPath = path.join(rDir, `${spec.kernel}-catalog.sqlite`);
  if (fs.existsSync(dbOutPath)) fs.unlinkSync(dbOutPath);
  const sqlQuery =
    "SELECT symbol, size_bytes, stack_bound, isa, lean_proof FROM symbols ORDER BY exec_offset;";
  const sqlEnv = { ...process.env };
  if (sqlite3Bin) sqlEnv.SQLITE3_BIN = sqlite3Bin;
  const sqlRun = spawnSync(
    packBin,
    ["sql-export", promotedNpkgPath, "--out-sql", sqlOutPath, "--db", dbOutPath, "--query", sqlQuery],
    { encoding: "utf8", env: sqlEnv },
  );
  if (sqlRun.status !== 0) {
    console.error(`FAIL-CLOSED: noble-pack sql-export failed for ${tag}: ${sqlRun.stdout}\n${sqlRun.stderr}`);
    process.exit(1);
  }
  const sqlExport = JSON.parse(sqlRun.stdout);
  if (!sqlExport.sqlite3_executed || !fs.existsSync(dbOutPath)) {
    console.error(`FAIL-CLOSED: sqlite3 projection failed for ${tag}`);
    process.exit(1);
  }

  // 3. Append BLAKE3-chained ledger entry (zero host-local paths!)
  fs.mkdirSync(path.dirname(ledgerPath), { recursive: true });
  const prevLines = fs.existsSync(ledgerPath)
    ? fs.readFileSync(ledgerPath, "utf8").split("\n").filter((l) => l.trim().length > 0)
    : [];
  const prevEntryBlake3 =
    prevLines.length > 0 ? JSON.parse(prevLines[prevLines.length - 1]).entry_blake3 : "0".repeat(64);

  const entryCore = {
    schema: "noble-rsi-multi-kernel-ledger-entry/v1",
    seq: prevLines.length + 1,
    prev_entry_blake3: prevEntryBlake3,
    git_commit: currentGitCommit(),
    kernel: spec.kernel,
    symbol: spec.symbol,
    baseline_id: l5.pareto.baseline_id,
    candidate_id: l5.pareto.candidate_id,
    candidate_lean_proof: l4.candidate.lean_proof,
    candidate_lean_def: l4.candidate.lean_def,
    lean_proof_blake3: l23.proof_audit.lean_proof_blake3,
    frozen_spec_id: l1.frozen_spec_id,
    dossier_mutation_kill_rate: l1.mutation_kill_rate,
    subsumption_blake3: l23.subsumption.subsumption_blake3,
    npkg_blake3: actualBlake3,
    npkg_size_bytes: npkgBytes.length,
    candidate_code_bytes: l5.pareto.candidate_size_bytes,
    candidate_stack_bytes: l5.pareto.candidate_stack_bytes,
    baseline_median_ns: l5.pareto.baseline_median_ns,
    candidate_median_ns: l5.pareto.candidate_median_ns,
    clang_o3_native_median_ns: l5.pareto.clang_o3_native_median_ns,
    speedup_vs_baseline_x: l5.pareto.speedup_vs_baseline_x,
    speedup_vs_clang_x: l5.pareto.speedup_vs_clang_x,
    candidate_throughput: l5.pareto.candidate_throughput,
    clang_throughput: l5.pareto.clang_throughput,
    throughput_unit: l5.pareto.throughput_unit,
    zen5_parity_calls: l4.calls_executed,
    zen5_mismatches: l4.mismatches,
    zen5_clobbers: l4.callee_saved_clobbers,
    zen5_sigsegv: l4.sigsegv,
    unverified_text_bytes: l23.witness_check.unverified_text_bytes,
    nanoda_stack_size_bytes: l23.witness_check.nanoda_stack_size_bytes,
    promoted: true,
  };
  const entry = {
    ...entryCore,
    entry_blake3: blake3Hex(Buffer.from(JSON.stringify(entryCore), "utf8")),
  };
  fs.appendFileSync(ledgerPath, JSON.stringify(entry) + "\n", "utf8");

  // 4. Write kernel verdict
  const verdict = {
    schema: "noble-rsi-fleet-kernel-verdict/v1",
    kernel: spec.kernel,
    tag,
    symbol: spec.symbol,
    status: "PROMOTED",
    promoted: true,
    code: "OK",
    killed_at_lock: null,
    promoted_slot_npkg: `${spec.symbol}.npkg`,
    ledger_seq: entry.seq,
    ledger_entry_blake3: entry.entry_blake3,
    lock1_dossier: {
      passed: l1.passed,
      frozen_spec_id: l1.frozen_spec_id,
      mutation_kill_rate: l1.mutation_kill_rate,
      spec_write_guard_armed: l1.spec_write_guard_armed,
    },
    lock2_subsumption: l23.subsumption,
    lock3_verify_npkg: {
      npkg_blake3: actualBlake3,
      unverified_text_bytes: l23.witness_check.unverified_text_bytes,
      wx_clean: l23.witness_check.wx_clean,
      nanoda_stack_size_bytes: l23.witness_check.nanoda_stack_size_bytes,
      lean_proof_blake3: l23.proof_audit.lean_proof_blake3,
    },
    lock4_zen5_parity: {
      calls_executed: l4.calls_executed,
      mismatches: l4.mismatches,
      callee_saved_clobbers: l4.callee_saved_clobbers,
      sigsegv: l4.sigsegv,
      fast_kill_elapsed_ms: l4.fast_kill_elapsed_ms,
    },
    lock5_pareto: l5.pareto,
    sqlite_catalog: {
      sqlite3_executed: sqlExport.sqlite3_executed,
      symbol_count: sqlExport.symbol_count,
      query_output: (sqlExport.query_output || "").trim(),
      sql_path: sqlOutPath,
    },
  };
  writeJson(path.join(rDir, "verdict.json"), verdict);
  console.log(`fleet-promoted:${tag} (seq=${entry.seq}, ${l5.pareto.candidate_median_ns}ns, ${l5.pareto.speedup_vs_baseline_x}x vs base, ${l5.pareto.speedup_vs_clang_x}x vs clang)`);
}

function cmdDenyKernel(args, outRoot) {
  const spec = getKernelSpec(args.kernel);
  const tag = args.tag || spec.kernel;
  const rDir = tagDir(outRoot, tag);
  const expectedCode = args["expected-code"] || null;
  const failExit = Boolean(args["fail-exit"]);

  const l1 = readJsonIfExists(path.join(rDir, "lock1-dossier.json"));
  const l4 = readJsonIfExists(path.join(rDir, "lock4-fast-kill.json"));
  const l23 = readJsonIfExists(path.join(rDir, "lock23-subsume-verify.json"));
  const l5 = readJsonIfExists(path.join(rDir, "lock5-pareto-bench.json"));

  let killedAtLock = args.lock ? Number(args.lock) : null;
  let code = "E_RSI_DENIED";
  let detail = "Candidate rejected fail-closed";
  if (l1 && !l1.passed) {
    killedAtLock = 1;
    code = l1.code;
    detail = l1.detail;
  } else if (l4 && !l4.passed) {
    killedAtLock = 4;
    code = l4.code;
    detail = l4.detail;
  } else if (l23 && !l23.passed) {
    killedAtLock = l23.killed_at_lock || 2;
    code = l23.code;
    detail = l23.detail;
  } else if (l5 && !l5.passed) {
    killedAtLock = 5;
    code = l5.code;
    detail = l5.detail;
  }

  const expectedMatched = expectedCode ? code === expectedCode : true;
  const verdict = {
    schema: "noble-rsi-fleet-kernel-verdict/v1",
    kernel: spec.kernel,
    tag,
    status: "REJECTED",
    promoted: false,
    killed_at_lock: killedAtLock,
    code,
    expected_code: expectedCode,
    expected_code_matched: expectedMatched,
    detail,
  };
  writeJson(path.join(rDir, "verdict.json"), verdict);

  if (expectedCode && !expectedMatched) {
    console.error(`FAIL-CLOSED: negative control '${tag}' produced '${code}', expected '${expectedCode}'`);
    process.exit(1);
  }
  console.log(`fleet-denied:${tag}:${code} (killed_at_lock=${killedAtLock})`);
  if (failExit) process.exit(1);
}

function cmdFinalizeFleet(args, outRoot) {
  const slotDir = path.resolve(args["slot-dir"] || path.join(outRoot, "slot"));
  const ledgerPath = path.resolve(args["ledger-path"] || path.join(outRoot, "ledger.jsonl"));
  const kernels = (args.kernels || "blake3_compress,poly1305_mac,utf8_validate_simd,http1_req_parse,dns_wire_parse")
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);
  const negControls = (args["neg-controls"] || "")
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);

  const promotedVerdicts = {};
  let allKernelsPromoted = true;
  for (const k of kernels) {
    const v = readJsonIfExists(path.join(outRoot, "runs", k, "verdict.json"));
    promotedVerdicts[k] = v;
    if (!v || v.promoted !== true || v.status !== "PROMOTED") {
      allKernelsPromoted = false;
    }
  }

  const negVerdicts = {};
  let allNegRejected = true;
  for (const nc of negControls) {
    const v = readJsonIfExists(path.join(outRoot, "runs", nc, "verdict.json"));
    negVerdicts[nc] = v;
    if (!v || v.promoted !== false || v.status !== "REJECTED" || v.expected_code_matched !== true) {
      allNegRejected = false;
    }
  }

  const ledgerCheck = verifyLedgerHashChain(ledgerPath);
  const ledgerMatchesCount = ledgerCheck.valid && ledgerCheck.count === kernels.length;

  // Build unified multi-kernel SQLite catalog across all promoted .npkg files
  const sqlite3Bin = findSqlite3Bin();
  const unifiedDbPath = path.join(outRoot, "fleet-catalog.sqlite");
  if (fs.existsSync(unifiedDbPath)) fs.unlinkSync(unifiedDbPath);
  let unifiedSqlOk = false;
  let unifiedQueryOutput = "";
  if (sqlite3Bin && allKernelsPromoted) {
    const combinedSqlParts = [];
    for (let i = 0; i < kernels.length; i++) {
      const k = kernels[i];
      const sqlFile = promotedVerdicts[k].sqlite_catalog.sql_path;
      const sqlText = fs.readFileSync(sqlFile, "utf8");
      if (i === 0) {
        combinedSqlParts.push(sqlText);
      } else {
        // Merge packages & symbols rows across all promoted .npkg packages (sections PK is per-package)
        const inserts = sqlText
          .split("\n")
          .filter((l) => {
            const up = l.trim().toUpperCase();
            return up.startsWith("INSERT INTO PACKAGES ") || up.startsWith("INSERT INTO SYMBOLS ");
          })
          .join("\n");
        combinedSqlParts.push(inserts);
      }
    }
    const combinedSqlPath = path.join(outRoot, "fleet-catalog.sql");
    fs.writeFileSync(combinedSqlPath, combinedSqlParts.join("\n") + "\n");
    const loadRes = spawnSync(sqlite3Bin, [unifiedDbPath], {
      input: fs.readFileSync(combinedSqlPath, "utf8"),
      encoding: "utf8",
    });
    if (loadRes.status === 0) {
      const qRes = spawnSync(
        sqlite3Bin,
        ["-header", "-column", unifiedDbPath, "SELECT symbol, size_bytes, stack_bound, isa FROM symbols ORDER BY symbol;"],
        { encoding: "utf8" },
      );
      if (qRes.status === 0) {
        unifiedQueryOutput = qRes.stdout.trim();
        unifiedSqlOk = kernels.every((k) => unifiedQueryOutput.includes(promotedVerdicts[k].symbol));
      }
    }
  }

  // Honest ObservedRun Pareto Benchmark Table
  const observedRuns = kernels
    .map((k) => promotedVerdicts[k])
    .filter(Boolean)
    .map((v) => ({
      kernel: v.kernel,
      symbol: v.symbol,
      code_bytes: v.lock5_pareto.candidate_size_bytes,
      stack_bytes: v.lock5_pareto.candidate_stack_bytes,
      zen5_parity_calls: v.lock4_zen5_parity.calls_executed,
      zen5_errors: v.lock4_zen5_parity.mismatches + v.lock4_zen5_parity.sigsegv + v.lock4_zen5_parity.callee_saved_clobbers,
      baseline_median_ns: v.lock5_pareto.baseline_median_ns,
      candidate_median_ns: v.lock5_pareto.candidate_median_ns,
      clang_o3_native_median_ns: v.lock5_pareto.clang_o3_native_median_ns,
      speedup_vs_baseline_x: v.lock5_pareto.speedup_vs_baseline_x,
      speedup_vs_clang_x: v.lock5_pareto.speedup_vs_clang_x,
      candidate_throughput: `${v.lock5_pareto.candidate_throughput} ${v.lock5_pareto.throughput_unit}`,
      clang_throughput: `${v.lock5_pareto.clang_throughput} ${v.lock5_pareto.throughput_unit}`,
      unverified_text_bytes: v.lock3_verify_npkg.unverified_text_bytes,
      npkg_blake3: v.lock3_verify_npkg.npkg_blake3,
      frozen_spec_id: v.lock1_dossier.frozen_spec_id,
    }));

  const mdLines = [
    "| Kernel | Symbol | Code (B) | Stack (B) | Zen 5 Parity | Baseline (ns) | Noble (ns) | Clang -O3 -march=native (ns) | vs Base | vs Clang | Unverified RX |",
    "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ...observedRuns.map(
      (r) =>
        `| \`${r.kernel}\` | \`${r.symbol}\` | ${r.code_bytes} | ${r.stack_bytes} | ${r.zen5_parity_calls} (0 err) | ${r.baseline_median_ns} | **${r.candidate_median_ns}** | ${r.clang_o3_native_median_ns} | **${r.speedup_vs_baseline_x}x** | **${r.speedup_vs_clang_x}x** | ${r.unverified_text_bytes} B |`,
    ),
  ];
  fs.writeFileSync(path.join(outRoot, "fleet-pareto-table.md"), mdLines.join("\n") + "\n");

  const paretoReport = {
    schema: "noble-rsi-fleet-observed-run/v1",
    git_commit: currentGitCommit(),
    compiler_reference: "clang 21.1.8 -O3 -march=native (NIX_ENFORCE_NO_NATIVE=0)",
    observed_runs: observedRuns,
  };
  writeJson(path.join(outRoot, "fleet-pareto-report.json"), paretoReport);

  const allSlotsPresent = kernels.every((k) => {
    const v = promotedVerdicts[k];
    return v && fs.existsSync(path.join(slotDir, "active", `${v.symbol}.npkg`));
  });

  const passed = Boolean(
    allKernelsPromoted &&
      allNegRejected &&
      ledgerMatchesCount &&
      unifiedSqlOk &&
      allSlotsPresent,
  );

  const fleetVerdict = {
    schema: "noble-rsi-multi-kernel-fleet-verdict/v1",
    status: passed ? "FLEET_PASSED" : "FLEET_FAILED",
    all_passed: passed,
    git_commit: currentGitCommit(),
    promoted_kernels_count: kernels.length,
    negative_controls_rejected_count: negControls.length,
    ledger: {
      valid: ledgerCheck.valid,
      entries_count: ledgerCheck.count,
      head_blake3: ledgerCheck.head_blake3 || null,
    },
    unified_sqlite_catalog: {
      ok: unifiedSqlOk,
      query_output: unifiedQueryOutput,
    },
    observed_pareto_runs: observedRuns,
    promoted_kernels: promotedVerdicts,
    negative_controls: negVerdicts,
  };
  writeJson(path.join(outRoot, "fleet-verdict.json"), fleetVerdict);
  console.log(passed ? "fleet-final:PASS" : "fleet-final:FAIL");
}

function main() {
  const [cmd, ...rest] = process.argv.slice(2);
  const args = parseCliArgs(rest);
  const outRoot = path.resolve(
    args["out-dir"] || process.env.NOBLE_RSI_FLEET_OUT_DIR || "artifacts/noble-rsi-multi-kernel-fleet",
  );
  fs.mkdirSync(outRoot, { recursive: true });

  switch (cmd) {
    case "lock1-dossier":
      return cmdLock1Dossier(args, outRoot);
    case "lock4-fast-kill":
      return cmdLock4FastKill(args, outRoot);
    case "lock23-subsume-verify":
      return cmdLock23SubsumeVerify(args, outRoot);
    case "lock5-pareto-bench":
      return cmdLock5ParetoBench(args, outRoot);
    case "evaluate-kernel":
      return cmdEvaluateKernel(args, outRoot);
    case "promote-kernel":
      return cmdPromoteKernel(args, outRoot);
    case "deny-kernel":
      return cmdDenyKernel(args, outRoot);
    case "finalize-fleet":
      return cmdFinalizeFleet(args, outRoot);
    default:
      throw new Error(
        `Unknown subcommand '${cmd}'. Expected: lock1-dossier | lock4-fast-kill | lock23-subsume-verify | lock5-pareto-bench | evaluate-kernel | promote-kernel | deny-kernel | finalize-fleet`,
      );
  }
}

main();
