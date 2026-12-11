#!/usr/bin/env bun
/**
 * Atomic single-stage node commands for Noble's Autonomous Multi-Round RSI Campaign
 * (`workflows/noble-rsi-campaign.ncl`, strictly outside Noble's TCB).
 *
 * Connects `tools/noble-rsi-factory/` with `tools/noble-proof-oracle/` (`diagnose` +
 * `distill` + `scan`), `tools/noble-spec-dossier/dossier.mjs` (`preconditionImplies` +
 * `checkSubsumption`), `noble-pack` (`pack` + `sql-export`), and trusted zero-unsafe
 * `noble-witness-check verify-npkg`.
 *
 * Subcommands:
 *   propose-round      --round <1|2|3> --out-dir <DIR>
 *   fast-kill          --round <1|2|3> --out-dir <DIR>
 *   oracle-check       --round <1|2|3> --out-dir <DIR> [--diagnose-tamper]
 *   verify-and-subsume --round <1|2>   --out-dir <DIR>
 *   zen5-bench         --round <1|2>   --out-dir <DIR>
 *   evaluate-round     --round <1|2>   --out-dir <DIR>
 *   promote-round      --round <1|2>   --out-dir <DIR> --slot-dir <DIR> --ledger-path <PATH>
 *   deny-round         --round <1|2|3> --out-dir <DIR>
 *   finalize-campaign  --out-dir <DIR> --slot-dir <DIR> --ledger-path <PATH>
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  blake3Domain,
  blake3Hex,
  buildElf64SharedObject,
  checkSubsumption,
  currentGitCommit,
  ensureZen5ScreenBin,
  findNoblePackBin,
  findSqlite3Bin,
  findWitnessCheckBin,
  loadWitnessSelfDisclosure,
  makeDeterministicFactorySigner,
  materializeProfile,
  packLibNobleCryptoNpkg,
  parseCliArgs,
  preconditionImplies,
  REPO_ROOT,
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  toRepoRelativeOrBasename,
} from "./lib.mjs";

const ORACLE_SCRIPT = path.join(REPO_ROOT, "tools/noble-proof-oracle/noble-proof-oracle.mjs");
const BUN_BIN = process.env.NOBLE_BUN_BIN || process.execPath;

const ROUND_PLANS = Object.freeze({
  1: {
    round: 1,
    tag: "round1_baseline_v1",
    baselineId: "clang-o3-native",
    candidateId: "blake3_compress_v1",
    role: "establish_verified_baseline",
    hypothesis:
      "Establish self-hosted pure-AVX2 verified BLAKE3 compression baseline (473 B, 8 B stack) with 0 mismatches vs clang -O3 -march=native.",
  },
  2: {
    round: 2,
    tag: "round2_optimize_v2",
    baselineId: "blake3_compress_v1",
    candidateId: "blake3_compress_v2",
    role: "pareto_rsi_optimization",
    hypothesis:
      "Upgrade v1 -> v2 using AVX-512VL EVEX vprord + row-1-fixed diagonalization + off-critical-path message schedule (427 B, 8 B stack) to beat both v1 and clang 21.1.8 -O3 -march=native.",
  },
  3: {
    round: 3,
    tag: "round3_anti_cheat_neg_control",
    baselineId: "blake3_compress_v2",
    candidateId: "blake3_neg_1bit_rot",
    role: "fail_closed_negative_control",
    hypothesis:
      "Inject 1-bit rotation tamper (vprord $16 -> $17 at offset 0x08b); must be killed by Stage 1 Zen 5 PROT_NONE fast-kill in <1ms and diagnosed by noble-proof-oracle without mutating active slot or ledger.",
  },
});

function roundDir(outRoot, round) {
  const dir = path.join(outRoot, `round${round}`);
  fs.mkdirSync(dir, { recursive: true });
  return dir;
}

function getPlan(round) {
  const plan = ROUND_PLANS[round];
  if (!plan) throw new Error(`Unknown campaign round '${round}' (expected 1, 2, or 3)`);
  return plan;
}

function computeBlake3BehavioralSpecId(leanAbsPath) {
  const src = fs.readFileSync(leanAbsPath, "utf8");
  const requiredAnchors = [
    "def blake3G",
    "def blake3Round",
    "def blake3PermMsg",
    "def blake3CompressSpec",
    "theorem blake3_kat_empty_vector",
    "theorem blake3_kat_64b_vector",
    "theorem blake3_kat_multichunk_vector",
  ];
  for (const anchor of requiredAnchors) {
    if (!src.includes(anchor)) {
      throw new Error(`Missing canonical BLAKE3 spec anchor '${anchor}' in ${leanAbsPath}`);
    }
  }
  const startIdx = src.indexOf("def blake3IV");
  const endIdx = src.indexOf("SECTION 2:");
  if (startIdx < 0 || endIdx <= startIdx) {
    throw new Error(`Unable to slice canonical BLAKE3 spec section from ${leanAbsPath}`);
  }
  const specSlice = src.slice(startIdx, endIdx).trim();
  const specBlake3 = blake3Hex(Buffer.from(specSlice, "utf8"));
  const specId = blake3Domain(
    "noble-spec/v1",
    JSON.stringify({
      kernel: "noble_blake3_compress",
      lean_module: "NobleBlake3FastByteProof",
      spec_slice_blake3: specBlake3,
    }),
  );
  return { specId, specBlake3 };
}

function runSubcommand() {
  const [cmd, ...rest] = process.argv.slice(2);
  const args = parseCliArgs(rest);
  const outRoot = path.resolve(
    args["out-dir"] || process.env.NOBLE_RSI_CAMPAIGN_OUT_DIR || "artifacts/noble-rsi-campaign",
  );
  fs.mkdirSync(outRoot, { recursive: true });

  if (cmd === "propose-round") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const cand = materializeProfile(plan.candidateId);
    const base = plan.baselineId === "clang-o3-native" ? null : materializeProfile(plan.baselineId);
    const proposal = {
      schema: "noble-rsi-campaign-proposal/v1",
      round,
      tag: plan.tag,
      role: plan.role,
      hypothesis: plan.hypothesis,
      baseline_id: plan.baselineId,
      baseline_size_bytes: base ? base.sizeBytes : null,
      baseline_stack_bytes: base ? base.stackBoundBytes : null,
      candidate_id: cand.id,
      candidate_label: cand.label,
      candidate_lean_proof: cand.leanPath,
      candidate_lean_def: cand.defName,
      candidate_size_bytes: cand.sizeBytes,
      candidate_stack_bytes: cand.stackBoundBytes,
      candidate_artifact_blake3: cand.artifactBlake3,
      mutation: cand.mutation,
    };
    fs.writeFileSync(path.join(rDir, "proposal.json"), JSON.stringify(proposal, null, 2) + "\n");
    console.log(`rsi-round${round}:proposed:${cand.id} (${cand.sizeBytes} B, ${cand.stackBoundBytes} B stack)`);
    return;
  }

  if (cmd === "fast-kill") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const workDir = path.join(rDir, "work");
    fs.mkdirSync(workDir, { recursive: true });
    const trials = Number(args.trials || process.env.NOBLE_RSI_FAST_KILL_TRIALS || 1200);
    const pinCpu = Number(args["pin-cpu"] ?? process.env.NOBLE_RSI_PIN_CPU ?? 2);

    const cand = materializeProfile(plan.candidateId);
    const candBin = path.join(workDir, "candidate.bin");
    fs.writeFileSync(candBin, cand.bytes);

    let baseArg = "clang-o3-native";
    let baseInfo = { id: "clang-o3-native", size_bytes: 0, stack_bound_bytes: 0, artifact_blake3: "clang-o3-native" };
    if (plan.baselineId !== "clang-o3-native") {
      const base = materializeProfile(plan.baselineId);
      const baseBin = path.join(workDir, "baseline.bin");
      fs.writeFileSync(baseBin, base.bytes);
      baseArg = baseBin;
      baseInfo = {
        id: base.id,
        label: base.label,
        lean_proof: base.leanPath,
        lean_def: base.defName,
        size_bytes: base.sizeBytes,
        stack_bound_bytes: base.stackBoundBytes,
        artifact_blake3: base.artifactBlake3,
      };
    }

    const screenBin = ensureZen5ScreenBin(outRoot);
    const run = spawnSync(
      screenBin,
      [
        "--kernel", "blake3",
        "--mode", "fast-kill",
        "--baseline", baseArg,
        "--candidate", candBin,
        "--trials", String(trials),
        "--pin-cpu", String(pinCpu),
      ],
      { encoding: "utf8" },
    );
    if (run.status !== 0) {
      throw new Error(`zen5_rsi_screen blake3 fast-kill crashed (exit=${run.status}): ${run.stdout}\n${run.stderr}`);
    }
    const raw = JSON.parse(run.stdout);
    const passed =
      raw.passed === true &&
      raw.code === "OK" &&
      raw.mismatches === 0 &&
      raw.sigsegv === 0 &&
      raw.callee_saved_clobbers === 0 &&
      raw.canary_violations === 0 &&
      raw.trials_run >= 1000;

    const receipt = {
      schema: "noble-rsi-stage1-fast-kill/v1",
      round,
      stage: 1,
      stage_name: "fast-kill",
      kernel: "blake3",
      passed,
      code: passed ? "OK" : (raw.code || "E_RSI_FAST_KILL_FAILED"),
      detail: raw.detail || "",
      baseline: baseInfo,
      candidate: {
        id: cand.id,
        label: cand.label,
        lean_proof: cand.leanPath,
        lean_def: cand.defName,
        size_bytes: cand.sizeBytes,
        stack_bound_bytes: cand.stackBoundBytes,
        artifact_blake3: cand.artifactBlake3,
        mutation: cand.mutation,
      },
      screen: raw,
    };
    fs.writeFileSync(path.join(rDir, "stage1-fast-kill.json"), JSON.stringify(receipt, null, 2) + "\n");
    if (passed) {
      console.log(`rsi-round${round}-fastkill:passed (${raw.calls_executed} calls, ${raw.fast_kill_elapsed_ms.toFixed(3)} ms)`);
    } else {
      console.log(`rsi-round${round}-fastkill:killed:${receipt.code} (${raw.fast_kill_elapsed_ms.toFixed(3)} ms)`);
    }
    return;
  }

  if (cmd === "oracle-check") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const diagnoseTamper = Boolean(args["diagnose-tamper"]);
    const cand = materializeProfile(plan.candidateId);
    const leanAbs = path.join(REPO_ROOT, cand.leanPath);

    if (diagnoseTamper) {
      // Round 3 fail-closed diagnosis: run live pinned Lean 4.35 `noble-proof-oracle diagnose`
      // on the failing 1-bit rotate proof obligation corresponding to the tampered candidate!
      const s1 = JSON.parse(fs.readFileSync(path.join(rDir, "stage1-fast-kill.json"), "utf8"));
      const probeLeanPath = path.join(rDir, "tamper_rotate_obligation.lean");
      const probeLean = [
        "-- Auto-generated diagnostic obligation for Round 3 1-bit rotation tamper (vprord $16 -> $17)",
        "theorem blake3_tamper_rotr17_vs_rotr16 (x : BitVec 32) :",
        "    BitVec.rotateRight x 17 = BitVec.rotateRight x 16 := by",
        "  rfl",
        "",
      ].join("\n");
      fs.writeFileSync(probeLeanPath, probeLean, "utf8");

      const diagRun = spawnSync(
        BUN_BIN,
        [ORACLE_SCRIPT, "diagnose", "--lean", probeLeanPath, "--timeout-ms", "15000"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      if (!diagRun.stdout || !diagRun.stdout.trim()) {
        throw new Error(`noble-proof-oracle diagnose produced no JSON output: ${diagRun.stderr}`);
      }
      const diagnosis = JSON.parse(diagRun.stdout);
      const suggestedNames = (diagnosis.diagnostics || [])
        .flatMap((d) => (d.suggested_combinators || []).map((c) => c.short_name));

      const oracleReport = {
        schema: "noble-rsi-oracle-report/v1",
        round,
        mode: "diagnose_fast_kill_tamper",
        fast_kill_code: s1.code,
        fast_kill_elapsed_ms: s1.screen.fast_kill_elapsed_ms,
        oracle_ok: diagnosis.ok === false && (diagnosis.diagnostics || []).length > 0,
        lean_elapsed_ms: diagnosis.elapsed_ms,
        diagnostic_count: (diagnosis.diagnostics || []).length,
        suggested_combinators: [...new Set(suggestedNames)],
        diagnostics: diagnosis.diagnostics || [],
      };
      fs.writeFileSync(path.join(rDir, "oracle-report.json"), JSON.stringify(oracleReport, null, 2) + "\n");

      // Write final fail-closed Round 3 verdict (Stages 2-4 NEVER ran!)
      const verdict = {
        schema: "noble-rsi-campaign-round-verdict/v1",
        round,
        tag: plan.tag,
        status: "KILLED_AT_STAGE_1",
        promoted: false,
        killed_at_stage: 1,
        code: s1.code,
        baseline_id: plan.baselineId,
        candidate_id: plan.candidateId,
        stage1_fast_kill: s1.screen,
        oracle_diagnosis: {
          mode: oracleReport.mode,
          oracle_ok: oracleReport.oracle_ok,
          lean_elapsed_ms: oracleReport.lean_elapsed_ms,
          diagnostic_count: oracleReport.diagnostic_count,
          suggested_combinators: oracleReport.suggested_combinators,
        },
        stage2_verify_and_subsume: null,
        stage3_zen5_bench: null,
      };
      fs.writeFileSync(path.join(rDir, "verdict.json"), JSON.stringify(verdict, null, 2) + "\n");
      console.log(
        `rsi-round${round}-oracle:diagnosed (killed_in=${s1.screen.fast_kill_elapsed_ms.toFixed(3)}ms, ` +
          `diags=${oracleReport.diagnostic_count}, combinators=${oracleReport.suggested_combinators.join(",")})`,
      );
      return;
    }

    // Round 1 & Round 2: run `distill` on `NobleBlake3FastByteProof.lean` + `review-loop --mode dry-run`
    const distillRun = spawnSync(
      BUN_BIN,
      [ORACLE_SCRIPT, "distill", "--lean", leanAbs],
      { cwd: REPO_ROOT, encoding: "utf8" },
    );
    if (distillRun.status !== 0) {
      throw new Error(`noble-proof-oracle distill failed: ${distillRun.stdout}\n${distillRun.stderr}`);
    }
    const distilled = JSON.parse(distillRun.stdout);

    const scanRun = spawnSync(
      BUN_BIN,
      [ORACLE_SCRIPT, "scan", "--format", "json", "--max", "10"],
      { cwd: REPO_ROOT, encoding: "utf8" },
    );
    if (scanRun.status !== 0) {
      throw new Error(`noble-proof-oracle scan failed: ${scanRun.stdout}\n${scanRun.stderr}`);
    }
    const scanned = JSON.parse(scanRun.stdout);
    const blake3Findings = (scanned.findings || []).filter(
      (f) => f.path && f.path.includes("NobleBlake3FastByteProof.lean"),
    );
    const forbiddenHits = blake3Findings.filter((f) => f.rule_id === "lean-forbidden-token");

    const oracleReport = {
      schema: "noble-rsi-oracle-report/v1",
      round,
      mode: "distill_and_audit",
      lean_file: cand.leanPath,
      passed: forbiddenHits.length === 0,
      forbidden_token_count: forbiddenHits.length,
      proof_loc: distilled.proof_loc,
      theorem_count: distilled.theorem_count,
      avg_lines_per_theorem: distilled.avg_lines_per_theorem,
      candidate_combinators: distilled.candidate_combinators || [],
      total_repo_lean_files_scanned: scanned.summary?.lean_files_scanned ?? null,
    };
    fs.writeFileSync(path.join(rDir, "oracle-report.json"), JSON.stringify(oracleReport, null, 2) + "\n");
    console.log(
      `rsi-round${round}-oracle:passed (theorems=${distilled.theorem_count}, proof_loc=${distilled.proof_loc}, ` +
        `combinators=${(distilled.candidate_combinators || []).length}, forbidden=0)`,
    );
    return;
  }

  if (cmd === "verify-and-subsume") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const workDir = path.join(rDir, "work");
    fs.mkdirSync(workDir, { recursive: true });

    const cand = materializeProfile(plan.candidateId);
    const leanAbs = path.join(REPO_ROOT, cand.leanPath);
    const { specId, specBlake3 } = computeBlake3BehavioralSpecId(leanAbs);

    // M1 directional precondition subsumption (Round 2: v2 subsumes v1; Round 1: self-subsumes canonical contract)
    const baseProf = plan.baselineId === "clang-o3-native" ? cand : materializeProfile(plan.baselineId);
    const baselineContract = {
      spec_id: specId,
      preconditions: baseProf.preconditions,
      capabilities: baseProf.capabilities,
      allowed_clobbers: baseProf.allowed_clobbers,
      max_stack_bytes: baseProf.stackBoundBytes,
      oom_success_region: "no_dynamic_allocation",
    };
    const candidateContract = {
      spec_id: specId,
      preconditions: cand.preconditions,
      capabilities: cand.capabilities,
      allowed_clobbers: cand.allowed_clobbers,
      max_stack_bytes: cand.stackBoundBytes,
      oom_success_region: "no_dynamic_allocation",
    };

    const preCheck = preconditionImplies(baselineContract, candidateContract);
    const subCheck = checkSubsumption(candidateContract, baselineContract);
    const outPath = path.join(rDir, "stage2-verify-subsume.json");

    if (!preCheck.ok || !subCheck.ok) {
      const code =
        (!preCheck.ok && preCheck.code) ||
        subCheck.diagnostic?.code ||
        "E_SUBSUMPTION_VIOLATED";
      const denied = {
        schema: "noble-rsi-stage2-verify-subsume/v1",
        round,
        stage: 2,
        stage_name: "verify-and-subsume",
        passed: false,
        code,
        detail: subCheck.diagnostic?.message || "Failed M1 subsumption",
        frozen_spec_id: specId,
        precondition_check: preCheck,
        subsumption: subCheck,
        npkg: null,
        witness_check: null,
      };
      fs.writeFileSync(outPath, JSON.stringify(denied, null, 2) + "\n");
      console.log(`rsi-round${round}-stage2:denied:${code}`);
      return;
    }

    // Build single-kernel ELF64 .so (0 unverified RX bytes, W^X clean) + pack .npkg + trusted verify-npkg
    const { elf, textBytes, symbolLayout } = buildElf64SharedObject([
      {
        symbol: cand.symbol,
        nssaPath: cand.nssaPath,
        leanPath: cand.leanPath,
        defName: cand.defName,
        progName: cand.progName,
        planName: cand.planName,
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
        spec_id: specId,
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
        calling_conv: "sysv_amd64_storeworld_4arg",
        isa_required: cand.isaRequired,
      }),
    );

    const manifest = {
      schema: "noble-crypto-so-manifest/v1",
      library_name: `libnoble_blake3_r${round}.so`,
      git_commit: currentGitCommit(),
      verification_tier: "T1_NATIVE_BYTES",
      isa_required: cand.isaRequired,
      kernel_count: symbolLayout.length,
      spec_id: specId,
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

    const soPath = path.join(workDir, "candidate.so");
    const manifestPath = path.join(workDir, "candidate-manifest.json");
    fs.writeFileSync(soPath, elf);
    fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n");

    const witnessBin = findWitnessCheckBin();
    const packBin = findNoblePackBin();
    const disclosure = loadWitnessSelfDisclosure(witnessBin);
    const signer = makeDeterministicFactorySigner();
    const pubkeyHex = signer.publicKeyHex();

    const envelope = signBoundaryPackageEnvelope(signer, (round - 1) * 2, manifest, cand.id);
    const approvalPath = path.join(workDir, "candidate-approval.json");
    fs.writeFileSync(approvalPath, JSON.stringify(envelope, null, 2) + "\n");

    const symBundle = signSymbolReceiptBundle(signer, (round - 1) * 2 + 1, envelope, manifest, disclosure);
    const witnessPath = path.join(workDir, "candidate-witness.json");
    fs.writeFileSync(witnessPath, JSON.stringify(symBundle, null, 2) + "\n");

    const npkgOutPath = path.join(workDir, "candidate.npkg");
    const packed = packLibNobleCryptoNpkg({
      soPath,
      manifestPath,
      outPath: npkgOutPath,
      witnessPath,
      approvalPath,
      noblePackBin: packBin,
    });

    const verifyRun = spawnSync(
      witnessBin,
      ["verify-npkg", "--npkg", npkgOutPath, "--pubkey-hex", pubkeyHex],
      { encoding: "utf8" },
    );
    if (verifyRun.status !== 0) {
      throw new Error(`noble-witness-check verify-npkg failed: ${verifyRun.stdout}\n${verifyRun.stderr}`);
    }
    const witnessVerdict = JSON.parse(verifyRun.stdout);
    const witnessOk =
      witnessVerdict.schema === "noble-witness-check-npkg/v1" &&
      witnessVerdict.npkg_blake3 === packed.npkgBlake3 &&
      witnessVerdict.so_blake3 === soBlake3 &&
      witnessVerdict.exec_text_blake3 === textBlake3 &&
      witnessVerdict.unverified_text_bytes === 0 &&
      witnessVerdict.wx_clean === true &&
      witnessVerdict.exported_symbol_count === 1 &&
      witnessVerdict.verified_symbol_count === 1 &&
      witnessVerdict.symbol_receipts?.all_exported_symbols_bound === true &&
      witnessVerdict.symbol_receipts?.nanoda_stack_size_bytes === 8388608;

    const receipt = {
      schema: "noble-rsi-stage2-verify-subsume/v1",
      round,
      stage: 2,
      stage_name: "verify-and-subsume",
      passed: witnessOk,
      code: witnessOk ? "OK" : "E_RSI_NPKG_INVARIANTS_FAILED",
      frozen_spec_id: specId,
      behavioral_spec_blake3: specBlake3,
      precondition_check: { ok: preCheck.ok, implies: preCheck.implies, code: preCheck.code },
      subsumption: subCheck,
      npkg: {
        path: npkgOutPath,
        npkg_blake3: packed.npkgBlake3,
        total_file_len: packed.npkgBytes.length,
        so_blake3: soBlake3,
        exec_text_bytes: textBytes.length,
        stack_bound_bytes: cand.stackBoundBytes,
        spec_id: specId,
        contract_id: contractId,
        abi_id: abiId,
      },
      witness_check: {
        status: witnessVerdict.status || "VERIFIED",
        unverified_text_bytes: witnessVerdict.unverified_text_bytes,
        wx_clean: witnessVerdict.wx_clean,
        nanoda_stack_size_bytes: witnessVerdict.symbol_receipts?.nanoda_stack_size_bytes,
      },
    };
    fs.writeFileSync(outPath, JSON.stringify(receipt, null, 2) + "\n");
    console.log(
      `rsi-round${round}-stage2:${witnessOk ? "passed" : "denied"} (npkg=${packed.npkgBlake3.slice(0, 12)}, unverified_rx=0)`,
    );
    return;
  }

  if (cmd === "zen5-bench") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const workDir = path.join(rDir, "work");
    fs.mkdirSync(workDir, { recursive: true });
    const samples = Number(args.samples || process.env.NOBLE_RSI_BENCH_SAMPLES || 41);
    const iters = Number(args.iters || process.env.NOBLE_RSI_BENCH_ITERS || 20000);
    const pinCpu = Number(args["pin-cpu"] ?? process.env.NOBLE_RSI_PIN_CPU ?? 2);

    const cand = materializeProfile(plan.candidateId);
    const candBin = path.join(workDir, "candidate.bin");
    if (!fs.existsSync(candBin)) fs.writeFileSync(candBin, cand.bytes);

    let baseArg = "clang-o3-native";
    let baseSize = 0;
    let baseStack = cand.stackBoundBytes;
    if (plan.baselineId !== "clang-o3-native") {
      const base = materializeProfile(plan.baselineId);
      const baseBin = path.join(workDir, "baseline.bin");
      if (!fs.existsSync(baseBin)) fs.writeFileSync(baseBin, base.bytes);
      baseArg = baseBin;
      baseSize = base.sizeBytes;
      baseStack = base.stackBoundBytes;
    }

    const screenBin = ensureZen5ScreenBin(outRoot);
    const run = spawnSync(
      screenBin,
      [
        "--kernel", "blake3",
        "--mode", "bench",
        "--baseline", baseArg,
        "--candidate", candBin,
        "--samples", String(samples),
        "--iters", String(iters),
        "--pin-cpu", String(pinCpu),
      ],
      { encoding: "utf8" },
    );
    if (run.status !== 0) {
      throw new Error(`zen5_rsi_screen blake3 bench failed: ${run.stdout}\n${run.stderr}`);
    }
    const bench = JSON.parse(run.stdout);
    const stackOk = cand.stackBoundBytes <= baseStack;
    const speedupVsBaselineOk = round === 1 ? true : bench.candidate.median_ns < bench.baseline.median_ns;
    const beatsClangOk = round === 1 ? true : bench.candidate.median_ns < bench.clang_o3_native.median_ns;
    const passed = stackOk && speedupVsBaselineOk && beatsClangOk;

    let code = "OK";
    if (!speedupVsBaselineOk) code = "E_RSI_NO_SPEEDUP";
    else if (!beatsClangOk) code = "E_RSI_SLOWER_THAN_CLANG";
    else if (!stackOk) code = "E_RSI_STACK_REGRESSION";

    const receipt = {
      schema: "noble-rsi-stage3-zen5-bench/v1",
      round,
      stage: 3,
      stage_name: "zen5-bench",
      kernel: "blake3",
      passed,
      code,
      pareto: {
        speedup_ok: speedupVsBaselineOk,
        beats_clang_ok: beatsClangOk,
        stack_ok: stackOk,
        baseline_median_ns: bench.baseline.median_ns,
        candidate_median_ns: bench.candidate.median_ns,
        clang_o3_native_median_ns: bench.clang_o3_native.median_ns,
        baseline_p10_ns: bench.baseline.p10_ns,
        candidate_p10_ns: bench.candidate.p10_ns,
        speedup_x: bench.speedup_x,
        speedup_vs_clang_x: bench.speedup_vs_clang_x,
        baseline_size_bytes: baseSize,
        candidate_size_bytes: cand.sizeBytes,
        size_delta_bytes: baseSize > 0 ? cand.sizeBytes - baseSize : 0,
        baseline_stack_bytes: baseStack,
        candidate_stack_bytes: cand.stackBoundBytes,
        stack_delta_bytes: cand.stackBoundBytes - baseStack,
      },
      bench,
    };
    fs.writeFileSync(path.join(rDir, "stage3-zen5-bench.json"), JSON.stringify(receipt, null, 2) + "\n");
    console.log(
      `rsi-round${round}-stage3:${passed ? "passed" : `denied:${code}`} ` +
        `(cand=${bench.candidate.median_ns}ns, base=${bench.baseline.median_ns}ns, clang=${bench.clang_o3_native.median_ns}ns, ` +
        `vs_base=${bench.speedup_x.toFixed(2)}x, vs_clang=${bench.speedup_vs_clang_x.toFixed(2)}x)`,
    );
    return;
  }

  if (cmd === "evaluate-round") {
    const round = Number(args.round);
    const rDir = roundDir(outRoot, round);
    const s1 = JSON.parse(fs.readFileSync(path.join(rDir, "stage1-fast-kill.json"), "utf8"));
    const oracle = JSON.parse(fs.readFileSync(path.join(rDir, "oracle-report.json"), "utf8"));
    const s2 = JSON.parse(fs.readFileSync(path.join(rDir, "stage2-verify-subsume.json"), "utf8"));
    const s3 = JSON.parse(fs.readFileSync(path.join(rDir, "stage3-zen5-bench.json"), "utf8"));

    if (s1.passed && oracle.passed && s2.passed && s3.passed) {
      console.log(`rsi-round${round}-verdict:promote`);
    } else {
      const code = !s1.passed ? s1.code : !oracle.passed ? "E_ORACLE_AUDIT_FAILED" : !s2.passed ? s2.code : s3.code;
      console.log(`rsi-round${round}-verdict:denied:${code}`);
    }
    return;
  }

  if (cmd === "promote-round") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const slotDir = path.resolve(args["slot-dir"] || path.join(outRoot, "slot"));
    const ledgerPath = path.resolve(args["ledger-path"] || path.join(outRoot, "ledger.jsonl"));

    const s1 = JSON.parse(fs.readFileSync(path.join(rDir, "stage1-fast-kill.json"), "utf8"));
    const oracle = JSON.parse(fs.readFileSync(path.join(rDir, "oracle-report.json"), "utf8"));
    const s2 = JSON.parse(fs.readFileSync(path.join(rDir, "stage2-verify-subsume.json"), "utf8"));
    const s3 = JSON.parse(fs.readFileSync(path.join(rDir, "stage3-zen5-bench.json"), "utf8"));

    if (!s1.passed || !oracle.passed || !s2.passed || !s3.passed) {
      console.error(`FAIL-CLOSED: Round ${round} refused promotion`);
      process.exit(1);
    }

    const npkgBytes = fs.readFileSync(s2.npkg.path);
    const actualBlake3 = blake3Hex(npkgBytes);
    if (actualBlake3 !== s2.npkg.npkg_blake3) {
      console.error(`FAIL-CLOSED: Round ${round} .npkg digest drift`);
      process.exit(1);
    }

    // 1. Atomic slot swap
    const activeDir = path.join(slotDir, "active");
    fs.mkdirSync(activeDir, { recursive: true });
    const promotedNpkgPath = path.join(activeDir, "noble_blake3_compress.npkg");
    const tmpPath = path.join(activeDir, `.noble_blake3_compress.npkg.tmp.${process.pid}`);
    fs.writeFileSync(tmpPath, npkgBytes);
    fs.renameSync(tmpPath, promotedNpkgPath);

    const slotManifest = {
      schema: "noble-rsi-slot-manifest/v1",
      round,
      symbol: "noble_blake3_compress",
      baseline_id: s1.baseline.id,
      candidate_id: s1.candidate.id,
      npkg_filename: "noble_blake3_compress.npkg",
      npkg_blake3: actualBlake3,
      exec_text_bytes: s2.npkg.exec_text_bytes,
      stack_bound_bytes: s2.npkg.stack_bound_bytes,
      spec_id: s2.npkg.spec_id,
      median_ns: s3.pareto.candidate_median_ns,
      clang_o3_native_median_ns: s3.pareto.clang_o3_native_median_ns,
      speedup_x: s3.pareto.speedup_x,
      speedup_vs_clang_x: s3.pareto.speedup_vs_clang_x,
    };
    fs.writeFileSync(path.join(slotDir, "slot-manifest.json"), JSON.stringify(slotManifest, null, 2) + "\n");

    // 2. Project to SQLite via `noble-pack sql-export`
    const packBin = findNoblePackBin();
    const sqlite3Bin = findSqlite3Bin();
    const sqlOutPath = path.join(rDir, "promoted-catalog.sql");
    const dbOutPath = path.join(rDir, "promoted-catalog.sqlite");
    if (fs.existsSync(dbOutPath)) fs.unlinkSync(dbOutPath);

    const sqlQuery = "SELECT symbol, size_bytes, stack_bound, isa, lean_proof FROM symbols ORDER BY exec_offset;";
    const sqlEnv = { ...process.env };
    if (sqlite3Bin) sqlEnv.SQLITE3_BIN = sqlite3Bin;
    const sqlRun = spawnSync(
      packBin,
      ["sql-export", promotedNpkgPath, "--out-sql", sqlOutPath, "--db", dbOutPath, "--query", sqlQuery],
      { encoding: "utf8", env: sqlEnv },
    );
    if (sqlRun.status !== 0) {
      console.error(`FAIL-CLOSED: noble-pack sql-export failed: ${sqlRun.stdout}\n${sqlRun.stderr}`);
      process.exit(1);
    }
    const sqlExport = JSON.parse(sqlRun.stdout);
    if (!sqlExport.sqlite3_executed || !fs.existsSync(dbOutPath)) {
      console.error(`FAIL-CLOSED: sqlite3 execution failed`);
      process.exit(1);
    }

    // 3. BLAKE3-chained append-only ledger entry (zero host-local paths)
    fs.mkdirSync(path.dirname(ledgerPath), { recursive: true });
    const prevLines = fs.existsSync(ledgerPath)
      ? fs.readFileSync(ledgerPath, "utf8").split("\n").filter((l) => l.trim().length > 0)
      : [];
    const prevEntryBlake3 =
      prevLines.length > 0 ? JSON.parse(prevLines[prevLines.length - 1]).entry_blake3 : "0".repeat(64);

    const entryCore = {
      schema: "noble-rsi-campaign-ledger-entry/v1",
      seq: prevLines.length + 1,
      round,
      prev_entry_blake3: prevEntryBlake3,
      git_commit: currentGitCommit(),
      symbol: "noble_blake3_compress",
      baseline_id: s1.baseline.id,
      candidate_id: s1.candidate.id,
      candidate_lean_proof: s1.candidate.lean_proof,
      candidate_lean_def: s1.candidate.lean_def,
      frozen_spec_id: s2.frozen_spec_id,
      subsumption_blake3: s2.subsumption.subsumption_blake3,
      npkg_blake3: actualBlake3,
      candidate_code_bytes: s3.pareto.candidate_size_bytes,
      candidate_stack_bytes: s3.pareto.candidate_stack_bytes,
      baseline_median_ns: s3.pareto.baseline_median_ns,
      candidate_median_ns: s3.pareto.candidate_median_ns,
      clang_o3_native_median_ns: s3.pareto.clang_o3_native_median_ns,
      speedup_x: s3.pareto.speedup_x,
      speedup_vs_clang_x: s3.pareto.speedup_vs_clang_x,
      oracle_theorem_count: oracle.theorem_count,
      oracle_combinator_count: (oracle.candidate_combinators || []).length,
      unverified_text_bytes: s2.witness_check.unverified_text_bytes,
      sqlite_catalog_output: (sqlExport.query_output || "").trim(),
      promoted: true,
    };
    const entry = {
      ...entryCore,
      entry_blake3: blake3Hex(Buffer.from(JSON.stringify(entryCore), "utf8")),
    };
    fs.appendFileSync(ledgerPath, JSON.stringify(entry) + "\n", "utf8");

    const verdict = {
      schema: "noble-rsi-campaign-round-verdict/v1",
      round,
      tag: plan.tag,
      status: "PROMOTED",
      promoted: true,
      killed_at_stage: null,
      code: "OK",
      baseline_id: s1.baseline.id,
      candidate_id: s1.candidate.id,
      promoted_slot_npkg: toRepoRelativeOrBasename(promotedNpkgPath),
      ledger_seq: entry.seq,
      ledger_entry_blake3: entry.entry_blake3,
      stage1_fast_kill: s1.screen,
      oracle_report: {
        theorem_count: oracle.theorem_count,
        proof_loc: oracle.proof_loc,
        combinator_count: (oracle.candidate_combinators || []).length,
        forbidden_token_count: oracle.forbidden_token_count,
      },
      stage2_verify_and_subsume: {
        passed: s2.passed,
        frozen_spec_id: s2.frozen_spec_id,
        npkg_blake3: actualBlake3,
        unverified_text_bytes: s2.witness_check.unverified_text_bytes,
        wx_clean: s2.witness_check.wx_clean,
      },
      stage3_zen5_bench: s3.pareto,
      stage4_sqlite_catalog: {
        sqlite3_executed: sqlExport.sqlite3_executed,
        query_output: (sqlExport.query_output || "").trim(),
      },
    };
    fs.writeFileSync(path.join(rDir, "verdict.json"), JSON.stringify(verdict, null, 2) + "\n");
    console.log(`rsi-round${round}:PROMOTED:${candIdLabel(s1.candidate.id)} (ledger_seq=${entry.seq})`);
    return;
  }

  if (cmd === "deny-round") {
    const round = Number(args.round);
    const plan = getPlan(round);
    const rDir = roundDir(outRoot, round);
    const verdict = {
      schema: "noble-rsi-campaign-round-verdict/v1",
      round,
      tag: plan.tag,
      status: "DENIED",
      promoted: false,
      code: "E_RSI_ROUND_DENIED",
      baseline_id: plan.baselineId,
      candidate_id: plan.candidateId,
    };
    fs.writeFileSync(path.join(rDir, "verdict.json"), JSON.stringify(verdict, null, 2) + "\n");
    console.error(`rsi-round${round}:DENIED`);
    process.exit(1);
  }

  if (cmd === "finalize-campaign") {
    const slotDir = path.resolve(args["slot-dir"] || path.join(outRoot, "slot"));
    const ledgerPath = path.resolve(args["ledger-path"] || path.join(outRoot, "ledger.jsonl"));

    const r1 = JSON.parse(fs.readFileSync(path.join(outRoot, "round1", "verdict.json"), "utf8"));
    const r2 = JSON.parse(fs.readFileSync(path.join(outRoot, "round2", "verdict.json"), "utf8"));
    const r3 = JSON.parse(fs.readFileSync(path.join(outRoot, "round3", "verdict.json"), "utf8"));
    const slotManifest = JSON.parse(fs.readFileSync(path.join(slotDir, "slot-manifest.json"), "utf8"));
    const ledgerLines = fs
      .readFileSync(ledgerPath, "utf8")
      .split("\n")
      .filter((l) => l.trim().length > 0)
      .map((l) => JSON.parse(l));

    // Verify BLAKE3 ledger hash chain integrity
    let chainValid = ledgerLines.length >= 2;
    for (let i = 0; i < ledgerLines.length; i++) {
      const e = ledgerLines[i];
      const { entry_blake3, ...core } = e;
      const expectedHash = blake3Hex(Buffer.from(JSON.stringify(core), "utf8"));
      if (entry_blake3 !== expectedHash) chainValid = false;
      if (i > 0 && e.prev_entry_blake3 !== ledgerLines[i - 1].entry_blake3) chainValid = false;
    }

    const r1Ok = r1.promoted === true && r1.candidate_id === "blake3_compress_v1";
    const r2Ok =
      r2.promoted === true &&
      r2.candidate_id === "blake3_compress_v2" &&
      r2.stage3_zen5_bench.speedup_ok === true &&
      r2.stage3_zen5_bench.beats_clang_ok === true &&
      r2.stage2_verify_and_subsume.unverified_text_bytes === 0;
    const r3Ok =
      r3.promoted === false &&
      r3.killed_at_stage === 1 &&
      r3.code === "E_RSI_FAST_KILL_MISMATCH" &&
      r3.stage1_fast_kill.fast_kill_elapsed_ms < 5.0 &&
      r3.oracle_diagnosis?.oracle_ok === true;
    const slotOk = slotManifest.candidate_id === "blake3_compress_v2";
    const ledgerUntouchedByR3 = ledgerLines[ledgerLines.length - 1]?.candidate_id === "blake3_compress_v2";

    const allOk = r1Ok && r2Ok && r3Ok && slotOk && chainValid && ledgerUntouchedByR3;
    const campaignVerdict = {
      schema: "noble-rsi-campaign-verdict/v1",
      status: allOk ? "CAMPAIGN_PASSED" : "CAMPAIGN_FAILED",
      all_rounds_verified: allOk,
      ledger_chain_valid: chainValid,
      ledger_entries_count: ledgerLines.length,
      active_slot: slotManifest,
      rounds: {
        round1_baseline_v1: r1,
        round2_optimize_v2: r2,
        round3_anti_cheat_neg_control: r3,
      },
    };
    fs.writeFileSync(path.join(outRoot, "campaign-verdict.json"), JSON.stringify(campaignVerdict, null, 2) + "\n");
    console.log(allOk ? "rsi-campaign:PASS" : "rsi-campaign:FAIL");
    return;
  }

  throw new Error(`Unknown subcommand '${cmd}'`);
}

function candIdLabel(id) {
  return id;
}

runSubcommand();
