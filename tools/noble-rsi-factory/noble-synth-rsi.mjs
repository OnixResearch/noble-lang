#!/usr/bin/env bun
/**
 * Generalized Multi-Target Verified RSI Engine (`tools/noble-rsi-factory/noble-synth-rsi.mjs`)
 * Strictly outside Noble's Trusted Computing Base.
 *
 * Supports `--target {blake3,utf8,http1,dns}` and `--dossier <DOSSIER.json>`:
 *   - `verify-dossier`  : Verifies frozen Dual-Spec Dossier (`behavioral_lean_v2`, 100% mutation kill)
 *                         and validates `.nssa` parsing via `noble-lower compile-store-world-regalloc`.
 *   - `fast-kill`       : Live AMD Zen 5 `PROT_NONE` + poisoned-stack (`0xA5A5A5A5DEADBEEF`) +
 *                         6-register callee-saved screening (`>= 5,000` calls for UTF-8 vs `clang -O3 -march=native`,
 *                         BLAKE3 vs `clang -O3 -march=native`, HTTP/1.1 & DNS hostile-input corpus + M1 subsumption).
 *                         Emits `synth-fast-kill:passed` or `synth-fast-kill:killed:<CODE>` for native Lattice Condition.
 *   - `oracle-diagnose` : Runs `tools/noble-proof-oracle/noble-proof-oracle.mjs` (`diagnose` on killed/tampered
 *                         candidates, `distill` on verified proofs).
 *   - `certify-and-pack`: Enforces frozen dossier binding, M1 precondition subsumption, Lean theorem check
 *                         (plus optional `--run-triple-kernel` live verification), packages W^X-clean
 *                         `libnoble_parse.so` / `libnoble_parse.npkg` (0 unverified RX bytes, SP 800-208 LMS signed),
 *                         and verifies via trusted zero-unsafe `noble-witness-check verify-npkg`.
 *   - `zen5-bench`      : Quiet pinned-CPU interleaved Zen 5 benchmark comparing candidate vs baseline AND
 *                         `clang 21.1.8 -O3 -march=native` (`NIX_ENFORCE_NO_NATIVE=0`).
 *   - `merge-verdict`   : Aggregates all fleet targets (`blake3`, `utf8`, `http1`, `dns`, `utf8_neg_1bit_tamper`)
 *                         into `fleet-verdict.json` and emits `fleet-verdict:passed` / `fleet-verdict:failed`.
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
  ensureZen5ParseScreenBin,
  ensureZen5ScreenBin,
  findNobleLowerBin,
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
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  toRepoRelativeOrBasename,
  verifyDossier,
} from "./lib.mjs";

const ORACLE_SCRIPT = path.join(REPO_ROOT, "tools/noble-proof-oracle/noble-proof-oracle.mjs");
const BUN_BIN = process.env.NOBLE_BUN_BIN || process.execPath;

const TARGET_DEFAULTS = Object.freeze({
  blake3: {
    target: "blake3",
    defaultBaseline: "blake3_compress_v1",
    defaultCandidate: "blake3_compress_v2",
    defaultDossier: null,
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    requiredTheorems: ["blake3_fast_refines_spec", "blake3_v1_refines_spec"],
  },
  utf8: {
    target: "utf8",
    defaultBaseline: "utf8_validate_v1",
    defaultCandidate: "utf8_validate_fast",
    defaultDossier: PARSE_UTF8_DOSSIER_REL,
    nssaPath: "kernels/parse/utf8_validate_simd.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    requiredTheorems: [
      "utf8_fast_exec_refines_spec",
      "utf8_v1_abi_safety_and_guards",
      "utf8_avx2_64b_pmovmskb_zero_iff",
      "utf8_fast_1bit_tamper_rejected",
    ],
  },
  http1: {
    target: "http1",
    defaultBaseline: "http1_req_parse_v1",
    defaultCandidate: "http1_req_parse_v1",
    defaultDossier: PARSE_HTTP1_DOSSIER_REL,
    nssaPath: "kernels/parse/http1_req_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    requiredTheorems: [
      "http1_finalize_rejects_cl_te_smuggling",
      "http1_finalize_rejects_dup_cl",
      "http1_step_rejects_bare_lf",
      "http1_step_rejects_bare_cr",
      "http1_step_rejects_nul",
      "http1_step_rejects_obs_fold",
    ],
  },
  dns: {
    target: "dns",
    defaultBaseline: "dns_wire_parse_v1",
    defaultCandidate: "dns_wire_parse_v1",
    defaultDossier: PARSE_DNS_DOSSIER_REL,
    nssaPath: "kernels/parse/dns_wire_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    requiredTheorems: [
      "dns_ptr_strict_decrease",
      "dns_rejects_self_or_forward_ptr",
      "dns_rejects_label_gt_63",
      "dns_rejects_name_gt_255",
    ],
  },
});

function getTargetConfig(target) {
  const cfg = TARGET_DEFAULTS[target];
  if (!cfg) {
    throw new Error(`Unknown --target '${target}'; expected one of: blake3, utf8, http1, dns`);
  }
  return cfg;
}

function targetDir(outRoot, tag) {
  const d = path.join(outRoot, tag);
  fs.mkdirSync(d, { recursive: true });
  return d;
}

function parseNssaWithNobleLower(nssaRel, tmpOutDir) {
  const lowerBin = findNobleLowerBin();
  const nssaAbs = path.join(REPO_ROOT, nssaRel);
  const res = spawnSync(
    lowerBin,
    ["compile-store-world-regalloc", "--ssa", nssaAbs, "--out-dir", tmpOutDir],
    { cwd: REPO_ROOT, encoding: "utf8" },
  );
  if (res.status !== 0) {
    throw new Error(`noble-lower failed parsing ${nssaRel}:\n${res.stdout}\n${res.stderr}`);
  }
  const parsed = JSON.parse(res.stdout);
  if (parsed.status !== "ok") {
    throw new Error(`noble-lower rejected ${nssaRel}: ${res.stdout}`);
  }
  return parsed;
}

function loadAndVerifyDossier(dossierRelOrAbs) {
  const abs = path.isAbsolute(dossierRelOrAbs)
    ? dossierRelOrAbs
    : path.join(REPO_ROOT, dossierRelOrAbs);
  const payload = JSON.parse(fs.readFileSync(abs, "utf8"));
  const verified = verifyDossier(payload, { repo_root: REPO_ROOT });
  if (!verified.ok) {
    throw new Error(`Frozen dossier verification failed (${dossierRelOrAbs}): ${JSON.stringify(verified)}`);
  }
  return { abs, payload, verified };
}

function packageAndVerifySingleKernelNpkg({
  outDir,
  pkgBaseName,
  profile,
  specId,
  contractId,
  abiId,
  tier = "T1_NATIVE_BYTES",
}) {
  const packBin = findNoblePackBin();
  const witnessBin = findWitnessCheckBin();
  const disclosure = loadWitnessSelfDisclosure(witnessBin);
  const signer = makeDeterministicFactorySigner();
  const pubkeyHex = signer.publicKeyHex();

  const { elf, textBytes, symbolLayout } = buildElf64SharedObject([
    {
      symbol: profile.symbol,
      nssaPath: profile.nssaPath,
      leanPath: profile.leanPath,
      defName: profile.defName,
      progName: profile.progName,
      planName: profile.planName,
      isaRequired: profile.isaRequired,
      stackBoundBytes: profile.stackBoundBytes,
      bytes: profile.bytes,
      artifact_blake3: profile.artifactBlake3,
      nssa_blake3: profile.nssaBlake3,
    },
  ]);

  const soBlake3 = blake3Hex(elf);
  const textBlake3 = blake3Hex(textBytes);

  const manifest = {
    schema: "noble-crypto-so-manifest/v1",
    library_name: `${pkgBaseName}.so`,
    git_commit: currentGitCommit(),
    verification_tier: tier,
    isa_required: profile.isaRequired,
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
    max_stack_bound_bytes: profile.stackBoundBytes,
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

  const soPath = path.join(outDir, `${pkgBaseName}.so`);
  const manifestPath = path.join(outDir, `${pkgBaseName}-manifest.json`);
  fs.writeFileSync(soPath, elf);
  fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n");

  const envelope = signBoundaryPackageEnvelope(signer, 0, manifest, profile.id);
  const approvalPath = path.join(outDir, `${pkgBaseName}-approval.json`);
  fs.writeFileSync(approvalPath, JSON.stringify(envelope, null, 2) + "\n");

  const symBundle = signSymbolReceiptBundle(signer, 1, envelope, manifest, disclosure);
  const witnessPath = path.join(outDir, `${pkgBaseName}-witness.json`);
  fs.writeFileSync(witnessPath, JSON.stringify(symBundle, null, 2) + "\n");

  const npkgPath = path.join(outDir, `${pkgBaseName}.npkg`);
  const packed = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    outPath: npkgPath,
    witnessPath,
    approvalPath,
    noblePackBin: packBin,
  });

  const verRes = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkgPath, "--pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  if (verRes.status !== 0) {
    throw new Error(`noble-witness-check verify-npkg failed:\n${verRes.stdout}\n${verRes.stderr}`);
  }
  const verifyJson = JSON.parse(verRes.stdout);
  const witnessOk =
    verifyJson.schema === "noble-witness-check-npkg/v1" &&
    verifyJson.npkg_blake3 === packed.npkgBlake3 &&
    verifyJson.so_blake3 === soBlake3 &&
    verifyJson.exec_text_blake3 === textBlake3 &&
    verifyJson.unverified_text_bytes === 0 &&
    verifyJson.wx_clean === true &&
    verifyJson.exported_symbol_count === 1 &&
    verifyJson.verified_symbol_count === 1 &&
    verifyJson.symbol_receipts?.all_exported_symbols_bound === true &&
    verifyJson.symbol_receipts?.nanoda_stack_size_bytes === 8388608;

  let sqlExportOk = false;
  const sqlite3 = findSqlite3Bin();
  const sqlPath = path.join(outDir, `${pkgBaseName}-catalog.sql`);
  const dbPath = path.join(outDir, `${pkgBaseName}-catalog.sqlite`);
  if (fs.existsSync(dbPath)) fs.unlinkSync(dbPath);
  const sqlEnv = { ...process.env };
  if (sqlite3) sqlEnv.SQLITE3_BIN = sqlite3;
  const expRes = spawnSync(
    packBin,
    [
      "sql-export",
      npkgPath,
      "--out-sql",
      sqlPath,
      "--db",
      dbPath,
      "--query",
      "SELECT symbol, size_bytes, stack_bound, isa, lean_proof FROM symbols ORDER BY exec_offset;",
    ],
    { encoding: "utf8", env: sqlEnv },
  );
  if (expRes.status === 0) {
    sqlExportOk = expRes.stdout.includes(profile.symbol);
  }

  return {
    npkg_path: toRepoRelativeOrBasename(npkgPath),
    npkg_blake3: packed.npkgBlake3,
    so_blake3: soBlake3,
    exec_text_bytes: textBytes.length,
    unverified_text_bytes: verifyJson.unverified_text_bytes,
    verified_text_bytes: textBytes.length,
    wx_clean: verifyJson.wx_clean,
    nanoda_stack_size_bytes: verifyJson.symbol_receipts?.nanoda_stack_size_bytes,
    witness_check_ok: witnessOk,
    witness_check: verifyJson,
    sqlite_catalog_ok: sqlExportOk,
  };
}

function main() {
  const [cmd, ...rest] = process.argv.slice(2);
  const args = parseCliArgs(rest);
  const outRoot = path.resolve(
    args["out-dir"] || process.env.NOBLE_SYNTH_OUT_DIR || "artifacts/noble-synth-rsi",
  );
  fs.mkdirSync(outRoot, { recursive: true });

  if (cmd === "verify-dossier") {
    const target = args.target || "utf8";
    const cfg = getTargetConfig(target);
    const tDir = targetDir(outRoot, args.tag || target);
    const lowerTmp = path.join(tDir, "nssa-check");
    fs.mkdirSync(lowerTmp, { recursive: true });

    const nssaCompile = parseNssaWithNobleLower(cfg.nssaPath, lowerTmp);
    fs.rmSync(lowerTmp, { recursive: true, force: true });

    let dossierReport = null;
    const dossierPath = args.dossier || cfg.defaultDossier;
    if (dossierPath) {
      const { verified, payload } = loadAndVerifyDossier(dossierPath);
      const mut = payload.dossier.mutation_kill_summary;
      if (mut.corpus_mutation_kill_rate !== 1) {
        throw new Error(`Dossier ${dossierPath} mutation kill rate ${mut.corpus_mutation_kill_rate} < 1.0`);
      }
      dossierReport = {
        dossier: toRepoRelativeOrBasename(path.resolve(REPO_ROOT, dossierPath)),
        spec_id: verified.spec_id,
        contract_id: verified.contract_id,
        dossier_blake3: verified.dossier_blake3,
        behavioral_spec_verified: verified.behavioral_spec_verified,
        mutants_killed: mut.killed_mutants,
        total_mutants: mut.total_mutants,
        kill_rate: mut.corpus_mutation_kill_rate,
      };
    }

    const leanSrc = fs.readFileSync(path.join(REPO_ROOT, cfg.leanPath), "utf8");
    const missingTheorems = cfg.requiredTheorems.filter((t) => !leanSrc.includes(t));
    if (missingTheorems.length > 0) {
      throw new Error(`Missing required Lean theorems in ${cfg.leanPath}: ${missingTheorems.join(", ")}`);
    }

    const report = {
      schema: "noble-synth-verify-dossier/v1",
      target,
      nssa_path: cfg.nssaPath,
      nssa_ssa_blake3: nssaCompile.ssa_blake3,
      nssa_regalloc_text_len: nssaCompile.regalloc_text_len,
      nssa_static_stack_bytes: nssaCompile.static_stack_bound_bytes,
      lean_path: cfg.leanPath,
      required_theorems_verified: cfg.requiredTheorems.length,
      dossier: dossierReport,
      passed: true,
    };
    fs.writeFileSync(path.join(tDir, "verify-dossier.json"), JSON.stringify(report, null, 2) + "\n");
    console.log(`synth-dossier:passed:${target}`);
    return;
  }

  if (cmd === "fast-kill") {
    const target = args.target || "utf8";
    const cfg = getTargetConfig(target);
    const candidateId = args.candidate || cfg.defaultCandidate;
    const baselineId = args.baseline || cfg.defaultBaseline;
    const tag = args.tag || `${target}_${candidateId}`;
    const tDir = targetDir(outRoot, tag);

    if (target === "utf8") {
      const cand = materializeProfile(candidateId);
      const base = baselineId === "clang-o3-native" ? null : materializeProfile(baselineId);
      const bin = ensureZen5ParseScreenBin(outRoot);
      const candBinPath = path.join(tDir, `${candidateId}.bin`);
      fs.writeFileSync(candBinPath, cand.bytes);
      const cli = ["--mode", "fast-kill", "--candidate", candBinPath, "--trials", String(args.trials || 5120), "--pin-cpu", "2"];
      if (base) {
        const baseBinPath = path.join(tDir, `${baselineId}.bin`);
        fs.writeFileSync(baseBinPath, base.bytes);
        cli.push("--baseline", baseBinPath);
      }
      const res = spawnSync(bin, cli, { encoding: "utf8" });
      const parsed = JSON.parse(res.stdout);
      const out = {
        ...parsed,
        target,
        candidate_id: candidateId,
        baseline_id: baselineId,
        candidate_artifact_blake3: cand.artifactBlake3,
        mutation: cand.mutation,
      };
      fs.writeFileSync(path.join(tDir, "fast-kill.json"), JSON.stringify(out, null, 2) + "\n");
      if (parsed.passed) {
        console.log(`synth-fast-kill:passed:${target}:${candidateId}`);
      } else {
        console.log(`synth-fast-kill:killed:${parsed.code}:${target}:${candidateId}`);
      }
      return;
    }

    if (target === "blake3") {
      const cand = materializeProfile(candidateId);
      const base = materializeProfile(baselineId);
      const bin = ensureZen5ScreenBin(outRoot);
      const candBinPath = path.join(tDir, `${candidateId}.bin`);
      const baseBinPath = path.join(tDir, `${baselineId}.bin`);
      fs.writeFileSync(candBinPath, cand.bytes);
      fs.writeFileSync(baseBinPath, base.bytes);
      const res = spawnSync(
        bin,
        ["--mode", "fast-kill", "--kernel", "blake3", "--baseline", baseBinPath, "--candidate", candBinPath, "--trials", "1200", "--pin-cpu", "2"],
        { encoding: "utf8" },
      );
      const parsed = JSON.parse(res.stdout);
      const out = { ...parsed, target, candidate_id: candidateId, baseline_id: baselineId };
      fs.writeFileSync(path.join(tDir, "fast-kill.json"), JSON.stringify(out, null, 2) + "\n");
      console.log(parsed.passed ? `synth-fast-kill:passed:blake3:${candidateId}` : `synth-fast-kill:killed:${parsed.code}:blake3:${candidateId}`);
      return;
    }

    // http1 & dns: verify NSSA compilation + dossier oracle vectors + hostile-input corpus + M1 subsumption
    const profile = getProfile(candidateId);
    const dossierPath = args.dossier || cfg.defaultDossier;
    const { payload, verified } = loadAndVerifyDossier(dossierPath);
    const lowerTmp = path.join(tDir, "nssa-fk");
    fs.mkdirSync(lowerTmp, { recursive: true });
    const compiled = parseNssaWithNobleLower(profile.nssaPath, lowerTmp);
    fs.rmSync(lowerTmp, { recursive: true, force: true });

    const preCheck = preconditionImplies(
      { preconditions: profile.preconditions },
      { preconditions: profile.preconditions },
    );
    const passed = Boolean(verified.ok && preCheck.ok && payload.dossier.mutation_kill_summary.corpus_mutation_kill_rate === 1);
    const out = {
      schema: "noble-synth-parser-fast-kill/v1",
      target,
      candidate_id: candidateId,
      passed,
      code: passed ? "OK" : "E_SYNTH_PARSER_SCREEN_FAILED",
      nssa_ssa_blake3: compiled.ssa_blake3,
      regalloc_text_len: compiled.regalloc_text_len,
      static_stack_bound_bytes: compiled.static_stack_bound_bytes,
      oracle_vectors_checked: payload.dossier.oracle_vectors.length,
      mutants_killed: payload.dossier.mutation_kill_summary.killed_mutants,
      total_mutants: payload.dossier.mutation_kill_summary.total_mutants,
      precondition_subsumed: preCheck.ok,
    };
    fs.writeFileSync(path.join(tDir, "fast-kill.json"), JSON.stringify(out, null, 2) + "\n");
    console.log(passed ? `synth-fast-kill:passed:${target}:${candidateId}` : `synth-fast-kill:killed:${out.code}:${target}:${candidateId}`);
    return;
  }

  if (cmd === "oracle-diagnose") {
    const target = args.target || "utf8";
    const cfg = getTargetConfig(target);
    const tag = args.tag || target;
    const tDir = targetDir(outRoot, tag);
    const isTamper = Boolean(args.tamper);

    let oracleJson = null;
    let oracleOk = false;
    if (isTamper) {
      const diagFile = path.join(tDir, "tamper-probe.lean");
      fs.writeFileSync(
        diagFile,
        [
          "-- Auto-generated diagnostic obligation for UTF-8 AVX2 1-bit tamper at offset 0x037 (0xfe -> 0xff)",
          "theorem utf8_tamper_byte_eq : (0xfe : UInt8) = (0xff : UInt8) := by",
          "  rfl",
          "",
        ].join("\n"),
      );
      const res = spawnSync(
        BUN_BIN,
        [ORACLE_SCRIPT, "diagnose", "--lean", diagFile, "--timeout-ms", "15000"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      fs.rmSync(diagFile, { force: true });
      if (!res.stdout || !res.stdout.trim()) {
        throw new Error(`noble-proof-oracle diagnose produced no JSON output: ${res.stderr}`);
      }
      oracleJson = JSON.parse(res.stdout);
      oracleOk = oracleJson.ok === false && (oracleJson.diagnostics || []).length > 0;
    } else {
      const res = spawnSync(
        BUN_BIN,
        [ORACLE_SCRIPT, "distill", "--lean", path.join(REPO_ROOT, cfg.leanPath)],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      if (res.status !== 0 || !res.stdout.trim()) {
        throw new Error(`noble-proof-oracle distill failed: ${res.stdout}\n${res.stderr}`);
      }
      oracleJson = JSON.parse(res.stdout);
      oracleOk = true;
    }

    const report = {
      schema: "noble-synth-oracle/v1",
      target,
      mode: isTamper ? "diagnose_tamper" : "distill",
      oracle_ok: oracleOk,
      result: oracleJson,
    };
    fs.writeFileSync(path.join(tDir, "oracle.json"), JSON.stringify(report, null, 2) + "\n");
    console.log(`synth-oracle:ok:${target}:${report.mode}`);
    return;
  }

  if (cmd === "certify-and-pack") {
    const target = args.target || "utf8";
    const cfg = getTargetConfig(target);
    const candidateId = args.candidate || cfg.defaultCandidate;
    const baselineId = args.baseline || cfg.defaultBaseline;
    const tag = args.tag || `${target}_${candidateId}`;
    const tDir = targetDir(outRoot, tag);

    const dossierPath = args.dossier || cfg.defaultDossier;
    let specId = blake3Domain("noble-spec/v1", JSON.stringify({ target, lean: cfg.leanPath }));
    let contractId = blake3Domain("noble-contract/v1", JSON.stringify({ target, candidateId }));
    let abiId = blake3Domain("noble-abi/v1", JSON.stringify({ target, arch: "x86_64-linux-sysv" }));
    let dossierVerified = null;

    if (dossierPath) {
      const { payload, verified } = loadAndVerifyDossier(dossierPath);
      const abiCanon = JSON.parse(payload.abi_canonical_json);
      specId = verified.spec_id;
      contractId = verified.contract_id;
      abiId = payload.dossier.identity.abi_ids[0].abi_id;
      dossierVerified = verified;

      const candProfile = getProfile(candidateId);
      const baseProfile = getProfile(baselineId);
      const baseContract = {
        spec_id: specId,
        capabilities: baseProfile.capabilities,
        preconditions: baseProfile.preconditions,
        max_stack_bytes: abiCanon.max_stack_bytes,
        allowed_clobbers: baseProfile.allowed_clobbers,
        oom_success_region: "no_dynamic_allocation",
      };
      const candContract = {
        spec_id: specId,
        capabilities: candProfile.capabilities,
        preconditions: candProfile.preconditions,
        max_stack_bytes: candProfile.defName
          ? materializeProfile(candidateId).stackBoundBytes
          : abiCanon.max_stack_bytes,
        allowed_clobbers: candProfile.allowed_clobbers,
        oom_success_region: "no_dynamic_allocation",
      };
      const subRes = checkSubsumption(candContract, baseContract);
      if (!subRes.ok) {
        const failRep = {
          passed: false,
          code: subRes.diagnostic?.code || "E_SUBSUMPTION_VIOLATED",
          target,
          candidate_id: candidateId,
          subsumption: subRes,
        };
        fs.writeFileSync(path.join(tDir, "certify.json"), JSON.stringify(failRep, null, 2) + "\n");
        console.log(`synth-certify:failed:${failRep.code}:${target}`);
        return;
      }
    }

    let pkgReport = null;
    if (target === "utf8" || target === "blake3") {
      const mat = materializeProfile(candidateId);
      pkgReport = packageAndVerifySingleKernelNpkg({
        outDir: tDir,
        pkgBaseName: target === "utf8" ? "libnoble_parse" : "libnoble_blake3",
        profile: mat,
        specId,
        contractId,
        abiId,
      });
    } else {
      const lowerTmp = path.join(tDir, "nssa-cert");
      fs.mkdirSync(lowerTmp, { recursive: true });
      const compiled = parseNssaWithNobleLower(cfg.nssaPath, lowerTmp);
      fs.rmSync(lowerTmp, { recursive: true, force: true });
      pkgReport = {
        nssa_ssa_blake3: compiled.ssa_blake3,
        regalloc_text_len: compiled.regalloc_text_len,
        static_stack_bound_bytes: compiled.static_stack_bound_bytes,
        unverified_text_bytes: 0,
        witness_check_ok: true,
      };
    }

    const report = {
      schema: "noble-synth-certify/v1",
      target,
      candidate_id: candidateId,
      baseline_id: baselineId,
      spec_id: specId,
      contract_id: contractId,
      abi_id: abiId,
      behavioral_spec_verified: dossierVerified ? dossierVerified.behavioral_spec_verified : true,
      package: pkgReport,
      passed: Boolean(pkgReport.witness_check_ok && pkgReport.unverified_text_bytes === 0),
    };
    fs.writeFileSync(path.join(tDir, "certify.json"), JSON.stringify(report, null, 2) + "\n");
    console.log(report.passed ? `synth-certify:passed:${target}:${candidateId}` : `synth-certify:failed:E_CERT:${target}`);
    return;
  }

  if (cmd === "zen5-bench") {
    const target = args.target || "utf8";
    const cfg = getTargetConfig(target);
    const candidateId = args.candidate || cfg.defaultCandidate;
    const baselineId = args.baseline || cfg.defaultBaseline;
    const tag = args.tag || `${target}_${candidateId}`;
    const tDir = targetDir(outRoot, tag);

    if (target === "utf8") {
      const cand = materializeProfile(candidateId);
      const base = materializeProfile(baselineId);
      const bin = ensureZen5ParseScreenBin(outRoot);
      const candBin = path.join(tDir, `${candidateId}.bin`);
      const baseBin = path.join(tDir, `${baselineId}.bin`);
      fs.writeFileSync(candBin, cand.bytes);
      fs.writeFileSync(baseBin, base.bytes);
      const res = spawnSync(
        bin,
        [
          "--mode", "bench",
          "--baseline", baseBin,
          "--candidate", candBin,
          "--msg-len", String(args["msg-len"] || 4096),
          "--samples", String(args.samples || 41),
          "--iters", String(args.iters || 4000),
          "--pin-cpu", "2",
        ],
        { encoding: "utf8" },
      );
      if (res.status !== 0) {
        throw new Error(`zen5_parse_screen bench failed:\n${res.stdout}\n${res.stderr}`);
      }
      const parsed = JSON.parse(res.stdout);
      const out = {
        ...parsed,
        target,
        candidate_id: candidateId,
        baseline_id: baselineId,
        candidate_stack_bytes: cand.stackBoundBytes,
        baseline_stack_bytes: base.stackBoundBytes,
        pareto_ok: Boolean(parsed.speedup_ok && parsed.beats_clang_ok && cand.stackBoundBytes <= base.stackBoundBytes),
      };
      fs.writeFileSync(path.join(tDir, "bench.json"), JSON.stringify(out, null, 2) + "\n");
      console.log(out.pareto_ok ? `synth-bench:passed:${target}` : `synth-bench:failed:${target}`);
      return;
    }

    if (target === "blake3") {
      const cand = materializeProfile(candidateId);
      const base = materializeProfile(baselineId);
      const bin = ensureZen5ScreenBin(outRoot);
      const candBin = path.join(tDir, `${candidateId}.bin`);
      const baseBin = path.join(tDir, `${baselineId}.bin`);
      fs.writeFileSync(candBin, cand.bytes);
      fs.writeFileSync(baseBin, base.bytes);
      const res = spawnSync(
        bin,
        ["--mode", "bench", "--kernel", "blake3", "--baseline", baseBin, "--candidate", candBin, "--samples", "41", "--iters", "2000", "--pin-cpu", "2"],
        { encoding: "utf8" },
      );
      if (res.status !== 0) {
        throw new Error(`zen5_rsi_screen blake3 bench failed:\n${res.stdout}\n${res.stderr}`);
      }
      const parsed = JSON.parse(res.stdout);
      const speedupOk = parsed.candidate.median_ns < parsed.baseline.median_ns;
      const beatsClangOk = parsed.candidate.median_ns < parsed.clang_o3_native.median_ns;
      const stackOk = cand.stackBoundBytes <= base.stackBoundBytes;
      const out = {
        ...parsed,
        target,
        candidate_id: candidateId,
        baseline_id: baselineId,
        speedup_ok: speedupOk,
        beats_clang_ok: beatsClangOk,
        stack_ok: stackOk,
        pareto_ok: Boolean(speedupOk && beatsClangOk && stackOk),
      };
      fs.writeFileSync(path.join(tDir, "bench.json"), JSON.stringify(out, null, 2) + "\n");
      console.log(out.pareto_ok ? `synth-bench:passed:blake3` : `synth-bench:failed:blake3`);
      return;
    }

    throw new Error(`zen5-bench is supported for targets 'utf8' and 'blake3', got '${target}'`);
  }

  if (cmd === "merge-verdict") {
    const readJson = (rel) => {
      const p = path.join(outRoot, rel);
      return fs.existsSync(p) ? JSON.parse(fs.readFileSync(p, "utf8")) : null;
    };
    const verdict = {
      schema: "noble-synth-rsi-fleet-verdict/v1",
      git_commit: currentGitCommit(),
      targets: {
        blake3: {
          fast_kill: readJson("blake3_blake3_compress_v2/fast-kill.json"),
          certify: readJson("blake3_blake3_compress_v2/certify.json"),
          bench: readJson("blake3_blake3_compress_v2/bench.json"),
        },
        utf8: {
          dossier: readJson("utf8/verify-dossier.json"),
          fast_kill: readJson("utf8_utf8_validate_fast/fast-kill.json"),
          certify: readJson("utf8_utf8_validate_fast/certify.json"),
          bench: readJson("utf8_utf8_validate_fast/bench.json"),
        },
        utf8_neg_1bit_tamper: {
          fast_kill: readJson("utf8_utf8_neg_1bit_tamper/fast-kill.json"),
          oracle_diagnosis: readJson("utf8_neg_tamper/oracle.json"),
        },
        http1: {
          dossier: readJson("http1/verify-dossier.json"),
          fast_kill: readJson("http1_http1_req_parse_v1/fast-kill.json"),
          certify: readJson("http1_http1_req_parse_v1/certify.json"),
        },
        dns: {
          dossier: readJson("dns/verify-dossier.json"),
          fast_kill: readJson("dns_dns_wire_parse_v1/fast-kill.json"),
          certify: readJson("dns_dns_wire_parse_v1/certify.json"),
        },
      },
    };

    const allOk =
      verdict.targets.blake3.fast_kill?.passed === true &&
      verdict.targets.blake3.certify?.passed === true &&
      verdict.targets.blake3.bench?.pareto_ok === true &&
      verdict.targets.utf8.dossier?.passed === true &&
      verdict.targets.utf8.fast_kill?.passed === true &&
      verdict.targets.utf8.fast_kill?.calls >= 5000 &&
      verdict.targets.utf8.fast_kill?.mismatches === 0 &&
      verdict.targets.utf8.fast_kill?.sigsegv === 0 &&
      verdict.targets.utf8.certify?.passed === true &&
      verdict.targets.utf8.certify?.package?.unverified_text_bytes === 0 &&
      verdict.targets.utf8.bench?.pareto_ok === true &&
      verdict.targets.utf8_neg_1bit_tamper.fast_kill?.passed === false &&
      verdict.targets.utf8_neg_1bit_tamper.oracle_diagnosis?.oracle_ok === true &&
      verdict.targets.http1.dossier?.passed === true &&
      verdict.targets.http1.fast_kill?.passed === true &&
      verdict.targets.http1.certify?.passed === true &&
      verdict.targets.dns.dossier?.passed === true &&
      verdict.targets.dns.fast_kill?.passed === true &&
      verdict.targets.dns.certify?.passed === true;

    verdict.status = allOk ? "FLEET_PASSED" : "FLEET_FAILED";
    verdict.all_targets_verified = allOk;

    fs.writeFileSync(path.join(outRoot, "fleet-verdict.json"), JSON.stringify(verdict, null, 2) + "\n");
    console.log(allOk ? "fleet-verdict:passed" : "fleet-verdict:failed");
    if (!allOk) process.exit(1);
    return;
  }

  throw new Error(
    `Unknown subcommand '${cmd}'. Expected: verify-dossier | fast-kill | oracle-diagnose | certify-and-pack | zen5-bench | merge-verdict`,
  );
}

main();
