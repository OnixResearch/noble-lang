#!/usr/bin/env bun
/**
 * Noble First-Class Untrusted MCP Server (`tools/noble-mcp/server.mjs`)
 *
 * Zero-external-dependency Bun/Node ES module implementing standard
 * MCP (Model Context Protocol) JSON-RPC 2.0 over newline-delimited stdio.
 *
 * STRICT TRUST BOUNDARY:
 *   - `tools/noble-mcp/` is strictly UNTRUSTED (`trust_role: "untrusted-mcp-adapter"`).
 *   - NEVER authors Lean proof statements, NEVER mints `ReleaseReceipt` / `ReleaseEvidence`,
 *     and NEVER fabricates kernel verification claims.
 *   - Strictly confines ALL user-supplied file paths inside the canonical repository root,
 *     rejecting `..`, NUL bytes, absolute paths outside repo root, and symlink escapes
 *     verified via `fs.realpathSync`.
 *   - Skill names, resource URIs, tool names, and Vermilion module names use closed allowlists.
 */

import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

export const SERVER_NAME = 'noble-mcp';
export const SERVER_VERSION = '1.0.0';
export const MCP_PROTOCOL_VERSION = '2024-11-05';
export const TRUST_ROLE = 'untrusted-mcp-adapter';
export const MAX_MCP_LINE_BYTES = 1_048_576;
export const MAX_VERMILION_MODULES = 16;

export const REPO_ROOT = fs.realpathSync(path.resolve(__dirname, '..', '..'));
export const SKILLS_DIR = path.join(REPO_ROOT, 'skills');

export const SKILL_ALLOWLIST = Object.freeze([
  'noble-spec-authoring',
  'noble-nssa-synth',
  'noble-proof-scaling',
  'noble-boundary-audit',
]);

export const VERMILION_MODULE_ALLOWLIST = Object.freeze([
  'extent_math',
  'interval_math',
  'elf64_loader',
  'ca_fs',
  'cap_arena',
  'linear_ring',
  'mesh_proto',
  'pvh_pt_audit',
  'sip_loader',
]);

const SKILL_URI_PREFIX = 'noble://skills/';

export class McpRpcError extends Error {
  constructor(rpcCode, errorCode, message) {
    super(message);
    this.name = 'McpRpcError';
    this.rpcCode = rpcCode;
    this.errorCode = errorCode;
  }
}

export const MCP_TOOLS = Object.freeze([
  {
    name: 'noble_skill_list',
    description:
      'List all bundled Noble AI agent skills from the closed allowlist with their descriptions and resource URIs.',
    inputSchema: {
      type: 'object',
      properties: {},
      additionalProperties: false,
    },
  },
  {
    name: 'noble_skill_get',
    description:
      'Read the full SKILL.md markdown content of a bundled Noble AI agent skill by closed-allowlist name.',
    inputSchema: {
      type: 'object',
      properties: {
        name: {
          type: 'string',
          enum: [...SKILL_ALLOWLIST],
          description: 'Bundled skill name.',
        },
      },
      required: ['name'],
      additionalProperties: false,
    },
  },
  {
    name: 'noble_spec_break',
    description:
      'Run the adversarial spec red-team tool (tools/noble-spec-dossier/spec-breaker.mjs) on a confined dossier JSON, all committed dossiers, or --self-test.',
    inputSchema: {
      type: 'object',
      properties: {
        dossier: {
          type: 'string',
          description: 'Repo-confined path to a 4-layer dossier JSON file.',
        },
        all: {
          type: 'boolean',
          description: 'Audit all committed dossiers under tools/noble-spec-dossier/dossiers/.',
        },
        self_test: {
          type: 'boolean',
          description: 'Run spec-breaker adversarial detector self-test suite.',
        },
        max_score: {
          type: 'integer',
          minimum: 0,
          maximum: 1000,
          description: 'Optional vulnerability score threshold for --max-score.',
        },
      },
      additionalProperties: false,
    },
  },
  {
    name: 'noble_synth_check',
    description:
      'Run the 1-2 ms dossier-driven counterexample checker (noble-synth-check --dossier <path> --ssa <path> --json) on repo-confined files.',
    inputSchema: {
      type: 'object',
      properties: {
        dossier: {
          type: 'string',
          description: 'Repo-confined path to a frozen dossier JSON file.',
        },
        ssa: {
          type: 'string',
          description: 'Repo-confined path to a Noble SSA (.nssa) source file.',
        },
        cases: {
          type: 'integer',
          minimum: 1,
          maximum: 100000,
          description: 'Optional randomized/boundary case count (--cases).',
        },
      },
      required: ['dossier', 'ssa'],
      additionalProperties: false,
    },
  },
  {
    name: 'noble_tcb_hygiene',
    description:
      'Run ./scripts/check-tcb-hygiene.sh (10 static TCB & downward prod-LOC ratchet gates) and return structured pass/fail lines plus prod_loc.',
    inputSchema: {
      type: 'object',
      properties: {},
      additionalProperties: false,
    },
  },
  {
    name: 'noble_vermilion_status',
    description:
      'Run ./scripts/verify-vermilion-core.sh (Vermilion -> Lean 4 #vrml_audit probe with solver provenance) and return the structured JSON probe report.',
    inputSchema: {
      type: 'object',
      properties: {
        all_modules: {
          type: 'boolean',
          default: false,
          description: 'Pass --all-modules to probe all 9 noble-pcc-core modules.',
        },
        modules: {
          type: 'array',
          minItems: 1,
          maxItems: MAX_VERMILION_MODULES,
          items: {
            type: 'string',
            enum: [...VERMILION_MODULE_ALLOWLIST],
          },
          description: 'Optional explicit subset of noble-pcc-core modules to probe (deduplicated, max 16).',
        },
      },
      additionalProperties: false,
    },
  },
  {
    name: 'noble_ca_hash_ssa',
    description:
      'Compute alpha-normalized canonical ssa_blake3 / merkle_blake3 for a repo-confined .nssa file via noble-lower merkle-hash.',
    inputSchema: {
      type: 'object',
      properties: {
        ssa: {
          type: 'string',
          description: 'Repo-confined path to a Noble SSA (.nssa) source file.',
        },
      },
      required: ['ssa'],
      additionalProperties: false,
    },
  },
]);

function isPlainObject(val) {
  return val !== null && typeof val === 'object' && !Array.isArray(val);
}

function assertAllowedKeys(obj, allowedKeys, context) {
  if (!isPlainObject(obj)) {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_ARGS', `${context} arguments must be a JSON object`);
  }
  const allowed = new Set(allowedKeys);
  for (const key of Object.keys(obj)) {
    if (!allowed.has(key)) {
      throw new McpRpcError(
        -32602,
        'E_MCP_UNKNOWN_ARG',
        `Unknown argument "${key}" for ${context}`,
      );
    }
  }
}

/**
 * Strictly confines a user-supplied file path inside `repoRootReal`.
 * Rejects NUL bytes, raw `..` segments, absolute paths outside repo root,
 * non-existent files, symlink escapes (verified via `realpathSync`), non-files,
 * and unexpected file extensions.
 */
export function confineRepoPath(
  rawPath,
  { repoRootReal = REPO_ROOT, expectedExtensions = null } = {},
) {
  if (typeof rawPath !== 'string' || rawPath.trim() === '') {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_PATH', 'Path must be a non-empty string');
  }
  if (rawPath.includes('\0')) {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_PATH', 'NUL byte is forbidden in path');
  }

  const normalizedSlashes = rawPath.replace(/\\/g, '/');
  const rawSegments = normalizedSlashes.split('/');
  if (rawSegments.includes('..')) {
    throw new McpRpcError(
      -32602,
      'E_MCP_PATH_TRAVERSAL',
      `Path traversal ("..") is forbidden: ${rawPath}`,
    );
  }

  const candidate = path.isAbsolute(rawPath)
    ? path.resolve(rawPath)
    : path.resolve(repoRootReal, rawPath);

  const relLexical = path.relative(repoRootReal, candidate);
  if (relLexical === '' || relLexical.startsWith('..') || path.isAbsolute(relLexical)) {
    throw new McpRpcError(
      -32602,
      'E_MCP_PATH_OUTSIDE_REPO',
      `Path escapes repository root: ${rawPath}`,
    );
  }

  let realTarget;
  try {
    realTarget = fs.realpathSync(candidate);
  } catch {
    throw new McpRpcError(
      -32602,
      'E_MCP_PATH_NOT_FOUND',
      `File does not exist inside repository: ${rawPath}`,
    );
  }

  const relReal = path.relative(repoRootReal, realTarget);
  if (relReal === '' || relReal.startsWith('..') || path.isAbsolute(relReal)) {
    throw new McpRpcError(
      -32602,
      'E_MCP_SYMLINK_ESCAPE',
      `Resolved realpath escapes repository root: ${rawPath}`,
    );
  }

  const stat = fs.statSync(realTarget);
  if (!stat.isFile()) {
    throw new McpRpcError(
      -32602,
      'E_MCP_NOT_A_FILE',
      `Target path must be a regular file: ${rawPath}`,
    );
  }

  if (
    Array.isArray(expectedExtensions) &&
    expectedExtensions.length > 0 &&
    !expectedExtensions.some((ext) => realTarget.endsWith(ext))
  ) {
    throw new McpRpcError(
      -32602,
      'E_MCP_INVALID_EXTENSION',
      `File must end with one of [${expectedExtensions.join(', ')}]: ${relReal}`,
    );
  }

  return {
    absPath: realTarget,
    relPath: relReal.replace(/\\/g, '/'),
  };
}

function parseSkillFrontmatter(markdown) {
  const match = markdown.match(/^---\r?\n([\s\S]*?)\r?\n---\r?\n/);
  if (!match) {
    return { name: '', description: '' };
  }
  const frontmatter = match[1];
  const meta = { name: '', description: '' };
  for (const line of frontmatter.split(/\r?\n/)) {
    const idx = line.indexOf(':');
    if (idx === -1) continue;
    const key = line.slice(0, idx).trim();
    let val = line.slice(idx + 1).trim();
    if (
      (val.startsWith('"') && val.endsWith('"')) ||
      (val.startsWith("'") && val.endsWith("'"))
    ) {
      val = val.slice(1, -1);
    }
    if (key === 'name' || key === 'description') {
      meta[key] = val;
    }
  }
  return meta;
}

function readBundledSkill(name, repoRootReal = REPO_ROOT) {
  if (typeof name !== 'string' || !SKILL_ALLOWLIST.includes(name)) {
    throw new McpRpcError(
      -32602,
      'E_MCP_UNKNOWN_SKILL',
      `Unknown skill "${String(name)}". Allowed skills: ${SKILL_ALLOWLIST.join(', ')}`,
    );
  }
  const relPath = `skills/${name}/SKILL.md`;
  const skillsRootDir = repoRootReal === REPO_ROOT ? SKILLS_DIR : path.join(repoRootReal, 'skills');
  const skillDir = path.join(skillsRootDir, name);
  const skillFile = path.join(skillDir, 'SKILL.md');

  let skillsRootLstat;
  let dirLstat;
  let fileLstat;
  try {
    skillsRootLstat = fs.lstatSync(skillsRootDir);
    dirLstat = fs.lstatSync(skillDir);
    fileLstat = fs.lstatSync(skillFile);
  } catch {
    throw new McpRpcError(
      -32602,
      'E_MCP_SKILL_MISSING',
      `Bundled skill file not found: ${relPath}`,
    );
  }
  if (
    skillsRootLstat.isSymbolicLink() ||
    !skillsRootLstat.isDirectory() ||
    dirLstat.isSymbolicLink() ||
    !dirLstat.isDirectory() ||
    fileLstat.isSymbolicLink() ||
    !fileLstat.isFile()
  ) {
    throw new McpRpcError(
      -32602,
      'E_MCP_SYMLINK_ESCAPE',
      `Bundled skill must be a non-symlink regular file under non-symlink skills/: ${relPath}`,
    );
  }
  const confined = confineRepoPath(relPath, { repoRootReal, expectedExtensions: ['.md'] });
  const content = fs.readFileSync(confined.absPath, 'utf8');
  const meta = parseSkillFrontmatter(content);
  return {
    name,
    description: meta.description,
    uri: `${SKILL_URI_PREFIX}${name}`,
    path: confined.relPath,
    content,
  };
}

function buildSubprocessEnv() {
  const env = { ...process.env };
  const pathEntries = (env.PATH || '').split(path.delimiter).filter(Boolean);
  if (env.HOME) {
    const nixProfileBin = path.join(env.HOME, '.nix-profile', 'bin');
    if (fs.existsSync(nixProfileBin) && !pathEntries.includes(nixProfileBin)) {
      pathEntries.unshift(nixProfileBin);
    }
  }
  const bunDir = path.dirname(process.execPath);
  if (bunDir && !pathEntries.includes(bunDir)) {
    pathEntries.unshift(bunDir);
  }
  env.PATH = pathEntries.join(path.delimiter);
  return env;
}

function isExecutableFile(p) {
  try {
    const st = fs.statSync(p);
    if (!st.isFile()) return false;
    fs.accessSync(p, fs.constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function locateWorkspaceBinary(binName, repoRootReal = REPO_ROOT) {
  const candidates = [];
  if (process.env.CARGO_TARGET_DIR) {
    candidates.push(path.join(process.env.CARGO_TARGET_DIR, 'release', binName));
    candidates.push(path.join(process.env.CARGO_TARGET_DIR, 'debug', binName));
  }
  candidates.push(path.join(repoRootReal, 'target', 'release', binName));
  candidates.push(path.join(repoRootReal, 'target', 'debug', binName));

  for (const cand of candidates) {
    if (isExecutableFile(cand)) {
      return cand;
    }
  }

  const pathDirs = (buildSubprocessEnv().PATH || '').split(path.delimiter).filter(Boolean);
  for (const dir of pathDirs) {
    const cand = path.join(dir, binName);
    if (isExecutableFile(cand)) {
      return cand;
    }
  }
  return null;
}

function tryParseJson(raw) {
  if (typeof raw !== 'string' || raw.trim() === '') return null;
  try {
    return JSON.parse(raw);
  } catch {
    return null;
  }
}

function runSubprocess(cmd, args, { cwd = REPO_ROOT, timeoutMs = 120_000 } = {}) {
  const result = spawnSync(cmd, args, {
    cwd,
    env: buildSubprocessEnv(),
    encoding: 'utf8',
    timeout: timeoutMs,
    maxBuffer: 16 * 1024 * 1024,
  });
  return {
    exitCode: typeof result.status === 'number' ? result.status : -1,
    signal: result.signal || null,
    stdout: result.stdout || '',
    stderr: result.stderr || '',
    spawnError: result.error ? result.error.message : null,
  };
}

function toolSkillList(args, repoRootReal) {
  assertAllowedKeys(args, [], 'noble_skill_list');
  const skills = SKILL_ALLOWLIST.map((name) => {
    const s = readBundledSkill(name, repoRootReal);
    return {
      name: s.name,
      description: s.description,
      uri: s.uri,
      path: s.path,
    };
  });
  return {
    trust_role: TRUST_ROLE,
    count: skills.length,
    skills,
  };
}

function toolSkillGet(args, repoRootReal) {
  assertAllowedKeys(args, ['name'], 'noble_skill_get');
  if (typeof args.name !== 'string') {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_ARGS', 'noble_skill_get requires string "name"');
  }
  const s = readBundledSkill(args.name, repoRootReal);
  return {
    trust_role: TRUST_ROLE,
    ...s,
  };
}

function toolSpecBreak(args, repoRootReal) {
  assertAllowedKeys(args, ['dossier', 'all', 'self_test', 'max_score'], 'noble_spec_break');
  const hasDossier = args.dossier !== undefined;
  const hasAll = args.all === true;
  const hasSelfTest = args.self_test === true;
  const modeCount = Number(hasDossier) + Number(hasAll) + Number(hasSelfTest);
  if (modeCount !== 1) {
    throw new McpRpcError(
      -32602,
      'E_MCP_INVALID_ARGS',
      'noble_spec_break requires exactly one of: dossier, all: true, or self_test: true',
    );
  }
  if (args.all !== undefined && typeof args.all !== 'boolean') {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_ARGS', '"all" must be a boolean');
  }
  if (args.self_test !== undefined && typeof args.self_test !== 'boolean') {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_ARGS', '"self_test" must be a boolean');
  }

  const scriptPath = path.join(repoRootReal, 'tools', 'noble-spec-dossier', 'spec-breaker.mjs');
  const cliArgs = [scriptPath];
  let mode = 'self_test';
  let targetRel = null;

  if (hasSelfTest) {
    mode = 'self_test';
    cliArgs.push('--self-test', '--json');
  } else if (hasAll) {
    mode = 'all';
    cliArgs.push('--all', '--json');
  } else {
    mode = 'dossier';
    const confined = confineRepoPath(args.dossier, {
      repoRootReal,
      expectedExtensions: ['.json'],
    });
    targetRel = confined.relPath;
    cliArgs.push('--dossier', confined.absPath, '--json');
  }

  if (args.max_score !== undefined) {
    if (!Number.isInteger(args.max_score) || args.max_score < 0 || args.max_score > 1000) {
      throw new McpRpcError(
        -32602,
        'E_MCP_INVALID_ARGS',
        '"max_score" must be an integer between 0 and 1000',
      );
    }
    cliArgs.push('--max-score', String(args.max_score));
  }

  const run = runSubprocess(process.execPath, cliArgs, { cwd: repoRootReal });
  const parsed = tryParseJson(run.stdout);
  return {
    trust_role: TRUST_ROLE,
    mode,
    dossier: targetRel,
    exit_code: run.exitCode,
    ok: run.exitCode === 0 && parsed !== null,
    report: parsed,
    stderr: run.stderr.trim() || undefined,
    spawn_error: run.spawnError || undefined,
  };
}

function toolSynthCheck(args, repoRootReal) {
  assertAllowedKeys(args, ['dossier', 'ssa', 'cases'], 'noble_synth_check');
  const confinedDossier = confineRepoPath(args.dossier, {
    repoRootReal,
    expectedExtensions: ['.json'],
  });
  const confinedSsa = confineRepoPath(args.ssa, {
    repoRootReal,
    expectedExtensions: ['.nssa'],
  });

  const cliArgs = [
    '--dossier',
    confinedDossier.absPath,
    '--ssa',
    confinedSsa.absPath,
    '--json',
  ];
  if (args.cases !== undefined) {
    if (!Number.isInteger(args.cases) || args.cases < 1 || args.cases > 100000) {
      throw new McpRpcError(
        -32602,
        'E_MCP_INVALID_ARGS',
        '"cases" must be an integer between 1 and 100000',
      );
    }
    cliArgs.push('--cases', String(args.cases));
  }

  const binPath = locateWorkspaceBinary('noble-synth-check', repoRootReal);
  if (!binPath) {
    return {
      trust_role: TRUST_ROLE,
      available: false,
      ok: false,
      error_code: 'E_TOOL_NOT_BUILT',
      message: 'noble-synth-check binary is not built yet',
      build_hint: 'cargo build --locked --release --workspace --bins',
      dossier: confinedDossier.relPath,
      ssa: confinedSsa.relPath,
    };
  }

  const run = runSubprocess(binPath, cliArgs, { cwd: repoRootReal });
  const parsed = tryParseJson(run.stdout);
  return {
    trust_role: TRUST_ROLE,
    available: true,
    dossier: confinedDossier.relPath,
    ssa: confinedSsa.relPath,
    exit_code: run.exitCode,
    ok: run.exitCode === 0,
    report: parsed,
    stdout: parsed ? undefined : run.stdout.trim() || undefined,
    stderr: run.stderr.trim() || undefined,
    spawn_error: run.spawnError || undefined,
  };
}

function toolTcbHygiene(args, repoRootReal) {
  assertAllowedKeys(args, [], 'noble_tcb_hygiene');
  const scriptPath = path.join(repoRootReal, 'scripts', 'check-tcb-hygiene.sh');
  const run = runSubprocess('bash', [scriptPath], { cwd: repoRootReal });

  const combinedLines = `${run.stdout}\n${run.stderr}`
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter(Boolean);

  const passed = [];
  const failed = [];
  let prodLoc = null;
  let prodLocCeiling = null;
  let totalLoc = null;
  let pccFiles = null;

  for (const line of combinedLines) {
    if (line.startsWith('[TCB-HYGIENE PASS]')) {
      const msg = line.slice('[TCB-HYGIENE PASS]'.length).trim();
      passed.push(msg);
      const locMatch = msg.match(
        /prod_loc=(\d+)\s*<=\s*ceiling=(\d+)\s*\(total_loc=(\d+),\s*files=(\d+)\)/,
      );
      if (locMatch) {
        prodLoc = Number.parseInt(locMatch[1], 10);
        prodLocCeiling = Number.parseInt(locMatch[2], 10);
        totalLoc = Number.parseInt(locMatch[3], 10);
        pccFiles = Number.parseInt(locMatch[4], 10);
      }
    } else if (line.startsWith('[TCB-HYGIENE FAIL]')) {
      failed.push(line.slice('[TCB-HYGIENE FAIL]'.length).trim());
    }
  }

  const allPassed =
    run.exitCode === 0 &&
    failed.length === 0 &&
    combinedLines.includes('ALL_TCB_HYGIENE_GATES_PASSED');

  return {
    trust_role: TRUST_ROLE,
    ok: allPassed,
    exit_code: run.exitCode,
    passed_count: passed.length,
    failed_count: failed.length,
    passed,
    failed,
    prod_loc: prodLoc,
    prod_loc_ceiling: prodLocCeiling,
    total_loc: totalLoc,
    pcc_files: pccFiles,
    spawn_error: run.spawnError || undefined,
  };
}

function toolVermilionStatus(args, repoRootReal) {
  assertAllowedKeys(args, ['all_modules', 'modules'], 'noble_vermilion_status');
  if (args.all_modules !== undefined && typeof args.all_modules !== 'boolean') {
    throw new McpRpcError(-32602, 'E_MCP_INVALID_ARGS', '"all_modules" must be a boolean');
  }
  if (args.all_modules === true && args.modules !== undefined) {
    throw new McpRpcError(
      -32602,
      'E_MCP_INVALID_ARGS',
      'Pass either "all_modules: true" or "modules", not both',
    );
  }

  const scriptPath = path.join(repoRootReal, 'scripts', 'verify-vermilion-core.sh');
  const cliArgs = [scriptPath];

  if (args.all_modules === true) {
    cliArgs.push('--all-modules');
  } else if (args.modules !== undefined) {
    if (!Array.isArray(args.modules) || args.modules.length === 0) {
      throw new McpRpcError(
        -32602,
        'E_MCP_INVALID_ARGS',
        '"modules" must be a non-empty array of allowed module names',
      );
    }
    if (args.modules.length > MAX_VERMILION_MODULES) {
      throw new McpRpcError(
        -32602,
        'E_MCP_TOO_MANY_MODULES',
        `"modules" array length (${args.modules.length}) exceeds maximum (${MAX_VERMILION_MODULES})`,
      );
    }
    const dedupedModules = [];
    const seenModules = new Set();
    for (const mod of args.modules) {
      if (typeof mod !== 'string' || !VERMILION_MODULE_ALLOWLIST.includes(mod)) {
        throw new McpRpcError(
          -32602,
          'E_MCP_UNKNOWN_MODULE',
          `Unknown Vermilion module "${String(mod)}". Allowed: ${VERMILION_MODULE_ALLOWLIST.join(', ')}`,
        );
      }
      if (!seenModules.has(mod)) {
        seenModules.add(mod);
        dedupedModules.push(mod);
      }
    }
    cliArgs.push('--modules', dedupedModules.join(','));
  }

  const run = runSubprocess('bash', cliArgs, { cwd: repoRootReal, timeoutMs: 300_000 });
  const parsed = tryParseJson(run.stdout);
  return {
    trust_role: TRUST_ROLE,
    exit_code: run.exitCode,
    ok: run.exitCode === 0 && parsed !== null,
    report: parsed,
    stderr: run.stderr.trim() || undefined,
    spawn_error: run.spawnError || undefined,
  };
}

function toolCaHashSsa(args, repoRootReal) {
  assertAllowedKeys(args, ['ssa'], 'noble_ca_hash_ssa');
  const confinedSsa = confineRepoPath(args.ssa, {
    repoRootReal,
    expectedExtensions: ['.nssa'],
  });

  const binPath = locateWorkspaceBinary('noble-lower', repoRootReal);
  if (!binPath) {
    return {
      trust_role: TRUST_ROLE,
      available: false,
      ok: false,
      error_code: 'E_TOOL_NOT_BUILT',
      message: 'noble-lower binary is not built yet',
      build_hint: 'cargo build --locked --release -p noble-lower --bin noble-lower',
      ssa: confinedSsa.relPath,
    };
  }

  const run = runSubprocess(binPath, ['merkle-hash', confinedSsa.absPath], {
    cwd: repoRootReal,
  });
  const parsed = tryParseJson(run.stdout);
  const ssaBlake3 =
    parsed && typeof parsed === 'object'
      ? parsed.module_merkle_blake3 || parsed.ssa_blake3 || parsed.merkle_blake3 || null
      : null;

  return {
    trust_role: TRUST_ROLE,
    available: true,
    ssa: confinedSsa.relPath,
    exit_code: run.exitCode,
    ok: run.exitCode === 0 && parsed !== null,
    ssa_blake3: ssaBlake3,
    report: parsed,
    stdout: parsed ? undefined : run.stdout.trim() || undefined,
    stderr: run.stderr.trim() || undefined,
    spawn_error: run.spawnError || undefined,
  };
}

function makeOversizedLineError(maxLineBytes = MAX_MCP_LINE_BYTES) {
  return {
    jsonrpc: '2.0',
    id: null,
    error: {
      code: -32600,
      message: `Invalid Request: JSON-RPC line exceeds maximum allowed size (${maxLineBytes} bytes)`,
      data: { error_code: 'E_MCP_LINE_TOO_LARGE', max_line_bytes: maxLineBytes },
    },
  };
}

export function createNobleMcpServer({ repoRootReal = REPO_ROOT } = {}) {
  function handleJsonRpcMessage(msg) {
    if (!isPlainObject(msg)) {
      return {
        jsonrpc: '2.0',
        id: null,
        error: { code: -32600, message: 'Invalid Request: JSON-RPC message must be an object' },
      };
    }

    const hasId = Object.prototype.hasOwnProperty.call(msg, 'id') && msg.id !== undefined;
    const id = hasId ? msg.id : null;
    if (
      hasId &&
      id !== null &&
      typeof id !== 'string' &&
      typeof id !== 'number'
    ) {
      return {
        jsonrpc: '2.0',
        id: null,
        error: { code: -32600, message: 'Invalid Request: "id" must be string, number, or null' },
      };
    }

    if (msg.jsonrpc !== '2.0' || typeof msg.method !== 'string' || msg.method.trim() === '') {
      return {
        jsonrpc: '2.0',
        id,
        error: {
          code: -32600,
          message: 'Invalid Request: requires jsonrpc="2.0" and non-empty string method',
        },
      };
    }

    const { method } = msg;
    const rawParams = msg.params === undefined ? {} : msg.params;
    if (!isPlainObject(rawParams)) {
      return {
        jsonrpc: '2.0',
        id,
        error: { code: -32602, message: 'Invalid params: "params" must be an object' },
      };
    }

    // Notifications without an id require no JSON-RPC response.
    if (!hasId && (method === 'notifications/initialized' || method === 'notifications/cancelled')) {
      return null;
    }

    try {
      if (method === 'initialize') {
        return {
          jsonrpc: '2.0',
          id,
          result: {
            protocolVersion: MCP_PROTOCOL_VERSION,
            capabilities: {
              tools: {},
              resources: {},
            },
            serverInfo: {
              name: SERVER_NAME,
              version: SERVER_VERSION,
            },
            instructions:
              'Untrusted Noble MCP adapter (trust_role=untrusted-mcp-adapter). Never mints ReleaseEvidence or Lean proof statements; confines all file paths inside repository root.',
          },
        };
      }

      if (method === 'notifications/initialized') {
        return { jsonrpc: '2.0', id, result: {} };
      }

      if (method === 'ping') {
        return { jsonrpc: '2.0', id, result: {} };
      }

      if (method === 'tools/list') {
        return {
          jsonrpc: '2.0',
          id,
          result: {
            tools: MCP_TOOLS,
          },
        };
      }

      if (method === 'resources/list') {
        const resources = SKILL_ALLOWLIST.map((name) => {
          const s = readBundledSkill(name, repoRootReal);
          return {
            uri: s.uri,
            name: s.name,
            description: s.description,
            mimeType: 'text/markdown',
          };
        });
        return {
          jsonrpc: '2.0',
          id,
          result: { resources },
        };
      }

      if (method === 'resources/read') {
        const uri = rawParams.uri;
        if (typeof uri !== 'string' || !uri.startsWith(SKILL_URI_PREFIX)) {
          throw new McpRpcError(
            -32602,
            'E_MCP_UNKNOWN_RESOURCE',
            `Unknown resource URI: ${String(uri)}`,
          );
        }
        const skillName = uri.slice(SKILL_URI_PREFIX.length);
        const s = readBundledSkill(skillName, repoRootReal);
        return {
          jsonrpc: '2.0',
          id,
          result: {
            contents: [
              {
                uri: s.uri,
                mimeType: 'text/markdown',
                text: s.content,
              },
            ],
          },
        };
      }

      if (method === 'tools/call') {
        const toolName = rawParams.name;
        const toolArgs = rawParams.arguments === undefined ? {} : rawParams.arguments;
        if (typeof toolName !== 'string' || toolName.trim() === '') {
          throw new McpRpcError(
            -32602,
            'E_MCP_INVALID_ARGS',
            'tools/call requires non-empty string "name"',
          );
        }

        let payload;
        switch (toolName) {
          case 'noble_skill_list':
            payload = toolSkillList(toolArgs, repoRootReal);
            break;
          case 'noble_skill_get':
            payload = toolSkillGet(toolArgs, repoRootReal);
            break;
          case 'noble_spec_break':
            payload = toolSpecBreak(toolArgs, repoRootReal);
            break;
          case 'noble_synth_check':
            payload = toolSynthCheck(toolArgs, repoRootReal);
            break;
          case 'noble_tcb_hygiene':
            payload = toolTcbHygiene(toolArgs, repoRootReal);
            break;
          case 'noble_vermilion_status':
            payload = toolVermilionStatus(toolArgs, repoRootReal);
            break;
          case 'noble_ca_hash_ssa':
            payload = toolCaHashSsa(toolArgs, repoRootReal);
            break;
          default:
            throw new McpRpcError(
              -32602,
              'E_MCP_UNKNOWN_TOOL',
              `Unknown tool: ${toolName}`,
            );
        }

        return {
          jsonrpc: '2.0',
          id,
          result: {
            content: [
              {
                type: 'text',
                text: JSON.stringify(payload),
              },
            ],
            structuredContent: payload,
            isError: false,
          },
        };
      }

      return {
        jsonrpc: '2.0',
        id,
        error: {
          code: -32601,
          message: `Method not found: ${method}`,
        },
      };
    } catch (err) {
      if (err instanceof McpRpcError) {
        return {
          jsonrpc: '2.0',
          id,
          error: {
            code: err.rpcCode,
            message: err.message,
            data: { error_code: err.errorCode },
          },
        };
      }
      return {
        jsonrpc: '2.0',
        id,
        error: {
          code: -32000,
          message: err instanceof Error ? err.message : String(err),
        },
      };
    }
  }

  function handleJsonRpcLine(line) {
    if (Buffer.byteLength(line, 'utf8') > MAX_MCP_LINE_BYTES) {
      return makeOversizedLineError(MAX_MCP_LINE_BYTES);
    }
    const trimmed = line.trim();
    if (trimmed === '') return null;
    let parsed;
    try {
      parsed = JSON.parse(trimmed);
    } catch {
      return {
        jsonrpc: '2.0',
        id: null,
        error: { code: -32700, message: 'Parse error: malformed JSON' },
      };
    }
    return handleJsonRpcMessage(parsed);
  }

  return {
    repoRootReal,
    handleJsonRpcMessage,
    handleJsonRpcLine,
  };
}

function runStdioServer({
  input = process.stdin,
  output = process.stdout,
  maxLineBytes = MAX_MCP_LINE_BYTES,
} = {}) {
  const server = createNobleMcpServer();
  let chunks = [];
  let bufferedBytes = 0;
  let droppingOversized = false;

  const writeResponse = (response) => {
    if (response !== null) {
      output.write(`${JSON.stringify(response)}\n`);
    }
  };

  const dispatchBuffer = (lineBuf) => {
    const trimmedBuf =
      lineBuf.length > 0 && lineBuf[lineBuf.length - 1] === 0x0d
        ? lineBuf.subarray(0, lineBuf.length - 1)
        : lineBuf;
    writeResponse(server.handleJsonRpcLine(trimmedBuf.toString('utf8')));
  };

  input.on('data', (rawChunk) => {
    const chunk = Buffer.isBuffer(rawChunk) ? rawChunk : Buffer.from(rawChunk, 'utf8');
    let offset = 0;

    while (offset < chunk.length) {
      const nlIdx = chunk.indexOf(0x0a, offset);
      if (nlIdx === -1) {
        if (droppingOversized) {
          break;
        }
        const rem = chunk.subarray(offset);
        if (bufferedBytes + rem.length > maxLineBytes) {
          chunks = [];
          bufferedBytes = 0;
          droppingOversized = true;
          writeResponse(makeOversizedLineError(maxLineBytes));
          break;
        }
        chunks.push(rem);
        bufferedBytes += rem.length;
        break;
      }

      const slice = chunk.subarray(offset, nlIdx);
      offset = nlIdx + 1;

      if (droppingOversized) {
        droppingOversized = false;
        chunks = [];
        bufferedBytes = 0;
        continue;
      }

      if (bufferedBytes + slice.length > maxLineBytes) {
        chunks = [];
        bufferedBytes = 0;
        writeResponse(makeOversizedLineError(maxLineBytes));
        continue;
      }

      const lineBuf =
        chunks.length === 0 ? slice : Buffer.concat([...chunks, slice], bufferedBytes + slice.length);
      chunks = [];
      bufferedBytes = 0;
      dispatchBuffer(lineBuf);
    }
  });

  input.on('end', () => {
    if (!droppingOversized && bufferedBytes > 0) {
      const lineBuf = chunks.length === 1 ? chunks[0] : Buffer.concat(chunks, bufferedBytes);
      chunks = [];
      bufferedBytes = 0;
      dispatchBuffer(lineBuf);
    } else {
      chunks = [];
      bufferedBytes = 0;
      droppingOversized = false;
    }
  });
}

const isEntrypoint =
  typeof process.argv[1] === 'string' &&
  fs.realpathSync(path.resolve(process.argv[1])) === fs.realpathSync(__filename);

if (isEntrypoint) {
  runStdioServer();
}
