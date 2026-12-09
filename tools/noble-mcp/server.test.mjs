#!/usr/bin/env bun
/**
 * End-to-End Stdio JSON-RPC 2.0 Test Suite for `tools/noble-mcp/server.mjs`
 *
 * Spawns the real MCP server subprocess over stdio and verifies:
 *  - initialize, notifications/initialized, ping
 *  - tools/list (all 7 tools + schemas)
 *  - resources/list & resources/read (all 4 bundled skills + unknown URI rejection)
 *  - tools/call: noble_skill_list, noble_skill_get (valid + fail-closed unknown),
 *    noble_spec_break (--self-test + real dossier), noble_tcb_hygiene (10/10 PASS),
 *    noble_synth_check & noble_ca_hash_ssa (confined paths + clean structured response)
 *  - Security negative controls: unknown tool, unknown method, path traversal
 *    (../../../etc/passwd), outside-repo absolute path, symlink escape outside repo,
 *    malformed JSON (-32700), invalid JSON-RPC request (-32600), and zero host-local paths in skills/.
 */

import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline';
import { fileURLToPath } from 'node:url';
import { createNobleMcpServer, MAX_MCP_LINE_BYTES, MAX_VERMILION_MODULES } from './server.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = fs.realpathSync(path.resolve(__dirname, '..', '..'));
const SERVER_PATH = path.join(__dirname, 'server.mjs');

const EXPECTED_TOOLS = [
  'noble_skill_list',
  'noble_skill_get',
  'noble_spec_break',
  'noble_synth_check',
  'noble_tcb_hygiene',
  'noble_vermilion_status',
  'noble_ca_hash_ssa',
];

const EXPECTED_SKILLS = [
  'noble-spec-authoring',
  'noble-nssa-synth',
  'noble-proof-scaling',
  'noble-boundary-audit',
];

let assertions = 0;
function assert(cond, msg) {
  assertions += 1;
  if (!cond) {
    throw new Error(`ASSERTION FAILED (#${assertions}): ${msg}`);
  }
}

function createStdioMcpClient() {
  const child = spawn(process.execPath, [SERVER_PATH], {
    cwd: REPO_ROOT,
    stdio: ['pipe', 'pipe', 'pipe'],
  });

  const stderrChunks = [];
  child.stderr.on('data', (chunk) => {
    stderrChunks.push(chunk.toString('utf8'));
  });

  const rl = readline.createInterface({ input: child.stdout, crlfDelay: Infinity });
  const queue = [];
  const waiters = [];

  rl.on('line', (line) => {
    if (waiters.length > 0) {
      const resolve = waiters.shift();
      resolve(line);
    } else {
      queue.push(line);
    }
  });

  function nextLine(timeoutMs = 30_000) {
    if (queue.length > 0) {
      return Promise.resolve(queue.shift());
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        const idx = waiters.indexOf(onLine);
        if (idx !== -1) waiters.splice(idx, 1);
        reject(new Error(`Timed out waiting for MCP stdout response (stderr=${stderrChunks.join('')})`));
      }, timeoutMs);
      function onLine(line) {
        clearTimeout(timer);
        resolve(line);
      }
      waiters.push(onLine);
    });
  }

  function sendRaw(rawLine) {
    child.stdin.write(`${rawLine}\n`);
  }

  async function requestRaw(rawLine) {
    sendRaw(rawLine);
    const out = await nextLine();
    return JSON.parse(out);
  }

  async function request(obj) {
    return requestRaw(JSON.stringify(obj));
  }

  async function close() {
    child.stdin.end();
    rl.close();
    await new Promise((resolve) => {
      const timer = setTimeout(() => {
        child.kill('SIGKILL');
        resolve();
      }, 3000);
      child.once('exit', () => {
        clearTimeout(timer);
        resolve();
      });
    });
  }

  return { sendRaw, requestRaw, request, close, getStderr: () => stderrChunks.join('') };
}

async function runTests() {
  const client = createStdioMcpClient();
  const symlinkJsonPath = path.join(__dirname, `.test-symlink-escape-${process.pid}.json`);
  const symlinkSsaPath = path.join(__dirname, `.test-symlink-escape-${process.pid}.nssa`);

  try {
    // 1. initialize
    const initResp = await client.request({
      jsonrpc: '2.0',
      id: 1,
      method: 'initialize',
      params: {
        protocolVersion: '2024-11-05',
        capabilities: {},
        clientInfo: { name: 'noble-mcp-test', version: '1.0.0' },
      },
    });
    assert(initResp.jsonrpc === '2.0' && initResp.id === 1, 'initialize jsonrpc/id');
    assert(initResp.result.protocolVersion === '2024-11-05', 'initialize protocolVersion');
    assert(initResp.result.serverInfo.name === 'noble-mcp', 'initialize serverInfo.name');
    assert(
      initResp.result.capabilities &&
        initResp.result.capabilities.tools &&
        initResp.result.capabilities.resources,
      'initialize advertises tools and resources capabilities',
    );
    assert(
      typeof initResp.result.instructions === 'string' &&
        initResp.result.instructions.includes('untrusted-mcp-adapter'),
      'initialize discloses untrusted trust role',
    );

    // 2. notifications/initialized produces NO response; next ping responds with id=2
    client.sendRaw(
      JSON.stringify({
        jsonrpc: '2.0',
        method: 'notifications/initialized',
      }),
    );
    const pingResp = await client.request({
      jsonrpc: '2.0',
      id: 2,
      method: 'ping',
    });
    assert(pingResp.id === 2 && pingResp.result && !pingResp.error, 'ping responds cleanly after notification');

    // 3. tools/list verifies all 7 tools + schemas
    const listResp = await client.request({
      jsonrpc: '2.0',
      id: 3,
      method: 'tools/list',
    });
    assert(Array.isArray(listResp.result.tools), 'tools/list returns array');
    const toolNames = listResp.result.tools.map((t) => t.name);
    assert(toolNames.length === EXPECTED_TOOLS.length, `expected ${EXPECTED_TOOLS.length} tools, got ${toolNames.length}`);
    for (const expectedName of EXPECTED_TOOLS) {
      const tool = listResp.result.tools.find((t) => t.name === expectedName);
      assert(Boolean(tool), `tool ${expectedName} present in tools/list`);
      assert(typeof tool.description === 'string' && tool.description.length > 10, `tool ${expectedName} has description`);
      assert(tool.inputSchema && tool.inputSchema.type === 'object', `tool ${expectedName} has object inputSchema`);
      assert(tool.inputSchema.additionalProperties === false, `tool ${expectedName} forbids additionalProperties`);
    }

    // 4. resources/list & resources/read verifies all 4 bundled skills
    const resListResp = await client.request({
      jsonrpc: '2.0',
      id: 4,
      method: 'resources/list',
    });
    assert(Array.isArray(resListResp.result.resources), 'resources/list returns array');
    assert(resListResp.result.resources.length === EXPECTED_SKILLS.length, 'resources/list has 4 skills');
    for (const skillName of EXPECTED_SKILLS) {
      const res = resListResp.result.resources.find((r) => r.name === skillName);
      assert(Boolean(res), `resource ${skillName} listed`);
      assert(res.uri === `noble://skills/${skillName}`, `resource URI for ${skillName}`);
      assert(res.mimeType === 'text/markdown', `resource mimeType for ${skillName}`);

      const readResp = await client.request({
        jsonrpc: '2.0',
        id: `read-${skillName}`,
        method: 'resources/read',
        params: { uri: res.uri },
      });
      assert(
        Array.isArray(readResp.result.contents) && readResp.result.contents.length === 1,
        `resources/read returns content for ${skillName}`,
      );
      const text = readResp.result.contents[0].text;
      assert(text.includes(`name: ${skillName}`), `SKILL.md frontmatter includes name: ${skillName}`);
      assert(!text.includes('/home/') && !text.includes('/Users/') && !text.includes('/tmp/'), `${skillName} has ZERO host-local paths`);
    }

    // Unknown resource URI rejected fail-closed
    const badResResp = await client.request({
      jsonrpc: '2.0',
      id: 5,
      method: 'resources/read',
      params: { uri: 'noble://skills/../../etc/passwd' },
    });
    assert(badResResp.error && badResResp.error.code === -32602, 'unknown resource URI rejected with -32602');

    // 5. tools/call: noble_skill_list
    const skillListResp = await client.request({
      jsonrpc: '2.0',
      id: 6,
      method: 'tools/call',
      params: { name: 'noble_skill_list', arguments: {} },
    });
    assert(!skillListResp.error && skillListResp.result.isError === false, 'noble_skill_list succeeds');
    const skillListPayload = JSON.parse(skillListResp.result.content[0].text);
    assert(skillListPayload.trust_role === 'untrusted-mcp-adapter', 'noble_skill_list trust_role');
    assert(skillListPayload.count === 4, 'noble_skill_list count === 4');

    // 6. tools/call: noble_skill_get (valid + unknown rejected fail-closed)
    const skillGetResp = await client.request({
      jsonrpc: '2.0',
      id: 7,
      method: 'tools/call',
      params: { name: 'noble_skill_get', arguments: { name: 'noble-boundary-audit' } },
    });
    assert(!skillGetResp.error, 'noble_skill_get valid succeeds');
    const skillGetPayload = JSON.parse(skillGetResp.result.content[0].text);
    assert(skillGetPayload.name === 'noble-boundary-audit', 'noble_skill_get name matches');
    assert(
      skillGetPayload.content.includes('18. **Equal-Flag Unikernel Baselines'),
      'noble-boundary-audit embeds all 18 Never-Regress invariants',
    );

    const skillGetBadResp = await client.request({
      jsonrpc: '2.0',
      id: 8,
      method: 'tools/call',
      params: { name: 'noble_skill_get', arguments: { name: 'nonexistent-skill' } },
    });
    assert(
      skillGetBadResp.error &&
        skillGetBadResp.error.code === -32602 &&
        skillGetBadResp.error.data.error_code === 'E_MCP_UNKNOWN_SKILL',
      'unknown skill rejected fail-closed with E_MCP_UNKNOWN_SKILL',
    );

    // 7. tools/call: noble_spec_break (--self-test PASS + real committed dossier)
    const specSelfResp = await client.request({
      jsonrpc: '2.0',
      id: 9,
      method: 'tools/call',
      params: { name: 'noble_spec_break', arguments: { self_test: true } },
    });
    assert(!specSelfResp.error, 'noble_spec_break --self-test no RPC error');
    const specSelfPayload = JSON.parse(specSelfResp.result.content[0].text);
    assert(specSelfPayload.ok === true, 'noble_spec_break --self-test ok === true');
    assert(specSelfPayload.report && specSelfPayload.report.passed === true, 'spec-breaker self-test passed');
    assert(specSelfPayload.report.adversarial_cases_passed >= 9, 'spec-breaker >= 9 adversarial cases passed');

    const specDossierResp = await client.request({
      jsonrpc: '2.0',
      id: 10,
      method: 'tools/call',
      params: {
        name: 'noble_spec_break',
        arguments: { dossier: 'tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json' },
      },
    });
    assert(!specDossierResp.error, 'noble_spec_break on confined dossier no RPC error');
    const specDossierPayload = JSON.parse(specDossierResp.result.content[0].text);
    assert(specDossierPayload.report && typeof specDossierPayload.report.risk_grade === 'string', 'dossier report returned');

    // 8. tools/call: noble_tcb_hygiene (10/10 PASS + prod_loc)
    const hygieneResp = await client.request({
      jsonrpc: '2.0',
      id: 11,
      method: 'tools/call',
      params: { name: 'noble_tcb_hygiene', arguments: {} },
    });
    assert(!hygieneResp.error, 'noble_tcb_hygiene no RPC error');
    const hygienePayload = JSON.parse(hygieneResp.result.content[0].text);
    assert(hygienePayload.ok === true, `noble_tcb_hygiene ok === true (got ${JSON.stringify(hygienePayload)})`);
    assert(hygienePayload.passed_count === 10, `expected 10/10 TCB hygiene passes, got ${hygienePayload.passed_count}`);
    assert(hygienePayload.failed_count === 0, 'expected 0 TCB hygiene failures');
    assert(
      Number.isInteger(hygienePayload.prod_loc) &&
        hygienePayload.prod_loc > 0 &&
        hygienePayload.prod_loc <= hygienePayload.prod_loc_ceiling,
      `prod_loc (${hygienePayload.prod_loc}) <= ceiling (${hygienePayload.prod_loc_ceiling})`,
    );

    // 9. tools/call: noble_synth_check & noble_ca_hash_ssa on valid confined repo files
    const synthResp = await client.request({
      jsonrpc: '2.0',
      id: 12,
      method: 'tools/call',
      params: {
        name: 'noble_synth_check',
        arguments: {
          dossier: 'tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json',
          ssa: 'kernels/crypto/mlkem1024_ntt.nssa',
        },
      },
    });
    assert(!synthResp.error, 'noble_synth_check valid confined paths returns structured JSON');
    const synthPayload = JSON.parse(synthResp.result.content[0].text);
    assert(synthPayload.trust_role === 'untrusted-mcp-adapter', 'noble_synth_check trust_role');
    assert(typeof synthPayload.available === 'boolean', 'noble_synth_check reports binary availability');

    const caHashResp = await client.request({
      jsonrpc: '2.0',
      id: 13,
      method: 'tools/call',
      params: {
        name: 'noble_ca_hash_ssa',
        arguments: { ssa: 'kernels/os/os_cap_arena.nssa' },
      },
    });
    assert(!caHashResp.error, 'noble_ca_hash_ssa valid confined path returns structured JSON');
    const caHashPayload = JSON.parse(caHashResp.result.content[0].text);
    assert(caHashPayload.trust_role === 'untrusted-mcp-adapter', 'noble_ca_hash_ssa trust_role');
    assert(typeof caHashPayload.available === 'boolean', 'noble_ca_hash_ssa reports binary availability');

    // 10. Security Negative Control: unknown tool name rejected fail-closed
    const unknownToolResp = await client.request({
      jsonrpc: '2.0',
      id: 14,
      method: 'tools/call',
      params: { name: 'noble_arbitrary_shell_exec', arguments: {} },
    });
    assert(
      unknownToolResp.error &&
        unknownToolResp.error.code === -32602 &&
        unknownToolResp.error.data.error_code === 'E_MCP_UNKNOWN_TOOL',
      'unknown tool name rejected with E_MCP_UNKNOWN_TOOL',
    );

    // 11. Security Negative Control: unknown JSON-RPC method rejected (-32601)
    const unknownMethodResp = await client.request({
      jsonrpc: '2.0',
      id: 15,
      method: 'noble/unregistered',
    });
    assert(unknownMethodResp.error && unknownMethodResp.error.code === -32601, 'unknown method returns -32601');

    // 12. Security Negative Control: path traversal (../../../etc/passwd) rejected fail-closed
    const travSpecResp = await client.request({
      jsonrpc: '2.0',
      id: 16,
      method: 'tools/call',
      params: {
        name: 'noble_spec_break',
        arguments: { dossier: '../../../etc/passwd' },
      },
    });
    assert(
      travSpecResp.error &&
        travSpecResp.error.code === -32602 &&
        travSpecResp.error.data.error_code === 'E_MCP_PATH_TRAVERSAL',
      'path traversal in noble_spec_break rejected with E_MCP_PATH_TRAVERSAL',
    );

    const travSsaResp = await client.request({
      jsonrpc: '2.0',
      id: 17,
      method: 'tools/call',
      params: {
        name: 'noble_ca_hash_ssa',
        arguments: { ssa: '../../../etc/passwd' },
      },
    });
    assert(
      travSsaResp.error &&
        travSsaResp.error.code === -32602 &&
        travSsaResp.error.data.error_code === 'E_MCP_PATH_TRAVERSAL',
      'path traversal in noble_ca_hash_ssa rejected with E_MCP_PATH_TRAVERSAL',
    );

    const absOutsideResp = await client.request({
      jsonrpc: '2.0',
      id: 18,
      method: 'tools/call',
      params: {
        name: 'noble_synth_check',
        arguments: {
          dossier: '/etc/passwd',
          ssa: 'kernels/os/os_cap_arena.nssa',
        },
      },
    });
    assert(
      absOutsideResp.error &&
        absOutsideResp.error.code === -32602 &&
        absOutsideResp.error.data.error_code === 'E_MCP_PATH_OUTSIDE_REPO',
      'absolute path outside repo rejected with E_MCP_PATH_OUTSIDE_REPO',
    );

    // 13. Security Negative Control: symlink escape outside repo rejected fail-closed
    fs.symlinkSync('/etc/hosts', symlinkJsonPath);
    fs.symlinkSync('/etc/hosts', symlinkSsaPath);

    const symSpecResp = await client.request({
      jsonrpc: '2.0',
      id: 19,
      method: 'tools/call',
      params: {
        name: 'noble_spec_break',
        arguments: { dossier: path.relative(REPO_ROOT, symlinkJsonPath) },
      },
    });
    assert(
      symSpecResp.error &&
        symSpecResp.error.code === -32602 &&
        symSpecResp.error.data.error_code === 'E_MCP_SYMLINK_ESCAPE',
      'symlink escape in noble_spec_break rejected with E_MCP_SYMLINK_ESCAPE',
    );

    const symSsaResp = await client.request({
      jsonrpc: '2.0',
      id: 20,
      method: 'tools/call',
      params: {
        name: 'noble_ca_hash_ssa',
        arguments: { ssa: path.relative(REPO_ROOT, symlinkSsaPath) },
      },
    });
    assert(
      symSsaResp.error &&
        symSsaResp.error.code === -32602 &&
        symSsaResp.error.data.error_code === 'E_MCP_SYMLINK_ESCAPE',
      'symlink escape in noble_ca_hash_ssa rejected with E_MCP_SYMLINK_ESCAPE',
    );

    // 14. Security Negative Control: malformed JSON (-32700) & invalid JSON-RPC (-32600)
    const parseErrResp = await client.requestRaw('{not-valid-json');
    assert(
      parseErrResp.jsonrpc === '2.0' &&
        parseErrResp.id === null &&
        parseErrResp.error &&
        parseErrResp.error.code === -32700,
      'malformed JSON rejected with -32700',
    );

    const invalidReqVersionResp = await client.request({
      jsonrpc: '1.0',
      id: 21,
      method: 'ping',
    });
    assert(
      invalidReqVersionResp.error && invalidReqVersionResp.error.code === -32600,
      'jsonrpc !== "2.0" rejected with -32600',
    );

    const invalidReqArrayResp = await client.request([1, 2, 3]);
    assert(
      invalidReqArrayResp.error && invalidReqArrayResp.error.code === -32600,
      'JSON array request rejected with -32600',
    );

    const invalidReqMissingMethod = await client.request({
      jsonrpc: '2.0',
      id: 22,
    });
    assert(
      invalidReqMissingMethod.error && invalidReqMissingMethod.error.code === -32600,
      'missing method rejected with -32600',
    );

    // 15. Security Negative Control: noble_vermilion_status closed module allowlist
    const badVermilionModResp = await client.request({
      jsonrpc: '2.0',
      id: 23,
      method: 'tools/call',
      params: {
        name: 'noble_vermilion_status',
        arguments: { modules: ['extent_math', '../evil'] },
      },
    });
    assert(
      badVermilionModResp.error &&
        badVermilionModResp.error.code === -32602 &&
        badVermilionModResp.error.data.error_code === 'E_MCP_UNKNOWN_MODULE',
      'unknown vermilion module rejected with E_MCP_UNKNOWN_MODULE',
    );

    const conflictVermilionResp = await client.request({
      jsonrpc: '2.0',
      id: 24,
      method: 'tools/call',
      params: {
        name: 'noble_vermilion_status',
        arguments: { all_modules: true, modules: ['extent_math'] },
      },
    });
    assert(
      conflictVermilionResp.error && conflictVermilionResp.error.code === -32602,
      'conflicting all_modules + modules rejected with -32602',
    );

    // 16. Security Negative Control (P1-3): > 16 vermilion modules rejected fail-closed
    const tooManyModsResp = await client.request({
      jsonrpc: '2.0',
      id: 25,
      method: 'tools/call',
      params: {
        name: 'noble_vermilion_status',
        arguments: { modules: Array(MAX_VERMILION_MODULES + 1).fill('extent_math') },
      },
    });
    assert(
      tooManyModsResp.error &&
        tooManyModsResp.error.code === -32602 &&
        tooManyModsResp.error.data.error_code === 'E_MCP_TOO_MANY_MODULES',
      `> ${MAX_VERMILION_MODULES} vermilion modules rejected with E_MCP_TOO_MANY_MODULES`,
    );

    // 17. Security Negative Control (P1-3): oversized stdin line (> 1 MiB) rejected with -32600 + clean recovery
    const oversizedPayload = `{"jsonrpc":"2.0","id":26,"method":"ping","params":{"pad":"${'A'.repeat(MAX_MCP_LINE_BYTES + 1024)}"}}`;
    const oversizedResp = await client.requestRaw(oversizedPayload);
    assert(
      oversizedResp.jsonrpc === '2.0' &&
        oversizedResp.id === null &&
        oversizedResp.error &&
        oversizedResp.error.code === -32600 &&
        oversizedResp.error.data.error_code === 'E_MCP_LINE_TOO_LARGE',
      'oversized (> 1 MiB) stdin JSON-RPC line rejected fail-closed with -32600 / E_MCP_LINE_TOO_LARGE',
    );
    const recoveryPing = await client.request({
      jsonrpc: '2.0',
      id: 27,
      method: 'ping',
    });
    assert(
      recoveryPing.id === 27 && recoveryPing.result && !recoveryPing.error,
      'stdio server recovers cleanly after rejecting oversized line',
    );

    // 18. Security Negative Control (P2-3): symlinked skills/ root dir rejected fail-closed
    const symSkillsTmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-mcp-symskills-'));
    try {
      fs.symlinkSync(path.join(REPO_ROOT, 'skills'), path.join(symSkillsTmp, 'skills'));
      const symServer = createNobleMcpServer({ repoRootReal: fs.realpathSync(symSkillsTmp) });
      const symSkillResp = symServer.handleJsonRpcMessage({
        jsonrpc: '2.0',
        id: 28,
        method: 'tools/call',
        params: { name: 'noble_skill_get', arguments: { name: 'noble-boundary-audit' } },
      });
      assert(
        symSkillResp.error &&
          symSkillResp.error.code === -32602 &&
          symSkillResp.error.data.error_code === 'E_MCP_SYMLINK_ESCAPE',
        'symlinked skills/ root dir rejected fail-closed with E_MCP_SYMLINK_ESCAPE',
      );
    } finally {
      fs.rmSync(symSkillsTmp, { recursive: true, force: true });
    }

    // 19. Security Negative Control (P1-4): scripts/noble option-injection & ancestor-symlink rejection
    const nobleCliTmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-cli-skill-smoke-'));
    try {
      const nobleBin = path.join(REPO_ROOT, 'scripts', 'noble');

      // 19a. `--target -t` rejected cleanly (no GNU option injection)
      const optInj = spawnSync('bash', [nobleBin, 'skill', 'install', '--target', '-t', '--skill', 'noble-boundary-audit'], {
        cwd: nobleCliTmp,
        encoding: 'utf8',
      });
      assert(
        optInj.status !== 0 && optInj.stderr.includes('E_SKILL_INVALID_TARGET'),
        `scripts/noble --target -t rejected with E_SKILL_INVALID_TARGET (status=${optInj.status}, stderr=${optInj.stderr})`,
      );

      // 19b. `--target ./-t` installs safely via `--` on mkdir/install
      const dashLiteral = spawnSync('bash', [nobleBin, 'skill', 'install', '--target', './-t', '--skill', 'noble-boundary-audit'], {
        cwd: nobleCliTmp,
        encoding: 'utf8',
      });
      assert(
        dashLiteral.status === 0 &&
          fs.existsSync(path.join(nobleCliTmp, '-t', 'noble-boundary-audit', 'SKILL.md')),
        `scripts/noble --target ./-t installs safely via -- (status=${dashLiteral.status}, stderr=${dashLiteral.stderr})`,
      );

      // 19c. `--target <tmp>/symlink_dir/new_sub` rejected before mkdir -p (ancestor symlink walk)
      const realDir = path.join(nobleCliTmp, 'real_target');
      const symDir = path.join(nobleCliTmp, 'symlink_dir');
      fs.mkdirSync(realDir);
      fs.symlinkSync(realDir, symDir);
      const ancestorSym = spawnSync(
        'bash',
        [nobleBin, 'skill', 'install', '--target', path.join(symDir, 'new_sub'), '--skill', 'noble-boundary-audit'],
        { cwd: nobleCliTmp, encoding: 'utf8' },
      );
      assert(
        ancestorSym.status !== 0 &&
          ancestorSym.stderr.includes('E_SKILL_SYMLINK_TARGET') &&
          !fs.existsSync(path.join(realDir, 'new_sub')),
        `scripts/noble rejects symlink ancestor before mkdir -p (status=${ancestorSym.status}, stderr=${ancestorSym.stderr})`,
      );
    } finally {
      fs.rmSync(nobleCliTmp, { recursive: true, force: true });
    }

    // 20. Trust boundary static assertion on server.mjs
    const serverSrc = fs.readFileSync(SERVER_PATH, 'utf8');
    assert(
      !/independent_kernel_verified\s*:\s*true/.test(serverSrc),
      'untrusted server.mjs must NEVER fabricate independent_kernel_verified: true',
    );

    console.log(
      JSON.stringify(
        {
          schema: 'noble-mcp-test-report/v1',
          passed: true,
          assertions_passed: assertions,
          tools_verified: EXPECTED_TOOLS.length,
          skills_verified: EXPECTED_SKILLS.length,
          hygiene_prod_loc: hygienePayload.prod_loc,
        },
        null,
        2,
      ),
    );
  } finally {
    try {
      if (fs.existsSync(symlinkJsonPath) || fs.lstatSync(symlinkJsonPath)) {
        fs.unlinkSync(symlinkJsonPath);
      }
    } catch {
      // ignore if already absent
    }
    try {
      if (fs.existsSync(symlinkSsaPath) || fs.lstatSync(symlinkSsaPath)) {
        fs.unlinkSync(symlinkSsaPath);
      }
    } catch {
      // ignore if already absent
    }
    await client.close();
  }
}

runTests().catch((err) => {
  console.error(err instanceof Error ? err.stack || err.message : String(err));
  process.exit(1);
});
