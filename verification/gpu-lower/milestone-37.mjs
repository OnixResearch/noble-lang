#!/usr/bin/env bun
/**
 * GPU-HW-37: Real JSON-RPC 2.0 `noble-lsp` Language Server + Unified `check` CLI Verification
 *
 * Acts as a real LSP 3.17 client over framed `Content-Length: N\r\n\r\n` stdio pipes
 * connected to `noble-gpu-lower lsp`, and verifies `noble-gpu-lower check <FILE.nssa> --verify-alive2`:
 *  1. Lifecycle: `initialize` (capabilities check) -> `initialized`
 *  2. Live Diagnostics: `textDocument/didOpen` on valid multi-function `struct`+`slice` `.nssa`
 *     -> asserts `textDocument/publishDiagnostics` has `0` errors
 *  3. Hover (`textDocument/hover`):
 *     - `fn` name (`parse_hdr`) -> signature + 64-hex `alpha_blake3` + `zero_alloca` + `noalias`
 *     - `struct` name (`FrameHdr`) -> fields + flat zero-`alloca` layout
 *     - SSA `%var` bindings/uses (`%hdr`: `struct FrameHdr`, `%frames`: `Buffer`, `%in_s`: `Slice`, `%w`: `i64`)
 *  4. Go-to-Definition (`textDocument/definition`):
 *     - `call parse_hdr(%w)` -> exact `(uri, range)` of `fn parse_hdr`
 *     - `struct.new FrameHdr` -> exact `(uri, range)` of `struct FrameHdr`
 *     - parameter type `FrameHdr` in `fn hdr_magic(%h: FrameHdr)` -> exact `(uri, range)` of `struct FrameHdr`
 *  5. Code Actions + Live Alive2 v21.0 (`textDocument/codeAction` + `workspace/executeCommand` `noble.verifyAlive2`):
 *     - Verifies `"Verify with Alive2 v21.0"` code action returned
 *     - Executes `noble.verifyAlive2` live on `parse_hdr` AND `score_frame` -> `outcome === "sound"`
 *  6. Live `textDocument/didChange` Diagnostics:
 *     - Edit 1: `E_SSA_REDEF` -> exact line + code
 *     - Edit 2: `E_STRUCT_UNKNOWN_FIELD` -> exact line + code
 *     - Edit 3: `E_AFFINE_ALIAS_VIOLATION` -> exact line + code
 *     - Restore valid code -> diagnostics clear back to `[]`
 *  7. Clean `shutdown` -> `exit` (exit code 0)
 *  8. Unified CLI: `noble-gpu-lower check <FILE.nssa> --verify-alive2` (valid + negative control)
 */

import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TARGET_DIR =
  process.env.CARGO_TARGET_DIR ||
  (fs.existsSync('/home/brittonr/.cargo-target-hw37/release/noble-gpu-lower')
    ? '/home/brittonr/.cargo-target-hw37'
    : '/home/brittonr/.cargo-target');

const LOWER_BIN = fs.existsSync(`${TARGET_DIR}/release/noble-gpu-lower`)
  ? `${TARGET_DIR}/release/noble-gpu-lower`
  : `${TARGET_DIR}/debug/noble-gpu-lower`;

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function findPos(source, lineMatch, token) {
  const lines = source.split('\n');
  const line = lines.findIndex((l) => l.includes(lineMatch));
  assert(line >= 0, `could not find line matching: ${lineMatch}`);
  const character = lines[line].indexOf(token);
  assert(character >= 0, `could not find token "${token}" on line ${line}: ${lines[line]}`);
  return { line, character };
}

class LspClient {
  constructor(binPath) {
    this.child = spawn(binPath, ['lsp'], {
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    this.nextId = 1;
    this.buf = Buffer.alloc(0);
    this.pending = new Map();
    this.notifications = [];
    this.notifWaiters = [];
    this.stderrChunks = [];

    this.exitPromise = new Promise((resolve) => {
      this.child.on('exit', (code, signal) => resolve({ code, signal }));
    });

    this.child.stderr.on('data', (chunk) => {
      this.stderrChunks.push(chunk.toString('utf8'));
    });

    this.child.stdout.on('data', (chunk) => {
      this.buf = Buffer.concat([this.buf, chunk]);
      this.drainBuffer();
    });
  }

  drainBuffer() {
    while (true) {
      const headerEnd = this.buf.indexOf('\r\n\r\n');
      if (headerEnd === -1) return;
      const headerStr = this.buf.subarray(0, headerEnd).toString('ascii');
      let contentLength = -1;
      for (const line of headerStr.split('\r\n')) {
        const m = /^Content-Length:\s*(\d+)$/i.exec(line.trim());
        if (m) contentLength = Number(m[1]);
      }
      assert(contentLength >= 0, `invalid LSP headers from server: ${JSON.stringify(headerStr)}`);
      const msgEnd = headerEnd + 4 + contentLength;
      if (this.buf.length < msgEnd) return;

      const bodyBytes = this.buf.subarray(headerEnd + 4, msgEnd);
      this.buf = this.buf.subarray(msgEnd);
      const msg = JSON.parse(bodyBytes.toString('utf8'));
      this.dispatchIncoming(msg);
    }
  }

  dispatchIncoming(msg) {
    if (msg.id !== undefined && msg.id !== null && this.pending.has(msg.id)) {
      const { resolve, reject, timer } = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      clearTimeout(timer);
      if (msg.error) {
        reject(new Error(`LSP error ${msg.error.code}: ${msg.error.message}`));
      } else {
        resolve(msg.result);
      }
      return;
    }
    if (msg.method) {
      const idx = this.notifWaiters.findIndex(
        (w) => w.method === msg.method && (!w.pred || w.pred(msg.params))
      );
      if (idx >= 0) {
        const waiter = this.notifWaiters.splice(idx, 1)[0];
        clearTimeout(waiter.timer);
        waiter.resolve(msg.params);
      } else {
        this.notifications.push(msg);
      }
    }
  }

  sendRaw(obj) {
    const json = JSON.stringify(obj);
    const bytes = Buffer.from(json, 'utf8');
    const frame = Buffer.concat([
      Buffer.from(`Content-Length: ${bytes.length}\r\n\r\n`, 'ascii'),
      bytes,
    ]);
    this.child.stdin.write(frame);
  }

  request(method, params, timeoutMs = 30000) {
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error(`Timed out waiting for response to ${method} (id=${id})`));
      }, timeoutMs);
      this.pending.set(id, { resolve, reject, timer });
      this.sendRaw({ jsonrpc: '2.0', id, method, params });
    });
  }

  notify(method, params) {
    this.sendRaw({ jsonrpc: '2.0', method, params });
  }

  waitForNotification(method, pred = null, timeoutMs = 15000) {
    const existingIdx = this.notifications.findIndex(
      (n) => n.method === method && (!pred || pred(n.params))
    );
    if (existingIdx >= 0) {
      return Promise.resolve(this.notifications.splice(existingIdx, 1)[0].params);
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        const idx = this.notifWaiters.indexOf(waiter);
        if (idx >= 0) this.notifWaiters.splice(idx, 1);
        reject(new Error(`Timed out waiting for notification ${method}`));
      }, timeoutMs);
      const waiter = { method, pred, resolve, reject, timer };
      this.notifWaiters.push(waiter);
    });
  }

  kill() {
    if (!this.child.killed) this.child.kill('SIGKILL');
  }
}

const VALID_NSSA = `// Multi-function .nssa wire-frame validator module for GPU-HW-37 LSP
struct FrameHdr {
  magic: i64,
  len: i64,
  flags: i64,
}

fn parse_hdr(%w: i64) -> FrameHdr {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %flags_raw = i64.shr %w, 16
  %flags = i64.and %flags_raw, 65535
  %hdr = struct.new FrameHdr { magic: %magic, len: %len, flags: %flags }
  ret %hdr
}

fn hdr_magic(%h: FrameHdr) -> i64 {
  %m = struct.get %h, magic
  ret %m
}

fn score_frame(%w: i64) -> i64 {
  %hdr = call parse_hdr(%w)
  %m = call hdr_magic(%hdr)
  %l = struct.get %hdr, len
  %f = struct.get %hdr, flags
  %is_magic = i64.eq %m, 20034
  %len_ok = i64.lt %l, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %xf = i64.xor %w, %f
    %x = i64.xor %xf, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %l, 3735879680
    yield %err
  }
  ret %tag
}

fn validate_stream(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %in_s = slice.view %frames, 0, %n
  %out_s = slice.view %out_tags, 0, %n
  %digest = iterate %n (%i, %acc = 0) {
    %w = slice.load %in_s, %i
    %tag = call score_frame(%w)
    slice.store %out_s, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
`;

async function main() {
  assert(
    fs.existsSync(LOWER_BIN),
    `noble-gpu-lower binary missing at ${LOWER_BIN} (build with CARGO_TARGET_DIR=${TARGET_DIR})`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw37_'));
  const client = new LspClient(LOWER_BIN);

  try {
    console.log('=== GPU-HW-37: Real JSON-RPC 2.0 noble-lsp + check CLI ===');

    // 1. LSP Lifecycle: initialize -> initialized
    const initRes = await client.request('initialize', {
      processId: process.pid,
      rootUri: `file://${tmpDir}`,
      capabilities: {},
    });
    assert(initRes.capabilities.textDocumentSync === 1, 'expected textDocumentSync === 1 (Full)');
    assert(initRes.capabilities.hoverProvider === true, 'expected hoverProvider === true');
    assert(initRes.capabilities.definitionProvider === true, 'expected definitionProvider === true');
    assert(initRes.capabilities.codeActionProvider === true, 'expected codeActionProvider === true');
    assert(
      Array.isArray(initRes.capabilities.executeCommandProvider?.commands) &&
        initRes.capabilities.executeCommandProvider.commands.includes('noble.verifyAlive2'),
      `expected executeCommandProvider to advertise noble.verifyAlive2, got: ${JSON.stringify(initRes.capabilities)}`
    );
    client.notify('initialized', {});
    console.log('  [PASS] LSP 3.17 lifecycle: initialize -> initialized (all capabilities declared)');

    // 2. Open valid multi-function struct+slice .nssa document -> 0 diagnostics
    const nssaPath = path.join(tmpDir, 'wire_stream.nssa');
    fs.writeFileSync(nssaPath, VALID_NSSA);
    const docUri = `file://${nssaPath}`;

    const openDiagP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === docUri && p.version === 1
    );
    client.notify('textDocument/didOpen', {
      textDocument: {
        uri: docUri,
        languageId: 'nssa',
        version: 1,
        text: VALID_NSSA,
      },
    });
    const openDiag = await openDiagP;
    assert(
      Array.isArray(openDiag.diagnostics) && openDiag.diagnostics.length === 0,
      `expected 0 diagnostics on valid .nssa, got: ${JSON.stringify(openDiag.diagnostics)}`
    );
    console.log('  [PASS] textDocument/didOpen: valid multi-function struct+slice module -> 0 diagnostics');

    // 3. Hover tests on fn name, struct name, and %vars
    const parseHdrDeclPos = findPos(VALID_NSSA, 'fn parse_hdr(', 'parse_hdr');
    const hoverFn = await client.request('textDocument/hover', {
      textDocument: { uri: docUri },
      position: parseHdrDeclPos,
    });
    assert(hoverFn && hoverFn.contents?.value, 'expected hover response on fn parse_hdr');
    const hoverFnText = hoverFn.contents.value;
    assert(
      hoverFnText.includes('fn parse_hdr(%w: i64) -> FrameHdr'),
      `fn hover missing signature: ${hoverFnText}`
    );
    const alphaMatch = /alpha_blake3.*?`([0-9a-f]{64})`/.exec(hoverFnText);
    assert(alphaMatch, `fn hover missing 64-hex alpha_blake3: ${hoverFnText}`);
    const parseHdrAlpha = alphaMatch[1];
    assert(hoverFnText.includes('zero_alloca'), `fn hover missing zero_alloca status: ${hoverFnText}`);
    assert(hoverFnText.includes('noalias'), `fn hover missing noalias provenance: ${hoverFnText}`);

    const structDeclPos = findPos(VALID_NSSA, 'struct FrameHdr {', 'FrameHdr');
    const hoverStruct = await client.request('textDocument/hover', {
      textDocument: { uri: docUri },
      position: structDeclPos,
    });
    assert(hoverStruct && hoverStruct.contents?.value, 'expected hover response on struct FrameHdr');
    const hoverStructText = hoverStruct.contents.value;
    assert(
      hoverStructText.includes('magic: i64') &&
        hoverStructText.includes('len: i64') &&
        hoverStructText.includes('flags: i64') &&
        hoverStructText.includes('%struct.FrameHdr = type { i64, i64, i64 }'),
      `struct hover missing fields/layout: ${hoverStructText}`
    );

    const hdrVarPos = findPos(VALID_NSSA, '%hdr = call parse_hdr', '%hdr');
    const hoverHdrVar = await client.request('textDocument/hover', {
      textDocument: { uri: docUri },
      position: hdrVarPos,
    });
    assert(
      hoverHdrVar?.contents?.value?.includes('struct FrameHdr') &&
        hoverHdrVar.contents.value.includes(`line ${hdrVarPos.line + 1}`),
      `%hdr hover missing type/line: ${JSON.stringify(hoverHdrVar)}`
    );

    const bufVarPos = findPos(VALID_NSSA, '%in_s = slice.view %frames', '%frames');
    const hoverBufVar = await client.request('textDocument/hover', {
      textDocument: { uri: docUri },
      position: bufVarPos,
    });
    assert(
      hoverBufVar?.contents?.value?.includes('Buffer'),
      `%frames hover missing Buffer type: ${JSON.stringify(hoverBufVar)}`
    );

    const sliceVarPos = findPos(VALID_NSSA, '%w = slice.load %in_s', '%in_s');
    const hoverSliceVar = await client.request('textDocument/hover', {
      textDocument: { uri: docUri },
      position: sliceVarPos,
    });
    assert(
      hoverSliceVar?.contents?.value?.includes('Slice'),
      `%in_s hover missing Slice type: ${JSON.stringify(hoverSliceVar)}`
    );

    console.log(
      `  [PASS] textDocument/hover: fn parse_hdr (alpha_blake3=${parseHdrAlpha.slice(0, 12)}...), struct FrameHdr, %hdr (struct FrameHdr), %frames (Buffer), %in_s (Slice)`
    );

    // 4. Go-to-Definition on callsite, struct.new, and parameter type annotation
    const callParsePos = findPos(VALID_NSSA, '%hdr = call parse_hdr(%w)', 'parse_hdr');
    const defCall = await client.request('textDocument/definition', {
      textDocument: { uri: docUri },
      position: callParsePos,
    });
    assert(
      defCall &&
        defCall.uri === docUri &&
        defCall.range.start.line === parseHdrDeclPos.line &&
        defCall.range.start.character === parseHdrDeclPos.character,
      `definition on call parse_hdr mismatch: got ${JSON.stringify(defCall)}, expected ${JSON.stringify(parseHdrDeclPos)}`
    );

    const structNewPos = findPos(VALID_NSSA, '%hdr = struct.new FrameHdr', 'FrameHdr');
    const defStructNew = await client.request('textDocument/definition', {
      textDocument: { uri: docUri },
      position: structNewPos,
    });
    assert(
      defStructNew &&
        defStructNew.uri === docUri &&
        defStructNew.range.start.line === structDeclPos.line &&
        defStructNew.range.start.character === structDeclPos.character,
      `definition on struct.new FrameHdr mismatch: got ${JSON.stringify(defStructNew)}, expected ${JSON.stringify(structDeclPos)}`
    );

    const paramTypePos = findPos(VALID_NSSA, 'fn hdr_magic(%h: FrameHdr)', 'FrameHdr');
    const defParamType = await client.request('textDocument/definition', {
      textDocument: { uri: docUri },
      position: paramTypePos,
    });
    assert(
      defParamType &&
        defParamType.uri === docUri &&
        defParamType.range.start.line === structDeclPos.line &&
        defParamType.range.start.character === structDeclPos.character,
      `definition on param type FrameHdr mismatch: got ${JSON.stringify(defParamType)}`
    );
    console.log(
      `  [PASS] textDocument/definition: call parse_hdr -> L${defCall.range.start.line}:C${defCall.range.start.character}, struct.new FrameHdr & param FrameHdr -> L${defStructNew.range.start.line}:C${defStructNew.range.start.character}`
    );

    // 5. Code Actions + Live Alive2 v21.0 Execution
    const codeActions = await client.request('textDocument/codeAction', {
      textDocument: { uri: docUri },
      range: {
        start: { line: parseHdrDeclPos.line, character: 0 },
        end: { line: parseHdrDeclPos.line + 8, character: 1 },
      },
      context: { diagnostics: [] },
    });
    assert(
      Array.isArray(codeActions) && codeActions.length >= 1,
      `expected >= 1 codeAction, got: ${JSON.stringify(codeActions)}`
    );
    const verifyAction = codeActions.find(
      (a) =>
        a.title?.includes('Verify with Alive2 v21.0') &&
        a.command?.command === 'noble.verifyAlive2'
    );
    assert(verifyAction, `missing "Verify with Alive2 v21.0" code action: ${JSON.stringify(codeActions)}`);

    const aliveResParse = await client.request('workspace/executeCommand', {
      command: verifyAction.command.command,
      arguments: verifyAction.command.arguments,
    });
    assert(
      aliveResParse.status === 'ok' &&
        aliveResParse.outcome === 'sound' &&
        aliveResParse.fn_name === 'parse_hdr' &&
        aliveResParse.alpha_blake3 === parseHdrAlpha,
      `Alive2 executeCommand failed for parse_hdr: ${JSON.stringify(aliveResParse)}`
    );

    // Also verify cross-function caller `score_frame` live via Alive2 v21.0
    const aliveResScore = await client.request('workspace/executeCommand', {
      command: 'noble.verifyAlive2',
      arguments: [{ uri: docUri, fn_name: 'score_frame' }],
    });
    assert(
      aliveResScore.status === 'ok' &&
        aliveResScore.outcome === 'sound' &&
        aliveResScore.fn_name === 'score_frame',
      `Alive2 executeCommand failed for score_frame: ${JSON.stringify(aliveResScore)}`
    );
    console.log(
      `  [PASS] textDocument/codeAction + executeCommand(noble.verifyAlive2): parse_hdr (${aliveResParse.alive2_mode}) & score_frame (${aliveResScore.alive2_mode}) BOTH Alive2 v21.0 SOUND`
    );

    // 6. Live didChange diagnostics for 3 error classes
    // 6a. E_SSA_REDEF
    const badRedefSrc = VALID_NSSA.replace(
      '  %magic = i64.and %magic_raw, 65535',
      '  %magic = i64.and %magic_raw, 65535\n  %magic = i64.add %magic, 1'
    );
    const expectedRedefLine = findPos(badRedefSrc, '%magic = i64.add %magic, 1', '%magic').line;
    const diagRedefP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === docUri && p.version === 2
    );
    client.notify('textDocument/didChange', {
      textDocument: { uri: docUri, version: 2 },
      contentChanges: [{ text: badRedefSrc }],
    });
    const diagRedef = await diagRedefP;
    assert(
      diagRedef.diagnostics.length === 1 &&
        diagRedef.diagnostics[0].severity === 1 &&
        diagRedef.diagnostics[0].code === 'E_SSA_REDEF' &&
        diagRedef.diagnostics[0].range.start.line === expectedRedefLine,
      `E_SSA_REDEF diagnostic mismatch (expected line ${expectedRedefLine}): ${JSON.stringify(diagRedef)}`
    );

    // 6b. E_STRUCT_UNKNOWN_FIELD
    const badFieldSrc = VALID_NSSA.replace(
      '  %l = struct.get %hdr, len',
      '  %l = struct.get %hdr, bogus_field'
    );
    const expectedFieldLine = findPos(badFieldSrc, 'bogus_field', 'bogus_field').line;
    const diagFieldP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === docUri && p.version === 3
    );
    client.notify('textDocument/didChange', {
      textDocument: { uri: docUri, version: 3 },
      contentChanges: [{ text: badFieldSrc }],
    });
    const diagField = await diagFieldP;
    assert(
      diagField.diagnostics.length === 1 &&
        diagField.diagnostics[0].severity === 1 &&
        diagField.diagnostics[0].code === 'E_STRUCT_UNKNOWN_FIELD' &&
        diagField.diagnostics[0].range.start.line === expectedFieldLine,
      `E_STRUCT_UNKNOWN_FIELD diagnostic mismatch (expected line ${expectedFieldLine}): ${JSON.stringify(diagField)}`
    );

    // 6c. E_AFFINE_ALIAS_VIOLATION
    const badAliasSrc = `${VALID_NSSA}
fn copy_pair(buf %a, buf %b) -> i64 {
  %v = buf.load %a, 0
  buf.store %b, 0, %v
  ret %v
}

fn bad_alias_caller(buf %b0) -> i64 {
  %r = call copy_pair(%b0, %b0)
  ret %r
}
`;
    const expectedAliasLine = findPos(badAliasSrc, 'call copy_pair(%b0, %b0)', 'copy_pair').line;
    const diagAliasP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === docUri && p.version === 4
    );
    client.notify('textDocument/didChange', {
      textDocument: { uri: docUri, version: 4 },
      contentChanges: [{ text: badAliasSrc }],
    });
    const diagAlias = await diagAliasP;
    assert(
      diagAlias.diagnostics.length === 1 &&
        diagAlias.diagnostics[0].severity === 1 &&
        diagAlias.diagnostics[0].code === 'E_AFFINE_ALIAS_VIOLATION' &&
        diagAlias.diagnostics[0].range.start.line === expectedAliasLine,
      `E_AFFINE_ALIAS_VIOLATION diagnostic mismatch (expected line ${expectedAliasLine}): ${JSON.stringify(diagAlias)}`
    );

    console.log(
      `  [PASS] Live didChange diagnostics: E_SSA_REDEF (L${expectedRedefLine}), E_STRUCT_UNKNOWN_FIELD (L${expectedFieldLine}), E_AFFINE_ALIAS_VIOLATION (L${expectedAliasLine})`
    );

    // 6d. Restore valid code -> diagnostics clear back to []
    const diagCleanP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === docUri && p.version === 5
    );
    client.notify('textDocument/didChange', {
      textDocument: { uri: docUri, version: 5 },
      contentChanges: [{ text: VALID_NSSA }],
    });
    const diagClean = await diagCleanP;
    assert(
      Array.isArray(diagClean.diagnostics) && diagClean.diagnostics.length === 0,
      `expected diagnostics to clear to [], got: ${JSON.stringify(diagClean.diagnostics)}`
    );
    console.log('  [PASS] Live didChange restore: diagnostics cleared back to []');

    // 7. Clean shutdown + exit
    const shutdownRes = await client.request('shutdown', null);
    assert(shutdownRes === null, `expected shutdown result null, got: ${JSON.stringify(shutdownRes)}`);
    client.notify('exit', null);
    const exitInfo = await client.exitPromise;
    assert(
      exitInfo.code === 0 && exitInfo.signal === null,
      `expected clean LSP exit code 0, got: ${JSON.stringify(exitInfo)} stderr=${client.stderrChunks.join('')}`
    );
    console.log('  [PASS] LSP shutdown -> exit cleanly terminated with code 0');

    // 8. Unified CLI: `noble-gpu-lower check <FILE.nssa> --verify-alive2`
    const checkRun = spawnSync(LOWER_BIN, ['check', nssaPath, '--verify-alive2'], {
      encoding: 'utf8',
      maxBuffer: 16 * 1024 * 1024,
    });
    assert(
      checkRun.status === 0,
      `noble-gpu-lower check --verify-alive2 failed (${checkRun.status}):\n${checkRun.stdout}\n${checkRun.stderr}`
    );
    const checkJson = JSON.parse(checkRun.stdout);
    assert(checkJson.status === 'ok' && checkJson.valid === true, `check status error: ${checkRun.stdout}`);
    assert(checkJson.diagnostics.length === 0, 'expected 0 diagnostics from check CLI');
    assert(checkJson.zero_alloca === true, 'expected zero_alloca === true');
    assert(checkJson.affine_proven_disjoint === true, 'expected affine_proven_disjoint === true');
    assert(checkJson.symbols.structs.length === 1, 'expected 1 struct symbol');
    assert(checkJson.symbols.functions.length === 4, 'expected 4 function symbols');
    assert(
      checkJson.symbols.functions.every((f) => /^[0-9a-f]{64}$/.test(f.alpha_blake3)),
      'every function symbol must carry 64-hex alpha_blake3'
    );
    assert(
      checkJson.alive2?.status === 'ok' &&
        checkJson.alive2?.outcome === 'partial_sound' &&
        checkJson.alive2?.scope === 'partial' &&
        checkJson.alive2?.per_function?.validate_stream === 'skipped_loop' &&
        checkJson.alive2?.verified_functions?.length === 3 &&
        checkJson.alive2?.skipped_loop_functions?.includes('validate_stream'),
      `unexpected check --verify-alive2 payload: ${JSON.stringify(checkJson.alive2)}`
    );

    // Negative control for `check` CLI on invalid `.nssa`
    const badPath = path.join(tmpDir, 'bad_redef.nssa');
    fs.writeFileSync(badPath, badRedefSrc);
    const badCheckRun = spawnSync(LOWER_BIN, ['check', badPath], {
      encoding: 'utf8',
    });
    assert(badCheckRun.status === 1, `expected exit 1 on invalid check, got ${badCheckRun.status}`);
    const badCheckJson = JSON.parse(badCheckRun.stdout);
    assert(
      badCheckJson.status === 'error' &&
        badCheckJson.valid === false &&
        badCheckJson.diagnostics.length === 1 &&
        badCheckJson.diagnostics[0].code === 'E_SSA_REDEF',
      `unexpected negative check JSON: ${badCheckRun.stdout}`
    );
    console.log(
      `  [PASS] noble-gpu-lower check --verify-alive2: 4 fns, 1 struct, zero_alloca=true, affine_proven_disjoint=true, Alive2 SOUND (${checkJson.alive2.verified_functions.length} acyclic fns verified, loop fn skipped), negative control E_SSA_REDEF`
    );

    const summary = {
      status: 'pass',
      milestone: 'GPU-HW-37',
      binary: LOWER_BIN,
      lsp_capabilities: initRes.capabilities,
      hover: {
        fn_parse_hdr_alpha_blake3: parseHdrAlpha,
        struct_FrameHdr: 'verified',
        vars: ['%hdr: struct FrameHdr', '%frames: Buffer', '%in_s: Slice'],
      },
      definition: {
        call_parse_hdr: defCall.range.start,
        struct_new_FrameHdr: defStructNew.range.start,
        param_type_FrameHdr: defParamType.range.start,
      },
      alive2_lsp_execute_command: {
        parse_hdr: {
          outcome: aliveResParse.outcome,
          mode: aliveResParse.alive2_mode,
          elapsed_ms: aliveResParse.elapsed_ms,
        },
        score_frame: {
          outcome: aliveResScore.outcome,
          mode: aliveResScore.alive2_mode,
          elapsed_ms: aliveResScore.elapsed_ms,
        },
      },
      live_didchange_diagnostics: {
        E_SSA_REDEF_line: expectedRedefLine,
        E_STRUCT_UNKNOWN_FIELD_line: expectedFieldLine,
        E_AFFINE_ALIAS_VIOLATION_line: expectedAliasLine,
        cleared_on_restore: true,
      },
      check_cli: {
        valid: checkJson.valid,
        zero_alloca: checkJson.zero_alloca,
        affine_proven_disjoint: checkJson.affine_proven_disjoint,
        module_alpha_blake3: checkJson.module_alpha_blake3,
        alive2_outcome: checkJson.alive2.outcome,
        alive2_verified_count: checkJson.alive2.verified_functions.length,
        negative_control_code: badCheckJson.diagnostics[0].code,
      },
    };
    console.log('\nGPU-HW-37 SUMMARY:');
    console.log(JSON.stringify(summary, null, 2));
  } finally {
    client.kill();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
