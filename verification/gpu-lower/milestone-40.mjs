#!/usr/bin/env bun
/**
 * GPU-HW-40: Hash-Backed `noble-lsp` Verification
 * (Zero-Hash-Churn Instant Rename, Multi-Document Hash Index, & Cross-File `call #<hash>` Go-To-Definition)
 *
 * Acts as a real LSP 3.17 client over framed `Content-Length: N\r\n\r\n` stdio pipes
 * connected to `noble-gpu-lower lsp`, verifying:
 *  1. `initialize` declares `renameProvider: { prepareProvider: true }` and `referencesProvider: true`
 *  2. Opening TWO workspace `.nssa` documents (`lib_math.nssa` + `app_main.nssa` calling `poly_mix`
 *     AND `call #<hash_prefix>` without any filename import) -> 0 diagnostics on both
 *  3. Cross-file `textDocument/hover` on `call #<hash_prefix>` -> human nickname, `#<16-char>` & 64-hex
 *     `alpha_blake3`, defining URI + line, `zero_alloca`, and `noalias` provenance
 *  4. Cross-file `textDocument/definition` on `call #<hash_prefix>` -> jumps directly from
 *     `app_main.nssa` to `lib_math.nssa` exact `(line, character)`
 *  5. Cross-file `textDocument/references` -> finds callers across both files (both human name AND `#<hash>`)
 *  6. `prepareRename` + `rename` on SSA `%var` (`%t0` -> `%a_sq`) -> 0 diagnostics + bit-exact identical `alpha_blake3`
 *  7. Refusal tests: renaming to already-bound `%a` -> JSON-RPC error `E_SSA_REDEF`;
 *     invalid SSA name -> `E_PARSE_SSA_NAME`; immutable `#<hash>` -> `E_RENAME_IMMUTABLE_HASH`
 *  8. `prepareRename` + `rename` on `fn poly_mix` -> `fn poly_kernel` across BOTH documents ->
 *     0 diagnostics + 100% bit-exact zero-hash-churn for BOTH `poly_kernel` AND caller `run_kernel`
 *  9. Cross-file `struct Pair` -> `struct Vec2` & `enum Op` -> `enum Mode` rename (declarations,
 *     param types, `struct.new`, `enum.new`, `match` arms) -> 0 diagnostics + zero hash churn
 * 10. Workspace `rootUri` `.nssa` scan on `initialize` resolves `call #<hash>` to an unopened file on disk
 * 11. Clean `shutdown` -> `exit` (exit code 0)
 */

import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TARGET_DIR =
  process.env.CARGO_TARGET_DIR ||
  (fs.existsSync('/home/brittonr/.cargo-target-hw40/release/noble-gpu-lower')
    ? '/home/brittonr/.cargo-target-hw40'
    : '/home/brittonr/.cargo-target-hw40');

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

function applyTextEdits(source, edits) {
  const lines = source.split('\n');
  const lineOffsets = [];
  let off = 0;
  for (const line of lines) {
    lineOffsets.push(off);
    off += line.length + 1;
  }
  const posToOffset = (p) => lineOffsets[p.line] + p.character;
  const sorted = [...edits].sort((a, b) => {
    const da = posToOffset(b.range.start) - posToOffset(a.range.start);
    if (da !== 0) return da;
    return posToOffset(b.range.end) - posToOffset(a.range.end);
  });
  let out = source;
  for (const e of sorted) {
    const start = posToOffset(e.range.start);
    const end = posToOffset(e.range.end);
    out = out.slice(0, start) + e.newText + out.slice(end);
  }
  return out;
}

function applyWorkspaceEdit(docMap, wsEdit) {
  assert(wsEdit && wsEdit.changes && typeof wsEdit.changes === 'object', `invalid WorkspaceEdit: ${JSON.stringify(wsEdit)}`);
  const touched = [];
  for (const [uri, edits] of Object.entries(wsEdit.changes)) {
    assert(docMap.has(uri), `WorkspaceEdit referenced unknown URI: ${uri}`);
    docMap.set(uri, applyTextEdits(docMap.get(uri), edits));
    touched.push(uri);
  }
  return touched;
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
        const err = new Error(`LSP error ${msg.error.code}: ${msg.error.message}`);
        err.rpcError = msg.error;
        reject(err);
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

function extractAlphaHash(hoverRes, label) {
  assert(hoverRes && hoverRes.contents?.value, `expected hover response for ${label}`);
  const md = hoverRes.contents.value;
  const m = /alpha_blake3.*?`([0-9a-f]{64})`/.exec(md);
  assert(m, `hover for ${label} missing 64-hex alpha_blake3:\n${md}`);
  return { hash: m[1], markdown: md };
}

const LIB_MATH_NSSA = `// Library module defining Pair, Op, poly_mix, and pair_eval
struct Pair {
  x: i64,
  y: i64,
}

enum Op {
  Add,
  Scale(i64),
}

fn poly_mix(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %a, %a
  %t1 = i64.mul %b, 3
  %t2 = i64.add %t0, %t1
  ret %t2
}

fn pair_eval(%p: Pair, %op: Op) -> i64 {
  %px = struct.get %p, x
  %py = struct.get %p, y
  %res = match %op {
    Op::Add => {
      %s = i64.add %px, %py
      yield %s
    },
    Op::Scale(%k) => {
      %m = i64.mul %px, %k
      %s2 = i64.add %m, %py
      yield %s2
    }
  }
  ret %res
}
`;

async function main() {
  assert(
    fs.existsSync(LOWER_BIN),
    `noble-gpu-lower binary missing at ${LOWER_BIN} (build with CARGO_TARGET_DIR=${TARGET_DIR})`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw40_'));
  const client = new LspClient(LOWER_BIN);
  let scanClient = null;

  try {
    console.log('=== GPU-HW-40: Hash-Backed noble-lsp (Zero-Hash-Churn Rename & Cross-File #<hash>) ===');

    // 1. Initialize & check capabilities
    const initRes = await client.request('initialize', {
      processId: process.pid,
      rootUri: `file://${tmpDir}`,
      capabilities: {},
    });
    assert(initRes.capabilities.textDocumentSync === 1, 'expected textDocumentSync === 1');
    assert(initRes.capabilities.hoverProvider === true, 'expected hoverProvider === true');
    assert(initRes.capabilities.definitionProvider === true, 'expected definitionProvider === true');
    assert(initRes.capabilities.referencesProvider === true, 'expected referencesProvider === true');
    assert(
      initRes.capabilities.renameProvider?.prepareProvider === true,
      `expected renameProvider.prepareProvider === true, got: ${JSON.stringify(initRes.capabilities)}`
    );
    client.notify('initialized', {});
    console.log('  [PASS] initialize: renameProvider={prepareProvider:true}, referencesProvider=true, hover/definition/codeAction declared');

    // 2. Open lib_math.nssa -> 0 diagnostics
    const libPath = path.join(tmpDir, 'lib_math.nssa');
    const appPath = path.join(tmpDir, 'app_main.nssa');
    const libUri = `file://${libPath}`;
    const appUri = `file://${appPath}`;

    const docs = new Map();
    const versions = new Map();
    docs.set(libUri, LIB_MATH_NSSA);
    versions.set(libUri, 1);

    const openLibP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === libUri && p.version === 1
    );
    client.notify('textDocument/didOpen', {
      textDocument: {
        uri: libUri,
        languageId: 'nssa',
        version: 1,
        text: LIB_MATH_NSSA,
      },
    });
    const openLibDiag = await openLibP;
    assert(
      openLibDiag.diagnostics.length === 0,
      `expected 0 diagnostics on lib_math.nssa, got: ${JSON.stringify(openLibDiag.diagnostics)}`
    );

    // Get poly_mix canonical alpha_blake3 from hover
    const polyDeclPos = findPos(LIB_MATH_NSSA, 'fn poly_mix(', 'poly_mix');
    const hoverPolyInitial = await client.request('textDocument/hover', {
      textDocument: { uri: libUri },
      position: polyDeclPos,
    });
    const { hash: polyAlphaBefore, markdown: polyMdBefore } = extractAlphaHash(hoverPolyInitial, 'fn poly_mix');
    const polyShortHash = polyAlphaBefore.slice(0, 16);
    assert(polyMdBefore.includes('`poly_mix`'), `hover missing nickname: ${polyMdBefore}`);
    assert(polyMdBefore.includes(`#${polyShortHash}`), `hover missing #<16-char> hash: ${polyMdBefore}`);
    assert(polyMdBefore.includes(libUri), `hover missing defining URI: ${polyMdBefore}`);
    assert(polyMdBefore.includes('zero_alloca'), `hover missing zero_alloca: ${polyMdBefore}`);
    assert(polyMdBefore.includes('noalias'), `hover missing noalias: ${polyMdBefore}`);

    // Open app_main.nssa referencing BOTH `poly_mix` AND `call #<polyShortHash>` with ZERO filename imports!
    const APP_MAIN_NSSA = `// Caller module (no filename imports! calls poly_mix by name AND by content hash)
fn run_kernel(%u: i64, %v: i64) -> i64 {
  %p = struct.new Pair { x: %u, y: %v }
  %o = enum.new Op::Scale(5)
  %r0 = call pair_eval(%p, %o)
  %r1 = call poly_mix(%u, %v)
  %r2 = call #${polyShortHash}(%u, %v)
  %s1 = i64.add %r0, %r1
  %s2 = i64.add %s1, %r2
  ret %s2
}
`;
    docs.set(appUri, APP_MAIN_NSSA);
    versions.set(appUri, 1);

    const openAppP = client.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === appUri && p.version === 1
    );
    client.notify('textDocument/didOpen', {
      textDocument: {
        uri: appUri,
        languageId: 'nssa',
        version: 1,
        text: APP_MAIN_NSSA,
      },
    });
    const openAppDiag = await openAppP;
    assert(
      openAppDiag.diagnostics.length === 0,
      `expected 0 diagnostics on app_main.nssa (cross-file + #<hash>), got: ${JSON.stringify(openAppDiag.diagnostics)}`
    );

    const runKernelPos = findPos(APP_MAIN_NSSA, 'fn run_kernel(', 'run_kernel');
    const { hash: runKernelAlphaBefore } = extractAlphaHash(
      await client.request('textDocument/hover', {
        textDocument: { uri: appUri },
        position: runKernelPos,
      }),
      'fn run_kernel'
    );
    console.log(
      `  [PASS] Multi-document didOpen: lib_math.nssa + app_main.nssa (with call #${polyShortHash}) -> 0 diagnostics`
    );

    // 3. Cross-file hover on `call #<polyShortHash>` in app_main.nssa
    const hashCallPos = findPos(APP_MAIN_NSSA, `call #${polyShortHash}`, `#${polyShortHash}`);
    const hoverHashCall = await client.request('textDocument/hover', {
      textDocument: { uri: appUri },
      position: hashCallPos,
    });
    const { hash: hoverHashVal, markdown: hoverHashMd } = extractAlphaHash(hoverHashCall, `call #${polyShortHash}`);
    assert(hoverHashVal === polyAlphaBefore, `hash hover mismatch: ${hoverHashVal} !== ${polyAlphaBefore}`);
    assert(hoverHashMd.includes('`poly_mix`'), `hash hover missing nickname: ${hoverHashMd}`);
    assert(hoverHashMd.includes(libUri), `hash hover missing defining file URI: ${hoverHashMd}`);
    assert(hoverHashMd.includes(`line ${polyDeclPos.line + 1}`), `hash hover missing defining line: ${hoverHashMd}`);
    assert(hoverHashMd.includes('zero_alloca'), `hash hover missing zero_alloca: ${hoverHashMd}`);
    assert(hoverHashMd.includes('noalias'), `hash hover missing noalias: ${hoverHashMd}`);
    console.log(`  [PASS] Cross-file hover on call #${polyShortHash}: nickname=poly_mix, defining URI+line, zero_alloca & noalias`);

    // 4. Cross-file definition on `call #<polyShortHash>` jumps from app_main.nssa -> lib_math.nssa
    const defHashCall = await client.request('textDocument/definition', {
      textDocument: { uri: appUri },
      position: hashCallPos,
    });
    assert(
      defHashCall &&
        defHashCall.uri === libUri &&
        defHashCall.range.start.line === polyDeclPos.line &&
        defHashCall.range.start.character === polyDeclPos.character,
      `cross-file definition on call #${polyShortHash} mismatch: got ${JSON.stringify(defHashCall)}, expected ${libUri} L${polyDeclPos.line}:C${polyDeclPos.character}`
    );
    console.log(
      `  [PASS] Cross-file definition on call #${polyShortHash} -> lib_math.nssa L${defHashCall.range.start.line}:C${defHashCall.range.start.character}`
    );

    // 5. Cross-file references: finds decl + human-name caller + `#<hash>` caller across both files
    const nameCallPos = findPos(APP_MAIN_NSSA, 'call poly_mix(', 'poly_mix');
    const refsWithDecl = await client.request('textDocument/references', {
      textDocument: { uri: libUri },
      position: polyDeclPos,
      context: { includeDeclaration: true },
    });
    assert(
      Array.isArray(refsWithDecl) && refsWithDecl.length === 3,
      `expected 3 references (decl + name call + hash call), got: ${JSON.stringify(refsWithDecl)}`
    );
    assert(
      refsWithDecl.some((l) => l.uri === libUri && l.range.start.line === polyDeclPos.line) &&
        refsWithDecl.some((l) => l.uri === appUri && l.range.start.line === nameCallPos.line) &&
        refsWithDecl.some((l) => l.uri === appUri && l.range.start.line === hashCallPos.line),
      `missing expected cross-file reference locations: ${JSON.stringify(refsWithDecl)}`
    );

    const refsCallersOnly = await client.request('textDocument/references', {
      textDocument: { uri: appUri },
      position: hashCallPos,
      context: { includeDeclaration: false },
    });
    assert(
      Array.isArray(refsCallersOnly) && refsCallersOnly.length === 2,
      `expected 2 callers when includeDeclaration=false, got: ${JSON.stringify(refsCallersOnly)}`
    );
    console.log('  [PASS] Cross-file references: found both human-name caller AND #<hash> caller across workspace');

    // Helper to send didChange and assert 0 diagnostics
    async function syncChangedDocs(touchedUris) {
      for (const uri of touchedUris) {
        const nextVer = (versions.get(uri) || 1) + 1;
        versions.set(uri, nextVer);
        const diagP = client.waitForNotification(
          'textDocument/publishDiagnostics',
          (p) => p.uri === uri && p.version === nextVer
        );
        client.notify('textDocument/didChange', {
          textDocument: { uri, version: nextVer },
          contentChanges: [{ text: docs.get(uri) }],
        });
        const diag = await diagP;
        assert(
          diag.diagnostics.length === 0,
          `expected 0 diagnostics after rename didChange on ${uri}, got: ${JSON.stringify(diag.diagnostics)}\nSOURCE:\n${docs.get(uri)}`
        );
      }
    }

    // 6. Refusal test BEFORE rename: renaming `%t0` to already-bound `%a` -> E_SSA_REDEF
    const t0Pos = findPos(docs.get(libUri), '%t0 = i64.mul', '%t0');
    let redefErr = null;
    try {
      await client.request('textDocument/rename', {
        textDocument: { uri: libUri },
        position: t0Pos,
        newName: '%a',
      });
    } catch (e) {
      redefErr = e;
    }
    assert(
      redefErr && redefErr.message.includes('E_SSA_REDEF'),
      `expected E_SSA_REDEF error when renaming %t0 -> %a, got: ${redefErr}`
    );

    // Invalid SSA name refusal
    let invalidVarErr = null;
    try {
      await client.request('textDocument/rename', {
        textDocument: { uri: libUri },
        position: t0Pos,
        newName: 'missing_percent',
      });
    } catch (e) {
      invalidVarErr = e;
    }
    assert(
      invalidVarErr && invalidVarErr.message.includes('E_PARSE_SSA_NAME'),
      `expected E_PARSE_SSA_NAME error on invalid var name, got: ${invalidVarErr}`
    );

    // Immutable `#<hash>` rename refusal
    let hashRenameErr = null;
    try {
      await client.request('textDocument/rename', {
        textDocument: { uri: appUri },
        position: hashCallPos,
        newName: 'anything',
      });
    } catch (e) {
      hashRenameErr = e;
    }
    assert(
      hashRenameErr && hashRenameErr.message.includes('E_RENAME_IMMUTABLE_HASH'),
      `expected E_RENAME_IMMUTABLE_HASH error on hash call rename, got: ${hashRenameErr}`
    );
    console.log('  [PASS] Rename refusal tests: E_SSA_REDEF (%t0 -> %a), E_PARSE_SSA_NAME, E_RENAME_IMMUTABLE_HASH');

    // 7. Zero-Hash-Churn Instant Rename on SSA `%var`: `%t0` -> `%a_sq`
    const prepVar = await client.request('textDocument/prepareRename', {
      textDocument: { uri: libUri },
      position: t0Pos,
    });
    assert(
      prepVar && prepVar.placeholder === '%t0' && prepVar.range.start.line === t0Pos.line,
      `prepareRename on %t0 mismatch: ${JSON.stringify(prepVar)}`
    );

    const varEdit = await client.request('textDocument/rename', {
      textDocument: { uri: libUri },
      position: t0Pos,
      newName: '%a_sq',
    });
    const varTouched = applyWorkspaceEdit(docs, varEdit);
    assert(varTouched.length === 1 && varTouched[0] === libUri, `expected only lib_math edited: ${varTouched}`);
    assert(docs.get(libUri).includes('%a_sq = i64.mul %a, %a'), 'expected %t0 def renamed to %a_sq');
    assert(docs.get(libUri).includes('%t2 = i64.add %a_sq, %t1'), 'expected %t0 use renamed to %a_sq');
    await syncChangedDocs(varTouched);

    const { hash: polyAlphaAfterVar } = extractAlphaHash(
      await client.request('textDocument/hover', {
        textDocument: { uri: libUri },
        position: findPos(docs.get(libUri), 'fn poly_mix(', 'poly_mix'),
      }),
      'fn poly_mix after %var rename'
    );
    assert(
      polyAlphaAfterVar === polyAlphaBefore,
      `HASH CHURN ON %var RENAME! before=${polyAlphaBefore} after=${polyAlphaAfterVar}`
    );
    console.log(
      `  [PASS] prepareRename + rename %t0 -> %a_sq: 0 diagnostics, ZERO HASH CHURN (alpha_blake3=${polyAlphaAfterVar.slice(0, 16)} bit-exact)`
    );

    // 8. Cross-file Zero-Hash-Churn Rename on `fn poly_mix` -> `fn poly_kernel`
    const polyPos2 = findPos(docs.get(libUri), 'fn poly_mix(', 'poly_mix');
    const prepFn = await client.request('textDocument/prepareRename', {
      textDocument: { uri: libUri },
      position: polyPos2,
    });
    assert(prepFn && prepFn.placeholder === 'poly_mix', `prepareRename on fn poly_mix mismatch: ${JSON.stringify(prepFn)}`);

    const fnEdit = await client.request('textDocument/rename', {
      textDocument: { uri: libUri },
      position: polyPos2,
      newName: 'poly_kernel',
    });
    const fnTouched = applyWorkspaceEdit(docs, fnEdit);
    assert(
      fnTouched.includes(libUri) && fnTouched.includes(appUri),
      `expected fn rename to touch BOTH lib_math.nssa and app_main.nssa, got: ${JSON.stringify(fnTouched)}`
    );
    assert(docs.get(libUri).includes('fn poly_kernel('), 'lib_math.nssa missing renamed fn poly_kernel');
    assert(docs.get(appUri).includes('call poly_kernel(%u, %v)'), 'app_main.nssa missing renamed call poly_kernel');
    assert(
      docs.get(appUri).includes(`call #${polyShortHash}(%u, %v)`),
      'app_main.nssa must keep content-addressed call #<hash> unchanged!'
    );
    await syncChangedDocs([libUri, appUri]);

    const polyKernelPos = findPos(docs.get(libUri), 'fn poly_kernel(', 'poly_kernel');
    const { hash: polyAlphaAfterFn } = extractAlphaHash(
      await client.request('textDocument/hover', {
        textDocument: { uri: libUri },
        position: polyKernelPos,
      }),
      'fn poly_kernel after fn rename'
    );
    const { hash: runKernelAlphaAfterFn } = extractAlphaHash(
      await client.request('textDocument/hover', {
        textDocument: { uri: appUri },
        position: findPos(docs.get(appUri), 'fn run_kernel(', 'run_kernel'),
      }),
      'fn run_kernel after fn rename'
    );
    assert(
      polyAlphaAfterFn === polyAlphaBefore,
      `HASH CHURN ON fn RENAME (callee)! before=${polyAlphaBefore} after=${polyAlphaAfterFn}`
    );
    assert(
      runKernelAlphaAfterFn === runKernelAlphaBefore,
      `HASH CHURN ON fn RENAME (caller)! before=${runKernelAlphaBefore} after=${runKernelAlphaAfterFn}`
    );

    // Verify hover on `call #<polyShortHash>` now shows updated nickname `poly_kernel` with same hash!
    const hoverHashAfterRename = await client.request('textDocument/hover', {
      textDocument: { uri: appUri },
      position: findPos(docs.get(appUri), `call #${polyShortHash}`, `#${polyShortHash}`),
    });
    assert(
      hoverHashAfterRename?.contents?.value?.includes('`poly_kernel`') &&
        hoverHashAfterRename.contents.value.includes(polyAlphaBefore),
      `expected hash hover to reflect new nickname poly_kernel + same hash: ${JSON.stringify(hoverHashAfterRename)}`
    );
    console.log(
      `  [PASS] Cross-file rename fn poly_mix -> poly_kernel (2 files): 0 diagnostics, ZERO HASH CHURN on callee (${polyAlphaAfterFn.slice(0, 16)}) AND caller (${runKernelAlphaAfterFn.slice(0, 16)})`
    );

    // 9. Cross-file struct (`Pair` -> `Vec2`) & enum (`Op` -> `Mode`) rename
    const pairPos = findPos(docs.get(libUri), 'struct Pair {', 'Pair');
    const structEdit = await client.request('textDocument/rename', {
      textDocument: { uri: libUri },
      position: pairPos,
      newName: 'Vec2',
    });
    const structTouched = applyWorkspaceEdit(docs, structEdit);
    assert(
      structTouched.includes(libUri) && structTouched.includes(appUri),
      `expected struct rename to touch BOTH files: ${JSON.stringify(structTouched)}`
    );
    assert(docs.get(libUri).includes('struct Vec2 {'), 'missing struct Vec2');
    assert(docs.get(libUri).includes('fn pair_eval(%p: Vec2, %op: Op)'), 'missing param type Vec2');
    assert(docs.get(appUri).includes('struct.new Vec2 {'), 'missing struct.new Vec2 in app_main');
    await syncChangedDocs([libUri, appUri]);

    const opPos = findPos(docs.get(libUri), 'enum Op {', 'Op');
    const enumEdit = await client.request('textDocument/rename', {
      textDocument: { uri: libUri },
      position: opPos,
      newName: 'Mode',
    });
    const enumTouched = applyWorkspaceEdit(docs, enumEdit);
    assert(
      enumTouched.includes(libUri) && enumTouched.includes(appUri),
      `expected enum rename to touch BOTH files: ${JSON.stringify(enumTouched)}`
    );
    assert(docs.get(libUri).includes('enum Mode {'), 'missing enum Mode');
    assert(docs.get(libUri).includes('Mode::Add =>'), 'missing match arm Mode::Add');
    assert(docs.get(libUri).includes('Mode::Scale(%k) =>'), 'missing match arm Mode::Scale');
    assert(docs.get(appUri).includes('enum.new Mode::Scale(5)'), 'missing enum.new Mode::Scale in app_main');
    await syncChangedDocs([libUri, appUri]);

    const { hash: runKernelAlphaAfterTypes } = extractAlphaHash(
      await client.request('textDocument/hover', {
        textDocument: { uri: appUri },
        position: findPos(docs.get(appUri), 'fn run_kernel(', 'run_kernel'),
      }),
      'fn run_kernel after struct+enum rename'
    );
    assert(
      runKernelAlphaAfterTypes === runKernelAlphaBefore,
      `HASH CHURN ON struct/enum RENAME! before=${runKernelAlphaBefore} after=${runKernelAlphaAfterTypes}`
    );
    console.log(
      `  [PASS] Cross-file struct (Pair -> Vec2) & enum (Op -> Mode) rename: 0 diagnostics, ZERO HASH CHURN (${runKernelAlphaAfterTypes.slice(0, 16)})`
    );

    // 10. Clean shutdown -> exit (primary LSP session)
    const shutdownRes = await client.request('shutdown', null);
    assert(shutdownRes === null, `expected shutdown null, got ${JSON.stringify(shutdownRes)}`);
    client.notify('exit', null);
    const exitInfo = await client.exitPromise;
    assert(exitInfo.code === 0 && exitInfo.signal === null, `expected clean exit 0, got ${JSON.stringify(exitInfo)}`);

    // 11. Workspace rootUri `.nssa` scan on initialize (file A NEVER opened via didOpen!)
    const scanDir = path.join(tmpDir, 'root_scan_ws');
    fs.mkdirSync(scanDir, { recursive: true });
    const unopenedLibPath = path.join(scanDir, 'lib_on_disk.nssa');
    fs.writeFileSync(unopenedLibPath, docs.get(libUri));
    const unopenedLibUri = `file://${unopenedLibPath}`;

    scanClient = new LspClient(LOWER_BIN);
    await scanClient.request('initialize', {
      processId: process.pid,
      rootUri: `file://${scanDir}`,
      capabilities: {},
    });
    scanClient.notify('initialized', {});

    const clientOnlyUri = `file://${path.join(scanDir, 'client_only.nssa')}`;
    const clientOnlySrc = `fn remote_call(%x: i64, %y: i64) -> i64 {\n  %r = call #${polyShortHash}(%x, %y)\n  ret %r\n}\n`;
    const scanDiagP = scanClient.waitForNotification(
      'textDocument/publishDiagnostics',
      (p) => p.uri === clientOnlyUri && p.version === 1
    );
    scanClient.notify('textDocument/didOpen', {
      textDocument: {
        uri: clientOnlyUri,
        languageId: 'nssa',
        version: 1,
        text: clientOnlySrc,
      },
    });
    const scanDiag = await scanDiagP;
    assert(scanDiag.diagnostics.length === 0, `root-scanned hash call had diagnostics: ${JSON.stringify(scanDiag)}`);

    const scanDef = await scanClient.request('textDocument/definition', {
      textDocument: { uri: clientOnlyUri },
      position: findPos(clientOnlySrc, `#${polyShortHash}`, `#${polyShortHash}`),
    });
    assert(
      scanDef &&
        scanDef.uri === unopenedLibUri &&
        scanDef.range.start.line === polyKernelPos.line &&
        scanDef.range.start.character === polyKernelPos.character,
      `root-scanned cross-file definition mismatch: ${JSON.stringify(scanDef)}`
    );
    await scanClient.request('shutdown', null);
    scanClient.notify('exit', null);
    const scanExit = await scanClient.exitPromise;
    assert(scanExit.code === 0, `scanClient exit code ${scanExit.code}`);
    console.log(
      `  [PASS] Workspace rootUri scan on initialize: call #${polyShortHash} jumped directly to unopened lib_on_disk.nssa L${scanDef.range.start.line}:C${scanDef.range.start.character}`
    );

    const summary = {
      status: 'pass',
      milestone: 'GPU-HW-40',
      binary: LOWER_BIN,
      capabilities: {
        renameProvider: initRes.capabilities.renameProvider,
        referencesProvider: initRes.capabilities.referencesProvider,
      },
      zero_hash_churn: {
        poly_mix_alpha_blake3_before: polyAlphaBefore,
        poly_mix_alpha_blake3_after_var_rename: polyAlphaAfterVar,
        poly_kernel_alpha_blake3_after_fn_rename: polyAlphaAfterFn,
        run_kernel_alpha_blake3_before: runKernelAlphaBefore,
        run_kernel_alpha_blake3_after_fn_rename: runKernelAlphaAfterFn,
        run_kernel_alpha_blake3_after_struct_enum_rename: runKernelAlphaAfterTypes,
        bit_exact_zero_churn:
          polyAlphaBefore === polyAlphaAfterVar &&
          polyAlphaBefore === polyAlphaAfterFn &&
          runKernelAlphaBefore === runKernelAlphaAfterFn &&
          runKernelAlphaBefore === runKernelAlphaAfterTypes,
      },
      cross_file_hash_resolution: {
        short_hash: `#${polyShortHash}`,
        definition_target: defHashCall,
        references_with_decl: refsWithDecl.length,
        references_callers_only: refsCallersOnly.length,
        unopened_root_scan_target: scanDef,
      },
      refusals_verified: ['E_SSA_REDEF', 'E_PARSE_SSA_NAME', 'E_RENAME_IMMUTABLE_HASH'],
    };
    console.log('\nGPU-HW-40 SUMMARY:');
    console.log(JSON.stringify(summary, null, 2));
  } finally {
    client.kill();
    if (scanClient) scanClient.kill();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
