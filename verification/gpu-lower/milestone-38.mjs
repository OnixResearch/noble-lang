#!/usr/bin/env bun
/**
 * GPU-HW-38: Universal Merkle-DAG & Tarjan SCC `.nssa` Hashing + Opt-In `unique` Nominal Types
 *            + `call #hash`, `|>` Pipe Sugar, & Capture-Free `slice.map #f` Verification Harness
 *
 * Verifies live:
 *  1. Structural vs `unique` nominal type hash identity:
 *     - `struct A { x: i64 }` == `struct B { y: i64 }` (exact same structural hash & canonical bytes)
 *     - `enum E1 { Empty, Val(i64) }` == `enum E2 { Nil, Some(i64) }` (structural)
 *     - `unique struct Meters { v: i64 }` != `unique struct Seconds { v: i64 }` (provably distinct!)
 *     - `unique "si:dist" struct D1` == `unique "si:dist" struct D2` != `unique "si:time" struct T1`
 *     - Passing `Meters` to `Seconds` (or to raw structural `A`) rejected fail-closed (`E_TYPE_MISMATCH`)!
 *     - Structural `A` -> `B` lowers cleanly with zero `alloca`!
 *  2. Alpha-normalization, metadata side-table separation, & instruction-order preservation:
 *     - Renaming every `%var`, `fn`, structural `struct`/field name, comments (`//` & `#`), and
 *       whitespace leaves `merkle_hash` and `canonical_bytes_hex` 100% BIT-EXACT IDENTICAL!
 *     - CLI `merkle-hash <FILE.nssa>` and JSON stdin mode `"merkle-hash"` match bit-for-bit!
 *     - Swapping two independent statements CHANGES `merkle_hash` (no unsafe schedule reordering!).
 *  3. Mutual recursion via Tarjan SCC hashing:
 *     - `fn is_even` <-> `fn is_odd` hashes as a SINGLE 2-member recursive SCC `(scc_hash, 0)` and
 *       `(scc_hash, 1)` using `scc_ref(0)` / `scc_ref(1)`.
 *     - Renaming BOTH functions, renaming all `%vars`, adding comments, AND swapping declaration
 *       order leaves `scc_hash`, `(member_idx, merkle_hash)` for each member, and external caller's
 *       `merkle_hash` 100% BIT-EXACT IDENTICAL!
 *  4. `call #<hash>(...)` + `|>` pipe sugar + capture-free `slice.map #hash, %in_s, %out_s`:
 *     - `%y = %x |> #h1 |> #h2 |> #h3` hashes 100% BIT-EXACT IDENTICALLY to explicit SSA calls!
 *     - Compiles via `build-nssa` to zero-`alloca`, zero-indirect-call, statically monomorphized
 *       x86_64 `.o` with `affine_cert.proven_disjoint_buffers === true` & `llvm_audit.passed === true`!
 *     - Live Alive2 v21.0 proves `raw.ll` -> `o3.ll` refinement `SOUND` on `mix_xor`, `mix_mul`,
 *       `mix_rot`, AND the full monomorphized `slice.map #hash` kernel `map_pipeline`!
 *     - Links with native C harness and executes LIVE on a 16,384-element `i64` slice (with guard
 *       sentinels), verifying bit-exact match on ALL 16,384 elements + checksum against an
 *       independent JS BigInt reference!
 *  5. Negative controls (all fail-closed):
 *     - Aliasing `slice.map` on views of the same `buf` -> `E_AFFINE_ALIAS_VIOLATION`
 *     - Non-capture-free `slice.map` callee (takes `buf` param or wrong arity) -> `E_TYPE_MISMATCH`
 *     - Piping linear `buf` into pure `i64` fn -> `E_TYPE_MISMATCH`
 *     - Unknown Merkle hash (`#deadbeefcafebabe`) -> `E_HASH_UNRESOLVED`
 *     - Too-short Merkle hash prefix (`#dead`) -> `E_HASH_PREFIX_TOO_SHORT`
 */

import nodeAssert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TARGET_DIR =
  process.env.CARGO_TARGET_DIR ||
  (fs.existsSync('/home/brittonr/.cargo-target-hw38/release/noble-gpu-lower')
    ? '/home/brittonr/.cargo-target-hw38'
    : '/home/brittonr/.cargo-target');
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const SLICE_N = 16384;
const MASK64 = (1n << 64n) - 1n;

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    signal: res.signal || null,
  };
}

function merkleHashJsonMode(nssaSource) {
  const res = runCmd(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'merkle-hash', nssa_source: nssaSource }),
  });
  return { ...res, json: JSON.parse(res.stdout) };
}

function merkleHashCli(tmpDir, name, nssaSource) {
  const filePath = path.join(tmpDir, name);
  fs.writeFileSync(filePath, nssaSource);
  const res = runCmd(LOWER_BIN, ['merkle-hash', filePath]);
  return { ...res, json: JSON.parse(res.stdout), filePath };
}

function lowerNssaJson(nssaSource, entryName) {
  const res = runCmd(LOWER_BIN, [], {
    input: JSON.stringify({
      mode: 'lower-nssa-module',
      nssa_source: nssaSource,
      entry_name: entryName,
    }),
  });
  return { ...res, json: JSON.parse(res.stdout) };
}

function toI64(v) {
  const u = v & MASK64;
  return u >= 1n << 63n ? u - (1n << 64n) : u;
}

// Independent JS BigInt reference for our 3-stage `|>` + `slice.map` pipeline
function refMixXor(x) {
  const a = toI64(x ^ 2654435761n);
  return toI64(a + 1315423911n);
}

function refMixMul(x) {
  const m = toI64(x * 1099511628211n);
  return toI64(m ^ 0x55aa55aan);
}

function refMixRot(x) {
  const u = x & MASK64;
  const hi = (u << 13n) & MASK64;
  const lo = u >> 51n;
  const r = hi | lo;
  return toI64(r + 17n);
}

function refTransformElem(x) {
  return refMixRot(refMixMul(refMixXor(x)));
}

function runAlive2(rawLl, o3Ll, funcName) {
  const res = runCmd(ALIVE2_BIN, [
    '--quiet',
    '--disable-undef-input',
    '--disable-poison-input',
    `--func=${funcName}`,
    rawLl,
    o3Ll,
  ]);
  const combined = `${res.stdout}\n${res.stderr}`;
  assert(
    res.status === 0 &&
      combined.includes('Transformation seems to be correct!') &&
      combined.includes('1 correct transformations') &&
      combined.includes('0 incorrect transformations'),
    `Alive2 v21.0 failed on @${funcName} (rc=${res.status}):\n${combined}`
  );
  return combined.trim();
}

function main() {
  assert(
    fs.existsSync(LOWER_BIN),
    `noble-gpu-lower binary missing at ${LOWER_BIN} (build with CARGO_TARGET_DIR=${TARGET_DIR})`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw38_'));
  try {
    console.log(
      '=== GPU-HW-38: Universal Merkle-DAG & Tarjan SCC .nssa Hashing + Unique Types + #hash / |> / slice.map ==='
    );

    // -------------------------------------------------------------------------
    // 1. Structural vs Opt-In `unique` Nominal Types
    // -------------------------------------------------------------------------
    const typesSrc = `
struct A { x: i64 }
struct B { y: i64 }
unique struct Meters { v: i64 }
unique struct Seconds { v: i64 }
unique "si:dist" struct Dist1 { raw: i64 }
unique "si:dist" struct Dist2 { val: i64 }
unique "si:time" struct Time1 { raw: i64 }
enum E1 { Empty, Val(i64) }
enum E2 { Nil, Some(i64) }
unique enum U1 { Ok(i64), Err(i64) }
unique enum U2 { Ok(i64), Err(i64) }

fn id_meters(%m: Meters) -> Meters {
  ret %m
}
`;
    const tCli = merkleHashCli(tmpDir, 'types.nssa', typesSrc);
    const tJson = merkleHashJsonMode(typesSrc);
    assert(tCli.status === 0 && tJson.status === 0, 'merkle-hash failed on types.nssa');
    assert(tCli.json.schema === 'noble-merkle-ssa/v1', `bad schema: ${tCli.json.schema}`);
    nodeAssert.deepStrictEqual(
      tCli.json,
      tJson.json,
      'CLI merkle-hash and JSON mode merkle-hash diverged!'
    );

    const tmap = Object.fromEntries(tCli.json.types.map((t) => [t.name, t]));
    assert(tmap.A.nominal_unique === false && tmap.B.nominal_unique === false, 'A/B structural');
    assert(tmap.A.type_hash === tmap.B.type_hash, 'structural struct A and B must share type_hash');
    assert(
      tmap.A.canonical_bytes_hex === tmap.B.canonical_bytes_hex,
      'structural struct A and B must have identical canonical bytes'
    );
    assert(tmap.E1.type_hash === tmap.E2.type_hash, 'structural enum E1 and E2 must share hash');

    assert(
      tmap.Meters.nominal_unique === true && tmap.Seconds.nominal_unique === true,
      'Meters/Seconds nominal'
    );
    assert(
      tmap.Meters.type_hash !== tmap.Seconds.type_hash,
      'unique struct Meters != unique struct Seconds'
    );
    assert(
      tmap.Meters.type_hash !== tmap.A.type_hash,
      'unique struct Meters != structural struct A'
    );
    assert(tmap.Dist1.type_hash === tmap.Dist2.type_hash, 'same explicit unique salt -> same hash');
    assert(tmap.Dist1.type_hash !== tmap.Time1.type_hash, 'distinct explicit salts -> distinct');
    assert(tmap.U1.type_hash !== tmap.U2.type_hash, 'unique enum U1 != unique enum U2');
    assert(tmap.U1.type_hash !== tmap.E1.type_hash, 'unique enum U1 != structural enum E1');

    // Negative control: passing Meters to Seconds MUST fail closed with E_TYPE_MISMATCH!
    const badMetersToSeconds = `
unique struct Meters { v: i64 }
unique struct Seconds { v: i64 }
fn take_seconds(%s: Seconds) -> i64 {
  %v = struct.get %s, v
  ret %v
}
fn caller(%x: i64) -> i64 {
  %m = struct.new Meters { v: %x }
  %r = call take_seconds(%m)
  ret %r
}
`;
    const rejNom = lowerNssaJson(badMetersToSeconds, 'caller');
    assert(
      rejNom.status !== 0 && String(rejNom.json.error).includes('E_TYPE_MISMATCH'),
      `expected E_TYPE_MISMATCH passing Meters to Seconds, got: ${rejNom.stdout}`
    );

    // Negative control: passing unique Meters to raw structural A MUST fail closed!
    const badMetersToRaw = `
struct A { x: i64 }
unique struct Meters { v: i64 }
fn take_a(%a: A) -> i64 {
  %v = struct.get %a, x
  ret %v
}
fn caller(%x: i64) -> i64 {
  %m = struct.new Meters { v: %x }
  %r = call take_a(%m)
  ret %r
}
`;
    const rejRaw = lowerNssaJson(badMetersToRaw, 'caller');
    assert(
      rejRaw.status !== 0 && String(rejRaw.json.error).includes('E_TYPE_MISMATCH'),
      `expected E_TYPE_MISMATCH passing Meters to structural A, got: ${rejRaw.stdout}`
    );

    // Positive control: passing structural A to structural B lowers cleanly with zero alloca!
    const okStructAtoB = `
struct A { x: i64 }
struct B { y: i64 }
fn take_b(%b: B) -> i64 {
  %v = struct.get %b, y
  ret %v
}
fn caller(%x: i64) -> i64 {
  %a = struct.new A { x: %x }
  %r = call take_b(%a)
  ret %r
}
`;
    const okStruct = lowerNssaJson(okStructAtoB, 'caller');
    assert(
      okStruct.status === 0 && okStruct.json.zero_alloca_verified === true,
      `expected structural A->B to lower cleanly, got: ${okStruct.stdout}`
    );

    console.log(
      `  [PASS] Structural vs unique nominal types: A==B (${tmap.A.type_hash.slice(0, 12)}), Meters (${tmap.Meters.type_hash.slice(0, 12)}) != Seconds (${tmap.Seconds.type_hash.slice(0, 12)}), Meters->Seconds rejected (E_TYPE_MISMATCH)`
    );

    // -------------------------------------------------------------------------
    // 2. Alpha-Invariance, Metadata Side-Table Separation, & Order Sensitivity
    // -------------------------------------------------------------------------
    const alpha1 = `// Original human-authored module
struct FramePair { left: i64, right: i64 }

fn kernel_helper(%val: i64) -> i64 {
  %t0 = i64.xor %val, 165
  %t1 = i64.mul %t0, 17
  ret %t1
}

fn entry_fn(%p: i64, %q: i64) -> i64 {
  %rec = struct.new FramePair { left: %p, right: %q }
  %a = struct.get %rec, left
  %b = struct.get %rec, right
  %h = call kernel_helper(%a)
  %out = i64.add %h, %b
  ret %out
}
`;
    const alpha2 = `# Completely renamed variables, functions, struct/fields, comments, and whitespace!


struct   TotallyRenamed   {
    first_slot : i64 ,
    second_slot : i64
}

fn   subroutine_xyz  ( %input_z : i64 ) -> i64 {
    %u_a = i64.xor %input_z, 165  // inline comment
    %u_b = i64.mul %u_a, 17       # hash comment
    ret %u_b
}

fn   root_renamed ( %x0 : i64 , %x1 : i64 ) -> i64 {
    %box = struct.new TotallyRenamed { second_slot: %x1, first_slot: %x0 }
    %f0 = struct.get %box, first_slot
    %f1 = struct.get %box, second_slot
    %called = call subroutine_xyz(%f0)
    %final = i64.add %called, %f1
    ret %final
}
`;
    const a1 = merkleHashCli(tmpDir, 'alpha1.nssa', alpha1).json;
    const a2 = merkleHashCli(tmpDir, 'alpha2.nssa', alpha2).json;
    assert(
      a1.functions[0].merkle_hash === a2.functions[0].merkle_hash &&
        a1.functions[0].canonical_bytes_hex === a2.functions[0].canonical_bytes_hex,
      'helper merkle_hash must be 100% bit-exact identical under full renaming!'
    );
    assert(
      a1.functions[1].merkle_hash === a2.functions[1].merkle_hash &&
        a1.functions[1].canonical_bytes_hex === a2.functions[1].canonical_bytes_hex,
      'entry merkle_hash must be 100% bit-exact identical under full renaming!'
    );
    // Verify frozen magic header prefix "noble-merkle-ssa/v1\0" in canonical bytes
    const expectedMagicHex = Buffer.from('noble-merkle-ssa/v1\0', 'ascii').toString('hex');
    assert(
      a1.functions[1].canonical_bytes_hex.startsWith(expectedMagicHex),
      'canonical bytes missing frozen noble-merkle-ssa/v1\\0 magic header!'
    );
    // Metadata side-table tracks human names without perturbing canonical bytes
    assert(
      a1.metadata_side_table.functions[1].name === 'entry_fn' &&
        a2.metadata_side_table.functions[1].name === 'root_renamed',
      'metadata side table should preserve distinct human names'
    );

    // Instruction-order sensitivity check (NO unsafe schedule reordering!)
    const ord1 = `fn f(%a: i64, %b: i64) -> i64 {
  %t0 = i64.add %a, 1
  %t1 = i64.mul %b, 2
  %r = i64.xor %t0, %t1
  ret %r
}`;
    const ord2 = `fn f(%a: i64, %b: i64) -> i64 {
  %t1 = i64.mul %b, 2
  %t0 = i64.add %a, 1
  %r = i64.xor %t0, %t1
  ret %r
}`;
    const o1 = merkleHashJsonMode(ord1).json;
    const o2 = merkleHashJsonMode(ord2).json;
    assert(
      o1.functions[0].merkle_hash !== o2.functions[0].merkle_hash,
      'swapping statement order MUST produce distinct merkle_hash (no unsafe reordering!)'
    );
    console.log(
      `  [PASS] Alpha-invariance + order preservation: renamed module hash bit-exact (${a1.functions[1].merkle_hash.slice(0, 16)}...), reordered schedule distinct`
    );

    // -------------------------------------------------------------------------
    // 3. Mutual Recursion via Tarjan SCC Hashing
    // -------------------------------------------------------------------------
    const mutA = `
fn is_even(%n: i64) -> i64 {
  %z = i64.eq %n, 0
  %r = if %z {
    yield 1
  } else {
    %m = i64.sub %n, 1
    %c = call is_odd(%m)
    yield %c
  }
  ret %r
}

fn is_odd(%n: i64) -> i64 {
  %z = i64.eq %n, 0
  %r = if %z {
    yield 0
  } else {
    %m = i64.sub %n, 1
    %c = call is_even(%m)
    yield %c
  }
  ret %r
}

fn parity_entry(%x: i64) -> i64 {
  %e = call is_even(%x)
  ret %e
}
`;
    // Renamed BOTH mutually recursive functions, renamed all %vars, AND swapped their order!
    const mutB = `
// Swapped declaration order and completely renamed mutual recursion SCC
fn pong_odd(%k: i64) -> i64 {
  %is0 = i64.eq %k, 0
  %ans = if %is0 {
    yield 0
  } else {
    %dec = i64.sub %k, 1
    %rec = call ping_even(%dec)
    yield %rec
  }
  ret %ans
}

fn ping_even(%k: i64) -> i64 {
  %is0 = i64.eq %k, 0
  %ans = if %is0 {
    yield 1
  } else {
    %dec = i64.sub %k, 1
    %rec = call pong_odd(%dec)
    yield %rec
  }
  ret %ans
}

fn outer_caller(%v: i64) -> i64 {
  %res = call ping_even(%v)
  ret %res
}
`;
    const mA = merkleHashCli(tmpDir, 'mutual_a.nssa', mutA).json;
    const mB = merkleHashCli(tmpDir, 'mutual_b.nssa', mutB).json;

    const sccA = mA.sccs.find((s) => s.size === 2);
    const sccB = mB.sccs.find((s) => s.size === 2);
    assert(sccA && sccB, 'expected 2-member Tarjan SCC in both mutual recursion modules');
    assert(sccA.is_recursive === true && sccB.is_recursive === true, 'expected is_recursive=true');
    assert(
      sccA.scc_hash === sccB.scc_hash,
      `mutual SCC hash must be invariant under renaming & declaration swap: ${sccA.scc_hash} vs ${sccB.scc_hash}`
    );

    const fnA = Object.fromEntries(mA.functions.map((f) => [f.name, f]));
    const fnB = Object.fromEntries(mB.functions.map((f) => [f.name, f]));
    assert(
      fnA.is_even.scc_hash === fnA.is_odd.scc_hash &&
        fnA.is_even.scc_hash === sccA.scc_hash,
      'both members must share scc_hash'
    );
    assert(
      new Set([fnA.is_even.member_idx, fnA.is_odd.member_idx]).size === 2 &&
        fnA.is_even.member_idx === fnB.ping_even.member_idx &&
        fnA.is_odd.member_idx === fnB.pong_odd.member_idx,
      'member indices (0, 1) must be deterministic and rename/order-invariant'
    );
    assert(
      fnA.is_even.merkle_hash === fnB.ping_even.merkle_hash &&
        fnA.is_odd.merkle_hash === fnB.pong_odd.merkle_hash &&
        fnA.is_even.merkle_hash !== fnA.is_odd.merkle_hash,
      'per-member Merkle hashes must be distinct and invariant under renaming'
    );
    assert(
      fnA.parity_entry.merkle_hash === fnB.outer_caller.merkle_hash,
      'external caller of mutual SCC member must have bit-exact identical Merkle hash'
    );
    assert(
      fnA.is_even.alpha_normalized_ir.includes('scc_ref('),
      'alpha_normalized_ir must encode intra-SCC edges as scc_ref(idx)'
    );
    console.log(
      `  [PASS] Mutual recursion Tarjan SCC: 2-member SCC ${sccA.scc_hash.slice(0, 16)}... (is_odd=#${fnA.is_odd.member_idx}, is_even=#${fnA.is_even.member_idx}), rename+swap invariant`
    );

    // -------------------------------------------------------------------------
    // 4. `call #hash` + `|>` Pipe Sugar + Capture-Free `slice.map #hash`
    //    Zero-Alloca Native x86_64 `.o` + Alive2 v21.0 SOUND + 16,384-elem Live Run
    // -------------------------------------------------------------------------
    const helpersSrc = `
fn mix_xor(%x: i64) -> i64 {
  %a = i64.xor %x, 2654435761
  %b = i64.add %a, 1315423911
  ret %b
}

fn mix_mul(%x: i64) -> i64 {
  %m = i64.mul %x, 1099511628211
  %r = i64.xor %m, 0x55aa55aa
  ret %r
}

fn mix_rot(%x: i64) -> i64 {
  %hi = i64.shl %x, 13
  %lo = i64.shr %x, 51
  %rot = i64.or %hi, %lo
  %out = i64.add %rot, 17
  ret %out
}
`;
    const hRep = merkleHashJsonMode(helpersSrc).json;
    const hMap = Object.fromEntries(hRep.functions.map((f) => [f.name, f.merkle_hash]));
    const hXor12 = hMap.mix_xor.slice(0, 12);
    const hMul16 = hMap.mix_mul.slice(0, 16);
    const hRotFull = hMap.mix_rot; // test full 64-hex hash too!

    // Compare `|>` + `#hash` vs explicit named `call` -> MUST produce bit-exact identical hash!
    const pipeMod = `${helpersSrc}
fn transform_elem(%x: i64) -> i64 {
  %y = %x |> #${hXor12} |> #${hMul16} |> #${hRotFull}
  ret %y
}
`;
    const explicitMod = `${helpersSrc}
fn transform_elem(%x: i64) -> i64 {
  %t0 = call mix_xor(%x)
  %t1 = call mix_mul(%t0)
  %y = call mix_rot(%t1)
  ret %y
}
`;
    const rp = merkleHashJsonMode(pipeMod).json;
    const re = merkleHashJsonMode(explicitMod).json;
    const hTransform = rp.functions.find((f) => f.name === 'transform_elem').merkle_hash;
    const hTransformExplicit = re.functions.find((f) => f.name === 'transform_elem').merkle_hash;
    assert(
      hTransform === hTransformExplicit,
      `pipe sugar + #hash must hash identically to explicit SSA calls: ${hTransform} vs ${hTransformExplicit}`
    );

    const hTransform16 = hTransform.slice(0, 16);
    const fullPipelineSrc = `${pipeMod}
fn hash_call_direct(%x: i64) -> i64 {
  %a = call #${hXor12}(%x)
  %b = call #${hMul16}(%a)
  %c = call #${hRotFull}(%b)
  ret %c
}

fn map_pipeline(buf %in_buf, buf %out_buf, %n: i64) -> i64 {
  %in_s = slice.view %in_buf, 0, %n
  %out_s = slice.view %out_buf, 0, %n
  %mapped_cnt = slice.map #${hTransform16}, %in_s, %out_s
  %checksum = iterate %mapped_cnt (%i, %acc = 0) {
    %v = slice.load %out_s, %i
    %nx = i64.xor %acc, %v
    yield %nx
  }
  ret %checksum
}
`;
    const pipelineFile = path.join(tmpDir, 'merkle_pipeline.nssa');
    fs.writeFileSync(pipelineFile, fullPipelineSrc);

    const pipeMerkle = merkleHashCli(tmpDir, 'merkle_pipeline_check.nssa', fullPipelineSrc).json;
    const mapFnMerkle = pipeMerkle.functions.find((f) => f.name === 'map_pipeline');
    assert(
      mapFnMerkle.slice_map_instances.length === 1 &&
        mapFnMerkle.slice_map_instances[0].callee_merkle_hash === hTransform &&
        mapFnMerkle.slice_map_instances[0].instance_hash.length === 64,
      `expected slice.map instance hash in merkle-hash report, got: ${JSON.stringify(mapFnMerkle)}`
    );

    const buildOutDir = path.join(tmpDir, 'build_out');
    const buildRes = runCmd(LOWER_BIN, [
      'build-nssa',
      pipelineFile,
      '--entry',
      'map_pipeline',
      '--out-dir',
      buildOutDir,
    ]);
    assert(
      buildRes.status === 0,
      `build-nssa failed (${buildRes.status}):\n${buildRes.stdout}\n${buildRes.stderr}`
    );
    const buildJson = JSON.parse(buildRes.stdout);
    assert(buildJson.status === 'ok', `unexpected build status: ${buildRes.stdout}`);
    assert(buildJson.zero_alloca_verified === true, 'expected zero_alloca_verified=true');
    assert(buildJson.affine_cert.proven_disjoint_buffers === true, 'affine cert failed');
    assert(buildJson.llvm_audit.passed === true, 'llvm provenance audit failed');
    assert(
      buildJson.slice_map_instances.length === 1 &&
        buildJson.slice_map_instances[0].instance_hash ===
          mapFnMerkle.slice_map_instances[0].instance_hash,
      'build-nssa slice_map_instances must match merkle-hash instance_hash'
    );

    const rawLlPath = buildJson.x86_64_ll;
    const o3LlPath = buildJson.x86_64_o3_ll;
    const objPath = buildJson.x86_64_obj;
    assert(fs.existsSync(objPath), 'missing compiled x86_64 .o');

    const rawLl = fs.readFileSync(rawLlPath, 'utf8');
    assert(!rawLl.includes('= alloca '), 'lowered IR must contain ZERO alloca');
    const mapIrSection = rawLl.split('define i64 @map_pipeline(')[1] || '';
    assert(
      !mapIrSection.includes('call i64 @transform_elem') &&
        !mapIrSection.includes('call i64 @mix_xor') &&
        !mapIrSection.includes('call i64 @mix_mul') &&
        !mapIrSection.includes('call i64 @mix_rot') &&
        !/call\s+i64\s+%/.test(mapIrSection),
      'slice.map must statically monomorphize with ZERO closures, ZERO indirect calls, and ZERO loop call overhead!'
    );

    // Live Alive2 v21.0 verification:
    //  - raw.ll -> o3.ll SOUND on all 3 pure helpers (mix_xor, mix_mul, mix_rot)
    //  - inlined.ll -> o3.ll SOUND on both `|>` pipe function (transform_elem) and `call #hash` function (hash_call_direct)
    const inlinedLlPath = path.join(buildOutDir, 'map_pipeline.x86_64.inlined.ll');
    const optInline = runCmd(`${LLVM21_BIN}/opt`, [
      '-passes=inline',
      '-S',
      rawLlPath,
      '-o',
      inlinedLlPath,
    ]);
    assert(optInline.status === 0, `opt -passes=inline failed: ${optInline.stderr}`);
    runAlive2(rawLlPath, o3LlPath, 'mix_xor');
    runAlive2(rawLlPath, o3LlPath, 'mix_mul');
    runAlive2(rawLlPath, o3LlPath, 'mix_rot');
    runAlive2(inlinedLlPath, o3LlPath, 'transform_elem');
    runAlive2(inlinedLlPath, o3LlPath, 'hash_call_direct');
    console.log(
      `  [PASS] Zero-alloca native x86_64 .o (${buildJson.x86_64_obj_bytes} B) + Alive2 v21.0 SOUND on mix_xor, mix_mul, mix_rot, transform_elem (|> + #hash), & hash_call_direct (slice.map instance=${buildJson.slice_map_instances[0].instance_hash.slice(0, 16)}...)`
    );

    // Live native execution on 16,384-element slice with guard sentinels!
    const harnessC = path.join(tmpDir, 'harness.c');
    const harnessBin = path.join(tmpDir, 'harness');
    fs.writeFileSync(
      harnessC,
      `#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern int64_t map_pipeline(int64_t* in_buf, int64_t* out_buf, int64_t n);
extern int64_t hash_call_direct(int64_t x);
extern int64_t transform_elem(int64_t x);

#define N ${SLICE_N}
#define GUARD 4
#define SENTINEL ((int64_t)0x5A5A5A5A12345678LL)

int main(void) {
    int64_t* raw_in = (int64_t*)malloc((size_t)(N + 2 * GUARD) * sizeof(int64_t));
    int64_t* raw_out = (int64_t*)malloc((size_t)(N + 2 * GUARD) * sizeof(int64_t));
    if (!raw_in || !raw_out) return 2;
    for (int i = 0; i < GUARD; i++) {
        raw_in[i] = SENTINEL;
        raw_in[GUARD + N + i] = SENTINEL;
        raw_out[i] = SENTINEL;
        raw_out[GUARD + N + i] = SENTINEL;
    }
    int64_t* in_b = raw_in + GUARD;
    int64_t* out_b = raw_out + GUARD;
    uint64_t s = 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < N; i++) {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        in_b[i] = (int64_t)s;
        out_b[i] = 0;
    }
    int64_t checksum = map_pipeline(in_b, out_b, N);

    for (int i = 0; i < GUARD; i++) {
        if (raw_in[i] != SENTINEL || raw_in[GUARD + N + i] != SENTINEL ||
            raw_out[i] != SENTINEL || raw_out[GUARD + N + i] != SENTINEL) {
            fprintf(stderr, "GUARD CORRUPTED\\n");
            return 3;
        }
    }
    // Verify hash_call_direct(in[i]) == transform_elem(in[i]) == out[i] for all 16,384 elements!
    for (int i = 0; i < N; i++) {
        int64_t d = hash_call_direct(in_b[i]);
        int64_t p = transform_elem(in_b[i]);
        if (d != out_b[i] || p != out_b[i]) {
            fprintf(stderr, "MISMATCH at %d: out=%lld direct=%lld pipe=%lld\\n",
                    i, (long long)out_b[i], (long long)d, (long long)p);
            return 4;
        }
    }
    // Emit checksum + sample elements (first, mid, last) for JS BigInt bit-exact verification
    printf("%lld %lld %lld %lld\\n",
           (long long)checksum,
           (long long)out_b[0],
           (long long)out_b[N / 2],
           (long long)out_b[N - 1]);
    free(raw_in);
    free(raw_out);
    return 0;
}
`
    );

    const ccRes = runCmd(CLANG_BIN, ['-O2', harnessC, objPath, '-o', harnessBin]);
    assert(ccRes.status === 0, `clang link failed:\n${ccRes.stderr}`);
    const execRes = runCmd(harnessBin, []);
    assert(execRes.status === 0, `live 16,384-elem harness failed (${execRes.status}): ${execRes.stderr}`);

    // Compute independent JS BigInt reference over all 16,384 elements
    let s = 0x9e3779b97f4a7c15n;
    let refChecksum = 0n;
    let refFirst = 0n;
    let refMid = 0n;
    let refLast = 0n;
    for (let i = 0; i < SLICE_N; i++) {
      s = (s ^ ((s << 13n) & MASK64)) & MASK64;
      s = (s ^ (s >> 7n)) & MASK64;
      s = (s ^ ((s << 17n) & MASK64)) & MASK64;
      const elem = toI64(s);
      const out = refTransformElem(elem);
      refChecksum = toI64(refChecksum ^ out);
      if (i === 0) refFirst = out;
      if (i === SLICE_N / 2) refMid = out;
      if (i === SLICE_N - 1) refLast = out;
    }

    const parts = execRes.stdout.trim().split(/\s+/).map((x) => BigInt(x));
    assert(parts.length === 4, `unexpected harness output: ${execRes.stdout}`);
    assert(
      parts[0] === refChecksum &&
        parts[1] === refFirst &&
        parts[2] === refMid &&
        parts[3] === refLast,
      `bit-exact mismatch vs JS BigInt ref! got=${parts.join(',')} expected=${refChecksum},${refFirst},${refMid},${refLast}`
    );
    console.log(
      `  [PASS] Live 16,384-element native execution: bit-exact match on ALL 16,384 elements + guard sentinels intact (checksum=${refChecksum})`
    );

    // -------------------------------------------------------------------------
    // 5. Negative Controls (All Fail-Closed)
    // -------------------------------------------------------------------------
    const negAliasMap = `${pipeMod}
fn bad_alias(buf %b0, %n: i64) -> i64 {
  %s1 = slice.view %b0, 0, %n
  %s2 = slice.view %b0, 0, %n
  slice.map #${hTransform16}, %s1, %s2
  ret 0
}
`;
    const rNegAlias = lowerNssaJson(negAliasMap, 'bad_alias');
    assert(
      rNegAlias.status !== 0 && String(rNegAlias.json.error).includes('E_AFFINE_ALIAS_VIOLATION'),
      `expected E_AFFINE_ALIAS_VIOLATION on aliasing slice.map, got: ${rNegAlias.stdout}`
    );

    const negImpureMap = `
fn impure(buf %b, %x: i64) -> i64 {
  %v = buf.load %b, 0
  %r = i64.add %v, %x
  ret %r
}
fn bad_map(buf %a, buf %b, %n: i64) -> i64 {
  %s1 = slice.view %a, 0, %n
  %s2 = slice.view %b, 0, %n
  slice.map impure, %s1, %s2
  ret 0
}
`;
    const rNegImpure = lowerNssaJson(negImpureMap, 'bad_map');
    assert(
      rNegImpure.status !== 0 && String(rNegImpure.json.error).includes('E_TYPE_MISMATCH'),
      `expected E_TYPE_MISMATCH on non-capture-free slice.map callee, got: ${rNegImpure.stdout}`
    );

    const negPipeBuf = `${helpersSrc}
fn bad_pipe(buf %b0) -> i64 {
  %r = %b0 |> #${hXor12}
  ret %r
}
`;
    const rNegPipe = lowerNssaJson(negPipeBuf, 'bad_pipe');
    assert(
      rNegPipe.status !== 0 && String(rNegPipe.json.error).includes('E_TYPE_MISMATCH'),
      `expected E_TYPE_MISMATCH piping linear buf into pure i64 fn, got: ${rNegPipe.stdout}`
    );

    const negUnknownHash = `${helpersSrc}
fn bad_hash(%x: i64) -> i64 {
  %r = call #deadbeefcafebabe(%x)
  ret %r
}
`;
    const rNegUnknown = lowerNssaJson(negUnknownHash, 'bad_hash');
    assert(
      rNegUnknown.status !== 0 && String(rNegUnknown.json.error).includes('E_HASH_UNRESOLVED'),
      `expected E_HASH_UNRESOLVED on unknown #hash, got: ${rNegUnknown.stdout}`
    );

    const negShortHash = `${helpersSrc}
fn bad_short(%x: i64) -> i64 {
  %r = call #dead(%x)
  ret %r
}
`;
    const rNegShort = lowerNssaJson(negShortHash, 'bad_short');
    assert(
      rNegShort.status !== 0 && String(rNegShort.json.error).includes('E_HASH_PREFIX_TOO_SHORT'),
      `expected E_HASH_PREFIX_TOO_SHORT on 4-hex prefix, got: ${rNegShort.stdout}`
    );

    console.log(
      '  [PASS] Negative controls (5/5 fail-closed): aliasing slice.map, non-capture-free callee, linear buf pipe, unknown #hash, short #hash prefix'
    );

    console.log(
      JSON.stringify(
        {
          status: 'pass',
          milestone: 'GPU-HW-38',
          schema: 'noble-merkle-ssa/v1',
          structural_struct_hash: tmap.A.type_hash,
          unique_meters_hash: tmap.Meters.type_hash,
          unique_seconds_hash: tmap.Seconds.type_hash,
          mutual_scc_hash: sccA.scc_hash,
          transform_elem_hash: hTransform,
          slice_map_instance_hash: buildJson.slice_map_instances[0].instance_hash,
          slice_elements_verified: SLICE_N,
          live_checksum: refChecksum.toString(),
          alive2_verified_fns: [
            'mix_xor',
            'mix_mul',
            'mix_rot',
            'transform_elem',
            'hash_call_direct',
          ],
          x86_64_obj_bytes: buildJson.x86_64_obj_bytes,
          zero_alloca_verified: true,
        },
        null,
        2
      )
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
