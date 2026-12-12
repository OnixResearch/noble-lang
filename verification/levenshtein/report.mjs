// Aggregate one successful bench.c invocation, not a proof or a release receipt.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { cpus } from 'node:os';
import { join } from 'node:path';
import { blake3Hex } from '../../tools/noble-spec-dossier/blake3.mjs';

const out = process.argv[2];
const file = name => readFileSync(join(out, name));
const digest = path => blake3Hex(readFileSync(path));
const builds = {};
for (const name of ['scalar_ra', 'scalar_so', 'myers_ra', 'myers_so']) {
  const c = JSON.parse(file(name + '.json'));
  const backend = name.endsWith('_ra') ? 'regalloc' : 'superopt';
  const src = 'levenshtein' + (name.startsWith('scalar') ? '_scalar' : '');
  assert.equal(c.schema, `noble-lower-compile-store-world-${backend}/v1`);
  assert.equal(c.status, 'ok');
  assert.equal(c.fn_name, 'noble_' + src);
  assert.equal(c.elf_blake3, blake3Hex(file(name + '.so')));
  assert.equal(c.raw_text_blake3, blake3Hex(file(name + '.bin')));
  const size = file(name + '.bin').length;
  assert(size > 0 && size === (c.regalloc_text_len ?? c.text_bytes));
  assert(Number.isSafeInteger(c.static_stack_bound_bytes) && c.static_stack_bound_bytes <= 4096);
  builds[name] = {backend, bytes: size, stack_bound: c.static_stack_bound_bytes,
    source_blake3: digest(`kernels/search/${src}.nssa`), elf_blake3: c.elf_blake3,
    text_blake3: c.raw_text_blake3, ssa_blake3: c.ssa_blake3};
}
for (const key of ['scalar', 'myers']) {
  assert.equal(builds[key + '_ra'].ssa_blake3, builds[key + '_so'].ssa_blake3);
}

const raw = file('samples.csv');
const [guard, ...rows] = raw.toString().trimEnd().split('\n');
assert.match(guard, /^guarded,6000,[56],\d+$/);
const [, cases, count, cpu] = guard.split(',');
const names = [...Object.keys(builds), 'paste_scalar', 'paste_simd'].slice(0, Number(count));
const results = {};
const median = xs => xs.toSorted((a,b) => a-b)[Math.floor(xs.length/2)];
const round = x => Number(x.toFixed(3));
// Validate the full matrix independently of the loop in the timed process.
for (const shape of ['6x7','16x20','32x32','63x64','64x64','65x80','128x128','256x256','16x32768','0x0']) {
  const ns = Object.fromEntries(names.map(n => [n, []]));
  const [m,n] = shape.split('x').map(Number);
  const pairs = m ? 1 : 2016;
  const reps = m ? 1 + Math.floor(250000/(m*n)) : 1;
  for (let sample = 1; sample <= 31; sample++) {
    for (let i = 0; i < names.length; i++) {
      const name = names[(i+sample) % names.length];
      const fields = rows.shift().split(',');
      const elapsed = Number(fields.pop());
      assert.deepEqual(fields, [m,n,pairs,name,sample,reps].map(String));
      assert(Number.isSafeInteger(elapsed) && elapsed > 0);
      ns[name].push(elapsed/(reps*pairs));
    }
  }
  const perArm = f => Object.fromEntries(names.map(name => [name, round(f(ns[name]))]));
  results[m ? shape : '64_words'] = {pairs, reps, median_ns_per_pair: perArm(median),
    paired_speedup_of_myers_so: perArm(xs => median(xs.map((x,i) => x/ns.myers_so[i])))};
}
assert.equal(rows.length, 0);
const inputs = ['workflows/noble-levenshtein.ncl', 'kernels/search/levenshtein.h',
  'tools/pqc-silicon-harness/zen5_guard.c', 'tools/noble-spec-dossier/dossiers/levenshtein.v1.json',
  ...['reference.c','bench.c','plan.h','corpus.h','corpus.lean','report.mjs'].map(p => 'verification/levenshtein/' + p)];
const report = {schema: 'noble-levenshtein-measurement/v1',
  scope: 'Finite guarded differential tests and warm timings, not certification. References are C translations.',
  cpu: cpus()[0].model, pinned_logical_cpu: Number(cpu), samples_per_arm: 31,
  guarded_per_arm: Number(cases), paste_simd: names.includes('paste_simd') ? 'AVX512BW/VL; scalar above 32767' : 'unmeasured: no AVX512BW/VL',
  inputs_blake3: Object.fromEntries(inputs.map(p => [p,digest(p)])),
  bench_blake3: blake3Hex(file('bench')), samples_blake3: blake3Hex(raw), builds, results};
writeFileSync(join(out,'report.json'), JSON.stringify(report, null, 2) + '\n', {flag: 'wx'});
