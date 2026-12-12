// Development freeze, not an LMS human approval. No implementation is read.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { generateKeyPairSync, sign, verify } from 'node:crypto';
import { computeSpecId, computeContractId, computeAbiId, canonicalJson, verifyDossier,
  runDualSpecCheck, runMutationKillHarness, buildSpecDossier } from './dossier.mjs';

// Shortest path in the edit grid, evaluated in row order.
export function distance(x, y) {
  let row = Array.from({length: x.length + 1}, (_, i) => i);
  for (const b of y) {
    let diagonal = row[0]++;
    for (let i = 1; i <= x.length; i++) {
      const above = row[i];
      row[i] = Math.min(above + 1, row[i - 1] + 1, diagonal + Number(x[i - 1] !== b));
      diagonal = above;
    }
  }
  return row[x.length];
}

// Independent maximization: enumerate all ordered alignments of byte pairs.
function alignment(x, y) {
  const best = (i, j) => {
    let score = 0;
    for (let a = i; a < x.length; a++) {
      for (let b = j; b < y.length; b++) {
        score = Math.max(score, (x[a] === y[b] ? 2 : 1) + best(a + 1, b + 1));
      }
    }
    return score;
  };
  return x.length + y.length - best(0, 0);
}

export function pairs(words, f = distance) {
  const out = [];
  for (let i = 0; i < words.length; i++) {
    for (let j = i + 1; j < words.length; j++) out.push(f(words[i], words[j]));
  }
  return out;
}

function freeze() {
  const spec = computeSpecId({spec_sem_id: 'byte-levenshtein/v1', pure_spec_ast: {
    alphabet: 'u8', insert: 1, delete: 1, replace: 1, equal: 0,
    distance: 'minimum total cost of edits transforming x into y',
    distances: 'lexicographic index order i < j, including duplicates',
  }});
  const contract = computeContractId({spec_id: spec.spec_id,
    types: {words: 'list of byte strings', result: 'distance or list of distances'},
    ownership: {inputs: 'immutable', scratch: 'exclusive, no initial contents required'},
  });
  const target = {target: 'x86_64-linux', calling_conv: "StoreWorld SysV AMD64 fn NAME(buf.u8 %ctx, buf.u8 %io, %m: i64, %n: i64) -> i64. Host normalizes shorter first, lengths 0<=m<=n<=1073741823, else return -1 before any memory access (unsigned). If m=0 return n without loads/stores. %io is immutable packed bytes. %ctx offsets 0 and 8 contain caller-supplied little-endian u64 byte offsets x and y into %io, each respective range valid and nonwrapping, no alignment required. Never modify offsets or inputs. %ctx+16 is exclusive readable/writable arbitrary dirty scratch, budget 2048 + 40*m bytes. Caller guarantees disjoint regions, no precomputed data. Compute exact unit byte Levenshtein distance. No truncation, arbitrary NUL and high bytes. Caller adapter allocates output for all i<j in input order and reuses scratch.", max_stack_bytes: 4096};
  const abi = computeAbiId({contract_id: contract.contract_id, ...target});
  const tests = [[], [[]], [[],[0],[255,0],[0]], [[1,2],[2,1],[1,2,3]], [[255],[0]]]
    .map((input,i) => ({name: 'ordered-' + i, input}));
  const ref = words => pairs(words);
  const inputs = [[]];
  for (let i = 1; i < 32; i++) inputs.push([...i.toString(2).slice(1)].map(Number));
  const dual = runDualSpecCheck({specA: ref,
    specB: words => words.flatMap((x,i) => words.slice(i+1).map(y => alignment(x,y))),
    exhaustiveInputs: [...tests.map(t => t.input), ...inputs.flatMap(x => inputs.map(y => [x,y]))],
    randomCount: 256, randomInputGenerator: rng => Array.from({length: rng.nextInt(6)},
      () => Array.from({length: rng.nextInt(7)}, () => rng.nextInt(256))),
  });
  const mutation = runMutationKillHarness({referenceSpec: ref, testCorpus: tests,
    specCheck: (_, a, b) => ({ok: canonicalJson(a) === canonicalJson(b), violated_clause: 'ordered byte distances'}),
    mutants: [
      {name: 'length-only', fn: w => pairs(w, (x,y) => Math.abs(x.length-y.length))},
      {name: 'no-diagonals', fn: w => pairs(w, (x,y) => x.length+y.length)},
      {name: 'strip-nul', fn: w => pairs(w.map(x => x.filter(Boolean)))},
      {name: 'reverse-pairs', fn: w => ref(w).reverse()},
      {name: 'skip-equal', fn: w => ref(w).filter(Boolean)},
    ],
  });
  const dossier = buildSpecDossier({title: 'Unit byte edit distance', requirement_id: 'BYTE-LEVENSHTEIN',
    requirement_text: 'Compute exact byte distance and every i < j in input order (https://pastebin.com/8mRh8GDp).',
    spec_layer: spec, contract_layer: contract, abi_layers: [{abi_id: abi.abi_id, ...target}],
    oracle_vectors: tests.map(({name,input}) => ({name,input,expected: ref(input)})),
    dual_spec_result: dual, mutation_result: mutation,
    reviewer_signoff: {status:'development_only', self_generated_not_cryptographic_signature:true},
  });
  return {schema:'noble-frozen-spec-dossier-artifact/v2', spec_canonical_json: spec.canonical_json,
    contract_canonical_json: contract.canonical_json, abi_canonical_json: abi.canonical_json, dossier};
}

if (import.meta.main) {
  const file = new URL('./dossiers/levenshtein.v1.json', import.meta.url);
  const payload = freeze();
  const bytes = Buffer.from(canonicalJson(payload));
  if (process.argv[2] === '--freeze') {
    const {publicKey, privateKey} = generateKeyPairSync('ed25519');
    const development_seal = {public_key: publicKey.export({type:'spki',format:'pem'}),
      signature: sign(null, bytes, privateKey).toString('base64')};
    writeFileSync(file, JSON.stringify({...payload, development_seal}, null, 2) + '\n', {flag:'wx'});
  }
  const {development_seal, ...stored} = JSON.parse(readFileSync(file));
  assert.equal(canonicalJson(stored), bytes.toString());
  const check = verifyDossier(stored, {allow_legacy_v1:true});
  assert(check.ok && !check.human_approved && !check.behavioral_spec_verified);
  assert(verify(null, bytes, development_seal.public_key, Buffer.from(development_seal.signature, 'base64')));
  const {identity, dual_spec_agreement, mutation_kill_summary} = payload.dossier;
  console.log(JSON.stringify({spec_id: identity.spec_id, checked: dual_spec_agreement.cases_checked,
    killed: mutation_kill_summary.killed_count, total: mutation_kill_summary.total_mutants}));
}
