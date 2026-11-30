#!/usr/bin/env bun
/**
 * GPU-HW-41: Rigorous 30-Task Multi-Model A/B Benchmark
 * Empirically Validating SSA-Only (`noble-ssa/0`) vs Concatenative Noble
 * across `underclass/claude-fable-5-2` and `underclass/gpt-6.2-astra`.
 *
 * 30 tasks x 2 languages (`concat_noble`, `noble_ssa`) x 2 models = 120 live evaluations
 * across 6 balanced categories (5 tasks each):
 *   Cat A: 1-2 Variable Pure Algebra (concatenative's home turf)
 *   Cat B: 3-5 Variable Multi-Use Expressions
 *   Cat C: Counted Loops & Accumulators
 *   Cat D: Branching & Piecewise Logic
 *   Cat E: Linear In-Place Buffers
 *   Cat F: Bug Repair
 *
 * Flags:
 *   --verify-refs-only     Verify all 60 reference solutions + 10 Cat F buggy controls (<5s, 0 LLM calls)
 *   --concurrency=N        Max parallel LLM calls (default: 6)
 *   --models=m1,m2         Comma-separated model keys (default: claude-fable-5-2,gpt-6.2-astra)
 *   --report-path=PATH     Output JSON report path (default: verification/gpu-lower/ab30-report.json)
 */

import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const REPO_ROOT = path.resolve(import.meta.dir, '../..');
const LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN ||
  '/home/brittonr/.cargo-target/release/noble-gpu-lower';
const LLVM21_BIN =
  process.env.LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';

const DEFAULT_REPORT_PATH = path.join(REPO_ROOT, 'verification/gpu-lower/ab30-report.json');

// ---------------------------------------------------------------------------
// Equal-Quality, Verified Syntax Guides (100% matched to lower_noble_native.rs & ssa_surface.rs)
// ---------------------------------------------------------------------------
const CONCAT_SYNTAX_GUIDE = `Concatenative Noble Syntax Guide:
- Output ONLY the expression body inside a \`\`\`noble\`\`\` code fence (NO \`fn\` header, NO braces \`{}\`, NO explanation).
- Inputs start on the stack bottom-to-top (first argument deepest, last argument on top). Your code MUST leave EXACTLY 1 \`i64\` result on the stack.
- Stack combinators (exact supported set — \`nip\` and \`tuck\` do NOT exist):
  - \`dup\`  : ( a -- a a )
  - \`drop\` : ( a -- )
  - \`swap\` : ( a b -- b a )
  - \`over\` : ( a b -- a b a )
  - \`rot\`  : ( a b c -- b c a )
  - \`[ ... ] dip\` : ( x [ q ] -- ... x ) pops quotation and top \`x\`, runs \`q\` on remaining stack, then pushes \`x\` back
- Wrapping 64-bit integer arithmetic & bitwise ops:
  - \`+\` or \`i64.add\` : ( a b -- a+b )
  - \`-\` or \`i64.sub\` : ( a b -- a-b )
  - \`*\` or \`i64.mul\` : ( a b -- a*b )
  - \`i64.neg\` : ( a -- -a )
  - \`i64.and\`, \`i64.or\`, \`i64.xor\`, \`i64.shl\`, \`i64.shr\` : ( a b -- a op b )
- Signed comparisons returning \`i64\` (\`1\` if true, \`0\` if false; NO \`le\`/\`ge\`/\`ne\`):
  - \`i64.eq\`, \`i64.lt\`, \`i64.gt\`, \`i64.ult\` : ( a b -- cond )   e.g. \`a b i64.lt\` is \`a < b\`
- Conditional: \`<cond> [ then_body ] [ else_body ] if\` (pops \`cond\` and both quotations; both branches MUST leave identical stack depth).
- Counted loop: \`<state...> <count> [ body ] iterate\` (pops \`count\` and quotation, runs \`body\` \`count\` times preserving stack depth; inside \`body\`, \`iter.idx\` pushes current index \`0 .. count-1\`).
- Linear buffer (when task uses \`buf0\`): \`buf0\` is a linear handle NOT on the stack (never duplicate a buffer handle).
  - \`buf0.load\`  : ( idx -- val )
  - \`buf0.store\` : ( idx val -- )   (\`idx\` deeper, \`val\` on top)
- Integer literals: decimal integers like \`0\`, \`7\`, \`-3\`.`;

const SSA_SYNTAX_GUIDE = `noble-ssa/0 Syntax Guide:
- Output ONLY a single function inside a \`\`\`noble\`\`\` code fence with the EXACT requested signature (NO explanation).
- Strict Single Static Assignment (SSA): every \`%var\` name starts with \`%\` and may only be defined ONCE across the ENTIRE function (including inside \`if\`/\`else\` branches and \`iterate\` bodies — never reuse or shadow any \`%var\` name!).
- Wrapping 64-bit integer arithmetic & bitwise ops (binary ops take two comma-separated operands; integer literals may be used directly as operands):
  - \`%r = i64.add %a, %b\`, \`%r = i64.sub %a, %b\`, \`%r = i64.mul %a, %b\`
  - \`%r = i64.neg %a\`
  - \`%r = i64.and %a, %b\`, \`%r = i64.or %a, %b\`, \`%r = i64.xor %a, %b\`, \`%r = i64.shl %a, %b\`, \`%r = i64.shr %a, %b\`
- Signed comparisons returning \`i64\` (\`1\` if true, \`0\` if false; NO \`le\`/\`ge\`/\`ne\`):
  - \`%c = i64.eq %a, %b\`, \`%c = i64.lt %a, %b\`, \`%c = i64.gt %a, %b\`, \`%c = i64.ult %a, %b\`
- Conditional expression (both branches MUST end with \`yield <val>\`):
  \`%r = if %cond { ... yield %v1 } else { ... yield %v2 }\`
- Counted loops (\`%i\` runs \`0 .. %n-1\`):
  - Without accumulator (for pure buffer loops): \`iterate %n (%i) { ... }\`
  - With one \`i64\` accumulator: \`%out = iterate %n (%i, %acc = 0) { ... yield %acc_next }\`
- Linear buffer (declared as \`buf %b0\` in parameter list):
  - \`%v = buf.load %b0, %i\`
  - \`buf.store %b0, %i, %v\`
- Return statement: \`ret %out\` (or \`ret 0\`).`;

// ---------------------------------------------------------------------------
// C Test Harness Helpers
// ---------------------------------------------------------------------------
function makeScalarHarness(fnName, params, vectors, exprC) {
  const sigArgs = params.map((p) => `int64_t ${p}`).join(', ');
  const k = params.length;
  const rows = vectors.map((v) => `{${v.join(', ')}}`).join(', ');
  const unpack = params.map((p, idx) => `int64_t ${p} = v[t][${idx}];`).join(' ');
  const callArgs = params.join(', ');
  return `#include <stdint.h>
#include <stdio.h>
extern int64_t ${fnName}(${sigArgs});
int main(void) {
  int64_t v[${vectors.length}][${k}] = {${rows}};
  for (int t = 0; t < ${vectors.length}; ++t) {
    ${unpack}
    int64_t exp = (${exprC});
    int64_t got = ${fnName}(${callArgs});
    if (got != exp) {
      fprintf(stderr, "case %d mismatch: got=%lld exp=%lld\\n", t, (long long)got, (long long)exp);
      return 1;
    }
  }
  return 0;
}`;
}

function makeLoopHarness(fnName, params, vectors, bodyC) {
  const sigArgs = params.map((p) => `int64_t ${p}`).join(', ');
  const k = params.length;
  const rows = vectors.map((v) => `{${v.join(', ')}}`).join(', ');
  const unpack = params.map((p, idx) => `int64_t ${p} = v[t][${idx}];`).join(' ');
  const callArgs = params.join(', ');
  return `#include <stdint.h>
#include <stdio.h>
extern int64_t ${fnName}(${sigArgs});
int main(void) {
  int64_t v[${vectors.length}][${k}] = {${rows}};
  for (int t = 0; t < ${vectors.length}; ++t) {
    ${unpack}
    int64_t exp = 0;
    { ${bodyC} }
    int64_t got = ${fnName}(${callArgs});
    if (got != exp) {
      fprintf(stderr, "case %d mismatch: got=%lld exp=%lld\\n", t, (long long)got, (long long)exp);
      return 1;
    }
  }
  return 0;
}`;
}

function makeBufHarness(fnName, cases) {
  // cases: [{ init: [...], expBuf: [...], expRet: 0 }]
  const caseBlocks = cases
    .map((c, idx) => {
      const n = c.init.length;
      if (n === 0) {
        return `  {
    int64_t dummy[1] = {99};
    int64_t ret = ${fnName}(dummy, 0);
    if (ret != ${c.expRet}LL) { fprintf(stderr, "case ${idx} ret got=%lld exp=${c.expRet}\\n", (long long)ret); return 1; }
    if (dummy[0] != 99LL) { fprintf(stderr, "case ${idx} oob write on n=0\\n"); return 1; }
  }`;
      }
      return `  {
    int64_t b[${n}] = {${c.init.map((x) => `${x}LL`).join(', ')}};
    int64_t exp[${n}] = {${c.expBuf.map((x) => `${x}LL`).join(', ')}};
    int64_t ret = ${fnName}(b, ${n});
    if (ret != ${c.expRet}LL) { fprintf(stderr, "case ${idx} ret got=%lld exp=${c.expRet}\\n", (long long)ret); return 1; }
    for (int i = 0; i < ${n}; ++i) {
      if (b[i] != exp[i]) { fprintf(stderr, "case ${idx} buf[%d] got=%lld exp=%lld\\n", i, (long long)b[i], (long long)exp[i]); return 1; }
    }
  }`;
    })
    .join('\n');
  return `#include <stdint.h>
#include <stdio.h>
extern int64_t ${fnName}(int64_t* buf, int64_t n);
int main(void) {
${caseBlocks}
  return 0;
}`;
}

// ---------------------------------------------------------------------------
// 30 Fair, Diverse, Balanced Benchmark Tasks (6 Categories x 5 Tasks)
// ---------------------------------------------------------------------------
const TASKS = [
  // =========================================================================
  // Cat A — 1-2 Variable Pure Algebra (5 tasks) [Concatenative's home turf]
  // =========================================================================
  {
    id: 'A1_horner_cubic',
    category: 'Cat A: 1-2 Var Algebra',
    fnName: 'horner_cubic',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( x )',
    ssaSig: 'fn horner_cubic(%x: i64) -> i64',
    spec: 'Return `((3*x + 5)*x + 7)*x + 11` using wrapping 64-bit integer arithmetic.',
    concatRef: 'dup dup 3 * 5 + * 7 + * 11 +',
    ssaRef: `fn horner_cubic(%x: i64) -> i64 {
  %t0 = i64.mul 3, %x
  %t1 = i64.add %t0, 5
  %t2 = i64.mul %t1, %x
  %t3 = i64.add %t2, 7
  %t4 = i64.mul %t3, %x
  %out = i64.add %t4, 11
  ret %out
}`,
    cHarness: makeScalarHarness(
      'horner_cubic',
      ['x'],
      [[-5], [-1], [0], [2], [11]],
      '((3*x + 5)*x + 7)*x + 11'
    ),
  },
  {
    id: 'A2_affine_mix',
    category: 'Cat A: 1-2 Var Algebra',
    fnName: 'affine_mix',
    numInputs: 2,
    isBuffer: false,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( a b ) with `b` on top',
    ssaSig: 'fn affine_mix(%a: i64, %b: i64) -> i64',
    spec: 'Return `7*a - 3*b + 11` using wrapping 64-bit integer arithmetic.',
    concatRef: '3 * swap 7 * swap - 11 +',
    ssaRef: `fn affine_mix(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul 7, %a
  %t1 = i64.mul 3, %b
  %t2 = i64.sub %t0, %t1
  %out = i64.add %t2, 11
  ret %out
}`,
    cHarness: makeScalarHarness(
      'affine_mix',
      ['a', 'b'],
      [[0, 0], [1, 2], [-4, 5], [10, -7], [-9, -3]],
      '7*a - 3*b + 11'
    ),
  },
  {
    id: 'A3_diff_squares',
    category: 'Cat A: 1-2 Var Algebra',
    fnName: 'diff_squares',
    numInputs: 2,
    isBuffer: false,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( a b ) with `b` on top',
    ssaSig: 'fn diff_squares(%a: i64, %b: i64) -> i64',
    spec: 'Return `(a + b) * (a - b)` using wrapping 64-bit integer arithmetic.',
    concatRef: 'over over + rot rot - *',
    ssaRef: `fn diff_squares(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  %d = i64.sub %a, %b
  %out = i64.mul %s, %d
  ret %out
}`,
    cHarness: makeScalarHarness(
      'diff_squares',
      ['a', 'b'],
      [[0, 0], [5, 3], [3, 5], [-7, 4], [-6, -9]],
      '(a + b) * (a - b)'
    ),
  },
  {
    id: 'A4_quad_form',
    category: 'Cat A: 1-2 Var Algebra',
    fnName: 'quad_form',
    numInputs: 2,
    isBuffer: false,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( a b ) with `b` on top',
    ssaSig: 'fn quad_form(%a: i64, %b: i64) -> i64',
    spec: 'Return `a*a + 3*a*b + b*b` using wrapping 64-bit integer arithmetic.',
    concatRef: 'over over * 3 * rot dup * rot dup * + +',
    ssaRef: `fn quad_form(%a: i64, %b: i64) -> i64 {
  %aa = i64.mul %a, %a
  %ab = i64.mul %a, %b
  %ab3 = i64.mul 3, %ab
  %bb = i64.mul %b, %b
  %t0 = i64.add %aa, %ab3
  %out = i64.add %t0, %bb
  ret %out
}`,
    cHarness: makeScalarHarness(
      'quad_form',
      ['a', 'b'],
      [[0, 0], [2, 3], [-4, 5], [7, -2], [-3, -6]],
      'a*a + 3*a*b + b*b'
    ),
  },
  {
    id: 'A5_poly_combo',
    category: 'Cat A: 1-2 Var Algebra',
    fnName: 'poly_combo',
    numInputs: 2,
    isBuffer: false,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( x y ) with `y` on top',
    ssaSig: 'fn poly_combo(%x: i64, %y: i64) -> i64',
    spec: 'Return `(2*x + 1)*(3*y - 4) + x*x` using wrapping 64-bit integer arithmetic.',
    concatRef: 'over dup * rot 2 * 1 + rot 3 * 4 - * +',
    ssaRef: `fn poly_combo(%x: i64, %y: i64) -> i64 {
  %x2 = i64.mul 2, %x
  %p1 = i64.add %x2, 1
  %y3 = i64.mul 3, %y
  %p2 = i64.sub %y3, 4
  %prod = i64.mul %p1, %p2
  %xx = i64.mul %x, %x
  %out = i64.add %prod, %xx
  ret %out
}`,
    cHarness: makeScalarHarness(
      'poly_combo',
      ['x', 'y'],
      [[0, 0], [1, 2], [-3, 4], [5, -2], [-6, -5]],
      '(2*x + 1)*(3*y - 4) + x*x'
    ),
  },

  // =========================================================================
  // Cat B — 3-5 Variable Multi-Use Expressions (5 tasks)
  // =========================================================================
  {
    id: 'B1_bilinear_mix',
    category: 'Cat B: 3-5 Var Multi-Use',
    fnName: 'bilinear_mix',
    numInputs: 4,
    isBuffer: false,
    concatStackDesc: '4 i64 inputs bottom-to-top: ( a b c d ) with `d` on top',
    ssaSig: 'fn bilinear_mix(%a: i64, %b: i64, %c: i64, %d: i64) -> i64',
    spec: 'Return `(a*d - b*c) + (a + d)*(b + c)` using wrapping 64-bit integer arithmetic.',
    // Let's trace: (a b c d) -> [ over over * rot rot + ] dip? Wait:
    // Simpler: simplify cleanly or compute directly:
    // (a b c d) -> pair/dip:
    // Compute bc and b+c using [ ] dip:
    // (a b c d):
    // [ over over * [ + ] dip ] dip -> wait on (a b c): over over -> (a b c b c)
    // Even cleaner: [ [ over over * ] dip ] etc. Let's trace explicitly:
    // Start: (a b c d)
    // [ over over + [ * ] dip ] dip -> on (a b c): over over + => (a b c b+c), then [ * ] dip => (a b*c b+c), restore d => (a b*c b+c d)
    // Wait: now we have (a bc bpc d):
    // rot rot -> (a d bc bpc) -> Wait: rot on (bc bpc d) gives (bpc d bc)!
    // Let's trace (a bc bpc d):
    // [ swap ] dip => (a bpc bc d)
    // rot => (a bc d bpc)  -- wait no, top 3 are (bpc bc d), rot -> (bc d bpc)
    // We want a and d together!
    // From (a bc bpc d):
    // [ [ swap ] dip ] dip => no need! Let's compute ad and a+d first:
    // Move d down to a:
    // (a b c d) -> [ rot ] dip -> (b c a d) -> wait: rot on (a b c) is (b c a), restore d -> (b c a d)!!
    // YES! Now (a, d) are top 2, and (b, c) are bottom 2!
    // Compute a*d and a+d on top 2:
    // over over * [ + ] dip  => (b c a+d a*d)!! Wait: over over => (b c a d a d), * => (b c a d a*d), [ + ] dip => (b c a+d a*d)!!
    // Now run the exact same thing on (b c) under (a+d a*d):
    // [ [ over over * [ + ] dip ] dip ] dip => (b+c b*c a+d a*d)!!
    // Let's check! Stack is (b+c, b*c, a+d, a*d):
    // [ swap ] dip => (b+c, a+d, b*c, a*d)
    // swap - => (b+c, a+d, a*d - b*c)
    // [ * ] dip => ((b+c)*(a+d), a*d - b*c)
    // + => (b+c)*(a+d) + (a*d - b*c)!!
    concatRef: '[ rot ] dip over over * [ + ] dip [ [ over over * [ + ] dip ] dip ] dip [ swap ] dip swap - [ * ] dip +',
    ssaRef: `fn bilinear_mix(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %ad = i64.mul %a, %d
  %bc = i64.mul %b, %c
  %det = i64.sub %ad, %bc
  %apd = i64.add %a, %d
  %bpc = i64.add %b, %c
  %prod = i64.mul %apd, %bpc
  %out = i64.add %det, %prod
  ret %out
}`,
    cHarness: makeScalarHarness(
      'bilinear_mix',
      ['a', 'b', 'c', 'd'],
      [[1, 2, 3, 4], [7, -3, 5, 11], [0, 0, 0, 0], [-5, -2, 9, -4], [13, -8, -6, 2]],
      '(a*d - b*c) + (a + d)*(b + c)'
    ),
  },
  {
    id: 'B2_cyclic_dot',
    category: 'Cat B: 3-5 Var Multi-Use',
    fnName: 'cyclic_dot',
    numInputs: 3,
    isBuffer: false,
    concatStackDesc: '3 i64 inputs bottom-to-top: ( a b c ) with `c` on top',
    ssaSig: 'fn cyclic_dot(%a: i64, %b: i64, %c: i64) -> i64',
    spec: 'Return `a*b + b*c + 2*c*a - (a + b + c)` using wrapping 64-bit integer arithmetic.',
    // Algebraic note: a*b + b*c + 2*c*a - a - b - c = (a + c)*b + c*(2*a - 1) - a - b
    // Even cleaner: compute directly on (a b c):
    // Stack: (a b c)
    // [ over over * ] dip => (a b a*b c)
    // Wait: let's compute (a+b+c) and (a*b + b*c + 2*c*a):
    // Start (a b c):
    // [ over over + ] dip => (a b a+b c) -> no, over over on (a b) gives (a b a b)
    // Let's factor cleanly: a*(b + 2*c - 1) + b*(c - 1) - c!
    // Wait: check algebra: a*b + 2*a*c - a + b*c - b - c = a*b + b*c + 2*c*a - (a + b + c). EXACT!
    // Trace on (a b c):
    // dup 2 * [ over + ] dip => wait on (a b c):
    // (a b c):
    // dup 1 - [ over * ] dip  -> wait:
    // Let's trace step by step:
    // (a b c)
    // dup [ swap ] dip => (a c b c)
    // 1 - * => (a c b*(c-1))
    // swap dup [ 2 * 1 - ] dip => (a b*(c-1) c 2*c-1) -- no, we lost b for a*b!
    // Let's keep (a b c) intact:
    // (a b c):
    // over over * => (a b c b*c)
    // [ [ over over * ] dip ] dip => (a b a*b c b*c)
    // [ [ rot ] dip ] dip => on (a b a*b): rot => (b a*b a), wait.
    // Let's just trace:
    // (a b c) -> dup [ over * ] dip -> (a b b*c c)
    // Wait: dup => (a b c c); [ over * ] dip => pops top c, runs `over *` on (a b c) -> (a b c b*c)? No! `over` on (a b c) pushes b -> (a b c b), `*` -> (a b c*b), restore c -> (a b b*c c)!
    // YES! Stack = (a, b, b*c, c)
    // Now swap => (a, b, c, b*c)
    // [ over over + ] dip => Wait: we still need a+b+c, a*b, 2*a*c!
    // Let's use the factored identity: a*b + b*c + 2*c*a - (a+b+c) = b*(a + c - 1) + c*(2*a - 1) - a!
    // Check: b*a + b*c - b + 2*a*c - c - a = a*b + b*c + 2*c*a - a - b - c. 100% IDENTICAL!
    // Trace on (a b c):
    // swap => (a c b)
    // [ over over + 1 - ] dip => (a c a+c-1 b)
    // * => (a c b*(a+c-1))
    // [ over 2 * 1 - * ] dip => pops b*(a+c-1), on (a c): over -> (a c a), 2 * 1 - -> (a c 2a-1), * -> (a c*(2a-1)), restores -> (a c*(2a-1) b*(a+c-1))
    // + => (a, c*(2a-1) + b*(a+c-1))
    // swap - => (c*(2a-1) + b*(a+c-1) - a)!!
    concatRef: 'swap [ over over + 1 - ] dip * [ over 2 * 1 - * ] dip + swap -',
    ssaRef: `fn cyclic_dot(%a: i64, %b: i64, %c: i64) -> i64 {
  %ab = i64.mul %a, %b
  %bc = i64.mul %b, %c
  %ca = i64.mul %c, %a
  %ca2 = i64.mul 2, %ca
  %s1 = i64.add %ab, %bc
  %s2 = i64.add %s1, %ca2
  %apb = i64.add %a, %b
  %sum = i64.add %apb, %c
  %out = i64.sub %s2, %sum
  ret %out
}`,
    cHarness: makeScalarHarness(
      'cyclic_dot',
      ['a', 'b', 'c'],
      [[0, 0, 0], [1, 2, 3], [-2, 5, -7], [4, -3, 9], [-5, -6, -8]],
      'a*b + b*c + 2*c*a - (a + b + c)'
    ),
  },
  {
    id: 'B3_det2x2_scaled',
    category: 'Cat B: 3-5 Var Multi-Use',
    fnName: 'det2x2_scaled',
    numInputs: 4,
    isBuffer: false,
    concatStackDesc: '4 i64 inputs bottom-to-top: ( a b c d ) with `d` on top',
    ssaSig: 'fn det2x2_scaled(%a: i64, %b: i64, %c: i64, %d: i64) -> i64',
    spec: 'Return `(a*d - b*c) * (a + b + c + d)` using wrapping 64-bit integer arithmetic.',
    // Same grouping trick as B1!
    // (a b c d) -> [ rot ] dip => (b c a d)
    // over over * [ + ] dip => (b c a+d a*d)
    // [ [ over over * [ + ] dip ] dip ] dip => (b+c b*c a+d a*d)
    // [ swap ] dip => (b+c a+d b*c a*d)
    // swap - => (b+c a+d a*d - b*c)
    // [ + ] dip => (a+b+c+d, a*d - b*c)
    // * => (a+b+c+d)*(a*d - b*c)!!
    concatRef: '[ rot ] dip over over * [ + ] dip [ [ over over * [ + ] dip ] dip ] dip [ swap ] dip swap - [ + ] dip *',
    ssaRef: `fn det2x2_scaled(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %ad = i64.mul %a, %d
  %bc = i64.mul %b, %c
  %det = i64.sub %ad, %bc
  %ab = i64.add %a, %b
  %abc = i64.add %ab, %c
  %abcd = i64.add %abc, %d
  %out = i64.mul %det, %abcd
  ret %out
}`,
    cHarness: makeScalarHarness(
      'det2x2_scaled',
      ['a', 'b', 'c', 'd'],
      [[1, 2, 3, 4], [5, -1, 2, 7], [0, 0, 0, 0], [-3, 6, -4, 2], [9, 8, 7, -6]],
      '(a*d - b*c) * (a + b + c + d)'
    ),
  },
  {
    id: 'B4_weighted_5var',
    category: 'Cat B: 3-5 Var Multi-Use',
    fnName: 'weighted_5var',
    numInputs: 5,
    isBuffer: false,
    concatStackDesc: '5 i64 inputs bottom-to-top: ( a b c d e ) with `e` on top',
    ssaSig: 'fn weighted_5var(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64) -> i64',
    spec: 'Return `a*b + c*d + e*(a - c) + (b + d)*e` using wrapping 64-bit integer arithmetic.',
    // Factor: (a + e)*b + (c + e)*d + e*(a - c)? Wait:
    // a*b + e*b + c*d + e*d + e*a - e*c = a*b + c*d + e*(a - c) + (b + d)*e.
    // Even simpler: a*(b + e) + c*(d - e) + (b + d)*e!
    // Check: a*b + a*e + c*d - c*e + b*e + d*e = a*b + c*d + e*(a - c) + (b + d)*e!
    // Wait, even cleaner on (a b c d e):
    // a*b + b*e + a*e = (a + e)*b + a*e, and c*d + d*e - c*e = (c + e)*d - c*e
    // So total = (a + e)*b + a*e + (c + e)*d - c*e = [a*b + (a+b)*e] + [c*d + (d-c)*e]!!
    // OH! Look at that split into (a, b, e) and (c, d, e):
    // Given (c, d, e): c*d + (d - c)*e
    // Given (a, b, e): a*b + (a + b)*e
    // Trace on (a b c d e):
    // dup => (a b c d e e)
    // [ over over - ] dip * => pops top e, on (a b c d e): wait, e is below!
    // Instead: dup [ swap ] dip => (a b c e d e) -> no, let's trace carefully:
    // (a b c d e):
    // dup [ [ over over * ] dip rot rot swap - * + ] dip
    // Wait let's trace `over over *` on (a b c d): -> (a b c d c*d)
    // Let's trace:
    // Start: (a b c d e)
    // dup => (a b c d e e)
    // [ [ over over * ] dip ] dip => on (a b c d): over over * -> (a b c d c*d), restore e, restore e -> (a b c d c*d e e)
    // Wait: we want to consume c and d!
    // On (c d e):
    // dup [ over over * ] dip => (c d c*d e e) -> no, `dip` pops top e, runs `over over *` on (c d e) which is (c d e d*e)!
    // Better: compute on (c d) FIRST by dipping e:
    // (a b c d e):
    // [ over over * [ swap - ] dip ] dip
    // Trace: pops e; on (a b c d):
    //   over over * -> (a b c d c*d)
    //   [ swap - ] dip -> pops c*d; on (a b c d): swap -> (a b d c), - -> (a b d-c); restores c*d -> (a b d-c c*d)
    // restores e -> (a b d-c c*d e)!!
    // Now duplicate e, save one copy, compute (d-c)*e + c*d:
    // dup [ swap * + ] dip -> wait: on (a b d-c c*d e):
    //   dup -> (a b d-c c*d e e)
    //   [ rot * + ] dip -> pops top e; on (a b d-c c*d e): rot -> (a b c*d e d-c), * -> (a b c*d e*(d-c)), + -> (a b c*d + e*(d-c))!
    //   restores top e -> (a b, term2, e)!!
    // NOW move term2 out of the way to top, leaving (a b e term2)!
    // swap -> (a b e term2)
    // Now dip term2, leaving (a b e) and compute a*b + (a+b)*e:
    // [ [ over over * [ + ] dip ] dip rot * + ] dip
    // Trace on (a b e):
    //   [ over over * [ + ] dip ] dip -> pops e; on (a b): over over * -> (a b a*b), [ + ] dip -> (a+b, a*b); restores e -> (a+b, a*b, e)
    //   rot * + -> (a*b, e, a+b) -> (a*b, e*(a+b)) -> (a*b + e*(a+b))!!
    // Restore term2 -> (term1, term2)
    // + -> term1 + term2!!
    // BOOM!!
    concatRef: '[ over over * [ swap - ] dip ] dip dup [ rot * + ] dip swap [ [ over over * [ + ] dip ] dip rot * + ] dip +',
    ssaRef: `fn weighted_5var(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64) -> i64 {
  %ab = i64.mul %a, %b
  %cd = i64.mul %c, %d
  %amc = i64.sub %a, %c
  %t1 = i64.mul %e, %amc
  %bpd = i64.add %b, %d
  %t2 = i64.mul %bpd, %e
  %s1 = i64.add %ab, %cd
  %s2 = i64.add %s1, %t1
  %out = i64.add %s2, %t2
  ret %out
}`,
    cHarness: makeScalarHarness(
      'weighted_5var',
      ['a', 'b', 'c', 'd', 'e'],
      [[1, 2, 3, 4, 5], [0, 0, 0, 0, 0], [-3, 7, 2, -5, 4], [8, -1, -6, 3, -2], [11, 13, 17, 19, -7]],
      'a*b + c*d + e*(a - c) + (b + d)*e'
    ),
  },
  {
    id: 'B5_pairwise_4var',
    category: 'Cat B: 3-5 Var Multi-Use',
    fnName: 'pairwise_4var',
    numInputs: 4,
    isBuffer: false,
    concatStackDesc: '4 i64 inputs bottom-to-top: ( a b c d ) with `d` on top',
    ssaSig: 'fn pairwise_4var(%a: i64, %b: i64, %c: i64, %d: i64) -> i64',
    spec: 'Return `a*b + a*c + a*d + b*c + b*d + c*d` using wrapping 64-bit integer arithmetic.',
    // Identity: a*b + c*d + (a + b)*(c + d)!!
    // Check: a*b + c*d + a*c + a*d + b*c + b*d! EXACT!
    // Trace on (a b c d):
    // over over * [ + ] dip => (a b c+d c*d)
    // [ [ over over * [ + ] dip ] dip ] dip => (a+b a*b c+d c*d)
    // [ swap ] dip => (a+b c+d a*b c*d)
    // + => (a+b c+d a*b+c*d)
    // [ * ] dip => ((a+b)*(c+d), a*b+c*d)
    // + => (a+b)*(c+d) + a*b + c*d!
    concatRef: 'over over * [ + ] dip [ [ over over * [ + ] dip ] dip ] dip [ swap ] dip + [ * ] dip +',
    ssaRef: `fn pairwise_4var(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %ab = i64.mul %a, %b
  %ac = i64.mul %a, %c
  %ad = i64.mul %a, %d
  %bc = i64.mul %b, %c
  %bd = i64.mul %b, %d
  %cd = i64.mul %c, %d
  %s1 = i64.add %ab, %ac
  %s2 = i64.add %s1, %ad
  %s3 = i64.add %s2, %bc
  %s4 = i64.add %s3, %bd
  %out = i64.add %s4, %cd
  ret %out
}`,
    cHarness: makeScalarHarness(
      'pairwise_4var',
      ['a', 'b', 'c', 'd'],
      [[1, 2, 3, 4], [0, 0, 0, 0], [-2, 5, -3, 7], [10, -10, 5, -5], [6, 7, 8, 9]],
      'a*b + a*c + a*d + b*c + b*d + c*d'
    ),
  },

  // =========================================================================
  // Cat C — Counted Loops & Accumulators (5 tasks)
  // =========================================================================
  {
    id: 'C1_sum_squares',
    category: 'Cat C: Loops & Accumulators',
    fnName: 'sum_squares',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( n )',
    ssaSig: 'fn sum_squares(%n: i64) -> i64',
    spec: 'Return `sum_{i=0}^{n-1} (i * i)` using wrapping 64-bit integer arithmetic (returns 0 if `n <= 0`).',
    concatRef: '0 swap [ iter.idx dup * + ] iterate',
    ssaRef: `fn sum_squares(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 0) {
    %sq = i64.mul %i, %i
    %next = i64.add %acc, %sq
    yield %next
  }
  ret %out
}`,
    cHarness: makeLoopHarness(
      'sum_squares',
      ['n'],
      [[0], [1], [5], [10], [25]],
      'for (int64_t i = 0; i < n; ++i) exp += i * i;'
    ),
  },
  {
    id: 'C2_sum_sq_poly',
    category: 'Cat C: Loops & Accumulators',
    fnName: 'sum_sq_poly',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( n )',
    ssaSig: 'fn sum_sq_poly(%n: i64) -> i64',
    spec: 'Return `sum_{i=0}^{n-1} (i*i + 2*i + 1)` using wrapping 64-bit integer arithmetic (returns 0 if `n <= 0`).',
    concatRef: '0 swap [ iter.idx 1 + dup * + ] iterate',
    ssaRef: `fn sum_sq_poly(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 0) {
    %sq = i64.mul %i, %i
    %t2 = i64.mul 2, %i
    %s1 = i64.add %sq, %t2
    %term = i64.add %s1, 1
    %next = i64.add %acc, %term
    yield %next
  }
  ret %out
}`,
    cHarness: makeLoopHarness(
      'sum_sq_poly',
      ['n'],
      [[0], [1], [5], [12], [20]],
      'for (int64_t i = 0; i < n; ++i) exp += i*i + 2*i + 1;'
    ),
  },
  {
    id: 'C3_factorial_prod',
    category: 'Cat C: Loops & Accumulators',
    fnName: 'factorial_prod',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( n )',
    ssaSig: 'fn factorial_prod(%n: i64) -> i64',
    spec: 'Return `n!` = `prod_{i=0}^{n-1} (i + 1)` using wrapping 64-bit integer arithmetic (returns 1 if `n <= 0`).',
    concatRef: '1 swap [ iter.idx 1 + * ] iterate',
    ssaRef: `fn factorial_prod(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 1) {
    %k = i64.add %i, 1
    %next = i64.mul %acc, %k
    yield %next
  }
  ret %out
}`,
    cHarness: makeLoopHarness(
      'factorial_prod',
      ['n'],
      [[0], [1], [5], [10], [12]],
      'exp = 1; for (int64_t i = 0; i < n; ++i) exp *= (i + 1);'
    ),
  },
  {
    id: 'C4_arith_series',
    category: 'Cat C: Loops & Accumulators',
    fnName: 'arith_series',
    numInputs: 3,
    isBuffer: false,
    concatStackDesc: '3 i64 inputs bottom-to-top: ( a d n ) with `n` on top',
    ssaSig: 'fn arith_series(%a: i64, %d: i64, %n: i64) -> i64',
    spec: 'Return `sum_{i=0}^{n-1} (a + i * d)` using wrapping 64-bit integer arithmetic (returns 0 if `n <= 0`).',
    concatRef: '0 swap [ [ over over iter.idx * + ] dip + ] iterate [ drop drop ] dip',
    ssaRef: `fn arith_series(%a: i64, %d: i64, %n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 0) {
    %id = i64.mul %i, %d
    %term = i64.add %a, %id
    %next = i64.add %acc, %term
    yield %next
  }
  ret %out
}`,
    cHarness: makeLoopHarness(
      'arith_series',
      ['a', 'd', 'n'],
      [[5, 3, 0], [5, 3, 1], [5, 3, 6], [-10, 4, 10], [7, -2, 8]],
      'for (int64_t i = 0; i < n; ++i) exp += (a + i * d);'
    ),
  },
  {
    id: 'C5_weighted_loop',
    category: 'Cat C: Loops & Accumulators',
    fnName: 'weighted_loop',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( n )',
    ssaSig: 'fn weighted_loop(%n: i64) -> i64',
    spec: 'Return `sum_{i=0}^{n-1} ((2*i + 1) * (3*i + 2))` using wrapping 64-bit integer arithmetic (returns 0 if `n <= 0`).',
    concatRef: '0 swap [ iter.idx dup 2 * 1 + swap 3 * 2 + * + ] iterate',
    ssaRef: `fn weighted_loop(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 0) {
    %t1 = i64.mul 2, %i
    %f1 = i64.add %t1, 1
    %t2 = i64.mul 3, %i
    %f2 = i64.add %t2, 2
    %prod = i64.mul %f1, %f2
    %next = i64.add %acc, %prod
    yield %next
  }
  ret %out
}`,
    cHarness: makeLoopHarness(
      'weighted_loop',
      ['n'],
      [[0], [1], [4], [9], [15]],
      'for (int64_t i = 0; i < n; ++i) exp += (2*i + 1) * (3*i + 2);'
    ),
  },

  // =========================================================================
  // Cat D — Branching & Piecewise Logic (5 tasks)
  // =========================================================================
  {
    id: 'D1_abs_val',
    category: 'Cat D: Branching & Piecewise',
    fnName: 'abs_val',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( x )',
    ssaSig: 'fn abs_val(%x: i64) -> i64',
    spec: 'Return `|x|`, i.e. `if x < 0 then -x else x`.',
    concatRef: 'dup 0 i64.lt [ i64.neg ] [ ] if',
    ssaRef: `fn abs_val(%x: i64) -> i64 {
  %neg = i64.lt %x, 0
  %out = if %neg {
    %nx = i64.neg %x
    yield %nx
  } else {
    yield %x
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'abs_val',
      ['x'],
      [[-42], [-1], [0], [1], [99]],
      'x < 0 ? -x : x'
    ),
  },
  {
    id: 'D2_clamp_0_100',
    category: 'Cat D: Branching & Piecewise',
    fnName: 'clamp_0_100',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( x )',
    ssaSig: 'fn clamp_0_100(%x: i64) -> i64',
    spec: 'Clamp `x` to `[0, 100]`: return `0` if `x < 0`, `100` if `x > 100`, otherwise `x`.',
    concatRef: 'dup 0 i64.lt [ drop 0 ] [ dup 100 i64.gt [ drop 100 ] [ ] if ] if',
    ssaRef: `fn clamp_0_100(%x: i64) -> i64 {
  %lo = i64.lt %x, 0
  %out = if %lo {
    yield 0
  } else {
    %hi = i64.gt %x, 100
    %mid = if %hi {
      yield 100
    } else {
      yield %x
    }
    yield %mid
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'clamp_0_100',
      ['x'],
      [[-50], [-1], [0], [42], [100], [101], [500]],
      'x < 0 ? 0 : (x > 100 ? 100 : x)'
    ),
  },
  {
    id: 'D3_max2',
    category: 'Cat D: Branching & Piecewise',
    fnName: 'max2',
    numInputs: 2,
    isBuffer: false,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( a b ) with `b` on top',
    ssaSig: 'fn max2(%a: i64, %b: i64) -> i64',
    spec: 'Return `max(a, b)`, i.e. `if a < b then b else a`.',
    concatRef: 'over over i64.lt [ swap drop ] [ drop ] if',
    ssaRef: `fn max2(%a: i64, %b: i64) -> i64 {
  %c = i64.lt %a, %b
  %out = if %c {
    yield %b
  } else {
    yield %a
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'max2',
      ['a', 'b'],
      [[3, 7], [7, 3], [5, 5], [-10, -2], [-2, -10]],
      'a < b ? b : a'
    ),
  },
  {
    id: 'D4_piecewise_score',
    category: 'Cat D: Branching & Piecewise',
    fnName: 'piecewise_score',
    numInputs: 1,
    isBuffer: false,
    concatStackDesc: '1 i64 input on stack: ( x )',
    ssaSig: 'fn piecewise_score(%x: i64) -> i64',
    spec: 'Return `if x < 0 then (-x)*3 + 1 else x*2 + 5`.',
    concatRef: 'dup 0 i64.lt [ i64.neg 3 * 1 + ] [ 2 * 5 + ] if',
    ssaRef: `fn piecewise_score(%x: i64) -> i64 {
  %c = i64.lt %x, 0
  %out = if %c {
    %nx = i64.neg %x
    %t1 = i64.mul %nx, 3
    %r1 = i64.add %t1, 1
    yield %r1
  } else {
    %t2 = i64.mul %x, 2
    %r2 = i64.add %t2, 5
    yield %r2
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'piecewise_score',
      ['x'],
      [[-7], [-1], [0], [4], [15]],
      'x < 0 ? ((-x)*3 + 1) : (x*2 + 5)'
    ),
  },
  {
    id: 'D5_order_mix',
    category: 'Cat D: Branching & Piecewise',
    fnName: 'order_mix',
    numInputs: 2,
    isBuffer: false,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( a b ) with `b` on top',
    ssaSig: 'fn order_mix(%a: i64, %b: i64) -> i64',
    spec: 'Return `if a < b then b*3 - a else a*2 + b`.',
    concatRef: 'over over i64.lt [ 3 * swap - ] [ swap 2 * + ] if',
    ssaRef: `fn order_mix(%a: i64, %b: i64) -> i64 {
  %c = i64.lt %a, %b
  %out = if %c {
    %b3 = i64.mul %b, 3
    %r1 = i64.sub %b3, %a
    yield %r1
  } else {
    %a2 = i64.mul %a, 2
    %r2 = i64.add %a2, %b
    yield %r2
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'order_mix',
      ['a', 'b'],
      [[2, 5], [5, 2], [4, 4], [-3, 1], [1, -3]],
      'a < b ? (b*3 - a) : (a*2 + b)'
    ),
  },

  // =========================================================================
  // Cat E — Linear In-Place Buffers (5 tasks)
  // =========================================================================
  {
    id: 'E1_buf_scale_bias',
    category: 'Cat E: Linear In-Place Buffers',
    fnName: 'buf_scale_bias',
    numInputs: 1,
    isBuffer: true,
    concatStackDesc: 'linear buffer `buf0` (not on stack) and 1 i64 input on stack: ( n )',
    ssaSig: 'fn buf_scale_bias(buf %b0, %n: i64) -> i64',
    spec: 'For `i = 0 .. n-1`, update `buf[i] = buf[i] * 3 + 7` in-place, then return `0`.',
    concatRef: '[ iter.idx dup buf0.load 3 * 7 + buf0.store ] iterate 0',
    ssaRef: `fn buf_scale_bias(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %v = buf.load %b0, %i
    %m = i64.mul %v, 3
    %r = i64.add %m, 7
    buf.store %b0, %i, %r
  }
  ret 0
}`,
    cHarness: makeBufHarness('buf_scale_bias', [
      { init: [], expBuf: [], expRet: 0 },
      { init: [0, 1, -2, 10], expBuf: [7, 10, 1, 37], expRet: 0 },
    ]),
  },
  {
    id: 'E2_buf_square',
    category: 'Cat E: Linear In-Place Buffers',
    fnName: 'buf_square',
    numInputs: 1,
    isBuffer: true,
    concatStackDesc: 'linear buffer `buf0` (not on stack) and 1 i64 input on stack: ( n )',
    ssaSig: 'fn buf_square(buf %b0, %n: i64) -> i64',
    spec: 'For `i = 0 .. n-1`, update `buf[i] = buf[i] * buf[i]` in-place, then return `0`.',
    concatRef: '[ iter.idx dup buf0.load dup * buf0.store ] iterate 0',
    ssaRef: `fn buf_square(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %v = buf.load %b0, %i
    %sq = i64.mul %v, %v
    buf.store %b0, %i, %sq
  }
  ret 0
}`,
    cHarness: makeBufHarness('buf_square', [
      { init: [], expBuf: [], expRet: 0 },
      { init: [-5, 0, 3, -1, 12], expBuf: [25, 0, 9, 1, 144], expRet: 0 },
    ]),
  },
  {
    id: 'E3_buf_relu',
    category: 'Cat E: Linear In-Place Buffers',
    fnName: 'buf_relu',
    numInputs: 1,
    isBuffer: true,
    concatStackDesc: 'linear buffer `buf0` (not on stack) and 1 i64 input on stack: ( n )',
    ssaSig: 'fn buf_relu(buf %b0, %n: i64) -> i64',
    spec: 'For `i = 0 .. n-1`, update `buf[i] = if buf[i] < 0 then 0 else buf[i]` in-place, then return `0`.',
    concatRef: '[ iter.idx dup buf0.load dup 0 i64.lt [ drop 0 ] [ ] if buf0.store ] iterate 0',
    ssaRef: `fn buf_relu(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %v = buf.load %b0, %i
    %neg = i64.lt %v, 0
    %clamped = if %neg {
      yield 0
    } else {
      yield %v
    }
    buf.store %b0, %i, %clamped
  }
  ret 0
}`,
    cHarness: makeBufHarness('buf_relu', [
      { init: [], expBuf: [], expRet: 0 },
      { init: [-9, -1, 0, 4, -3, 17], expBuf: [0, 0, 0, 4, 0, 17], expRet: 0 },
    ]),
  },
  {
    id: 'E4_buf_index_weight',
    category: 'Cat E: Linear In-Place Buffers',
    fnName: 'buf_index_weight',
    numInputs: 1,
    isBuffer: true,
    concatStackDesc: 'linear buffer `buf0` (not on stack) and 1 i64 input on stack: ( n )',
    ssaSig: 'fn buf_index_weight(buf %b0, %n: i64) -> i64',
    spec: 'For `i = 0 .. n-1`, update `buf[i] = buf[i] + i * 5` in-place, then return `0`.',
    concatRef: '[ iter.idx dup buf0.load iter.idx 5 * + buf0.store ] iterate 0',
    ssaRef: `fn buf_index_weight(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %v = buf.load %b0, %i
    %w = i64.mul %i, 5
    %r = i64.add %v, %w
    buf.store %b0, %i, %r
  }
  ret 0
}`,
    cHarness: makeBufHarness('buf_index_weight', [
      { init: [], expBuf: [], expRet: 0 },
      { init: [10, -2, 0, 7, -20], expBuf: [10, 3, 10, 22, 0], expRet: 0 },
    ]),
  },
  {
    id: 'E5_buf_poly_sum',
    category: 'Cat E: Linear In-Place Buffers',
    fnName: 'buf_poly_sum',
    numInputs: 1,
    isBuffer: true,
    concatStackDesc: 'linear buffer `buf0` (not on stack) and 1 i64 input on stack: ( n )',
    ssaSig: 'fn buf_poly_sum(buf %b0, %n: i64) -> i64',
    spec: 'For `i = 0 .. n-1`, compute `v = buf[i]*buf[i] + 2*buf[i] + 1`, store `buf[i] = v` in-place, and return the total sum `sum_{i=0}^{n-1} v` (returns `0` if `n <= 0`).',
    concatRef: '0 swap [ iter.idx buf0.load dup dup * swap 2 * + 1 + dup iter.idx swap buf0.store + ] iterate',
    ssaRef: `fn buf_poly_sum(buf %b0, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %x = buf.load %b0, %i
    %sq = i64.mul %x, %x
    %x2 = i64.mul %x, 2
    %t1 = i64.add %sq, %x2
    %v = i64.add %t1, 1
    buf.store %b0, %i, %v
    %acc_next = i64.add %acc, %v
    yield %acc_next
  }
  ret %sum
}`,
    cHarness: makeBufHarness('buf_poly_sum', [
      { init: [], expBuf: [], expRet: 0 },
      { init: [0, 1, -2, 4], expBuf: [1, 4, 1, 25], expRet: 31 },
    ]),
  },

  // =========================================================================
  // Cat F — Bug Repair (5 tasks; each includes verified buggy negative control)
  // =========================================================================
  {
    id: 'F1_repair_linear_buf',
    category: 'Cat F: Bug Repair',
    fnName: 'buf_affine_fix',
    numInputs: 1,
    isBuffer: true,
    isRepair: true,
    concatStackDesc: 'linear buffer `buf0` (not on stack) and 1 i64 input on stack: ( n )',
    ssaSig: 'fn buf_affine_fix(buf %b0, %n: i64) -> i64',
    spec: 'Repair the buggy function so that for `i = 0 .. n-1`, it sets `buf[i] = buf[i] * 4 - 3` in-place and returns `0`.',
    concatBuggy: 'buf0.handle dup drop drop [ iter.idx buf0.load 4 * 3 - iter.idx buf0.store ] iterate 0',
    ssaBuggy: `fn buf_affine_fix(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %v = buf.load %b0, %i
    %v = i64.mul %v, 4
    %v = i64.sub %v, 3
    buf.store %b0, %i, %v
  }
  ret 0
}`,
    concatRef: '[ iter.idx dup buf0.load 4 * 3 - buf0.store ] iterate 0',
    ssaRef: `fn buf_affine_fix(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %v0 = buf.load %b0, %i
    %v1 = i64.mul %v0, 4
    %v2 = i64.sub %v1, 3
    buf.store %b0, %i, %v2
  }
  ret 0
}`,
    cHarness: makeBufHarness('buf_affine_fix', [
      { init: [], expBuf: [], expRet: 0 },
      { init: [0, 1, -2, 5], expBuf: [-3, 1, -11, 17], expRet: 0 },
    ]),
  },
  {
    id: 'F2_repair_3var_expr',
    category: 'Cat F: Bug Repair',
    fnName: 'weighted_diff',
    numInputs: 3,
    isBuffer: false,
    isRepair: true,
    concatStackDesc: '3 i64 inputs bottom-to-top: ( a b c ) with `c` on top',
    ssaSig: 'fn weighted_diff(%a: i64, %b: i64, %c: i64) -> i64',
    spec: 'Repair the buggy function so that it returns `a*b - b*c + 2*c` using wrapping 64-bit integer arithmetic.',
    concatBuggy: 'dup 2 * [ over * ] dip + [ * ] dip swap -',
    ssaBuggy: `fn weighted_diff(%a: i64, %b: i64, %c: i64) -> i64 {
  %t1 = i64.mul %a, %c
  %t2 = i64.mul %b, %c
  %d = i64.sub %t2, %t1
  %c2 = i64.mul 2, %b
  %out = i64.add %d, %c2
  ret %out
}`,
    // Reference: a*b - b*c + 2*c = b*(a - c) + 2*c
    // Trace on (a b c): dup 2 * [ swap [ over - ] dip * ] dip +
    // Let's trace on (a b c):
    // dup 2 * => (a b c 2c)
    // [ swap [ over - ] dip * ] dip => pops 2c; on (a b c): swap -> (a c b), [ over - ] dip -> pops b, on (a c) over -> (a c a) no!
    // Wait: on (a b c):
    // [ swap ] dip => (b a c)
    // dup 2 * [ [ swap - ] dip * ] dip +? Let's trace!
    // (a b c) -> [ swap ] dip => (b a c)
    // dup 2 * => (b a c 2c)
    // [ - * ] dip => pops 2c; on (b a c): - => (b a-c), * => (b*(a-c)); restores 2c => (b*(a-c), 2c)
    // + => b*(a-c) + 2c = a*b - b*c + 2*c!!
    concatRef: '[ swap ] dip dup 2 * [ - * ] dip +',
    ssaRef: `fn weighted_diff(%a: i64, %b: i64, %c: i64) -> i64 {
  %ab = i64.mul %a, %b
  %bc = i64.mul %b, %c
  %d = i64.sub %ab, %bc
  %c2 = i64.mul 2, %c
  %out = i64.add %d, %c2
  ret %out
}`,
    cHarness: makeScalarHarness(
      'weighted_diff',
      ['a', 'b', 'c'],
      [[1, 2, 3], [5, -4, 2], [0, 7, -3], [-6, -2, 8], [10, 3, 10]],
      'a*b - b*c + 2*c'
    ),
  },
  {
    id: 'F3_repair_loop_acc',
    category: 'Cat F: Bug Repair',
    fnName: 'sum_cubes',
    numInputs: 1,
    isBuffer: false,
    isRepair: true,
    concatStackDesc: '1 i64 input on stack: ( n )',
    ssaSig: 'fn sum_cubes(%n: i64) -> i64',
    spec: 'Repair the buggy function so that it returns `sum_{i=0}^{n-1} (i * i * i)` (returns `0` if `n <= 0`).',
    concatBuggy: '1 swap [ iter.idx dup * + ] iterate',
    ssaBuggy: `fn sum_cubes(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 1) {
    %sq = i64.mul %i, %i
    %next = i64.add %acc, %sq
    yield %next
  }
  ret %out
}`,
    concatRef: '0 swap [ iter.idx dup dup * * + ] iterate',
    ssaRef: `fn sum_cubes(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 0) {
    %sq = i64.mul %i, %i
    %cu = i64.mul %sq, %i
    %next = i64.add %acc, %cu
    yield %next
  }
  ret %out
}`,
    cHarness: makeLoopHarness(
      'sum_cubes',
      ['n'],
      [[0], [1], [4], [7], [12]],
      'for (int64_t i = 0; i < n; ++i) exp += i * i * i;'
    ),
  },
  {
    id: 'F4_repair_branch_cond',
    category: 'Cat F: Bug Repair',
    fnName: 'min_or_triple',
    numInputs: 2,
    isBuffer: false,
    isRepair: true,
    concatStackDesc: '2 i64 inputs bottom-to-top: ( a b ) with `b` on top',
    ssaSig: 'fn min_or_triple(%a: i64, %b: i64) -> i64',
    spec: 'Repair the buggy function so that it returns `if a < b then a * 2 else b * 3`.',
    concatBuggy: 'over over i64.gt [ drop 3 * ] [ swap drop 2 * ] if',
    ssaBuggy: `fn min_or_triple(%a: i64, %b: i64) -> i64 {
  %c = i64.gt %a, %b
  %out = if %c {
    %r1 = i64.mul %a, 3
    yield %r1
  } else {
    %r2 = i64.mul %b, 2
    yield %r2
  }
  ret %out
}`,
    concatRef: 'over over i64.lt [ drop 2 * ] [ swap drop 3 * ] if',
    ssaRef: `fn min_or_triple(%a: i64, %b: i64) -> i64 {
  %c = i64.lt %a, %b
  %out = if %c {
    %r1 = i64.mul %a, 2
    yield %r1
  } else {
    %r2 = i64.mul %b, 3
    yield %r2
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'min_or_triple',
      ['a', 'b'],
      [[2, 5], [5, 2], [4, 4], [-3, 1], [-1, -5]],
      'a < b ? (a * 2) : (b * 3)'
    ),
  },
  {
    id: 'F5_repair_structural_bug',
    category: 'Cat F: Bug Repair',
    fnName: 'piecewise_neg_shift',
    numInputs: 1,
    isBuffer: false,
    isRepair: true,
    concatStackDesc: '1 i64 input on stack: ( x )',
    ssaSig: 'fn piecewise_neg_shift(%x: i64) -> i64',
    spec: 'Repair the buggy function (which currently fails compilation!) so that it returns `if x < 0 then 0 - x else x + 10`.',
    concatBuggy: 'dup 0 i64.lt [ 0 swap ] [ 10 + ] if',
    ssaBuggy: `fn piecewise_neg_shift(%x: i64) -> i64 {
  %c = i64.lt %x, 0
  %out = if %c {
    %r = i64.sub 0, %x
    yield %r
  } else {
    %r = i64.add %x, 10
    yield %r
  }
  ret %out
}`,
    concatRef: 'dup 0 i64.lt [ 0 swap - ] [ 10 + ] if',
    ssaRef: `fn piecewise_neg_shift(%x: i64) -> i64 {
  %c = i64.lt %x, 0
  %out = if %c {
    %r1 = i64.sub 0, %x
    yield %r1
  } else {
    %r2 = i64.add %x, 10
    yield %r2
  }
  ret %out
}`,
    cHarness: makeScalarHarness(
      'piecewise_neg_shift',
      ['x'],
      [[-15], [-1], [0], [5], [20]],
      'x < 0 ? (0 - x) : (x + 10)'
    ),
  },
];

// ---------------------------------------------------------------------------
// Prompt Builder (Strictly Fair Across Both Languages)
// ---------------------------------------------------------------------------
function buildPrompt(lang, task) {
  if (lang === 'concat_noble') {
    const repairSection = task.isRepair
      ? `\nBuggy Concatenative Noble code to repair:\n\`\`\`noble\n${task.concatBuggy}\n\`\`\`\n`
      : '';
    return `${CONCAT_SYNTAX_GUIDE}

Task (${task.id}):
- Inputs: ${task.concatStackDesc}
- Specification: ${task.spec}${repairSection}
Return ONLY the Concatenative Noble expression body inside a \`\`\`noble\`\`\` code fence.`;
  }
  if (lang === 'noble_ssa') {
    const repairSection = task.isRepair
      ? `\nBuggy noble-ssa/0 code to repair:\n\`\`\`noble\n${task.ssaBuggy}\n\`\`\`\n`
      : '';
    return `${SSA_SYNTAX_GUIDE}

Task (${task.id}):
- Exact signature: \`${task.ssaSig}\`
- Specification: ${task.spec}${repairSection}
Return ONLY the \`noble-ssa/0\` function inside a \`\`\`noble\`\`\` code fence.`;
  }
  throw new Error(`unknown lang ${lang}`);
}

// ---------------------------------------------------------------------------
// Async Verification Pipeline (noble-gpu-lower -> llc -O2 -> clang -O2 -> exec)
// ---------------------------------------------------------------------------
function runCmdAsync(cmd, args, opts = {}) {
  const timeoutMs = opts.timeout ?? 30_000;
  return new Promise((resolve) => {
    const child = spawn(cmd, args, {
      stdio: [opts.input !== undefined ? 'pipe' : 'ignore', 'pipe', 'pipe'],
    });
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;

    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, timeoutMs);

    if (opts.input !== undefined) {
      child.stdin.on('error', () => {});
      child.stdin.end(opts.input);
    }
    child.stdout.on('data', (c) => outChunks.push(c));
    child.stderr.on('data', (c) => errChunks.push(c));

    child.on('error', (err) => {
      clearTimeout(timer);
      resolve({ status: -1, stdout: '', stderr: String(err) });
    });

    child.on('close', (code) => {
      clearTimeout(timer);
      resolve({
        status: timedOut ? -1 : (code ?? -1),
        stdout: Buffer.concat(outChunks).toString('utf8'),
        stderr: timedOut
          ? `timeout after ${timeoutMs}ms: ${Buffer.concat(errChunks).toString('utf8')}`
          : Buffer.concat(errChunks).toString('utf8'),
      });
    });
  });
}

function classifyError(stage, errText) {
  const s = (errText || '').toLowerCase();
  if (stage === 'verified') return 'none';
  if (stage === 'llm_error') return 'llm_error';
  if (stage === 'sig_mismatch') return 'sig_mismatch';
  if (stage === 'test') return 'wrong_answer';
  if (stage === 'affine') {
    if (s.includes('e_affine_dup_linear')) return 'E_AFFINE_DUP_LINEAR';
    if (s.includes('e_affine_use_after_move')) return 'E_AFFINE_USE_AFTER_MOVE';
    if (s.includes('e_affine_stack')) return 'E_AFFINE_STACK';
    return 'affine_other';
  }
  if (stage === 'ssa_lower') {
    if (s.includes('e_ssa_redef')) return 'E_SSA_REDEF';
    if (s.includes('e_ssa_undef')) return 'E_SSA_UNDEF';
    if (s.includes('unsupported noble-ssa/0 op')) return 'unsupported_op';
    if (s.includes('expected `') || s.includes('unexpected token')) return 'ssa_syntax';
    return 'ssa_other';
  }
  if (stage === 'lower') {
    if (s.includes('underflow')) return 'stack_underflow';
    if (s.includes('must leave exactly 1') || s.includes('stack-effect mismatch') || s.includes('must preserve stack depth')) {
      return 'stack_depth_mismatch';
    }
    if (s.includes('unknown') || s.includes('unsupported')) return 'unknown_word';
    if (s.includes('e_affine')) return 'affine_error';
    return 'concat_lower_other';
  }
  return stage;
}

async function verifyLlvmCandidate(work, llvmIr, cHarness, chars) {
  const llPath = path.join(work, 'cand.ll');
  const objPath = path.join(work, 'cand.o');
  const cPath = path.join(work, 'harness.c');
  const binPath = path.join(work, 'test_bin');
  fs.writeFileSync(llPath, llvmIr);
  const lc = await runCmdAsync(`${LLVM21_BIN}/llc`, ['-O2', '-filetype=obj', llPath, '-o', objPath]);
  if (lc.status !== 0) {
    const err = (lc.stderr || lc.stdout || '').trim().slice(0, 300);
    return { pass: false, stage: 'llc', errorClass: classifyError('llc', err), err, chars };
  }
  fs.writeFileSync(cPath, cHarness);
  const cc = await runCmdAsync(CLANG_BIN, ['-O2', cPath, objPath, '-o', binPath]);
  if (cc.status !== 0) {
    const err = (cc.stderr || cc.stdout || '').trim().slice(0, 300);
    return { pass: false, stage: 'link', errorClass: classifyError('link', err), err, chars };
  }
  const r = await runCmdAsync(binPath, [], { timeout: 5_000 });
  if (r.status !== 0) {
    const err = (r.stderr || r.stdout || `exit=${r.status}`).trim().slice(0, 300);
    return { pass: false, stage: 'test', errorClass: classifyError('test', err), err, chars };
  }
  return { pass: true, stage: 'verified', errorClass: 'none', err: null, chars };
}

async function verifyCandidate(tmpDir, lang, task, code) {
  const work = fs.mkdtempSync(path.join(tmpDir, `ab_${lang}_${task.id}_`));
  const chars = code.length;
  try {
    if (!code || !code.trim()) {
      return { pass: false, stage: 'empty', errorClass: 'empty_output', err: 'empty code block', chars: 0 };
    }
    if (lang === 'concat_noble') {
      const numBuffers = task.isBuffer ? 1 : 0;
      if (task.isBuffer) {
        const aff = await runCmdAsync(LOWER_BIN, [], {
          input: JSON.stringify({
            mode: 'check-affine-linearity',
            fn_name: task.fnName,
            num_buffers: numBuffers,
            num_inputs: task.numInputs,
            noble_source: code,
          }),
        });
        if (aff.status !== 0) {
          const err = (aff.stdout || aff.stderr || '').trim().slice(0, 300);
          return { pass: false, stage: 'affine', errorClass: classifyError('affine', err), err, chars };
        }
      }
      const low = await runCmdAsync(LOWER_BIN, [], {
        input: JSON.stringify({
          mode: 'lower-noble-native',
          fn_name: task.fnName,
          num_buffers: numBuffers,
          num_inputs: task.numInputs,
          noble_source: code,
        }),
      });
      if (low.status !== 0) {
        const err = (low.stdout || low.stderr || '').trim().slice(0, 300);
        return { pass: false, stage: 'lower', errorClass: classifyError('lower', err), err, chars };
      }
      const art = JSON.parse(low.stdout);
      return await verifyLlvmCandidate(work, art.llvm_x86_64_ir, task.cHarness, chars);
    }
    if (lang === 'noble_ssa') {
      const low = await runCmdAsync(LOWER_BIN, [], {
        input: JSON.stringify({
          mode: 'lower-noble-ssa',
          ssa_source: code,
        }),
      });
      if (low.status !== 0) {
        const err = (low.stdout || low.stderr || '').trim().slice(0, 300);
        return { pass: false, stage: 'ssa_lower', errorClass: classifyError('ssa_lower', err), err, chars };
      }
      const art = JSON.parse(low.stdout);
      const expectedBufs = task.isBuffer ? 1 : 0;
      if (
        art.fn_name !== task.fnName ||
        art.num_buffers !== expectedBufs ||
        art.num_inputs !== task.numInputs
      ) {
        const err = `sig mismatch: got fn=${art.fn_name}(bufs=${art.num_buffers}, inputs=${art.num_inputs}), expected ${task.fnName}(bufs=${expectedBufs}, inputs=${task.numInputs})`;
        return { pass: false, stage: 'sig_mismatch', errorClass: 'sig_mismatch', err, chars };
      }
      return await verifyLlvmCandidate(work, art.llvm_x86_64_ir, task.cHarness, chars);
    }
    throw new Error(`unknown lang ${lang}`);
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
}

// ---------------------------------------------------------------------------
// Async Live Model Invocation (`omp` -> `underclass/...`) with 1 Retry
// ---------------------------------------------------------------------------
function extractCodeBlock(text) {
  const matches = [...text.matchAll(/```[a-zA-Z0-9_.-]*\n([\s\S]*?)```/g)];
  if (matches.length > 0) {
    // Use the last non-empty fenced block (fair if model quotes buggy snippet before fix)
    for (let i = matches.length - 1; i >= 0; --i) {
      const inner = matches[i][1].trim();
      if (inner.length > 0) return inner;
    }
  }
  return text.trim();
}

function spawnOmpOnce(modelKey, prompt, timeoutMs = 120_000) {
  return new Promise((resolve) => {
    const t0 = performance.now();
    const child = spawn(
      'omp',
      [
        '-p',
        '--no-session',
        '--no-tools',
        '--no-lsp',
        '--thinking=low',
        `--model=underclass/${modelKey}`,
        prompt,
      ],
      { stdio: ['ignore', 'pipe', 'pipe'] }
    );
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;

    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, timeoutMs);

    child.stdout.on('data', (c) => outChunks.push(c));
    child.stderr.on('data', (c) => errChunks.push(c));

    child.on('error', (err) => {
      clearTimeout(timer);
      resolve({
        ok: false,
        ms: Math.round(performance.now() - t0),
        raw: '',
        stderr: String(err),
        timedOut: false,
      });
    });

    child.on('close', (code) => {
      clearTimeout(timer);
      const raw = Buffer.concat(outChunks).toString('utf8').trim();
      const stderr = Buffer.concat(errChunks).toString('utf8').trim();
      resolve({
        ok: !timedOut && code === 0 && raw.length > 0,
        ms: Math.round(performance.now() - t0),
        raw,
        stderr: timedOut ? `timeout after ${timeoutMs}ms: ${stderr}` : stderr,
        timedOut,
      });
    });
  });
}

async function callLiveModelWithRetry(modelKey, prompt) {
  let last = await spawnOmpOnce(modelKey, prompt);
  if (last.ok) return { ...last, attempts: 1 };
  // 1 retry on transient network/socket/timeout error
  await new Promise((r) => setTimeout(r, 1500));
  const retry = await spawnOmpOnce(modelKey, prompt);
  return { ...retry, attempts: 2, firstError: last.stderr.slice(0, 200) };
}

async function runPool(items, concurrency, fn) {
  const results = new Array(items.length);
  let nextIdx = 0;
  async function worker() {
    while (true) {
      const idx = nextIdx++;
      if (idx >= items.length) return;
      results[idx] = await fn(items[idx], idx);
    }
  }
  const workers = Array.from({ length: Math.min(concurrency, items.length) }, () => worker());
  await Promise.all(workers);
  return results;
}

// ---------------------------------------------------------------------------
// Statistics & Exact McNemar Two-Sided Binomial Test
// ---------------------------------------------------------------------------
function median(arr) {
  if (arr.length === 0) return 0;
  const s = [...arr].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid] : Math.round((s[mid - 1] + s[mid]) / 2);
}

function mean(arr) {
  if (arr.length === 0) return 0;
  return Math.round((arr.reduce((a, b) => a + b, 0) / arr.length) * 10) / 10;
}

function exactBinomialTwoSidedP(k, n) {
  if (n === 0) return 1.0;
  const m = Math.min(k, n - k);
  // Compute sum_{i=0}^{m} C(n, i) * 0.5^n * 2 (clamped at 1.0)
  let log2p = -n;
  let sum = 0;
  let comb = 1;
  for (let i = 0; i <= m; ++i) {
    if (i > 0) comb = (comb * (n - i + 1)) / i;
    sum += comb * Math.pow(2, log2p);
  }
  return Math.min(1.0, Number((2 * sum).toPrecision(4)));
}

function summarizeGroup(records) {
  const total = records.length;
  const passed = records.filter((r) => r.pass).length;
  const latencies = records.map((r) => r.ms).filter((x) => typeof x === 'number');
  const charsAll = records.map((r) => r.chars).filter((x) => typeof x === 'number' && x > 0);
  const charsPassed = records.filter((r) => r.pass).map((r) => r.chars);
  const stages = {};
  const errorClasses = {};
  for (const r of records) {
    stages[r.stage] = (stages[r.stage] || 0) + 1;
    if (!r.pass) {
      errorClasses[r.errorClass] = (errorClasses[r.errorClass] || 0) + 1;
    }
  }
  return {
    passed,
    total,
    pass_at_1_pct: total > 0 ? Number(((passed / total) * 100).toFixed(1)) : 0,
    mean_ms: mean(latencies),
    median_ms: median(latencies),
    mean_chars: mean(charsAll),
    mean_chars_passed: mean(charsPassed),
    stages,
    error_classes: errorClasses,
  };
}

function computePairedMcNemar(records, filterModel = null) {
  const byKey = new Map();
  for (const r of records) {
    if (filterModel && r.model !== filterModel) continue;
    const key = `${r.model}::${r.task_id}`;
    if (!byKey.has(key)) byKey.set(key, {});
    byKey.get(key)[r.lang] = r.pass;
  }
  let bothPass = 0;
  let bothFail = 0;
  let ssaOnlyPass = 0;
  let concatOnlyPass = 0;
  for (const pair of byKey.values()) {
    const c = Boolean(pair.concat_noble);
    const s = Boolean(pair.noble_ssa);
    if (c && s) bothPass++;
    else if (!c && !s) bothFail++;
    else if (s && !c) ssaOnlyPass++;
    else concatOnlyPass++;
  }
  const discordant = ssaOnlyPass + concatOnlyPass;
  return {
    pairs: byKey.size,
    both_pass: bothPass,
    both_fail: bothFail,
    ssa_only_pass: ssaOnlyPass,
    concat_only_pass: concatOnlyPass,
    exact_mcnemar_p: exactBinomialTwoSidedP(ssaOnlyPass, discordant),
  };
}

// ---------------------------------------------------------------------------
// Mode 1: Verify All 60 Reference Solutions + 10 Cat F Buggy Negative Controls
// ---------------------------------------------------------------------------
async function verifyAllReferences(tmpDir) {
  console.log('=== GPU-HW-41 Reference & Negative-Control Verification ===');
  const refJobs = [];
  for (const task of TASKS) {
    refJobs.push({ task, lang: 'concat_noble', code: task.concatRef });
    refJobs.push({ task, lang: 'noble_ssa', code: task.ssaRef });
  }
  const refResults = await runPool(refJobs, 12, async (j) => {
    const res = await verifyCandidate(tmpDir, j.lang, j.task, j.code);
    return { ...j, res };
  });
  let refPass = 0;
  let refFail = 0;
  for (const r of refResults) {
    if (r.res.pass) refPass++;
    else {
      refFail++;
      console.error(`  [FAIL REF ${r.lang.padEnd(12)}] ${r.task.id}: ${r.res.stage} -> ${r.res.err}`);
    }
  }
  console.log(`  Reference solutions: ${refPass}/${TASKS.length * 2} PASS`);

  const repairTasks = TASKS.filter((t) => t.isRepair);
  const negJobs = [];
  for (const task of repairTasks) {
    negJobs.push({ task, lang: 'concat_noble', code: task.concatBuggy });
    negJobs.push({ task, lang: 'noble_ssa', code: task.ssaBuggy });
  }
  const negResults = await runPool(negJobs, 10, async (j) => {
    const res = await verifyCandidate(tmpDir, j.lang, j.task, j.code);
    return { ...j, res };
  });
  let negOk = 0;
  let negUnexpectedPass = 0;
  for (const r of negResults) {
    if (!r.res.pass) negOk++;
    else {
      negUnexpectedPass++;
      console.error(`  [FAIL NEG ${r.lang.padEnd(12)}] ${r.task.id} buggy starter unexpectedly passed!`);
    }
  }
  console.log(`  Cat F buggy negative controls: ${negOk}/${repairTasks.length * 2} properly FAIL`);

  if (refFail > 0 || negUnexpectedPass > 0) {
    throw new Error(`Reference verification failed: refFail=${refFail}, negUnexpectedPass=${negUnexpectedPass}`);
  }
  return { ref_pass: refPass, ref_total: TASKS.length * 2, neg_controls_failed_as_expected: negOk };
}

// ---------------------------------------------------------------------------
// Main Execution
// ---------------------------------------------------------------------------
async function main() {
  const args = process.argv.slice(2);
  const verifyRefsOnly = args.includes('--verify-refs-only');
  const concArg = args.find((a) => a.startsWith('--concurrency='));
  const concurrency = concArg ? Math.max(1, Number(concArg.split('=')[1])) : 6;
  const modelsArg = args.find((a) => a.startsWith('--models='));
  const models = modelsArg
    ? modelsArg.split('=')[1].split(',').filter(Boolean)
    : ['claude-fable-5-2', 'gpt-6.2-astra'];
  const reportArg = args.find((a) => a.startsWith('--report-path='));
  const reportPath = reportArg ? path.resolve(reportArg.split('=')[1]) : DEFAULT_REPORT_PATH;

  if (!fs.existsSync(LOWER_BIN)) {
    throw new Error(`noble-gpu-lower binary not found at ${LOWER_BIN}`);
  }
  if (!fs.existsSync(`${LLVM21_BIN}/llc`)) {
    throw new Error(`llc not found at ${LLVM21_BIN}/llc`);
  }
  if (!fs.existsSync(CLANG_BIN)) {
    throw new Error(`clang not found at ${CLANG_BIN}`);
  }

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw41_ab30_'));
  try {
    const tRef0 = performance.now();
    const refStats = await verifyAllReferences(tmpDir);
    const refMs = Math.round(performance.now() - tRef0);
    console.log(`  [PASS] All ${refStats.ref_pass}/${refStats.ref_total} reference solutions + ${refStats.neg_controls_failed_as_expected}/10 negative controls verified in ${refMs}ms!\n`);

    if (verifyRefsOnly) {
      return;
    }

    const langs = ['concat_noble', 'noble_ssa'];
    const jobs = [];
    for (const model of models) {
      for (const task of TASKS) {
        for (const lang of langs) {
          jobs.push({ model, task, lang });
        }
      }
    }

    console.log(
      `=== GPU-HW-41 Live Multi-Model A/B Benchmark (${TASKS.length} tasks x ${langs.length} langs x ${models.length} models = ${jobs.length} runs, concurrency=${concurrency}) ===`
    );

    const tBench0 = performance.now();
    let completed = 0;
    const records = await runPool(jobs, concurrency, async (job) => {
      const { model, task, lang } = job;
      const prompt = buildPrompt(lang, task);
      const llm = await callLiveModelWithRetry(model, prompt);
      let ver;
      let extractedCode = '';
      if (!llm.ok) {
        ver = {
          pass: false,
          stage: 'llm_error',
          errorClass: 'llm_error',
          err: (llm.stderr || 'omp returned non-zero/empty').slice(0, 300),
          chars: 0,
        };
      } else {
        extractedCode = extractCodeBlock(llm.raw);
        ver = await verifyCandidate(tmpDir, lang, task, extractedCode);
      }
      completed++;
      const tag = ver.pass ? 'PASS' : `FAIL(${ver.stage}:${ver.errorClass})`;
      console.log(
        `  [${String(completed).padStart(3)}/${jobs.length}] ${model.padEnd(16)} | ${lang.padEnd(12)} | ${task.id.padEnd(24)} | ${tag.padEnd(28)} | ${String(llm.ms).padStart(5)}ms | ${ver.chars} chars`
      );
      return {
        model,
        lang,
        category: task.category,
        task_id: task.id,
        fn_name: task.fnName,
        pass: ver.pass,
        stage: ver.stage,
        errorClass: ver.errorClass,
        err: ver.err,
        ms: llm.ms,
        chars: ver.chars,
        attempts: llm.attempts,
        code: extractedCode,
      };
    });

    const totalBenchSec = Number(((performance.now() - tBench0) / 1000).toFixed(1));

    // Build structured report
    const categories = [...new Set(TASKS.map((t) => t.category))];
    const byModelLang = {};
    for (const model of models) {
      byModelLang[model] = {};
      for (const lang of langs) {
        byModelLang[model][lang] = summarizeGroup(
          records.filter((r) => r.model === model && r.lang === lang)
        );
      }
    }

    const overallByLang = {};
    for (const lang of langs) {
      overallByLang[lang] = summarizeGroup(records.filter((r) => r.lang === lang));
    }

    const byCategory = {};
    for (const cat of categories) {
      byCategory[cat] = {
        combined: {},
        by_model: {},
      };
      for (const lang of langs) {
        byCategory[cat].combined[lang] = summarizeGroup(
          records.filter((r) => r.category === cat && r.lang === lang)
        );
      }
      for (const model of models) {
        byCategory[cat].by_model[model] = {};
        for (const lang of langs) {
          byCategory[cat].by_model[model][lang] = summarizeGroup(
            records.filter((r) => r.category === cat && r.model === model && r.lang === lang)
          );
        }
      }
    }

    const mcnemar = {
      overall: computePairedMcNemar(records),
      by_model: Object.fromEntries(models.map((m) => [m, computePairedMcNemar(records, m)])),
    };

    const perTaskMatrix = TASKS.map((t) => {
      const row = { task_id: t.id, category: t.category };
      for (const m of models) {
        for (const l of langs) {
          const rec = records.find((r) => r.task_id === t.id && r.model === m && r.lang === l);
          row[`${m}::${l}`] = rec ? (rec.pass ? 'PASS' : `FAIL:${rec.stage}`) : 'N/A';
        }
      }
      return row;
    });

    const report = {
      schema: 'noble-ab30-report/v1',
      milestone: 'GPU-HW-41',
      timestamp_utc: new Date().toISOString(),
      elapsed_sec: totalBenchSec,
      config: {
        num_tasks: TASKS.length,
        models: models.map((m) => `underclass/${m}`),
        langs,
        concurrency,
        thinking: 'low',
        binary: LOWER_BIN,
      },
      reference_verification: { ...refStats, elapsed_ms: refMs },
      overall_by_lang: overallByLang,
      by_model_lang: byModelLang,
      mcnemar_paired_analysis: mcnemar,
      by_category: byCategory,
      per_task_matrix: perTaskMatrix,
      records,
    };

    fs.writeFileSync(reportPath, `${JSON.stringify(report, null, 2)}\n`);

    // Print clean summary tables
    console.log('\n================================================================================');
    console.log(`GPU-HW-41 SUMMARY (${jobs.length} live evaluations in ${totalBenchSec}s)`);
    console.log('================================================================================');
    console.log('\n1. Overall Pass@1 by Model x Language:');
    console.log('Model                | Language     | Pass@1          | Mean ms | Med ms | Mean chars');
    console.log('---------------------|--------------|-----------------|---------|--------|-----------');
    for (const m of models) {
      for (const l of langs) {
        const s = byModelLang[m][l];
        console.log(
          `${m.padEnd(20)} | ${l.padEnd(12)} | ${String(s.passed).padStart(2)}/${String(s.total).padEnd(2)} (${String(s.pass_at_1_pct).padStart(5)}%) | ${String(s.mean_ms).padStart(7)} | ${String(s.median_ms).padStart(6)} | ${String(s.mean_chars).padStart(10)}`
        );
      }
    }
    console.log('---------------------|--------------|-----------------|---------|--------|-----------');
    for (const l of langs) {
      const s = overallByLang[l];
      console.log(
        `${'COMBINED (2 models)'.padEnd(20)} | ${l.padEnd(12)} | ${String(s.passed).padStart(2)}/${String(s.total).padEnd(2)} (${String(s.pass_at_1_pct).padStart(5)}%) | ${String(s.mean_ms).padStart(7)} | ${String(s.median_ms).padStart(6)} | ${String(s.mean_chars).padStart(10)}`
      );
    }

    console.log('\n2. Pass@1 by Category (Combined / Fable / Astra):');
    console.log('Category                       | Concat (Comb | Fable | Astra) | SSA (Comb | Fable | Astra)');
    console.log('-------------------------------|-------------------------------|----------------------------');
    for (const cat of categories) {
      const cc = byCategory[cat].combined.concat_noble;
      const sc = byCategory[cat].combined.noble_ssa;
      const cf = models.includes('claude-fable-5-2')
        ? `${byCategory[cat].by_model['claude-fable-5-2'].concat_noble.passed}/5`
        : '-';
      const ca = models.includes('gpt-6.2-astra')
        ? `${byCategory[cat].by_model['gpt-6.2-astra'].concat_noble.passed}/5`
        : '-';
      const sf = models.includes('claude-fable-5-2')
        ? `${byCategory[cat].by_model['claude-fable-5-2'].noble_ssa.passed}/5`
        : '-';
      const sa = models.includes('gpt-6.2-astra')
        ? `${byCategory[cat].by_model['gpt-6.2-astra'].noble_ssa.passed}/5`
        : '-';
      console.log(
        `${cat.padEnd(30)} | ${String(cc.passed).padStart(2)}/${cc.total} (${String(cc.pass_at_1_pct).padStart(5)}%) | ${cf.padStart(5)} | ${ca.padStart(5)} | ${String(sc.passed).padStart(2)}/${sc.total} (${String(sc.pass_at_1_pct).padStart(5)}%) | ${sf.padStart(5)} | ${sa.padStart(5)}`
      );
    }

    console.log('\n3. Paired McNemar Analysis (Exact Two-Sided Binomial Test):');
    console.log(
      `  Overall (${mcnemar.overall.pairs} pairs): both_pass=${mcnemar.overall.both_pass}, ssa_only=${mcnemar.overall.ssa_only_pass}, concat_only=${mcnemar.overall.concat_only_pass}, both_fail=${mcnemar.overall.both_fail}, p=${mcnemar.overall.exact_mcnemar_p}`
    );
    for (const m of models) {
      const mc = mcnemar.by_model[m];
      console.log(
        `  ${m.padEnd(18)} (${mc.pairs} pairs): both_pass=${mc.both_pass}, ssa_only=${mc.ssa_only_pass}, concat_only=${mc.concat_only_pass}, both_fail=${mc.both_fail}, p=${mc.exact_mcnemar_p}`
      );
    }

    console.log('\n4. Error Class Breakdown:');
    for (const l of langs) {
      console.log(`  ${l}: ${JSON.stringify(overallByLang[l].error_classes)}`);
    }

    console.log(`\nSaved structured JSON report to: ${reportPath}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
