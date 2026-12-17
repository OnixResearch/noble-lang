# Proved cost, size, stack, and CT-leakage monotonicity for rewrite passes

## ADDED Requirements

### Requirement: MONOOPT-REWRITE-01
r[MONOOPT-REWRITE-01]

Every rewrite rule admitted into `noble-isa-lap::rewrite_opt` MUST carry a triple-kernel Lean 4.35 proof in `NobleRewriteMonotone.lean` establishing—in addition to functional equivalence—monotone non-increase in modeled step count, encoded machine-code byte length, peak stack depth, and constant-time leakage class (`CtSafe P ==> CtSafe (applyRule r P)`), preserved inductively across arbitrary multi-pass rewrite traces.

#### Scenario: MONOOPT-CASE-01 byte-expanding or CT-breaking rewrite refuted fail-closed

- GIVEN a candidate rewrite rule that replaces a constant-time arithmetic sequence with a secret-dependent branch or expands encoded length past the original byte budget
- WHEN audited against `NobleRewriteMonotone.lean` and `rewrite_opt.rs`
- THEN the rule fails the monotonicity gate fail-closed and cannot be emitted into verified machine code
